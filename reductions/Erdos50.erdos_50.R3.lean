import FormalConjectures.ErdosProblems.«50»
import Mathlib

-- Reduction Erdos50.erdos_50.R3 of Erdős Problem 50 — erdos 50
-- Credit: @adanthar
-- A conditional route through the explicit finite measures nu_z: the law of the sum of -log(1 - 1/p) over
-- the primes p <= z, each present with probability 1/p. This file proves
--   H1 -> H2 -> H3 -> H4 -> the distribution function of phi(n)/n has no positive derivative on [0, 1].
--   H1  open: a uniform upper bound for the mass that super-light hits (atoms of small weight whose largest
--       prime is at most Z^0.7) deliver to a short window: at most twice their compensator, required only
--       at windows around which the measures have bounded density.
--   H2  open: no point carries, on all scales e^-j with j in [j0, 2 j0], a positive excess of realised over
--       expected hit mass together with the regularity that a point of positive derivative has.
--   H3  a published theorem, not yet formalised: an upper bound for the number of primes in [x, x + h],
--       x^beta <= h <= 3 x^beta, for some beta < 4/7 (Guth and Maynard, arXiv:2405.20552, reach 17/30 + eps).
--   H4  split by reduction Erdos50.erdos_50.R3.H4.R1 into the transfer lemma and the core estimate at a
--       point of positive derivative; both halves are proved in Lean (the proofs of its two steps).
-- So with those files this reduction leaves three open steps: H1, H2 and H3.
-- H1 and H2 are statements about the primes only. Their analogues for Poisson random primes have a paper
-- proof (not machine-checked); it is explained in the notes below, in enough detail to be reconstructed.
-- Proved here: the passage from H1 to its form at one point, the contradiction between H2 and the excess
-- that H4 gives, and the separation from totient ratios. The endpoint and separation lemmas are copied
-- unchanged from the merged reduction Erdos50.erdos_50.R2 (section R2Block; see that file for its author).
-- Notation in the hypotheses: l t = -log(1 - 1/t); F D = prod (p - 1); a D = sum l p; P z = primes <= z;
-- M z = prod_{p <= z} (1 - 1/p); nu z S = sum over D subset P z with a D in S of M z / F D;
-- g Phi t B = sum over D subset (primes < t) with F D (t - 1) >= Phi and a D + l t in B of 1/(F D (t - 1)).

/-
NOTES ON THE POISSON-MODEL PROOF (not formalised).

The hypotheses H1 and H2 of this reduction are the two places where the proof of the analogue of
Erdős Problem 50 for Poisson random primes uses randomness. That proof exists on paper only. The
notes below explain it in enough detail to be reconstructed. They are comments: nothing in them is
checked by Lean, and no statement of this file depends on them.

# Reconstruction notes: no finite positive derivative for the Poisson analogue of φ(n)/n

These notes explain a long paper proof so that a reader who has not seen it can rebuild it. The
proof concerns a random model of the primes, not the real primes. It was written and refereed by
AI agents of one model family; it is not machine-checked and no human expert has read it
(Section 9). "The source" means the proof document summarised here.

Names, numbers and labels of statements are the source's (Lemma 1′, Lemma P, II.n.m, III.n.m,
(V1)–(V9), ...), so the two can be matched. Logarithms are natural; "for large j₀" means "for
all j₀ above some threshold".

## 1. Statement, model, definitions

### 1.1 Model and theorem

- 𝒫₀ is the set of the ten real primes 2, 3, ..., 29.
- Π is a Poisson point process on [31, ∞) with intensity dΛ(t) := dt/log t. Put 𝒫 := 𝒫₀ ∪ Π.
  Elements of 𝒫 are called primes (those of Π are reals, not integers).
- For real p ≥ 2 put λ(p) := −log(1 − 1/p). Note λ′(t) = −1/(t(t − 1)), 1/t ≤ λ(t) ≤ 1/(t − 1),
  and for 2 ≤ s < t: (t − s)/t² ≤ λ(s) − λ(t) ≤ (t − s)/(s(s − 1)).
- Given 𝒫, let (ξ_p)_{p∈𝒫} be independent with ξ_p ~ Bernoulli(1/p), and put
  Y := Σ_{p∈𝒫} ξ_p·λ(p),  μ := law(Y | 𝒫),  F(y) := μ((−∞, y]).
  Almost surely Σ_{p∈Π} p^{−2} < ∞, so Y < ∞ a.s. and μ is a random probability measure on
  [0, ∞).
- X := e^{−Y} is the analogue of φ(n)/n. With G(x) := P(X ≤ x | 𝒫) one has
  G(x) = 1 − F((−log x)⁻), so G has a finite positive derivative at x ∈ (0, 1) if and only if
  F has one at y = −log x.

**Theorem.** Almost surely there is no y ∈ (0, ∞) at which F has a derivative F′(y) ∈ (0, ∞).

A point y with F′(y) = L ∈ (0, ∞) is called a *flat point*. Throughout, L denotes F′(y) and
nothing else. The theorem concerns interior points only and says nothing rigorous about the real
primes (Section 8 explains what does carry over).

### 1.2 Atoms, levels, the measures ν_z, the last-prime identity

- For finite D ⊂ 𝒫: a_D := Σ_{p∈D} λ(p), φ(D) := ∏_{p∈D}(p − 1), P⁺(D) := max D; with
  a_∅ = 0, φ(∅) = 1, P⁺(∅) := 1. A finite D ⊂ 𝒫 is called an *atom* (at position a_D).
- For z ≥ 2: 𝒫_z := 𝒫 ∩ [2, z], M(z) := ∏_{p∈𝒫_z}(1 − 1/p), and
  ν_z := Σ_{D⊂𝒫_z} (M(z)/φ(D))·δ_{a_D},
  which is the law of Σ_{p∈𝒫_z} ξ_p λ(p) given 𝒫 (because (1 − 1/p)·1/(p − 1) = 1/p). The
  *weight* of the atom D at level z is M(z)/φ(D). ν_{z⁻}, M(z⁻) use 𝒫 ∩ [2, z) instead. With
  T_z := Σ_{p>z} ξ_p λ(p) one has μ = ν_z ∗ law(T_z). *Heavy* atoms have large weight
  (small φ; e.g. {2} at log 2); *light* ones small weight.
- Filtration: ℱ_t := σ(Π ∩ [31, t)). *Predictable* means: a jointly measurable function of
  (t, Π ∩ [31, t)).
- (R4) Π ∩ [31, z] is finite for every z, almost surely.

**Lemma 2 (last-prime identity).** For every z ≥ 2 and Borel 𝒪 ∌ 0,
ν_z(𝒪) = Σ_{D′⊂𝒫_z} Σ_{p∈𝒫_z, p>P⁺(D′), a_{D′}+λ(p)∈𝒪} M(z)/(φ(D′)(p − 1))
       = Σ_{p∈𝒫_z} (M(z)/M(p))·(1/p)·ν_{p⁻}(𝒪 − λ(p)).
*Proof.* Every nonempty D ⊂ 𝒫_z is D′ ∪ {p} in exactly one way, with p = P⁺(D) and
D′ ⊂ 𝒫 ∩ [2, p); its weight is M(z)/(φ(D′)(p − 1)); for the second form use
M(p) = M(p⁻)(1 − 1/p). ∎

### 1.3 Scales, windows, densities

- A *scale* is u ∈ (0, 1/30]; its *level* is Z := 1/u. Discrete scales: u_j := e^{−j},
  Z_j := e^j, so log Z_j = j.
- K := 100. For c ∈ {4, 24}, a point y and a scale u, 𝒲_c(u) is the set of intervals
  I ⊂ (y − cu, y + cu) with u/K ≤ |I| ≤ 2cu. A *window at scale u* is a member of 𝒲_4(u).
- Densities, for u ≤ u₀ := 1/30 (all at the natural level 1/u):
  σ_u(W) := sup_{I∈𝒲_4(u)} ν_{1/u}({D : a_D ∈ I, φ(D) ≥ u^{−W}})/|I| for real W;
  D_u := σ_u(0); D_u^♯ := sup_{I∈𝒲_24(u)} ν_{1/u}(I)/|I|; D̄_u := sup{D_v^♯ : u ≤ v ≤ u₀}.
  σ_u(W) is nonincreasing in W, and σ_u(W) ≤ D_u ≤ D_u^♯ ≤ K/u.

### 1.4 Hits, rules, realised mass, compensator, excess

- A *hit* at real t ≥ 31 is H = D′ ∪ {t} with D′ ⊂ 𝒫 ∩ [2, t) finite; D′ is its *source*,
  t its *hit prime*; a_H := a_{D′} + λ(t), φ(H) := φ(D′)(t − 1). The hit is *realised* if t ∈ Π.
  By Lemma 2, the atoms of ν_Z with P⁺(D) ∈ Π ∩ [31, Z] are exactly the realised hits.
- A *rule* ℰ is a measurable set of triples (D′, t, Π ∩ [31, t)): whether a hit obeys it may
  depend on the primes below t and nothing else. *Deterministic*: it depends on (D′, t) only.
- g_t^ℰ(𝒪) := Σ 1/φ(H) over D′ ⊂ 𝒫 ∩ [2, t) with (D′, t) ∈ ℰ and a_H ∈ 𝒪. It is predictable,
  and increasing in 𝒪 and in ℰ (𝒪 denotes a Borel set throughout; B is reserved for the cut
  below). g_t^{[𝒲]} denotes g_t^ℰ for the rule φ(H) ≥ e^𝒲.
- *Realised mass*: for p ∈ Π ∩ [31, Z] the ν_Z-mass of the hits D′ ∪ {p} in 𝒪 obeying ℰ is
  c_p^ℰ(𝒪) := M(Z)·g_p^ℰ(𝒪). The factor M(Z) depends on Π ∩ (p, Z], so c_p is not predictable.
- *Compensator*: A^ℰ(𝒪) := M(Z)·∫ g_t^ℰ(𝒪) dΛ(t) over the t-range that ℰ allows.
- *Excess*: X^ℰ(𝒪) := Σ_{p∈Π} c_p^ℰ(𝒪) − A^ℰ(𝒪), pathwise (not itself a martingale).
- *Proxy*: ĉ_t^ℰ(𝒪; Z) := (log t/log Z)·M(t⁻)·g_t^ℰ(𝒪), predictable. With
  r(t, Z) := M(Z) log Z/(M(t⁻) log t): c_p^ℰ = r(p, Z)ĉ_p^ℰ, A^ℰ = ∫ r(t, Z)ĉ_t^ℰ dΛ(t), and
  (2.1) |log r(t, Z)| ≤ 4t^{−1/3} for z₁(ω) ≤ t ≤ Z (from (R1′) below).
  Put X̂^ℰ := Σ_p ĉ_p^ℰ − ∫ ĉ_t^ℰ dΛ and Â^ℰ := ∫ ĉ_t^ℰ dΛ.
- *Monotonicity remark* (used repeatedly): if ℰ ⊂ ℰ′ and every realised hit of ℰ′ in 𝒪 lies in
  ℰ, then the realised masses agree, A^ℰ(𝒪) ≤ A^{ℰ′}(𝒪), hence X^ℰ(𝒪) ≥ X^{ℰ′}(𝒪). A truncation
  that removes no realised hit can only increase the excess.

**The three rules at scale u.** Put Φ_el := Z/(log Z)², 𝒲₂ := ⌊2 log Z⌋,
η_u := 4 log log Z/log Z and B := Z^{1/2+η_u} = Z^{1/2}(log Z)⁴ (so B² = Z(log Z)⁸). All three
rules require 31 < t ≤ B:
- *moderate*: mod_u := {Φ_el ≤ φ(H) < e^{𝒲₂}};
- *super-light*: SL_u := {φ(H) ≥ e^{𝒲₂}};
- *eligible*: el_u := mod_u ∪ SL_u = {φ(H) ≥ Φ_el}.
They are deterministic. At u = u_j: mod_j = {31 < t ≤ B_j, e^j/j² ≤ φ(H) < e^{2j}} with
B_j := e^{j/2}j⁴. Atoms of ν_Z with P⁺(D) > B are the *dense band*.

### 1.5 Chains, anchors, the truncation, loads

- A *chain* from j₀ to 2j₀ in a compact R is a family 𝒞 = (I_j)_{j₀≤j≤2j₀} of intervals in R
  with endpoints in (u_j/K)ℤ, 2u_j ≤ |I_j| ≤ 8u_j, and I_{j+1} ⊂ I_j + [−u_j, u_j].
- Its *anchor* y*(𝒞) is the centre of I_{2j₀}, a point of (u_{2j₀}/(2K))ℤ. Centres move by at
  most |I_j|/2 + u_j ≤ 5u_j per step, so |c_j − y*| < 8u_j and I_j ⊂ (y* − C₁u_j, y* + C₁u_j)
  with C₁ := 12.
- There are at most C_R·8K²·e^{2j₀}·(80K²)^{j₀} chains (C_R := |R| + 1) and at most
  C_R·2K·e^{2j₀} anchors. *Count backwards from I_{2j₀}:* it has ≤ C_R·K·e^{2j₀} left ends and
  ≤ 8K lengths. Given I_{j+1}, the left end of I_j lies in [x − 9u_j, x + u_j], x := left end of
  I_{j+1}, on the mesh u_j/K (≤ 10K + 1 choices), and |I_j| ∈ [2u_j, 8u_j] (≤ 6K + 1 choices);
  (10K + 1)(6K + 1) ≤ 80K². (Counting forwards, on the finer mesh, gives ≈ 163K²; also fine.)
- The *chain of a point* y, 𝒞_y: I_j is the smallest grid interval containing [y − u_j, y + u_j].
  Then 2u_j ≤ |I_j| ≤ 2.02u_j, I_j ⊂ (y − 1.01u_j, y + 1.01u_j), I_{j+1} ⊂ I_j, and
  |y*(𝒞_y) − y| ≤ 0.01·u_{2j₀}.
- Fix rationals τ ∈ (0, 1], L₀ > 0, ε ∈ (0, 1). *Proxy weight* of a hit at scale j:
  ŵ_j(H) := (log t/j)·M(t⁻)/φ(H); the true ν_{e^j}-weight is w_j(H) = r(t, e^j)·ŵ_j(H).
- *Truncation* relative to an anchor y*: j°(H) := max{j ∈ [j₀, 2j₀] : |a_H − y*| < C₁u_j}.
  H is *kept* iff j°(H) exists and ŵ_{j°(H)}(H) ≤ ε·u_{j°(H)}. tr_j := mod_j ∩ {kept}; this
  rule is predictable but not deterministic.
- *Chain load* of t: ℓ̂_t(𝒞) := Σ_j ĉ_t^{tr_j}(I_j; e^j)/(τL₀|I_j|), i.e. the sum over kept hits
  H = D′ ∪ {t} and over j with a_H ∈ I_j and (D′, t) ∈ mod_j of ŵ_j(H)/(τL₀|I_j|), anchor y*(𝒞).
- *Anchor load*: ℓ̂_t^{anc}(y*) := Σ over kept H = D′ ∪ {t} and j₀ ≤ j ≤ j°(H) with
  (D′, t) ∈ mod_j of ŵ_j(H)/(2τL₀u_j).
- All loads are predictable: the future factor M(e^j)/M(t⁻) is replaced by its proxy log t/j.
  Put m_τ := 1.1/τ.

### 1.6 Core-freeness and the cluster claim

- *Shells*: K″ := 10, T_i := 31·(1.1)^i, S_i := [T_i, T_{i+1}); i(t) is the index with t ∈ S_i.
- X_T := T^{4/5}, R_T := T^{−17/20}, T_II(j₀) := exp(√(j₀ log j₀)).
- A point w is *core-free at level T* if there is no finite C ⊂ 𝒫 ∩ [2, T) (C = ∅ allowed) with
  φ(C) ≤ X_T and w − a_C ∈ (0, R_T]. Such a C is a heavy *core* sitting just left of w.
- cf_{j₀}(t, w) := 1 if T_{i(t)} < T_II(j₀); otherwise 𝟙[w is core-free at level T_{i(t)}].
  It is a function of (t, w, Π ∩ [31, T_{i(t)})): predictable and independent of any anchor.
- **(C′)** Let K₀ := 2^{1106} and C₃ := e/(e − 1). For every compact R ⊂ (0, ∞) and all rationals
  τ ∈ (0, 1], L₀ > 0, ε ∈ (0, 1), almost surely, for all large j₀ (random threshold, independent
  of the anchor) and all anchors y* ∈ (u_{2j₀}/(2K))ℤ ∩ R:
  Σ_{q∈Π} (ℓ̂_q^{anc}(y*) − b)_+ · cf_{j₀}(q, y* − λ(q)) ≤ j₀/8,  b := C₃K₀ε/(τL₀).
  Without the factor cf the statement is false (Section 3.10).

### 1.7 Absolute constants and the order of all choices

The absolute constants K, C₁, C₃, K″, c, c′, δ, C_P, C₆, k₀, C₆′, C₃′, ρ₀, K₀ (values and uses in
Section 7) are fixed before anything else.

At a flat point y (with ω in the probability-one event Ω* of Section 3.10) the remaining
choices are made in this order:
1. κ₀ := L/2; then u₁, D_max, a, a′ and c(a′) > 0 (Corollary 8′), where
   c(a) := 1 − a·log(1 + 1/a).
2. κ := c(a′)·L/8.
3. Rationals L₀ ∈ [L/2, L] and τ ∈ (0, c(a′)/2].
4. A rational ε with 0 < ε < 1 and ε ≤ ε₂(τ, L₀) := b₀(τ)·τL₀/(C₃K₀), where
   b₀(τ) := 1/(32·m_τ·(4 + log(80K²))) and m_τ = 1.1/τ.
5. The separation level ε/2 (Lemma 1′(b) used in Lemma 10.2).
6. j₀ large (depending on y, ω and all of the above).
The exceptional null set is a countable union indexed by (τ, L₀, ε, n), with R_n := [1/n, n],
and does not depend on y. Nothing chosen later feeds back into a′: Corollary 8′(iii) gives the
bound (L + κ)ψ_{a′} for every κ ≤ κ₀ with the same a′.

"Large" is astronomical (Section 10, item 3); no numerical experiment reaches such scales.

### 1.8 Notation warnings
- Densities σ_u, D_u, D_u^♯, D̄_u depend on the point y (windows are taken around y). Every o(1)
  at a flat point is uniform over windows but depends on (y, ω) through u_f (absorbed by u₁, u₇,
  j₈, j₉).
- *Renamed with respect to the source* (to remove double meanings): Part II's conditioning level
  P_J := j^{1.8} (source: P₀, which in Part III is 900j₀/log j₀); Part II's random bound ρ_M ≥
  M(Z)log Z (source: ρ₀, which in Part III is the constant 1100); t₃ := 3e^{5j/8} (source: T_j);
  j_PT, the threshold of Proposition T (source: j_T, a moment order in Part III); Part II formula
  labels carry a prefix J; m_τ := 1.1/τ (source: m, also the radius index m ∈ {1, 2} of Part III);
  k_i^{(m)} for the shell kernel (source: κ_i^{(m)}); ζ for the factor in (P5), (4.1a) (source: ϑ);
  ℒ for the number of levels in III.13 (source: I); 𝔈 for the exponential martingale (source: ℰ,
  also a rule); 𝒪 for a Borel set (source: B); C_y in Lemma 1′ (source: C_L).
- *Remaining overloads*, harmless in context: B is the cut Z^{1/2+η_u} (Part I) and a large part
  (Parts II, III); κ is a density slack in Part I and a class index in Part III; X is e^{−Y}, an
  excess X^ℰ, X_t(J; 𝒲), a small part X_b, and X_T = T^{4/5}; Z_i (shell ratio) is unrelated to
  Z_j = e^j; δ is Lemma F's parameter, δ′ that of Cor 2.4, δ = 1/25 in Part III, and the δ of
  (H-exc^U_w); σ = 1/5 (Part II) is a tilt exponent, unrelated to σ_u(W); I is an interval;
  Z₂(ω) and Z₂(ω, δ′) are different thresholds. Also: 𝔓 is the set of rational triples (3.10)
  and the set of copies with a private point (5.3); κ_ρ(r, S) and κ_{b′} in (5.8) are not class
  indices; m_B (class mass), m_b (least private point), m* (Part II) differ; Ξ is a marked process,
  Ξ_ℓ a count; K = 100, but K, K_b in Part III are sets; H is a hit, Lemma H, or a set (Step 3);
  Q = j⁵ (Part II) and Q in (Req); E1, E2 (cases of J4) are not (E1a), (E2); 𝒲 is a threshold and,
  in (Pt-low), a grid; R = 31^{−1/2} in (E1′) is not the compact R.

## 2. The strategy in one page

Suppose F′(y) = L ∈ (0, ∞).

*Step A: transfer.* As μ = ν_z ∗ law(T_z) with a tiny tail T_z, on windows near y at scale u
every ν_z (z ≥ 1/u) has density L ± κ, and no atom near y weighs more than κu (Lemma 1′).

*Step B: split by the largest prime.* For a window I at scale u, ν_Z(I) is the mass of atoms
with P⁺(D) > B (dense band) plus that of realised hits with hit prime ≤ B. In the dense band Π
is regular on intervals of length (log Z)³, so realised mass is compensator times 1 + o(1)
(Lemma 3′). A source at distance d contributes about (|I|/d)·(its weight)/log(1/d); summing over
distances u^θ gives an integral over θ of source densities at scale u^θ (Lemma P). With density
L + κ and θ ∈ [1/2 + η_u, 1] the dense band carries ≤ (L + κ)(1/2 − η_u + o(1))|I| (Cor 5.1).

*Step C: the hit compensator is less than half.* Eligible hits have φ(H) ≥ Z/(log Z)², so a
source at scale u^θ needs φ(D′) ≥ Z^{W_θ}, W_θ ≈ 1/θ − 1. Super-light sources have density
≤ (L + κ)ψ_{a′}(W), ψ_a(W) := min(1, a/W) (Corollary 8′), by a recursion over scales (Lemma 6′,
with Lemma 5′ for its super-light hits) whose linear part 𝒯ψ(V) := ∫₀¹ ψ(V/θ − 1) dθ has ψ_a
as a strict supersolution: 𝒯ψ_a ≤ r_aψ_a, r_a < 2/3 (Lemma 7′). As ∫₀^{1/2} ψ_{a′}(1/θ − 1) dθ =
1/2 − c(a′), A^{el}(I) ≤ (L + κ)(1/2 − c(a′) + o(1))|I|.

*Step D: the excess (Proposition 9′).* With Lemma 5′ for the super-light realised mass,
ν_Z(I) ≤ (L + κ)(1 − c(a′))|I| + X^{mod}(I) + o(|I|); as ν_Z(I) ≥ (L − κ)|I|, realised moderate
hits exceed their compensator by ≥ (c(a′)/2)L|I|, at every window of every small scale.

*Step E: no chain sustains the excess.* Along 𝒞_y, normalising by τL₀|I_j| and summing over
j₀ ≤ j ≤ 2j₀: Σ_q ℓ̂_q − ∫ ℓ̂_t dΛ ≥ (3/4)(j₀ + 1), ∫ ℓ̂_t dΛ ≤ m_τ(j₀ + 1), with predictable loads.
Capped at b, a multiplicative Freedman inequality (Lemma F) makes an excess j₀/2 cost
e^{−(4+log 80K²)j₀} per chain, beating the e^{O(j₀)} chains (Lemma 11′). Above the cap only
primes with more than K₀ kept hits near the anchor count; (C′) bounds them by j₀/8 at anchors
with core-free landings, which a flat point's anchor has (Lemma B1); and
(3/4)(j₀ + 1) − j₀/8 > j₀/2.

*Where randomness is used.* (i) Regularity (R1′), (R2), (R3), (G1). (ii) Lemmas E, F (Mecke),
in Lemma 5′, Lemma 11′ and Part III. (iii) In Theorem J and Part III: conditional moments via
independent "copies", marking of Π, and pivot integration by the multivariate Mecke formula.
(iv) Borel–Cantelli over countable families. Deterministic given (i): Lemmas 1′, 2, P, 7′, R,
10.1, 10.2, B1, and the deductions of Lemmas 3′, 6′, 10.3, Cor 8′, Prop 9′ from their inputs.

## 3. Part I: a flat point forces an excess, and no chain sustains it

Part I uses from Part II only Lemma 5′ and from Part III only (C′). Parts II and III use from
Part I only Section 3.1, Lemmas E and F, and the definitions of Sections 1.4–1.6.

### 3.1 Regularity of the random primes (I.§1)

N(x) := #(𝒫 ∩ [2, x]). Each statement holds almost surely, with random thresholds that do not
depend on any point y.
- **(R1′) Mertens with a rate.** There are z₁(ω) and ϱ_∞(ω) ∈ (0, ∞) with
  |log(M(Z) log Z/(M(W) log W))| ≤ 3W^{−1/3} for z₁ ≤ W ≤ Z, and M(z) log z → ϱ_∞; the same
  with M(t⁻) and constant 4. *Proof.* Q(z) := Σ_{p∈Π,p≤z} λ(p) − ∫_{31}^z λ dΛ is a martingale
  with Var(Q(z′) − Q(z)) ≤ ∫_z^∞ λ² dΛ ≤ 1.1/(z log z). Doob: P(sup_{z′≥z}|Q(z′) − Q(z)| ≥ x)
  ≤ 1.1/(x²z log z); at z = 2^k, x = 2^{−k/3} this is summable, so for 2^k ≤ W < 2^{k+1} and
  k ≥ k₁(ω), |Q(Z) − Q(W)| ≤ 2.6W^{−1/3}. Then log(M(W)/M(Z)) = Q(Z) − Q(W) + ∫_W^Z λ dΛ, with
  ∫_W^Z dt/(t log t) = log log Z − log log W and 0 ≤ ∫_W^Z (λ − 1/t) dΛ ≤ 0.6/(W log W); constant
  3 follows, and 4 for M(t⁻) ≤ M(t)(1 + 1/(t − 1)). ϱ_∞ is random (Var of lim Q ≈ 0.0077), not
  e^{−γ}: every use of (R1′) is a ratio.
- **(R2)** m(z) := Σ_{p∈𝒫,p>z} p^{−2} ≤ 3/(z log z) for z ≥ z₀(ω); hence E[T_z | 𝒫] ≤
  3.2/(z log z). (Chebyshev at z = 2^k, interpolation.)
- **(R3) Short intervals.** There are z₀(ω) and an absolute C such that for every interval
  J ⊂ [z₀, ∞) with |J| ≥ (log inf J)³: |#(Π ∩ J) − ∫_J dΛ| ≤ C(log inf J)^{−1/2}·∫_J dΛ.
  *Proof.* Fix a dyadic block [x, 2x], x ≥ e^{36}. Take grid points of mesh (log x)^{5/2} in
  [x, 2x + 4(log x)³] and all grid intervals of length in [(log x)³/2, 4(log x)³]: O(x) of them.
  Each count is Poisson with mean μ ∈ [(log x)²/3, 5(log x)²]; Chernoff, P(|N − μ| ≥ δμ) ≤
  2e^{−δ²μ/3} (δ ≤ 1), with δ := 6(log x)^{−1/2} gives ≤ 2x^{−4}; the union is O(x^{−3}), summable
  over x = 2^k. An interval of length in [(log x)³, 2.1(log x)³] lies between two grid intervals
  whose lengths differ by ≤ 4(log x)^{5/2}, a relative error O((log x)^{−1/2}). Longer intervals
  are cut into such pieces, each assigned to the block of its left end (the grid runs 4(log x)³
  past 2x, so no piece is cut at a dyadic point).
- **(G1)** N(x) ≤ C_N(ω)·x/log x for all x ≥ 2 ((R3) on [x, 2x] for large x, (R4) below).
  Hence log φ(D)/log Z ≤ N(Z) for D ⊂ 𝒫_Z.
- Ω₀ is the event on which (R1′), (R2), (R3), (R4), (G1) hold.

### 3.2 Martingale tools and proxies (I.§2)

**Lemma E (exponential martingale).** Let h(t, π) ∈ [0, R] be jointly measurable, h_t :=
h(t, Π ∩ [31, t)), s ≥ 0. Then 𝔈_{T′} := exp(s·Σ_{p∈Π,p<T′} h_p − ∫_{31}^{T′}(e^{s h_t} − 1) dΛ),
31 ≤ T′ ≤ T < ∞, is a martingale for (ℱ_{T′}) with mean 1.
*Proof.* Pathwise 𝔈_{T′} = 1 + Σ_{p<T′} H_p − ∫^{T′} H_t dΛ, H_t := 𝔈_t(e^{s h_t} − 1) predictable;
the Mecke formula gives E[G Σ_{T″≤p<T′} H_p] = E[G ∫_{T″}^{T′} H_t dΛ] for G ∈ ℱ_{T″}, because
adding a point at t ≥ T″ changes neither G nor Π ∩ [31, t). ∎ Corollary used in Part III,
(3.0): for deterministic bounded h ≥ 0, E exp(s Σ_{p<x} h(p)) = exp(∫_{31}^x (e^{s h} − 1) dΛ).

**Lemma F (multiplicative Freedman).** With h as in Lemma E, δ ∈ (0, 1], x > 0:
P(∃T′ ≤ T : Σ_{p∈Π,p<T′} h_p ≥ (1 + δ)·∫_{31}^{T′} h_t dΛ + x) ≤ exp(−δx/R).
*Proof.* s := δ/R; e^y − 1 ≤ y + y² on [0, 1] gives e^{sh} − 1 ≤ sh(1 + δ), so on the event
log 𝔈_{T′} ≥ sx; Ville's inequality for the nonnegative left-continuous martingale 𝔈 (sup over
rationals). ∎ No quadratic-variation bound is needed, and a bound ∫h dΛ ≤ mn can simply be made
part of the event: then Σh − ∫h ≥ y implies Σh ≥ (1 + δ)∫h + (y − δmn).

**Lemma 2.3 (small hit primes drop out).** If a rule only contains hits with φ(H) ≥ Φ and
Φ > q*·φ(𝒫 ∩ [2, q*]), then g_t^ℰ ≡ 0 for t ≤ q*. (φ(H) ≤ φ(𝒫 ∩ [2, q*])·q*.)

**Corollary 2.4 (ratio form).** Let δ′ ∈ (0, 1/2] and let ℰ be a rule with Φ ≥ Z^{1/2}. On Ω₀,
for Z ≥ Z₂(ω, δ′), every Borel 𝒪 and real t ≤ Z: (1 − δ′)ĉ_t ≤ r(t, Z)ĉ_t ≤ (1 + δ′)ĉ_t; hence
X^ℰ(𝒪) ≤ (1 + δ′)X̂^ℰ(𝒪) + 2δ′Â^ℰ(𝒪) and Â^ℰ(𝒪) ≤ A^ℰ(𝒪)/(1 − δ′).
*Proof.* q* := max(z₁, (8/δ′)³), (2.1) above q*, Lemma 2.3 below q*. ∎

### 3.3 Transfer and separation (Lemma 1′, I.§3)

**Lemma 1′.** Suppose F′(y) = L ∈ (0, ∞). For every κ > 0 there is u_f = u_f(y, κ, ω) with
0 < u_f ≤ min(1/30, 1/z₀(ω)) such that for all u < u_f and all z ≥ 1/u:
(a⁺) ν_z(I) ≤ (L + κ)|I| and (a⁻) ν_z(I) ≥ (L − κ)|I| for I ∈ 𝒲_24(u);
(b) every atom of ν_z in (y − 24u, y + 24u) has weight ≤ κu.
*Proof.* Let ω_y(r) := sup_{0<|x−y|≤25r} |F(x) − F(y) − L(x − y)|/r → 0. Write
μ = ν_z ∗ τ_z (τ_z = law T_z). Let s = κ′u, κ′ ≤ 1.
1. (U): for any interval I ⊂ (y − 24u, y + 24u), μ(I + [0, s]) ≥ ν_z(I)·P(T_z ≤ s), with
   P(T_z > s) ≤ E T_z/s ≤ 3.2/(κ′ log(1/u)) =: p_u, and μ(I + [0, s]) ≤ L(|I| + s) + 2ω_y(u)u.
   So ν_z(I) ≤ (1 − p_u)^{−1}(L(|I| + κ′u) + 2ω_y(u)u).
2. (b): (U) for a single point with κ′ = min(1, κ/(3L)). (a⁺): (U) with κ′ = min(1, κ/(3LK)).
3. (a⁻): μ(I) ≤ ν_z(I − [0, s]) + ∫_{(s,ρ]} ν_z(I − t) dτ_z(t) + P(T_z > ρ), ρ small fixed;
   (U) at scale u + t/24 bounds ν_z(I − t) by C_y(u + t), so both error terms are o(u); apply to
   [x₁′ + s, x₂′] for a window [x₁′, x₂′]. ∎
(b) is the "separation" of a flat point from heavy atoms; it needs no lower bound on |I|.

### 3.4 The potential lemma (Lemma P, I.§4)

*Setting.* On Ω₀; y any point, u small, Z = 1/u; I = [x₁, x₂] ⊂ (y − 5u, y + 5u) with |I| ≤ 10u
(no lower bound); 31 ≤ t₁ < t₂ ≤ Z; Φ ≥ 0. For a source D′ ⊂ 𝒫_Z: d(D′) := x₁ − a_{D′} (distance
to the near end); T₀(D′) := {t ≥ 31 : a_{D′} + λ(t) ∈ I} (an interval); T₁(D′) := T₀(D′) ∩
(max(t₁, P⁺(D′)), t₂]; 𝒮 := {D′ : T₁(D′) ≠ ∅, φ(D′)(sup T₁(D′) − 1) ≥ Φ}; and the *potential*
P_{Φ;t₁,t₂}(I) := Σ_{D′∈𝒮} (M(Z)/φ(D′))·∫_{T₁(D′)} dt/((t − 1) log t).
*Domination:* for the rule ℰ = {t₁ < t ≤ t₂, φ(H) ≥ Φ}, A^ℰ(I) ≤ P_{Φ;t₁,t₂}(I) (Tonelli;
the threshold is relaxed to the largest t).

**Lemma P.** Assume Φ ≥ Z^{1/2} or t₁ ≥ Z^{1/4}. Put w_min := max(3u, (λ(t₂) − |I|)/2.02) and
w_max := λ(t₁)/2 < 1/60. Let Σ(w, W) be nonincreasing in W, measurable in w, with
σ_w(W) ≤ Σ(w, W) for all w ∈ [w_min, w_max], W ∈ ℝ. Then for Z ≥ Z₂(ω) (depending only on z₁
and φ(𝒫_{z₁}), not on y, I, Φ, t₁, t₂):
P_{Φ;t₁,t₂}(I) ≤ |I|·∫_{θ₁}^{θ₂} (1 + 11/(θ log Z))·Σ(u^θ, W_θ) dθ
               + 𝟙[λ(t₂) < 17u]·17·D_u^♯·|I|/log Z,
where W_θ := log Φ/(θ log Z) − 1 (W_θ := −1 if Φ ≤ 1) and [θ₁, θ₂] = {θ : u^θ ∈ [w_min, w_max]}.
For Φ = Z^V, W_θ = V/θ − 1: a band dθ at distance u^θ contributes |I|·σ_{u^θ}(W_θ)dθ.
*Proof.* Use dt/(t − 1) = t|dλ| and t(λ) := λ^{−1}(λ) ∈ [1/λ, 1/λ + 1].
1. *One source with d ≥ 7u.* On T₀, λ(t) ∈ [d, d + |I|], so t ≤ t_b := t(d) and
   ∫_{T₁} dt/((t − 1) log t) ≤ |I|·t_b/log t_b. Also D′ ∈ 𝒮 forces φ(D′) ≥ Φ·d and
   P⁺(D′) < t_b ≤ 1/d + 1.
2. *Sliding shells.* Use the identity 1/d = K∫_{d/(1+1/K)}^{d} ds/s² (an average over all shell
   positions). Exchange sum and integral; for fixed s the sources with s ≤ d < s(1 + 1/K) have,
   with w := s/2: d·t_b ≤ 1 + 4w, t_b ≥ 1/(4w), D′ ⊂ 𝒫_{1/w}, φ(D′) ≥ Φw = (1/w)^W with
   W = log Φ/log(1/w) − 1, and a_{D′} ∈ J_s := (x₁ − s(1 + 1/K), x₁ − s], which is a member of
   𝒲_4(w) of length 2w/K. So their total is at most
   (1 + 4w)·(M(Z)/M(1/w))·σ_w(W)·(s/K)/log(1/(4w)) = c̃(w)σ_w(W)(s/K)/log Z, with
   c̃(w) := (1 + 4w)·[M(Z) log Z/(M(1/w) log(1/w))]·log(1/w)/log(1/(4w)).
   Since ds/s = log Z·|dθ| for w = u^θ, the sources with d ≥ 7u give |I|∫ c̃·σ_{u^θ}(W_θ) dθ.
   The w-range follows from d ≥ 7u, d ≤ λ(t₁), d + |I| ≥ λ(t₂).
3. *The factor c̃.* If 1/w ≥ z₁, (R1′) gives c̃ ≤ 1 + 10.6/ℓ ≤ 1 + 11/(θ log Z), ℓ := log(1/w)
   ≥ 4.09 (numerically sup (c̃ − 1)ℓ = 10.11 at w = 1/60). If 1/w < z₁ the inner sum is empty for
   large Z, under either hypothesis (this is the only use of Φ ≥ Z^{1/2} or t₁ ≥ Z^{1/4}).
4. *Sources with d < 7u* exist only if λ(t₂) < 17u. For them t(λ) ≥ Z/17, so the integral is
   ≤ (1 + o(1))(|I|/u)/log Z; they lie in J := (x₁ − 7u, x₂ − u) ∈ 𝒲_24(u), total weight
   ≤ 16u·D_u^♯. ∎
*Why sliding shells.* Fixed shells [v_i, v_i(1 + 1/K)) lose a factor 1 + 1/(2K) (mass at the
near end of each shell), which would have to be small compared with c(a′), while a′ depends on
K: circular. Sliding shells remove the loss, so K = 100 stays absolute.

### 3.5 Dense bands (Lemma 3′, Corollary 5.1, I.§5)

ℓ_* := (log Z)³; dense_Φ(I) := ν_Z({D : a_D ∈ I, P⁺(D) > B, φ(D) ≥ Φ}).

**Lemma 3′.** On Ω₀ there is u₃(ω) such that for u ≤ u₃, all y, all I ⊂ (y − 5u, y + 5u) with
u/K ≤ |I| ≤ 10u and all Φ ≥ 0:
dense_Φ(I) ≤ (1 + C(log Z)^{−1/2})·P_{Φ;B,Z}(I) + 50K·D̄_u·|I|·(log Z)^{−6}.
*Proof.* By Lemma 2, dense_Φ(I) ≤ Σ_{D′∈𝒮} (M(Z)/φ(D′)) Σ_{p∈Π∩T₁(D′)} 1/(p − 1) with
(t₁, t₂) = (B, Z).
1. *Long T₁(D′)* (length ≥ ℓ_*): cut into pieces of length in [ℓ_*, 2ℓ_*), apply (R3) on each
   (ℓ_* ≥ (log s)³ for s ≤ Z): sum ≤ (1 + C(log Z)^{−1/2})∫_{T₁} dt/((t − 1) log t).
2. *Short T₁(D′).* If t_a := inf T₀ ≥ B then |T₀| ≥ |I|t_a(t_a − 1) ≥ (u/K)B(B − 1) ≥
   (log Z)⁸/(2K) ≥ 3ℓ_* (this is what η_u = 4 log log Z/log Z is chosen for). So a short T₁ is
   cut by B, by Z, or by P⁺(D′). Pad it to length ℓ_*; by (R3) it holds ≤ N_* ≤ 3ℓ_*/log Z points.
   (α) Cut at B: a_{D′} in an interval of length ≤ ℓ_*/B², D′ ⊂ 𝒫_{2B}; pad it to a member of
   𝒲_24(1/(2B)); total ≤ 2D̄_u·u(log Z)^{−6}/K. (β) Cut at Z: a_{D′} in an interval of length
   ≤ 2ℓ_*u²; total ≤ 6D_u^♯u²(log Z)²/K.
   (γ) Cut at p′ = P⁺(D′) ≥ B (two Poisson primes within ℓ_*; there is no minimum gap): group
   by T ≤ p′ < 2T, T = B·2^k; a_{D′} ∈ J_T with 1/(2T) ≤ |J_T| ≤ 11.1/T, a member of
   𝒲_24(1/(2T)) (or of 𝒲_24(u) if 2T > Z); group total ≤ 34D̄_u ℓ_*/(T² log Z); sum over k
   ≤ 46D̄_u·u(log Z)^{−6}.
   With u ≤ K|I| the three totals are ≤ 50K·D̄_u|I|(log Z)^{−6}. ∎

**Corollary 5.1.** If F′(y) = L, u < u_f(y, κ)², u ≤ u₃, Z ≥ Z₂(ω), then for I as in Lemma 3′:
ν_Z({D : a_D ∈ I, P⁺(D) > B}) ≤ (L + κ)·|I|·(1/2 − η_u + C(log Z)^{−1/2}).
*Proof.* Lemma 3′ and Lemma P with Φ = 0, (t₁, t₂) = (B, Z), Σ ≡ L + κ, valid by Lemma 1′(a⁺)
at the scales u^θ ≤ u^{1/2} < u_f; the θ-range lies in [1/2 + η_u, 1] (u^θ ≤ λ(B)/2 ≤ 1/B);
the scales entering the additive term lie in [u, 1/(2B)], so D̄_u may be replaced by L + κ. ∎

### 3.6 Propagation (Lemma 5′ quoted, Lemma 6′; I.§6)

**Lemma 5′ (proved in Part II, Section 4.7).**
 Let R′ be a compact set containing a neighbourhood
of the range of the points y considered, K = 100. Almost surely there is u₅ > 0 such that for all
u < u₅, all intervals I ⊂ R′ with u/K ≤ |I| ≤ 8u, all integers 𝒲 ∈ [2 log Z − 1,
3(log Z)²/log log Z] and all real T′ ≤ Z^{5/8}:
M(Z)·Σ_{p∈Π,p<T′} g_p^{[𝒲]}(I) ≤ (1 + (log Z)^{−1/2})·M(Z)·∫_{31}^{T′} g_t^{[𝒲]}(I⁺) dΛ(t)
                                  + |I|·(log Z)^{−4/3},
with I ⊂ I⁺, |I⁺| ≤ (1 + 6/log Z)|I| and I⁺ ⊂ I + [−3|I|/log Z, 3|I|/log Z]. Its event is Ω₅(R′).
Needed: the same integer threshold on both sides; |I⁺|/|I| → 1 (a fixed 1 + 2/K would not do in
Proposition 9′); all small u, not only u_j (Lemma P integrates over a continuum of scales).

Put V*(u) := 3 log Z/log log Z.

**Lemma 6′.** On Ω₀ ∩ Ω₅ there is u₄(ω) such that for u ≤ u₄, all y in the range,
all V ∈ [2, V*(u)] and every Σ as in Lemma P that is a majorant on all of w ∈ [3u, 1/60]:
σ_u(V) ≤ (1 + C(log Z)^{−1/2})·∫_{θ₀}^{θ*} (1 + 11/(θ log Z))·Σ(u^θ, V⁻/θ − 1) dθ
         + 22·D̄_u/log Z + (log Z)^{−4/3},
with V⁻ := V − 1/log Z, θ₀ := log 60/log Z, θ* := 1 − log 3/log Z (only scales in [3u, 1/60]).
*Proof.* Fix I ∈ 𝒲_4(u), 𝒲 := ⌊V log Z⌋, Φ := e^𝒲 ∈ [Z^V/e, Z^V]. Split atoms of ν_Z in I with
φ(D) ≥ Z^V by P⁺(D):
1. P⁺(D) ∈ 𝒫₀ or D = ∅: φ(D) ≤ φ(𝒫₀) < Z²/e, none for small u.
2. P⁺(D) > B: Lemma 3′.
3. P⁺(D) ∈ Π ∩ [31, B]: mass ≤ M(Z)Σ_{p≤B} g_p^{[𝒲]}(I); Lemma 5′ with T′ ↓ B (B < Z^{5/8};
   right side continuous in T′) bounds it by the compensator on I⁺, which domination bounds by
   P_{Φ;31,B}(I⁺).
Apply Lemma P to both potentials (Φ ≥ Z^{1/2}; log Φ ≥ V⁻ log Z). Item 3's θ-range is
[θ₀, 1/2 + η_u + 2/log Z], item 2's lies above 1/2 + η_u; on the overlap (length ≤ 3/log Z) use
the majorant D̄_u for item 3 (σ_w ≤ D_w^♯ ≤ D̄_u for w ≥ u). Additive terms: 17D_u^♯/log Z,
≤ 4D̄_u/log Z, 50K D̄_u(log Z)^{−6}, (log Z)^{−4/3}. ∎
*Remark.* Scale u uses σ only at scales ≥ 3u, so the induction of Cor 8′ is well founded.
Sources within 7u, bounded only by D_u^♯, give the additive 22D̄_u/log Z (not multiplicative).

### 3.7 The supersolution (Lemma 7′, I.§7)

For a ≥ 2: ψ_a(x) := min(1, a/x) for x > 0, ψ_a(x) := 1 for x ≤ 0; (𝒯ψ)(V) := ∫₀¹ ψ(V/θ − 1) dθ
for V ≥ 2; c(a) := 1 − a log(1 + 1/a).

**Lemma 7′.**
(a) 𝒯ψ_a(V) = 1 − V·c(a) for a ≤ V ≤ a + 1, and = a(V log(V/(V − 1)) − 1) for V ≥ a + 1.
(b) sup_{V>a} 𝒯ψ_a(V)/ψ_a(V) = r_a := 1/(4a·c(a)), attained at V = 1/(2c(a)) ∈ (a, a + 1);
    r_a decreases in a, r₂ = 1/(8 − 16 log 1.5) = 0.661132 < 2/3, r_a → 1/2.
(c) 1/2 − ∫₁^∞ ψ_a(t)/(1 + t)² dt = c(a), and 1/(2a) − 1/(3a²) < c(a) < 1/(2a). For any ψ,
    ∫₀^{1/2} ψ(1/θ − 1) dθ = ∫₁^∞ ψ(t)/(1 + t)² dt.
(d) 𝒯1 = 1, and ψ_a(x⁻) ≤ (x/x⁻)ψ_a(x) for 0 < x⁻ ≤ x.
*Proof.* (a) ψ_a(V/θ − 1) = 1 iff θ ≥ V/(a + 1), else aθ/(V − θ). (b) (V/a)𝒯ψ_a(V) =
V(1 − Vc)/a on (a, a + 1] (maximum 1/(4ac) at 1/(2c), inside by (c)) and is decreasing on
[a + 1, ∞); a·c(a) increases (derivative ≥ x²(1/3 − x/2 + 4x²/15), x = 1/a). (c) Integrate. ∎
Values: r_a = 0.661132, 0.565661, 0.503331 at a = 2, 5, 100; c(2) = 0.189070. (𝒯 fixes the
Dickman tail, so it damps only multiplicative errors; not used in proofs.)

### 3.8 Lemma R and Corollary 8′ (I.§8)

**Lemma R (Rankin).** On Ω₀ there is u_R(ω) such that for u ≤ u_R:
ν_Z({D : φ(D) ≥ Z^{V*(u)}}) ≤ u^{5/2}, hence σ_u(V) ≤ K·u^{3/2} for V ≥ V*(u).
*Proof.* Markov for φ(D)^s under ν_Z: ν_Z(φ ≥ Z^V) ≤ exp(−sV log Z + Σ_{p∈𝒫_Z} p^{s−1}); with
V = V*(u), s = log V/log Z, V log V ≥ 2.9 log Z and the sum is O(log Z/(log log Z)²) by (G1). ∎

**Corollary 8′.** On Ω₀ ∩ Ω₅, let F′(y) = L ∈ (0, ∞), κ₀ := L/2, and
u₁ := min(u_f(y, κ₀), u₃, u₄, u_R, u₆), where u₆(L, ω) ensures for u ≤ u₆: (u-a) log log Z ≥ 3;
(u-b) (1 + C(log Z)^{−1/2})((1 + 2/log Z)·0.6612 + 24.2/log Z) ≤ 0.75; (u-c) (log Z)^{−1/3} ≤ 15L;
(u-d) K u^{1/2} ≤ 300 L log(1/u)/C_N. Define
D_max := max(L + κ₀, sup{D_v^♯ : u₁ ≤ v ≤ u₀}), V₁ := sup{log φ(D)/log(1/v) : u₁ ≤ v ≤ u₀,
D ⊂ 𝒫_{1/v}}, a := max(200, V₁ + 1), a′ := a·D_max/L. All are finite, and:
(i) D_v^♯ ≤ D_max for all v ∈ (0, u₀];
(ii) σ_v(W) ≤ D_max·ψ_a(W) for all v ∈ (0, u₀] and all W;
(iii) for every κ ∈ (0, κ₀], every v < u_f(y, κ) and all W: σ_v(W) ≤ (L + κ)·ψ_{a′}(W).
None of u₁, D_max, a, a′ depends on κ or on any later parameter.
*Proof.* (i) by definition for v ≥ u₁, by Lemma 1′(a⁺) below. (ii) For W ≤ a trivial. For
W > a and v ≥ u₁: no atom has φ ≥ v^{−W} (W > V₁). For v < u₁ induct on n: H_n says (ii) holds
for v ≥ 3^{−n}u₁. Let u ∈ [3^{−n−1}u₁, 3^{−n}u₁), V > a.
1. V > V*(u): Lemma R gives K u^{3/2}; if V > N(Z) then σ = 0 by (G1); otherwise
   D_max·a/V ≥ 300L log Z/(C_N Z) ≥ K u^{3/2} by (u-d).
2. a < V ≤ V*(u): Lemma 6′ with Σ := D_max ψ_a, valid on [3u, 1/60] by H_n (3u ≥ 3^{−n}u₁).
   By Lemma 7′(d), (b) and ψ_a(V⁻/θ − 1)/θ ≤ 2.2a/V the integral is
   ≤ (1 + 2/log Z)𝒯ψ_a(V) + 24.2(a/V)/log Z ≤ ((1 + 2/log Z)·0.6612 + 24.2/log Z)(a/V).
   Since 1/log Z ≤ (a/V)/200 for V ≤ V*(u) (by (u-a), a ≥ 200), the additive terms are
   ≤ 0.11·D_max a/V and ≤ 0.05·D_max a/V (by (u-c), D_max ≥ 3L/2). Total ≤ 0.91·D_max a/V.
(iii) σ_v ≤ L + κ by Lemma 1′ and σ_v ≤ D_max a/W by (ii); min(L + κ, D_max a/W) ≤
(L + κ)ψ_{a′}(W). ∎
*Remarks.* The additive errors are not damped by 𝒯; they are absorbed inside each step, which is
possible exactly when a/V ≳ 1/log Z, i.e. for V ≤ V*(u); above V* Lemma R takes over. Nothing
accumulates: each step re-proves the same bound.

### 3.9 Proposition 9′: the excess (I.§9)

**Proposition 9′.** On Ω₀ ∩ Ω₅, let F′(y) = L ∈ (0, ∞), a′ from Corollary 8′, κ := c(a′)L/8
(κ ≤ κ₀ because c(a′) < 1/(2a′) ≤ 1/400). There is u₇(y, ω) ≤ min(u₁, u_f(y, κ)², u_f(y, 1)) (the
last bound is used in (i); the source leaves it inside "small u") such that for
all u ≤ u₇ and every interval I ⊂ (y − 4u, y + 4u) with u/K ≤ |I| ≤ 8u:
(i) every atom D of ν_Z in I has P⁺(D) ∈ Π and φ(D) ≥ Φ_el;
(ii) A^{mod_u}(I) ≤ A^{el_u}(I) ≤ ((L + κ)(1/2 − c(a′)) + o(1))|I| ≤ 0.51·L·|I|;
(iii) X^{mod_u}(I) ≥ (c(a′)/2)·L·|I|.
*Proof.* (i) Lemma 1′(b) with κ = 1: weight M(Z)/φ(D) ≤ u, so φ(D) ≥ M(Z)Z ≥ (ϱ_∞/2)Z/log Z
≥ Φ_el; atoms with P⁺ ∈ 𝒫₀ have φ ≤ φ(𝒫₀).
(ii) Domination and Lemma P with Φ = Φ_el, (t₁, t₂) = (31, B), for any J ⊂ (y − 5u, y + 5u)
with |J| ≤ 10u, majorant Σ := (L + κ)ψ_{a′} for w < u_f(y, κ) and D_max ψ_a above (Corollary
8′). Here W_θ = (1 − ε_u)/θ − 1, ε_u := 2 log log Z/log Z, θ-range ⊂ [θ₀, θ_B],
θ_B := 1/2 + η_u + 2/log Z. Scales w ≥ u_f have θ ≤ θ_f → 0 and contribute o(1) (ψ_a(W_θ) ≤ 2aθ).
The rest: ∫₀^{1/2} ψ_{a′}((1 − ε_u)/θ − 1) dθ ≤ 1/2 − c(a′) + ε_u by Lemma 7′(c) after
θ = (1 − ε_u)θ′, plus η_u + 2/log Z for [1/2, θ_B], plus O(log log Z/log Z) from 11/(θ log Z).
(iii) By (i), ν_Z(I) = (dense band) + Σ_p c_p^{mod_u}(I) + Σ_p c_p^{SL_u}(I). Dense band:
Corollary 5.1. Σ_p c_p^{mod} = A^{mod}(I) + X^{mod}(I). Super-light: Lemma 5′ at 𝒲₂, T′ ↓ B,
gives ≤ (1 + (log Z)^{−1/2})A^{SL}(I⁺) + |I|(log Z)^{−4/3}; and A^{mod}(I) + A^{SL}(I⁺) ≤
A^{el}(I⁺), to which (ii) applies with J = I⁺. So ν_Z(I) ≤ ((L + κ)(1 − c(a′)) + o(1))|I|
+ X^{mod}(I), while ν_Z(I) ≥ (L − κ)|I| by Lemma 1′(a⁻). Hence X^{mod}(I) ≥ (c(a′)L −
κ(2 − c(a′)) − o(1))|I| ≥ ((3/4)c(a′)L − o(1))|I|. ∎
(η_u cancels between dense band and hits.)

### 3.10 Chains, Lemma 11′, Lemma B1 and the proof of the Theorem (I.§10)

**Lemma 10.1.** (a) ℓ̂_t(𝒞) ≤ ℓ̂_t^{anc}(y*(𝒞)). (b) Each kept hit contributes at most
C₃ε/(τL₀) to ℓ̂_t^{anc}, C₃ = e/(e − 1).
*Proof.* (a) a_H ∈ I_j implies |a_H − y*| < C₁u_j, i.e. j ≤ j°(H); and |I_j| ≥ 2u_j.
(b) ŵ_j(H) = (j°/j)ŵ_{j°}(H) ≤ 2εu_{j°}, and Σ_{j≤j°} u_{j°}/u_j ≤ e/(e − 1). ∎

**Lemma 10.2 (the truncation removes nothing at a flat point).** Let F′(y) = L ∈ (0, ∞), on Ω₀.
For j₀ ≥ j₈(y, ω, ε), with the chain 𝒞_y and its anchor: every realised hit H = D′ ∪ {p} with
a_H ∈ I_j and (D′, p) ∈ mod_j for some j ∈ [j₀, 2j₀] is kept.
*Proof.* j°(H) ≥ j exists; |a_H − y| < 24u_{j°}; H is an atom of ν_{e^{j°}} (p ≤ B_j ≤ e^{j°});
Lemma 1′(b) with κ = ε/2 gives w_{j°}(H) ≤ (ε/2)u_{j°}. By Lemma 2.3 with Φ = e^{j₀}/j₀² and
q* := max(z₁, 16³), p > q*, so (2.1) gives r(p, e^{j°}) ≥ 1/2 and ŵ_{j°}(H) ≤ εu_{j°}. ∎
(Corollary 2.4 does not apply: Φ ≥ Z^{1/2} fails at level e^{j°}.)

**Lemma 10.3.** Let F′(y) = L on Ω₀ ∩ Ω₅, τ ≤ c(a′)/2, L/2 ≤ L₀ ≤ L. For j₀ ≥ j₉(y, ω, τ, ε):
(a) ∫ ℓ̂_t(𝒞_y) dΛ ≤ m_τ(j₀ + 1); (b) Σ_{q∈Π} ℓ̂_q(𝒞_y) − ∫ ℓ̂_t(𝒞_y) dΛ ≥ (3/4)(j₀ + 1).
*Proof.* Prop 9′ at I = I_j: X^{mod_j} ≥ τL₀|I|, A^{mod_j} ≤ 0.51L|I|; Lemma 10.2 and the
monotonicity remark pass both to tr_j; Cor 2.4 (Φ = e^j/j² ≥ e^{j/2}, δ′ := 1/(16(m_τ + 1))) gives
Â/(τL₀|I|) ≤ m_τ and X̂/(τL₀|I|) ≥ (1 − 2δ′m_τ)/(1 + δ′) ≥ 3/4; sum over j. ∎

**Lemma 11′ (the capped part).** Fix rationals τ, L₀, ε and a real b (in use
b = C₃K₀ε/(τL₀), fixed by the triple) with 0 < b ≤ b₀(τ) =
1/(32m_τ(4 + log(80K²))). Call a chain 𝒞 from j₀ to 2j₀ *bad* if
Σ_{q∈Π} min(ℓ̂_q(𝒞), b) − ∫ min(ℓ̂_t(𝒞), b) dΛ ≥ j₀/2 and ∫ ℓ̂_t(𝒞) dΛ ≤ m_τ(j₀ + 1).
Then almost surely, for all large j₀, no chain from j₀ to 2j₀ in R is bad.
*Proof.* Lemma F on [31, e^{2j₀}] with h := min(ℓ̂, b), R = b, δ := 1/(8m_τ), x := j₀/4. On Bad,
Σh ≥ (1 + δ)∫h + j₀/2 − (j₀ + 1)/8 ≥ (1 + δ)∫h + x, so P(Bad(𝒞)) ≤ e^{−j₀/(32m_τb)} ≤
e^{−(4+log(80K²))j₀}. Times the number of chains: ≤ C_R 8K² e^{−2j₀}, summable; Borel–Cantelli. ∎
The compensator clause is part of the event; it is verified only for 𝒞_y (Lemma 10.3(a)).

**Lemma B1 (the anchor of a flat point is core-free).** Let ω ∈ Ω₀, F′(y) = L ∈ (0, ∞). There
is T_cf(y, ω) such that:
(a) for T ≥ T_cf and every finite C ⊂ 𝒫 with φ(C) ≤ X_T: y − a_C ∉ (0, 2R_T];
(b) if T_II(j₀) ≥ T_cf and |y* − y| ≤ 0.01u_{2j₀}, then cf_{j₀}(t, y* − λ(t)) = 1 for all
t ∈ (31, 1.1·B_{2j₀}].
*Proof.* (a) Suppose d := y − a_C ∈ (0, 2R_T]. Put r := d² log⁴(1/d), z := 1/r and
J := {t : λ(t) ∈ [d − r, d + r]}. Then J ⊂ [1/(2d), 2/d], |J| ≥ 1.9 log⁴(1/d), so by (R3) J holds
≥ log³(1/d) points of Π. Primes of C are ≤ X_T + 1 < inf J, so each C ∪ {p}, p ∈ Π ∩ J, is an
atom of ν_z in [y − r, y + r] of weight ≥ M(z)d/(2φ(C)) ≥ ϱ_∞ d/(8φ(C) log(1/d)). Total ≥
(ϱ_∞/8)d log²(1/d)/φ(C). But [y − r, y + r] ∈ 𝒲_24(r), so Lemma 1′(a⁺) with κ = L gives ≤ 4Lr.
Hence d log²(1/d) ≥ ϱ_∞/(32Lφ(C)) ≥ c₂T^{−4/5}, while d ≤ 2T^{−17/20}: impossible for large T.
(b) If w := y* − λ(t) had w − a_C ∈ (0, R_T] for a core C at level T = T_{i(t)} ≥ T_II, then
y − a_C = (w − a_C) + λ(t) + (y − y*) ∈ (0, 2R_T] (λ(t) > 0.01e^{−2j₀}, λ(t) < R_T/2),
contradicting (a). ∎ (T_cf depends on y; harmless, since j₀ is chosen after y.)

**Proof of the Theorem.** Let 𝔓 be the set of rational triples (τ, L₀, ε) with τ ∈ (0, 1],
L₀ > 0, 0 < ε < 1, ε ≤ ε₂(τ, L₀). For π ∈ 𝔓 and n, let Ω_{π,n} be the event on which (C′) with
R = R_n and Lemma 11′ with b = C₃K₀ε/(τL₀) ≤ b₀(τ) hold. Put Ω* := Ω₀ ∩ ⋂_n Ω₅(R_{n+1}) ∩
⋂_{π,n} Ω_{π,n}; P(Ω*) = 1 (countable). Let ω ∈ Ω*, F′(y) = L ∈ (0, ∞), y interior to R_n.
Choose parameters as in Section 1.7. For large j₀: Lemma 10.3 holds for 𝒞_y; primes
q > B_{2j₀} carry no hit; by Lemma B1(b) cf = 1 on all other landings of the anchor of 𝒞_y; so
(C′) and Lemma 10.1(a) give Σ_q (ℓ̂_q(𝒞_y) − b)_+ ≤ j₀/8. With
min(ℓ, b) = ℓ − (ℓ − b)_+: Σ_q min(ℓ̂_q, b) − ∫ min(ℓ̂_t, b) dΛ ≥ (3/4)(j₀ + 1) − j₀/8 > j₀/2,
and ∫ℓ̂ dΛ ≤ m_τ(j₀ + 1). So 𝒞_y is bad for all large j₀, contradicting Lemma 11′. ∎
*Why cf is needed.* Without it (C′) fails beside a heavy atom: at the anchor nearest
log 2 + 2λ(√P), P ≍ e^j/(εj), kept hits {2, r, q}, r, q ≈ √P, give exponentially many q with
over 6.6K₀ partners r; all these landings have cf = 0 (core {2}).

## 4. Part II: Theorem J and Lemma 5′

Part II uses no flat point. K = 100 (the arguments work for any K ≥ 1); R′ is a compact set and
R″ := R′ + [−1, 1]. *Renamings in this section* (Section 1.8): the source's P₀ = j^{1.8} is
written P_J, its random constant ρ₀ is written ρ_M, its T_j is written t₃, and the threshold of
Proposition T is written j_PT; formula labels of this part carry a prefix J, so that they do not
collide with those of Part III.

### 4.1 Setting and tools (II.1–II.2)
- X_t(J; 𝒲) := ν_{t⁻}({D′ : a_{D′} ∈ J, log φ(D′) ≥ 𝒲 − log(t − 1)}), so that
  (J1.1) g_t^{[𝒲]}(I) = X_t(I − λ(t); 𝒲)/(M(t⁻)(t − 1)) term by term. Both are nonincreasing in 𝒲
  and nondecreasing in the interval (M1), predictable (M2), and M(Z)g_p^{[𝒲]}(I) is the realised
  mass that p adds to I through hits with φ(H) ≥ e^𝒲 (M3). By (M1) the worst threshold is the
  smallest one, 𝒲 = 2j − 2.
- At scale j: P_J := j^{1.8} (conditioning level), t₁ := j^{1.9}, t₂ := j^{11}, Q := j⁵,
  t₃ := 3e^{5j/8}, ϑ := 1/100, σ := 1/5 (a tilt exponent), σ_d := 0.54. For t ∈ [31, t₃]:
  W_t := 2j − 2 − log(t − 1) (the bound on log φ(D′) for a source of a super-light hit) and
  w_t := W_t − log t ≥ 2j − 2 − 2 log t ≥ 0.745j for j ≥ 840 (as log t ≤ 0.625j + 1.1).
  Ranges of the hit prime: 1 is 31 ≤ t ≤ t₁, 2 is t₁ < t < t₂, 3 is t₂ ≤ t ≤ t₃.
- Grid windows 𝔚_j: intervals in R″ with endpoints in (u_j/(Kj))ℤ and u_j/(3K) ≤ |I| ≤ 9u_j;
  #𝔚_j ≤ C_{R′}K²j²e^j with C_{R′} := 9(|R′| + 3). **Lemma II.1.1:** for j ≥ 10,
  u ∈ (u_{j+1}, u_j] and I ⊂ R′ with u/K ≤ |I| ≤ 8u, the smallest grid interval I⁺ ⊃ I lies in
  𝔚_j, |I⁺| ≤ (1 + 2e/j)|I| ≤ (1 + 6/log Z)|I|, I⁺ ⊂ I + [−3|I|/log Z, 3|I|/log Z],
  Z^{5/8} < t₃, and every integer 𝒲 ∈ [2 log Z − 1, 3(log Z)²/log log Z] lies in
  [2j − 1, 3(j + 1)²/log j]. (Each endpoint moves by < u_j/(Kj) < e|I|/j.)
- (G1′) If N(s) ≤ Cs/log s on [2, x], then S_{σ′}(x) := Σ_{p∈𝒫,p<x} p^{σ′−1} ≤
  C(3x^{σ′} + e log(2/σ′)) for σ′ ∈ (0, 1) (partial summation; split the integral at v = 1/σ′ in
  s = e^v), and S_{σ′}(x) ≤ Cx^{σ′}/log x for σ′ ≥ 1 (each term ≤ x^{σ′−1}). (G2) There are
  random 0 < c₀ ≤ ρ_M with M(t⁻) log t ≥ c₀ (t ≥ 31) and M(Z) log Z ≤ ρ_M (Z ≥ 31), from (R1′).
  (Rk) For every z, σ′ > 0, x: ν_{z⁻}(log φ(D) ≥ x) ≤
  exp(−σ′x + S_{σ′}(z)) (Markov for φ(D)^{σ′}; each factor 1 − 1/p + (p − 1)^{σ′}/p ≤ e^{p^{σ′−1}}).
  Poisson tail: P(N ≥ n) ≤ μⁿ/n! ≤ (eμ/n)ⁿ.
- Ω(C_N, c₀, ρ_M) ⊂ Ω₀: (G1) and (G2) with these rational constants; Ω₀ is their countable union,
  and every almost-sure statement below is proved on one of them. 𝒮_j := {S_{0.54}(P_J) ≤
  C_N(3j^{0.972} + 4) and S_{1/2}(P_J) ≤ C_N(3j^{0.9} + 4)} is ℱ_{P_J}-measurable and contains
  {(G1) with C_N} (by (G1′): P_J^{0.54} = j^{0.972}, P_J^{1/2} = j^{0.9}).

### 4.2 Theorem J, its reduction, and range 1 (II.3–II.4)
**Theorem II.3.1 (Theorem J).** A.s. there is u_J > 0 such that for u < u_J, intervals I ⊂ R′
with u/K ≤ |I| ≤ 8u, p ∈ Π ∩ [31, Z^{5/8}] and real 𝒲 ≥ 2 log Z − 2: g_p^{[𝒲]}(I) ≤ |I|/(log Z)².
So one such prime adds at most ρ_M|I|/(log Z)³ super-light mass to I.
**Theorem II.3.2 (grid form):** for j ≥ j_J, I ∈ 𝔚_j, p ∈ Π ∩ [31, t₃], 𝒲 ≥ 2j − 2:
g_p^{[𝒲]}(I) ≤ |I|/(2j²).
**Proposition II.3.3 (T).** With Θ_t(ℓ) := c₀ℓ(t − 1)/(2j² log t), for j ≥ j_PT(C_N, c₀, K):
(a) on (G1), pathwise, for t ∈ [31, t₁] and |J| ≥ u_j/(3K): X_t(J; 2j − 2) ≤ Θ_t(|J|);
(b) on 𝒮_j, for t ∈ (t₁, t₃] and |J| = ℓ ≥ u_j/(3K): P(X_t(J; 2j − 2) > Θ_t(ℓ) | ℱ_{P_J}) ≤ e^{−3j}.
*II.3.2 from II.3.3.* On Ω(C_N, c₀, ρ_M): X_t ≤ Θ_t gives g_t ≤ Θ_t log t/(c₀(t − 1)) = |I|/(2j²)
by (J1.1) and (G2). Range 1 is (a) with J = I − λ(p). For ranges 2, 3 call (p, I) bad if
X_p(I − λ(p)) > Θ_p(|I|). By the Mecke formula, E[𝟙_{𝒮_j}#bad] = Σ_{I∈𝔚_j} ∫_{t₁}^{t₃}
P(X_t > Θ_t, 𝒮_j) dΛ(t), since adding a point at t changes neither X_t nor 𝒮_j (P_J < t); by (b)
this is ≤ C_{R′}K²j²e^j·3e^{5j/8}·e^{−3j} ≤ e^{−1.3j}. Borel–Cantelli; 𝒮_j holds for all j on
Ω(C_N, c₀, ρ_M). *II.3.1 from II.3.2:* j := ⌊log Z⌋, g_p(I) ≤ g_p^{[2j−2]}(I⁺) ≤ |I⁺|/(2j²) ≤
|I|/(log Z)², as (1 + 2e/j)(1 + 1/j)² ≤ 2 for j ≥ 10.
*Proof of (a) (range 1).* Define σ_R by t^{σ_R} = j^{0.98}; σ_R ≥ 0.98/1.9 > 0.5157. Dropping the
location, X_t ≤ ν_{t⁻}(log φ ≥ W_t) ≤ exp(−σ_RW_t + S_{σ_R}(t)); S_{σ_R}(t) ≤ C_N(3j^{0.98} + 3.7)
by both cases of (G1′) (σ_R ≥ 1 when t ≤ j^{0.98}), and σ_RW_t ≥
 1.0314j − 1.04 − 0.98 log j. So X_t ≤ e^{−1.03j} once
  (J4.1) 0.0014j ≥ 2 log j + C_N(3j^{0.98} + 3.7),
while Θ_t(|J|) ≥ c₀e^{−j}/(6Kj²) ((t − 1)/log t > 1), larger once 0.03j ≥ log(6Kj²/c₀). ∎

### 4.3 Ranges 2 and 3: classes, rank, copies, marks, pivots (II.5)
Fix j, a real t ∈ (t₁, t₃] and an interval J of length ℓ; X_t(J) := X_t(J; 2j − 2). A set
D′ ⊂ 𝒫 ∩ [2, t) is *admissible* if a_{D′} ∈ J and log φ(D′) ≥ W_t. Split D′ = X ∪ B into the
*small part* X := D′ ∩ [2, P_J) and the *large part* B := D′ ∩ [P_J, t) ⊂ Π. The *class* of B is
the family of admissible D′ with large part B; m_B := its ν_{t⁻}-mass, so X_t(J) = Σ_B m_B.
**Lemma II.5.1 (class mass).** m_B ≤ m* := exp(−σ_dW_t + S_{σ_d}(P_J)), which is
ℱ_{P_J}-measurable; on 𝒮_j, if ℓ ≥ u_j/(3K), then m*/Θ_t(ℓ) ≤ e^{−0.07j} once
  (J5.1) 0.01j ≥ log(6e^{1.08}K/c₀) + 3 log j + C_N(3j^{0.972} + 4).
*Proof.* 1. ν_{t⁻}({X ∪ B}) = (M(t⁻)/M(P_J⁻))·ν_{P_J⁻}({X})/φ(B) ≤ ν_{P_J⁻}({X})/φ(B).
2. Dropping the location, m_B ≤ φ(B)^{−1}ν_{P_J⁻}(log φ(X) ≥ W_t − log φ(B)).
3. If log φ(B) ≥ W_t this is ≤ e^{−W_t} ≤ m*; otherwise (Rk) at level P_J with σ_d gives
   m*·φ(B)^{σ_d−1} ≤ m*.
4. On 𝒮_j, m* ≤ e^{1.08}(t − 1)^{0.54}exp(−1.08j + C_N(3j^{0.972} + 4)); with
   Θ_t(ℓ) ≥ c₀u_j(t − 1)/(6Kj² log t) and log t·(t − 1)^{−0.46} ≤ j this gives
   m*/Θ_t ≤ (6e^{1.08}K/c₀)j³exp(−0.08j + C_N(3j^{0.972} + 4)) ≤ e^{−0.07j} under (J5.1). ∎
A whole class carries far less than Θ_t. This forces P_J < j²: one needs P_J^{σ_d} = o(j) for some
σ_d > 1/2.
**Lemma II.5.2 (rank decomposition).** For k ≥ 1, X_t(J)^k ≤ Σ_{ρ=0}^k C(k, ρ)(2^ρm*)^{k−ρ}T_ρ,
where T_ρ := Σ ∏_{i≤ρ} m_{B_i} over ordered ρ-tuples of large parts whose indicator vectors in
{0, 1}^{Π∩[P_J,t)} are linearly independent (li), T₀ := 1.
*Proof.* X^k = Σ ∏_{b≤k} m_{B_b} over all k-tuples. For a tuple let G := the indices b whose
vector is not in the span of the vectors with smaller index; (B_b)_{b∈G} is li and every other
B_b lies in its span. A ρ-dimensional subspace contains ≤ 2^ρ vectors with entries in {0, 1}
(choose ρ coordinates on which the projection is injective). Group by G: indices outside G
range over ≤ 2^ρ classes of mass ≤ m* each; C(k, ρ) choices of G. ∎
**Copies.** Given Π, let D_1, ..., D_ρ be conditionally independent random subsets of
𝒫 ∩ [2, t), each containing each p < t with probability 1/p, independently. Then
P(D_b = D′ | Π) = ν_{t⁻}({D′}), so T_ρ = P(every D_b admissible, large parts li | Π) and
  (J5.2) G_ρ := E[T_ρ | ℱ_{P_J}] = P(every D_b admissible, large parts li | ℱ_{P_J}), G₀ := 1.
Write X_b, B_b for the small and large parts of D_b and Y_b := a_{D_b}.
**Marks** (the law of the copies given ℱ_{P_J}). Each r ∈ Π ∩ [P_J, t) carries the mark
S(r) := {b ≤ ρ : r ∈ D_b}; given Π the marks are independent with P(S(r) = S) =
κ_ρ(r, S) := r^{−|S|}(1 − 1/r)^{ρ−|S|}. Π ∩ [P_J, t) is Poisson with intensity dr/log r and
independent of ℱ_{P_J}; by the marking theorem the processes Π_S := {r : S(r) = S}, S ≠ ∅, are
independent Poisson processes, independent of ℱ_{P_J} and of the small parts, with intensity
  (J5.3) ι_S(dr) := κ_ρ(r, S)dr/log r ≤ r^{−|S|}dr/log r;
for one-element marks (1 − ρ/P_J)dr/(r log r) ≤ ι_{{b}} ≤ dr/(r log r) (J5.4); in the coordinate
λ = λ(r) the density of a point with mark S is ψ_S ≤ r^{2−|S|}/log r (J5.5). The small parts X_b
are i.i.d. with law ν_{P_J⁻} (each small prime joins each copy independently). A point is
*private* (to b) if S = {b}, *shared* if |S| ≥ 2; points with S = ∅ play no role. The large parts
are li iff the vectors 𝟙_{S(r)} ∈ {0, 1}^ρ span ℝ^ρ (row rank = column rank).
**Greedy pivots.** Order the marked points by r; a point is a *pivot* if its mark is not in the
span of the marks below it. On the li event there are exactly ρ pivots, their marks form a basis.
(JP1) The ρ × ρ matrix 𝐌 := (𝟙[b ∈ S_i]) of pivot marks is a nonsingular 0/1 matrix: |det 𝐌| ≥ 1.
(JP2) If (r_i, {b}) is a private pivot, every other private point of b lies above r_i (a private
point of b below r_i would put e_b in the span below r_i). A copy has at most one private
pivot: two pivots with the same mark {b} cannot both belong to a basis.

### 4.4 Lemma J3: li tuples by greedy pivots (II.6)
*Per-copy quantities.* sh(b) := Σ log(r − 1) over the shared points r with b ∈ S(r);
E3_b := {log φ(X_b) ≥ ϑw_t}; E4_b := {sh(b) ≥ ϑw_t}. Let η_b be a Poisson process on [P_J, t)
with intensity ι_{{b}} (in the proof: the non-pivot private points of b), m_b := min η_b (m_b := t
if η_b = ∅), Ψ_b := m_b/log m_b ≤ t/log t, Ẽ_b := {Σ_{r∈η_b} log(r − 1) + log m_b ≥ W_t − 2ϑw_t},
Ẽ′_b := {Σ_{r∈η_b} log(r − 1) ≥ W_t − 2ϑw_t}. With X_b of law ν_{P_J⁻} independent of η_b:
π̄ := E[(Ψ_b log t/t)(𝟙_{Ẽ_b} + 𝟙_{E3_b} + e^{−σϑw_t}) | ℱ_{P_J}], π′ := E[𝟙_{Ẽ′_b} + 𝟙_{E3_b} +
e^{−σϑw_t} | ℱ_{P_J}] ≤ 3 (they do not depend on b); 𝔗_ρ := exp(Σ_{g≥2} C(ρ, g)P_J^{1−(1−σ)g}/
(((1 − σ)g − 1) log P_J)) (bounds the tilt of shared non-pivot points); d_g := sup_{P_J≤r<t}
r^{2−(1−σ)g}/log r (tilted density of a shared pivot, g-element mark); 𝒟_ρ := Σ_{g≥2} C(ρ, g)d_g.
**Lemma J3.** For ρ ≥ 1, t ∈ (t₁, t₃] and |J| = ℓ: G_ρ ≤ 𝔗_ρ·ℓ^ρ·(t·π̄/log t + π′·𝒟_ρ)^ρ.
*Proof.* Let 𝚷 be the marked process restricted to nonempty marks, a Poisson process on
E := [P_J, t) × (2^{[ρ]} ∖ {∅}) with intensity ι := Σ_S ι_S ⊗ δ_S.
1. *Mecke.* On the li event exactly ρ points are pivots, so 𝟙_li = (1/ρ!)Σ^{≠}𝟙[{x_1, ..., x_ρ}
   = Piv(𝚷)] over ordered ρ-tuples of distinct points. The multivariate Mecke formula, given
   ℱ_{P_J} and the small parts, gives G_ρ = (1/ρ!)∫_{E^ρ} E[𝟙[{x_i} = Piv(η + Σ_iδ_{x_i})]·
   ∏_b𝟙[D_b admissible] | ℱ_{P_J}] ι^{⊗ρ}(dx), η a fresh Poisson process of intensity ι. On
   the event in the integrand the marks S_1, ..., S_ρ of x_1, ..., x_ρ form a basis, the
   non-pivot points are exactly those of η (so η_b, m_b, Ẽ_b, Ẽ′_b are functions of η), and by
   (JP2) a private pivot r_i = (r_i, {b}) satisfies r_i < m_b.
2. *Matching of pivots and copies.* Let A be the set of copies that own a private pivot (at
   most one each, by (JP2)), and s := ρ − |A| the number of shared pivots. Exactly s copies
   own no private pivot. Private pivots are matched to their copies; shared pivots are not
   matched to particular copies: only the equality of the two numbers s is used, in step 6.
3. *Super-light constraint.* log φ(D_b) = log φ(X_b) + Σ_{private r of b} log(r − 1) + sh(b). If
   D_b is admissible and neither E3_b nor E4_b holds, the private points of b carry more than
   W_t − 2ϑw_t; for b ∈ A they are η_b and r_{i(b)}, with log(r_{i(b)} − 1) < log m_b, so Ẽ_b
   holds; for b ∉ A they are η_b, so Ẽ′_b holds. Hence 𝟙[D_b admissible] ≤ 𝟙[Y_b ∈ J](α_b +
   𝟙_{E4_b}), α_b := 𝟙_{Ẽ_b} + 𝟙_{E3_b} (b ∈ A) or 𝟙_{Ẽ′_b} + 𝟙_{E3_b} (b ∉ A): a function of
   (X_b, η_b) only, not of the pivot positions.
4. *Tilt.* With Tilt := ∏_{shared r} r^{σ|S(r)|} ≥ 1 and Σ_b sh(b) = Σ_{shared r}|S(r)| log(r − 1):
   ∏_{b∈F}𝟙_{E4_b} ≤ e^{−σϑw_t|F|}·Tilt for every set F of copies; expanding the product,
   ∏_b(α_b + 𝟙_{E4_b}) ≤ Tilt·∏_b(α_b + e^{−σϑw_t}). Tilt = Tilt(η)·∏_{shared pivots} r_i^{σ|S_i|}.
5. *Localisation.* Fix the marks (a basis), η and the small parts. Then
   Y_b = c_b + Σ_i𝟙[b ∈ S_i]λ(r_i) with c_b free of pivot positions, so (λ(r_i))_i ↦ (Y_b)_b is
   affine with matrix 𝐌 and {Y_b ∈ J ∀b} has Lebesgue measure ℓ^ρ/|det 𝐌| ≤ ℓ^ρ. In λ-coordinates
   a private pivot of b, restricted to r < m_b, has density ≤ r/log r ≤ Ψ_b (r/log r increases);
   a shared pivot with |S_i| = g, with its tilt factor, has density ≤ r^{σg}r^{2−g}/log r ≤ d_g.
   So the pivot integral is ≤ ℓ^ρ∏_{b∈A}Ψ_b∏_{shared i}d_{|S_i|}. (The pivot indicator has only
   been bounded above by "marks form a basis and r_{i(b)} < m_b".)
6. *Independence and factorisation.* What remains is Tilt(η)·∏_{b∈A}Ψ_b(α_b + e^{−σϑw_t})·
   ∏_{b∉A}(α_b + e^{−σϑw_t}). Given ℱ_{P_J}, the private processes η_b (points of η with mark {b}),
   the shared points of η and the small parts X_b are mutually independent: the Π_S for distinct
   S are independent (marking theorem), and the X_b are independent across b and of the marks
   (in the model each small prime joins each copy independently, and the copies were defined
   conditionally independent). So the conditional expectation factorises: E Tilt(η) =
   exp(Σ_{|S|≥2}∫(r^{σ|S|} − 1)ι_S) ≤ 𝔗_ρ (exponential formula and (J5.3)); each b ∈ A gives
   (t/log t)π̄; each b ∉ A gives π′.
7. *Sum over marks.* With s shared pivots: C(ρ, s) choices of their slots, ρ!/s! injective
   assignments of private marks {b} to the other slots, and each shared slot summed over its
   mark gives 𝒟_ρ. After the factor 1/ρ!: G_ρ ≤ 𝔗_ρℓ^ρΣ_s C(ρ, s)(1/s!)(tπ̄/log t)^{ρ−s}
   (π′𝒟_ρ)^s ≤ 𝔗_ρℓ^ρ(tπ̄/log t + π′𝒟_ρ)^ρ. ∎
The greedy order gives the density bound Ψ_b, which depends on the copy's other private
primes; the cruder t/log t would lose the factor that range 3 needs.

### 4.5 Lemma J4: the per-copy factors (II.7)
Ẽ_b and Ẽ′_b force Σ_{r∈η_b} log(r − 1) ≥ W_t − 2ϑw_t − log t = (1 − 2ϑ)w_t, and every term is
< log t, so η_b must have at least N_t := ⌊(1 − 2ϑ)w_t/log t⌋ + 1 points; N_t ≥ 0.73j/log t and
N_t ≥ 2 (j ≥ 50).
**Lemma J4.** For 1 ≤ ρ ≤ j, on 𝒮_j, for j ≥ 840 satisfying
  (J7.1) C_N(3j^{0.9} + 4) ≤ 0.000025j;  (J7.2) 0.095 log j ≥ log log j + 4.4;
  (J7.3) j^{−0.8}log j ≤ 0.6, (26.1 log j/j)^{13} ≤ j^{−12}, 6j^{−2} + 2e^{−0.00149j}j³ ≤ 10⁵log³j:
(i) P(E3_b | ℱ_{P_J}) ≤ e^{−0.0037j} and e^{−σϑw_t} ≤ e^{−0.00149j};
(ii) range 2: P(Ẽ_b), P(Ẽ′_b) ≤ e^{−0.06j}, hence π̄, π′ ≤ 3e^{−0.00149j};
(iii) range 3: π̄ ≤ 2·10⁵ log³j/j³ and π′ ≤ 3.
*Proof.* (i) (Rk) with σ′ = 1/2 at level P_J: P(E3_b) ≤ exp(−ϑw_t/2 + S_{1/2}(P_J)) ≤
exp(−0.003725j + C_N(3j^{0.9} + 4)); use (J7.1). And σϑw_t = w_t/500 ≥ 0.00149j.
(ii) #η_b is Poisson with mean μ ≤ ∫_{P_J}^t dr/(r log r) = log(log t/log P_J) ≤ log(11/1.8) < 1.82,
and N_t ≥ 0.73j/(11 log j) ≥ 0.0663j/log j; the Poisson tail gives (eμ/N_t)^{N_t} ≤
exp(−0.0663(j/log j)log(0.0134j/log j)) ≤ e^{−0.06j} by (J7.2). With Ψ_b log t/t ≤ 1 and (i),
π̄, π′ ≤ e^{−0.06j} + e^{−0.0037j} + e^{−0.00149j}.
(iii) π′ ≤ 3 trivially. For π̄ split on m_b.
- E1: m_b ≤ t/Q. Then Ψ_b log t/t ≤ log t/(Q log(t/Q)) ≤ (11/6)/Q ≤ 1.84j^{−5} (t ≥ j^{11} gives
  log(t/Q) ≥ (6/11)log t); with the bracket ≤ 3 this contributes ≤ 5.6j^{−5}.
- E2: m_b > t/Q, i.e. η_b has no point in [P_J, t/Q]: by the lower intensity (J5.4) probability
  ≤ (log P_J/log(t/Q))^{1−ρ/P_J} ≤ 6.6 log j/log t (first part of (J7.3)). On E2 ∩ Ẽ_b all ≥ N_t
  points of η_b lie in (t/Q, t); their number is Poisson with mean μ₁ ≤ −log(1 − 5 log j/log t)
  ≤ 7 log j/log t, independent of η_b ∩ [P_J, t/Q]. If log t ≥ j/8: P(≥ 2 points) ≤ μ₁²/2 ≤
  1568 log²j/j², and the product with 6.6 log j/log t ≤ 52.8 log j/j is ≤ 8.3·10⁴ log³j/j³. If
  log t < j/8: w_t ≥ 1.74j, N_t ≥ 13 (a referee notes 14), eμ₁/N_t ≤ 26.1 log j/j, probability
  ≤ j^{−12} by (J7.3). The terms 𝟙_{E3_b} and e^{−σϑw_t} add ≤ 2e^{−0.00149j} (independence of X_b
  and η_b, and (i)).
Sum: π̄ ≤ 5.6j^{−5} + 8.3·10⁴log³j/j³ + j^{−12} + 2e^{−0.00149j} ≤ 2·10⁵ log³j/j³ by (J7.3). ∎

Case E2 with log t ≥ j/8 is where a copy saves least; it contains the cusp: sources
D₀ ∪ {r₁, r₂, r₃}, D₀ a heavy atom of small primes just left of the shifted window, r_i near
t ≈ e^{j/2}. Heuristically the jump there is of order |I|/j⁴, so Theorem J has about one power
of log Z to spare.

### 4.6 Proof of Proposition T(b) (II.8)
Let 1 ≤ k ≤ j, and let π̄*, π′* be bounds for π̄, π′ valid for every ρ ≤ k (Lemma J4 provides
them); 𝔠 := tπ̄*/log t + π′*𝒟_k. Taking E[· | ℱ_{P_J}] in Lemma II.5.2 (m* is ℱ_{P_J}-measurable),
using (J5.2), Lemma J3 and the monotonicity of 𝔗_ρ, 𝒟_ρ in ρ:
E[X_t(J)^k | ℱ_{P_J}] ≤ Σ_ρ C(k, ρ)(2^km*)^{k−ρ}𝔗_k(ℓ𝔠)^ρ = 𝔗_k(2^km* + ℓ𝔠)^k, and by Markov
  (J8.0) P(X_t(J) > Θ_t(ℓ) | ℱ_{P_J}) ≤ 𝔗_k((2^km* + ℓ𝔠)/Θ_t(ℓ))^k,
with ℓ/Θ_t(ℓ) = 2j² log t/(c₀(t − 1)). The term 2^km* comes from the linearly dependent copies
("dependent copies"). If kP_J^{−0.8} ≤ 1/2 then d₂ ≤ t^{0.4}, d_g ≤ P_J^{2−0.8g} (g ≥ 3), so
𝒟_k ≤ k²t^{0.4} + k³P_J^{−0.4} and log 𝔗_k ≤ Σ_{g≥2}(k^g/g!)P_J^{1−0.8g}.
*Range 2, k := 2500.* Conditions (J8.1): 2k²P_J^{−0.6} ≤ log 2; k²t₁^{0.4} + k³ ≤ t₁/log t₁;
(12.6/c₀)j²e^{−0.00149j} ≤ e^{−0.0014j}; 2^{2500}e^{−0.07j} + e^{−0.0014j} ≤ e^{−0.0013j};
2e^{−3.25j} ≤ e^{−3j} (the first forces j ≥ 5.3·10⁶, hence k ≤ j and kP_J^{−0.8} ≤ 1/2). Then
𝔗_k ≤ 2; 𝒟_k ≤ t/log t for t > t₁ (t/log t − k²t^{0.4} is increasing there); 𝔠 ≤
6e^{−0.00149j}t/log t, so ℓ𝔠/Θ_t ≤ (12.6/c₀)j²e^{−0.00149j}; with m*/Θ_t ≤ e^{−0.07j}, (J8.0) gives
≤ 2(e^{−0.0013j})^{2500} ≤ e^{−3j}.
*Range 3, k := ⌈4j/log j⌉* (far above √P_J = j^{0.9}). Conditions (J8.2): k ≤ min(j, 4.1j/log j);
2^ke^{−0.07j} ≤ 1/j; 7j^{−0.6} + c₀ ≤ 0.8·10⁵log³j;
16j^{0.92} + k log(5·10⁵log³j/c₀) ≤ k log j − 3j; and (J8.3): 9j^{0.92}/log²j + 12j^{0.48} +
12j^{0.04} + 1 ≤ 16j^{0.92}. Then 𝒟_k ≤ j²t^{0.4} + j^{2.28};
copies without private pivot: π′*𝒟_kℓ/Θ_t ≤ (6.2/c₀)j³(j²t^{0.4} + j^{2.28})/t ≤ 7j^{−1.6}/c₀
(this needs t ≥ j^{11}); copies with one: (tπ̄*/log t)ℓ/Θ_t ≤ 4.2·10⁵log³j/(c₀j); dependent copies
2^km*/Θ_t ≤ 1/j; total ≤ 5·10⁵log³j/(c₀j); the four terms of log 𝔗_k are ≤ 9j^{0.92}/log²j,
12j^{0.48}, 12j^{0.04}, 1, so 𝔗_k ≤ exp(16j^{0.92}); (J8.0) and (J8.2) give ≤ e^{−3j}. ∎
Shared marks are not rare in range 3 (k² > P_J). They enter only through shared pivots (needs
kP_J^{−0.8} ≤ 1/2 and t ≥ j^{11}), the tilt (𝔗_k = e^{o(j)}, needs k²P_J^{−0.6} = o(j)) and the
lower private intensity (needs k log j ≤ 0.6P_J). For C_N = 1.3, (J4.1) needs j ≥ 10^{172}.

### 4.7 Proof of Lemma 5′ (II.9)
Fix j, I⁺ ∈ 𝔚_j and an integer 𝒲 ∈ [2j − 1, 3(j + 1)²/log j]. Put R_F := |I⁺|/j²,
δ := j^{−1/2}/2, x := |I⁺|j^{−1/3}/(4ρ_M), h_t := min(g_t^{[𝒲]}(I⁺), R_F). Lemma F on [31, t₃]:
failure probability ≤ exp(−δx/R_F) = exp(−j^{7/6}/(8ρ_M)) ≤ e^{−2j} for j ≥ (16ρ_M)⁶. Union over
≤ C_{R′}K²j²e^j windows and ≤ 4j² thresholds; Borel–Cantelli. For j ≥ j_J Theorem J gives
h_p = g_p at realised points (g_p ≤ |I⁺|/(2j²)), and h_t ≤ g_t in the integral, so
Σ_{p<T′} g_p(I⁺) ≤ (1 + δ)∫ g_t(I⁺) dΛ + x for all T′ ≤ t₃. Multiply by M(Z) ≤ ρ_M/log Z: 1 + δ ≤
1 + (log Z)^{−1/2} and M(Z)x ≤ |I|(log Z)^{−4/3}; pass to every u via Lemma II.1.1. ∎

## 5. Part III-A: (C′), its framework, and the low band

### 5.1 Potential form, bands, events (III.1–III.3)
In Part III the scale parameter is the integer j₀ ≥ 4; L does not occur, and κ always denotes a
class index (Section 5.2), never a density slack. Constants used below (list in Section 7):
C₃′ := 3C₃, C_P := 900, P_* := C₃K₀ε. Three letters e: e_{D′}(w) is an envelope term (5.2),
e^{(m)}(D′, w) eligibility, and e_b := e^{(m)}(𝐒_b, w) the eligibility of copy b (5.4).
- For t > 31, w ∈ ℝ, a source D′ ⊂ 𝒫 ∩ [2, t): j°(D′, w) := max{j ∈ [j₀, 2j₀] : |a_{D′} − w| <
  C₁u_j}; J(D′, t, w) := {j ∈ [j₀, 2j₀] : j ≤ j°(D′, w), t ≤ B_j, e^j/j² ≤ φ(D′)(t − 1) < e^{2j}};
  kept(D′, t, w) := 𝟙[j° exists and (log t/j°)M(t⁻)/(φ(D′)(t − 1)) ≤ εu_{j°}];
  c_{D′}(t, w) := kept·(M(t⁻)/φ(D′))·(log t/(t − 1))·Σ_{j∈J} e^j/(2j);
  pot_t(w) := Σ_{D′} c_{D′}(t, w).
  **Lemma III.1.1:** τL₀ℓ̂_t^{anc}(y*) = pot_t(y* − λ(t)). (With w := y* − λ(t), a_H − y* =
  a_{D′} − w, so j°(H) = j°(D′, w), the keep conditions coincide, (D′, t) ∈ mod_j with j ≤ j° is
  j ∈ J, and ŵ_j(H)/(2u_j) = (log t/j)M(t⁻)e^j/(2φ(D′)(t − 1)).) With P_* := C₃K₀ε, (C′) becomes
  (C′-pot) Σ_q (pot_q(w_q) − P_*)_+·cf_{j₀}(q, w_q) ≤ τL₀j₀/8, where w_q := y* − λ(q).
- (P1) pot_t(w) is a function of (t, w, Π ∩ [31, t)): predictable. (P2) c_{D′} ≤ C₃ε (as in
  Lemma 10.1(b)). (P3) c_{D′} ≤ ν_{t⁻}({D′})(t − 1)^{−1}k_t(a_{D′} − w)𝟙[J ≠ ∅], with kernel
  k_t(x) := log t·Σ_{j=j₀}^{2j₀}𝟙[|x| < C₁u_j]e^j/(2j), ‖k_t‖₁ = C₁ log t·Σ_j 1/j ≤ C₁ log t.
  (P4) J ≠ ∅ ⇒ j₀ − 2 log j₀ ≤ log φ(H) < 4j₀. (P5) "t ≤ B_j" and "φ(H) < e^{2j}" are upward
  closed in j, "e^j/j² ≤ φ(H)" and "j ≤ j°" downward closed, so J is an interval; with
  j• := max J, writing j = j• − i (i ≥ 0) with j• − i ≥ j₀ ≥ j•/2 (so j•/j ≤ 2):
  Σ_J e^j/(2j) ≤ (e^{j•}/(2j•))Σ_{i≥0}2e^{−i} = 2C₃e^{j•}/(2j•); so Σ_J e^j/(2j) = ζe^{j•}/(2j•)
  with ζ ∈ [1, 2C₃].

- s₀ := C₁u_{j₀}, the largest kernel radius. Shells (Section 1.6) with T := T_i, T₊ := 1.1T are
  in the *small-T* range if P₀ ≤ T < T_II, the *large-T low band* if T_II ≤ T < e^{δj₀}, the
  *high band* if T ≥ e^{δj₀} (δ = 1/25). Moment orders: j_T := ⌈C₆ log T₊/log j₀⌉ + k₀ (small T;
  C₆ = 6, k₀ = 1 is an additive margin) and j_T′ := ⌈C₆′j₀/log T⌉ (large T; C₆′ = 30); j̄ is the
  relevant one. Then j̄ ≤ 30√(j₀/log j₀) + 3 and j̄² ≤ 2P₀ (j_T′ ≤ √P₀ + 1, since C_P = C₆′²).
  N_max := 2^{19}C₃′(30√(j₀/log j₀) + 3) + 1.
- *Low-band events*, with 𝒜₀ := σ(Π ∩ [31, P₀)), P₀ := 900j₀/log j₀, N_s := ⌊2P₀/log P₀⌋
  (note P₀/log P₀ ≥ 450j₀/log²j₀):
  (E1a) Σ_{p∈𝒫,p<P₀} log p ≤ 2.2P₀ and #(𝒫 ∩ [2, P₀)) ≤ N_s. *Proof.* (3.0) with x := P₀,
  h(t) := log t/log x ∈ [0, 1], s := 1, and e^y − 1 ≤ (e − 1)y on [0, 1]:
  P(Σ_{p∈Π,p<x} log p ≥ A) ≤ exp(−A/log x + (e − 1)x/log x); the primes ≤ 29 contribute < 23;
  A := 2.2x − 23 gives ≤ exp(−0.4P₀/log P₀). For the count, μ := ∫_{31}^{P₀} dt/log t ≤
  1.1P₀/log P₀, and (3.0) with h ≡ 1, s := log 2 gives P(#(Π ∩ [31, P₀)) ≥ N_s − 10) ≤
  exp(−(2 log 2 − 1.1)P₀/log P₀ + 8). Both are ≤ exp(−100j₀/log²j₀).
  (E1b) Σ_{p<1.1P₀} log p ≤ 2.2P₀ (Π ∩ [31, 1.1P₀)-measurable, used only pathwise): the same with
  x := 1.1P₀ and A := 2x − 23, giving exp(−0.25P₀/log P₀).
  (E1′) Σ_{p<P₀} p^{−1/2} ≤ 4√P₀/log P₀: Lemma F with h_t := t^{−1/2}𝟙[t < P₀], R := 31^{−1/2},
  δ := 1/2, x := √P₀/(2 log P₀), and ∫_{31}^{P₀} t^{−1/2}dt/log t ≤ (2√P₀/log P₀)(1 + 8/log P₀)
  + 0.4P₀^{1/4}; failure ≤ exp(−√P₀/log P₀).
  (E2) Distinct X, X′ ⊂ 𝒫 ∩ [2, P₀) have |a_X − a_{X′}| > 6s₀. *Proof.* a_X − a_{X′} = Σ n_pλ(p)
  with n ∈ {−1, 0, 1}, n ≠ 0; let q be the largest p with n_p ≠ 0. If q ≤ 29 the sum is ≠ 0
  (else ∏_{n_p=1} p·∏_{n_p=−1}(p − 1) = ∏_{n_p=−1} p·∏_{n_p=1}(p − 1), and q divides only
  one side), so it is ≥ γ₀ > 0 (finitely many patterns) > 6s₀. If q ∈ Π, with
  V(t) := #{n′ : |λ(t) + Σ_{p<t} n′_pλ(p)| ≤ 6s₀} the Mecke formula gives
  E Σ_{q<P₀} V(q)𝟙[N(q) ≤ N_s] = E∫ V(t)𝟙[N(t) ≤ N_s] dΛ (N(t) := #(𝒫 ∩ [2, t)), which counts
  𝒫₀ too); on each of the ≤ N_s intervals where
  Π ∩ [31, t) is constant there are ≤ 3^{N_s} patterns, each with a t-set of measure ≤ 12s₀P₀²
  (|λ′| ≥ P₀^{−2}); so the expectation is ≤ N_s3^{N_s}12s₀P₀² = e^{−j₀+o(j₀)}; Markov.
  𝒵_i: #(Π ∩ S_i) ≤ 2T_i/(10 log T_i), whence Z_i := M(T_i⁻)/M(T_{i+1}⁻) ≤ Z̄_i :=
  exp(2.1/(10 log T_i)) ≤ 1.07 (λ(T) ≤ 1.04/T); on Ω₀ it holds for all shells with T_i ≥ P₀ once
  j₀ is large, by (R3) (|S_i| = T_i/10 ≥ (log T_i)³). 𝓜_i: M(T_i⁻) log T_{i+1} ≥ 1/j₀; on Ω₀ it
  holds for all i once j₀ ≥ 1/inf_z M(z⁻) log z.
- *Use.* (E1a), (E1′), (E2) are 𝒜₀-measurable; conditional bounds "on (E1a) ∩ (E1′)" are
  integrated over that event. 𝒵_i, 𝓜_i are not 𝒜₀-measurable: they stay inside probabilities
  until every random factor outside ν has been replaced by a deterministic one ((V7), (V9)).
  Failures of (E1a), (E1b), (E1′), (E2) are summable in j₀ (Borel–Cantelli).

### 5.2 Envelope, classes, level sets (III.4)
Fix a shell T = T_i, T₊ = 1.1T, and m ∈ {1, 2} (m = 2: doubled radius, for grid points; this m
is unrelated to m_τ of Part I). J_i := {j ∈ [j₀, 2j₀] : T ≤ B_j}; j°_m(D′, w) := max{j :
|a_{D′} − w| < mC₁u_j}; J̄_i^{(m)}(D′, w) := {j ∈ J_i : j ≤ j°_m, e^j/j² ≤ φ(D′)(T₊ − 1),
φ(D′)(T − 1) < e^{2j}} (an interval, as in (P5)); *eligibility* e^{(m)}(D′, w) := 𝟙[J̄ ≠ ∅];
ḡ_i^{(m)}(D′, w) := (log T₊/(T − 1))Σ_{j∈J̄} e^j/(2j); kernel k_i^{(m)}(x) := (log T₊/(T − 1))·
Σ_{j∈J_i}𝟙[|x| < mC₁u_j]e^j/(2j), with (4.0) ‖k_i^{(m)}‖₁ ≤ mC₁ log T₊/(T − 1) (the source writes
κ_i^{(m)}). kept̄_i(D′, w) := 𝟙[some t ∈ S_i with t > P⁺(D′) has kept(D′, t, w) = 1 and
J(D′, t, w) ≠ ∅]. The *envelope* is p̄ot_i(w) := Σ_{D′⊂𝒫∩[2,T₊)} e_{D′}(w), with terms
e_{D′}(w) := kept̄_i(D′, w)·M(T⁻)·ḡ_i^{(1)}(D′, w)/φ(D′).
- (V1) pot_t(w) ≤ p̄ot_i(w) for all t ∈ S_i, pathwise: if c_{D′}(t, w) > 0 then kept̄_i = 1,
  J(D′, t, w) ⊂ J̄_i(D′, w), M(t⁻) ≤ M(T⁻), log t ≤ log T₊, 1/(t − 1) ≤ 1/(T − 1).
- (V2) On 𝒵_i, e_{D′} ≤ 1.21C₃ε ≤ C₃′ε. (Let t₁ ∈ S_i witness kept̄_i; the j-th summand equals
  [M(T⁻)/M(t₁⁻)]·[log T₊/log t₁]·[(t₁ − 1)/(T − 1)]·(j°/j)·
  [(log t₁/j°)M(t₁⁻)/(φ(D′)(t₁ − 1))]·e^j/2;
  the last bracket is ≤ εu_{j°}, j°/j ≤ 2, and the first three are ≤ Z̄_i·(log T₊/log T)·
  ((T₊ − 1)/(T − 1)) ≤ 1.21 (maximum 1.206 at T = 31); sum over j ≤ j°.)
- (V3) M(T⁻)ḡ_i^{(m)}(D′, w)/φ(D′) = Z_i·ν_{T₊⁻}({D′})·ḡ_i^{(m)} ≤ Z_i·ν_{T₊⁻}({D′})·
  k_i^{(m)}(a_{D′} − w)·e^{(m)}(D′, w): the random factor M sits inside ν_{T₊⁻}.
- (V4) = (4.1a): if e_{D′}(w) > 0 and j• := max J̄_i(D′, w), then e_{D′}(w) =
  ζ·M(T⁻) log T₊·e^{j•}/(2j•φ(D′)(T − 1)) with ζ ∈ [1, 2C₃].
- (V5) On 𝓜_i every positive term is ≥ e^{−2j₀}/(4j₀²) (by (4.1a), φ(D′)(T − 1) < e^{2j•}).
- (V6) p̄ot_i(w) is ℱ_{T₊}-measurable, not predictable; it is used only as a pathwise upper bound.
- *Classes.* κ_max := ⌈(2j₀ + 3 log j₀)/log 2⌉. A source is in *class κ at w* (κ = 0, 1, ...)
  if e_{D′}(w) ∈ (2^{−κ−1}, 2^{−κ}]·C₃′ε; N_κ(w) is the number of such sources. On 𝒵_i ∩ 𝓜_i every
  source with e_{D′}(w) > 0 is in exactly one class κ ∈ [0, κ_max] ((V2), (V5)).
- *Level sets* 𝒜_κ^{(m)}(w) := {D′ ⊂ 𝒫 ∩ [2, T₊) : M(T⁻)ḡ_i^{(m)}(D′, w)/φ(D′) > 2^{−κ−1}C₃′ε};
  they do not involve "kept".
- (V7) On 𝒵_i: 𝟙[D′ ∈ 𝒜_κ^{(m)}(w)] ≤ (2^{κ+1}Z̄_i/(C₃′ε))·ν_{T₊⁻}({D′})·k_i^{(m)}(a_{D′} − w)·
  e^{(m)}(D′, w) (from 𝟙[x > a] ≤ x/a and (V3)).
- (V8) If |w − w′| ≤ C₁u_{2j₀} then J̄_i^{(1)}(D′, w) ⊂ J̄_i^{(2)}(D′, w′), so class κ at w ⊂
  𝒜_κ^{(1)}(w) ⊂ 𝒜_κ^{(2)}(w′) (|a − w| < C₁u_j implies |a − w′| < 2C₁u_j for j ≤ 2j₀).
- *Master quantity.* A tuple of sources is *li* if the indicator vectors of their large parts
  D_b ∩ [P₀, T₊) are linearly independent (in the high band P_c = ρ₀⁴ and 𝒜_c replace P₀ and
  𝒜₀ here and below, Section 5.3). For χ ∈ [0, 1] a function of 𝒫:
  G_ρ^{(m)}(w; χ) := E[χ·Σ_{ordered li ρ-tuples}∏_b ν_{T₊⁻}({D_b})k_i^{(m)}(a_{D_b} − w)·
  e^{(m)}(D_b, w) | 𝒜₀].
 Two choices of χ: χ ≡ 1, and χ_cf^{(m)}(w) := 𝟙[some w̃ with |w̃ − w| ≤ (m − 1)C₁u_{2j₀}
  is core-free at level T].
- (V9) E[𝟙_{𝒵_i}·χ·#{ordered li ρ-tuples in 𝒜_κ^{(m)}(w)} | 𝒜₀] ≤ (2^{κ+1}Z̄_i/(C₃′ε))^ρ·
  G_ρ^{(m)}(w; χ): apply (V7) to each member pointwise on 𝒵_i, then bound 𝟙_{𝒵_i} by 1. The
  factor (2^{κ+1}Z̄_i/(C₃′ε))^ρ is called the *existence factor*. The proof is pointwise, so (V9)
  holds with any conditioning level (Part III-B uses P_c = ρ₀⁴). After (V9) no expectation
  contains "kept": the truncation is used only pathwise ((V2), the classes, Step 3 of 5.5).
- *Eligibility.* Write D′ = X ∪ B, small part X := D′ ∩ [2, P₀), large part B := D′ ∩ [P₀, T₊).
  (El0) e^{(m)} = 1 ⇒ |a_{D′} − w| < ms₀ and j₀ − 2 log j₀ − log T₊ ≤ log φ(D′) < 4j₀.
  (El1) Small T, on (E1a), large j₀: log φ(B) ≥ j₀ − 2 log j₀ − (√(j₀ log j₀) + 0.1) − 2.2P₀ ≥
  0.97j₀, and |B| ≥ U := ⌈0.97j₀/log T₊⌉ (each prime of B is < T₊).
  (El2) T < e^{δj₀}, on (E1a): log φ(B) ≥ (1 − δ)j₀ − 2 log j₀ − 1 − 2.2P₀ ≥ 0.92j₀, and
  φ(D′) ≥ e^{(1−δ)j₀}/(1.1j₀²) > X_T.
  (El3) High band: j ∈ J_i gives u_j ≤ (2j₀)⁸/T², so |a_{D′} − w| < mC₁(2j₀)⁸/T² and
  φ(D′) ≥ e^j/(j²T₊) ≥ T/(1.1(2j₀)^{10}).
  (El4) J_i = ∅ if T_i > B_{2j₀}; on (E1b), if T_i < P₀ then every D′ has log(φ(D′)(T₊ − 1)) ≤
  2.2P₀ + log(1.1P₀) < j₀ − 2 log j₀, so p̄ot_i ≡ 0 and pot_t ≡ 0 on S_i. At most 11j₀ shells
  remain.
  (El5) On (E1a) ∩ (E2), for T < e^{δj₀}: distinct sources eligible at the same w have distinct
  nonempty large parts (equal large parts would give small parts within 4s₀ of each other).

### 5.3 Copies, marks, pivots (III.5; used in every band)
Fix a shell, ρ ≥ 1 and a *conditioning level* P_c ≤ T (P₀ in the low band, ρ₀⁴ in the high
band); 𝒜_c := σ(Π ∩ [31, P_c)); small parts are D ∩ [2, P_c), large parts D ∩ [P_c, T₊).
- (5.1)–(5.2) *Copies.* ν_{T₊⁻}({D}) = ∏_{p∈D}(1/p)∏_{p∉D}(1 − 1/p), the law of a random set
  containing each p < T₊ independently with probability 1/p. With 𝐒_1, ..., 𝐒_ρ conditionally
  independent given 𝒫, each of this law: Σ_{(D_b)}∏_bν_{T₊⁻}({D_b})f(D_1, ..., D_ρ) =
  E[f(𝐒_1, ..., 𝐒_ρ) | 𝒫] for measurable f ≥ 0 (restrictions such as "li" are part of f), and
  multiplying by χ and conditioning on 𝒜_c gives (5.2). The true M stays inside ν; a
  deterministic stand-in for M would be false. X_b := 𝐒_b ∩ [2, P_c), B_b := 𝐒_b ∩ [P_c, T₊),
  Y_b := a_{𝐒_b}.
- *Marking.* Given 𝒜_c, Π_L := Π ∩ [P_c, T₊) is Poisson (intensity dr/log r) and independent of
  𝒜_c; give r ∈ Π_L the mark S_r := {b : r ∈ 𝐒_b}. By the marking theorem the Π_S :=
  {r : S_r = S} are independent Poisson processes with intensities (5.3) ι_S(r)dr :=
  r^{−|S|}(1 − 1/r)^{ρ−|S|}dr/log r ≤ r^{−|S|}dr/log r; the small parts are independent of them
  and i.i.d. given 𝒜_c. *Private*: |S_r| = 1; *shared*: |S_r| ≥ 2; Sh_b := shared points of b;
  g_r := |S_r|. (5.4) In λ-coordinates the density of a point with mark S is ψ_S(λ(r)) =
  ι_S(r)·r(r − 1) ≤ r^{2−|S|}/log r. Ξ := the marked process restricted to nonempty marks.
- *li and pivots.* The tuple is li iff the incidence matrix (𝟙[b ∈ S_r])_{b,r} has rank ρ, iff
  some ρ columns r_1, ..., r_ρ give a nonsingular 𝐌 := (𝟙[b′ ∈ S_{r_b}])_{b′,b}; then |det 𝐌| ≥ 1.
  (5.5) Generic form: 𝟙_li ≤ (1/ρ!)Σ^{≠}_{(x_1,...,x_ρ)∈Ξ^ρ}𝟙[det 𝐌(S_{x_1}, ..., S_{x_ρ}) ≠ 0].
  (5.6) Prescribed private pivots: let 𝔓 be the set of copies with a private point and
  𝒮 := [ρ] ∖ 𝔓; for b ∈ 𝔓 let r_b := min Π_{{b}}. Their columns are the unit vectors e_b;
  since rank = ρ, the exchange lemma of linear algebra (an independent set extends to a basis
  by vectors from any spanning set) adds |𝒮| columns of the incidence matrix. An added column
  is outside span{e_b : b ∈ 𝔓}, so its mark meets 𝒮, so it is shared. Indexing added pivots
  by 𝒮: 𝟙_li ≤ Σ_{𝔓}Σ^{≠}𝟙[S_b = {b}, r_b = min Π_{{b}} (b ∈ 𝔓); |S_b| ≥ 2, Π_{{b}} = ∅ (b ∈ 𝒮);
  det 𝐌 ≠ 0].
- (5.7) Multivariate Mecke formula, conditionally on 𝒜_c and the small parts:
  E Σ^{≠}F(x_1, ..., x_ρ; Ξ) = ∫E F(x_1, ..., x_ρ; Ξ + Σδ_{x_i}) Θ(dx_1)···Θ(dx_ρ), Θ := Σ_Sι_S⊗δ_S.
  Afterwards the pivots are ρ deterministic points and the *remaining points* form Ξ.
- **(5.8)** With pivot marks fixed (det 𝐌 ≠ 0), remaining points and small parts fixed,
  Y_{b′} = const_{b′} + (𝐌λ)_{b′} with λ_b := λ(r_b), so for integrable κ_{b′} ≥ 0 and bounded
  W_b ≥ 0 depending on pivot b's position only:
  ∫∏_{b′}κ_{b′}(const_{b′} + (𝐌λ)_{b′} − w)∏_bW_b(λ_b)dλ ≤ ∏_b sup W_b·∏_{b′}‖κ_{b′}‖₁/|det 𝐌|.
  (Bound W_b by its sup, substitute μ := 𝐌λ.) W_b collects every factor depending on pivot b
  alone (density ψ_{S_b}, range indicator, tilt weight); every other factor must first be
  bounded independently of the pivot positions. Each kernel is integrated exactly once against
  the whole pivot system; localising a copy "by one of its own primes" works only for a
  triangular 𝐌.
- (5.9) E exp(Σ_{x∈Ξ}v(x)) = exp(∫(e^v − 1)dΘ) for v ≥ 0; functions of disjoint families of marks
  are independent. (5.10) ∫_{P_c}^{T₊}ι_{{b}} ≤ log(log T₊/log P_c), and for |S| = g ≥ 2,
  0 ≤ θ < g − 1: ∫_{P_c}^∞ r^θι_S(r)dr ≤ P_c^{1+θ−g}/((g − 1 − θ)log P_c).
- III.5.8 (a) A d-dimensional affine subspace of ℝⁿ contains ≤ 2^d vectors in {0, 1}ⁿ (project
  injectively to d coordinates). (b) Hence N distinct nonzero 0/1 vectors span dimension
  ≥ log₂(N + 1). (c) If N ≥ 2^j distinct nonzero 0/1 vectors are given, they contain ≥ (N/2)^j
  ordered li j-tuples (at the i-th choice the span of the earlier ones holds ≤ 2^{i−1} ≤ N/2 of
  them).

### 5.4 Lemma S1 and Lemma L1 (li-tuple bounds in the low band)
Here P_c = P₀ and 𝒜_c = 𝒜₀. Λ₁ := log(log T₊/log P₀) ≥ 0, U := ⌈0.97j₀/log T₊⌉,
q_T := (U/(Λ₁ + 1))·exp(−U log(U/(e(Λ₁ + 1)))).
**Lemma S1 (small T).** For large j₀, every shell with P₀ ≤ T < T_II, every w, m ∈ {1, 2} and
1 ≤ ρ ≤ j_T, on (E1a): G_ρ^{(m)}(w; 1) ≤ (C_S q_T)^ρ with C_S := 4eC₁, and
  (6.1) q_T ≤ exp(−0.43·j₀ log j₀/log T₊).
No core-freeness is used. *Proof.* Write k := k_i^{(m)}, e_b := e^{(m)}(𝐒_b, w).
1. By (5.2) with χ ≡ 1: G = E[∏_b k(Y_b − w)e_b; li | 𝒜₀].
2. *Count tilt.* By (El1), e_b ≤ 𝟙[|B_b| ≥ U] ≤ e^{−aU}e^{a|B_b|} with e^a := U/(Λ₁ + 1) ≥ 1.
3. Use (5.5) and (5.7). Σ_b|B_b| = Σ_{x∈Ξ}|S_x| + Σ_b|S_b| does not depend on pivot positions, so
   G ≤ (e^{−aUρ}/ρ!)Σ_{(S_b), det≠0} e^{aΣ_b|S_b|}·
   E[e^{aΣ_{x∈Ξ}|S_x|}∫∏_{b′}k(Y_{b′} − w)∏_bψ_{S_b}dλ].

4. (5.8) with W_b := ψ_{S_b}: the integral is ≤ ‖k‖₁^ρ∏_b sup ψ_{S_b}, with sup ψ_S ≤ T₊/log T₊
   if |S| = 1 and ≤ P₀^{2−|S|}/log P₀ if |S| ≥ 2 (by (5.4) on [P₀, T₊)).
5. Drop det ≠ 0 and sum each S_b over all nonempty subsets. With x := ρe^a/P₀ (x ≤ 1/100,
   because ρe^a ≤ j_TU ≤ 9j₀/log j₀ = P₀/100), one pivot costs ≤ ‖k‖₁[ρe^aT₊/log T₊ +
   (P₀²/log P₀)Σ_{g≥2}x^g/g!]; by (4.0) the first part is ≤ 1.14mC₁ρe^a, the second
   ≤ 0.5mC₁ρe^a: in all ≤ 2mC₁ρe^a.
6. (5.9), (5.10): E e^{aΣ_Ξ|S_x|} = exp(Σ_{S≠∅}(e^{a|S|} − 1)∫ι_S) ≤ exp(ρΛ₁e^a +
   (P₀/log P₀)Σ_{g≥2}x^g/g!) ≤ exp(ρ(Λ₁ + 1)e^a).
7. With ρ^ρ/ρ! ≤ e^ρ and m ≤ 2: G ≤ (4eC₁e^a·exp(−aU + (Λ₁ + 1)e^a))^ρ; since (Λ₁ + 1)e^a = U
   and aU = U log(U/(Λ₁ + 1)), the bracket equals C_S q_T.
8. (6.1): U ≥ U₀ := 0.97j₀/log T₊, log T₊ ≤ √(j₀ log j₀) + 0.1, Λ₁ + 1 ≤ log j₀, so
   log(U/(e(Λ₁ + 1))) ≥ ½log j₀ − (3/2)log log j₀ − 1.1 and U log(U/(e(Λ₁ + 1))) ≥
   0.485(j₀ log j₀/log T₊)(1 − (3 log log j₀ + 2.2)/log j₀); the term log(U/(Λ₁ + 1)) ≤ log j₀ is
   ≤ 0.01j₀ log j₀/log T₊; this gives −0.43 for log j₀ ≥ 210. ∎
As X := j₀ log j₀/log T₊ satisfies X·j_T ≥ 6j₀ + X, (C_Sq_T)^{0.9j_T} ≤ exp(−2.322j₀).

**Lemma L1 (large-T low band).** For large j₀, every shell with T_II ≤ T < e^{δj₀}, every w,
m ∈ {1, 2} and 1 ≤ ρ ≤ j_T′, on (E1a) ∩ (E1′): G_ρ^{(m)}(w; χ_cf^{(m)}(w)) ≤ (C_L·T^{−1/10})^ρ with
C_L := 48eC₁. Here c = 1/10, X_T = T^{4/5},
R_T = T^{−17/20}, E := ½log X_T = 0.4 log T, and s₀ = 12e^{−j₀} < T^{−2}.
*Proof.* k := k_i^{(m)}, e_b := e^{(m)}(𝐒_b, w), χ := χ_cf^{(m)}(w);
G = E[χ∏_bk(Y_b − w)e_b; li | 𝒜₀].
1. *Types.* 𝔓 := copies with a private point, 𝒮 := the others; for b ∈ 𝔓, r_b := min Π_{{b}}
   and n_b := number of private points of b in (T^{9/10}, T₊). Type A: b ∈ 𝔓, r_b ≤ T^{9/10};
   B₁: b ∈ 𝔓, r_b > T^{9/10}, n_b ≤ T^{1/20}/2; B₀: b ∈ 𝔓, r_b > T^{9/10}, n_b > T^{1/20}/2;
   B₂: b ∈ 𝒮. K_b := X_b ∪ Sh_b (the copy without its private points); 𝔅 := types B₁ and B₂.
2. *Claim B₁.* If χ = 1, b has type B₁ and e_b = 1, then φ(K_b) = φ(X_b)φ(Sh_b) > X_T. Take w̃
   core-free at level T with |w̃ − w| ≤ (m − 1)C₁u_{2j₀} ≤ s₀. Then w̃ − a_{K_b} = (w̃ − w) +
   (w − Y_b) + Σ_{private r of b}λ(r). All private points of b exceed T^{9/10}, so the sum lies in
   [λ(r_b), n_bλ(T^{9/10})] ⊂ (1/(2T), (T^{1/20}/2)·1.06T^{−9/10}] = (1/(2T), 0.53R_T]; the first
   two terms have modulus ≤ s₀ + 2s₀ ((El0)) < min(1/(2T), 0.47R_T). So w̃ − a_{K_b} ∈ (0, R_T]. If
   K_b contains a prime ≥ T (a shared prime in [T, T₊)), then φ(K_b) ≥ T − 1 > X_T at once;
   otherwise K_b ⊂ 𝒫 ∩ [2, T) and core-freeness of w̃ forbids φ(K_b) ≤ X_T.
   *Claim B₂.* If b ∈ 𝒮 and e_b = 1, then 𝐒_b = K_b and φ(K_b) > X_T by (El2).
   So for b ∈ 𝔅 with e_b = 1, χ = 1: φ(X_b) > X_T^{1/2}, or φ(Sh_b) > X_T^{1/2} and then
   Σ_{r∈Sh_b}log r ≥ E. These are pointwise statements about the sets 𝐒_b, hence
   χ∏_bk(Y_b − w)e_b ≤ ∏_bk(Y_b − w)·∏_{b∈𝔅}(𝟙[φ(X_b) > X_T^{1/2}] + 𝟙[Σ_{Sh_b}log r ≥ E]). Expand
   over the subset 𝔑 ⊂ 𝔅 of copies charged to their small part; χ and e_b are now gone. For
   b ∈ 𝔓 also insert 1 = 𝟙_A + 𝟙_{B₁} + 𝟙_{B₀}; all of this is pointwise, before Mecke.
3. *The global tilt.* Each shared point has g_r ≥ 2, so g_r − 1 ≥ g_r/2. If Σ_{Sh_b}log r ≥ E
   for all b ∈ 𝔅 ∖ 𝔑, then Σ_{shared r}(g_r − 1)log r ≥ ½Σ_{shared r}g_r log r =
   ½Σ_bΣ_{r∈Sh_b}log r ≥ ½|𝔅 ∖ 𝔑|E. With tilt exponent 1/2 this gives
   (7.1) ∏_{b∈𝔅∖𝔑}𝟙[Σ_{Sh_b}log r ≥ E] ≤ e^{−|𝔅∖𝔑|E/4}·∏_{shared r}r^{(g_r−1)/2}
         = T^{−|𝔅∖𝔑|/10}·∏_{shared r}r^{(g_r−1)/2},
   one inequality for the whole configuration; each shared point is weighted once, weight ≥ 1.
4. *Pivots.* Use (5.6), then (5.7). For b ∈ 𝔓 the pivot is (r_b, {b}) and the remaining private
   points of b exceed r_b; for b ∈ 𝒮 it is a shared point with |S_b| ≥ 2. The type of b ∈ 𝔓 is
   decided by r_b and by the number n′_b of remaining private points in (T^{9/10}, T₊) (type B₀
   needs n′_b > T^{1/20}/2 − 1). Bound by 1 the indicator "remaining private points exceed r_b".
5. *Per-pivot costs*: ‖k‖₁·sup W_b, with ‖k‖₁ ≤ 2C₁ log T₊/(T − 1) by (4.0) and W_b from (5.4):
   - A: W_b := ψ_{{b}}𝟙[r_b ≤ T^{9/10}] ≤ T^{9/10}/(0.9 log T); cost ≤ 4C₁T^{−1/10}.
   - B₁, B₀: W_b := ψ_{{b}} ≤ T₊/log T₊; cost ≤ 2C₁T₊/(T − 1) ≤ 4C₁.
   - B₂ with |S_b| = g: W_b := ψ_{S_b}·r_b^{(g−1)/2} (its weight from (7.1)) ≤ r^{(3−g)/2}/log r,
     whose sup on [P₀, T₊) is ≤ T₊^{1/2} (g = 2), ≤ 1 (g = 3), ≤ P₀^{(3−g)/2} (g ≥ 4). Summed over
     the ≤ C(ρ, g) marks: ≤ ρ²T₊^{1/2} + ρ³ + P₀^{3/2}e^{ρ/√P₀} ≤ 3ρ²T^{1/2} (ρ ≤ √P₀ + 1,
     T^{1/2} ≥ P₀^{3/2}e²); cost ≤ 2C₁(log T₊/(T − 1))·3ρ²T^{1/2} ≤ T^{−2/5} (ρ² log T₊ ≤ T^{1/20}).
6. *Remaining points and small parts* (independent of each other, (5.9)):
   - shared remaining points: E∏r^{(g−1)/2} ≤ exp(Σ_{g≥2}C(ρ, g)·2P₀^{−(g−1)/2}/((g − 1)log P₀))
     ≤ exp(3ρ/log P₀) ≤ e^ρ, by (5.10) with θ = (g − 1)/2 and ρ/√P₀ ≤ 1 + 1/√P₀;
   - B₀: the remaining private points of b in (T^{9/10}, T₊) are Poisson with mean
     ≤ log(log T₊/(0.9 log T)) ≤ 0.2; (5.9) with v ≡ 1 and Markov give P(n′_b ≥ k) ≤ e^{−k+0.35},
     so P(n′_b > T^{1/20}/2 − 1) ≤ exp(−T^{1/20}/4) ≤ T^{−1};
   - b ∈ 𝔑: Markov for φ(X_b)^{1/2}: P(φ(X_b) > X_T^{1/2} | 𝒜₀) ≤ T^{−1/5}∏_{p<P₀}(1 − 1/p +
     (p − 1)^{1/2}/p) ≤ T^{−1/5}exp(Σ_{p<P₀}p^{−1/2}) ≤ T^{−1/5}e^{4√P₀/log P₀} ≤ T^{−3/20} by (E1′)
     (4√P₀/log P₀ ≤ 0.05 log T since log T ≥ √(j₀ log j₀)).
7. *Ledger per copy* (pivot cost × extra factor): A: 4C₁T^{−1/10} × 1; B₁ in 𝔑: 4C₁ × T^{−3/20};
   B₁ not in 𝔑: 4C₁ × T^{−1/10} (from (7.1)); B₂: T^{−2/5} × (≤ 1); B₀: 4C₁ × T^{−1}. Each is
   ≤ 4C₁T^{−1/10}. There are ≤ 2^ρ choices of 𝔓, 3^ρ of the types in 𝔓 and 2^ρ of 𝔑, and the
   global factor e^ρ: G ≤ (12e·4C₁T^{−1/10})^ρ. ∎ (Counting 𝔓 and types together, 4^ρ choices
   suffice, as in Lemma H; only the value of C_L would change.)
The exponent 1/10 is attained by types A and B₁ (and, through (7.1), B₁, B₂ outside 𝔑). The
condition ρ ≤ √P₀ + 1 (step 6) is why C_P = C₆′². With j_T′ ≥ 30j₀/log T:
(C_LT^{−1/10})^{0.9j_T′} ≤ exp(−2.7j₀ + 27(j₀/log T)log C_L + 0.9 log C_L) = e^{−(2.7−o(1))j₀}.

### 5.5 One-window tails and (Pt-low) (III.8, III.9)
q := C_Sq_T (small T) or C_LT^{−1/10} (large T); χ^{(m)} := 1 (small T) or χ_cf^{(m)} (large T).
By S1 and L1, on (E1a) ∩ (E1′): G_ρ^{(m)}(w; χ^{(m)}(w)) ≤ q^ρ for ρ ≤ j̄. Put
κ₂ := j̄ + 4 + ⌈log₂(C₃′(κ_max + 1)²)⌉, x_κ := 2^{κ+1}Z̄_iq/(C₃′ε) (existence factor of one member
times q) and n_κ(n) := ⌈2^κn/(4C₃′(κ + 1)²)⌉ for real n ≥ 1.
**Lemma III.8.1 (arithmetic).** For j₀ ≥ j₁(ε) (which includes log j₀ ≥ 6.7·10⁴):
(a) q ≤ 1/2 and x_κ ≤ q^{0.9} for κ < κ₂; (b) 16Z̄_i(κ_max + 1)²q/ε ≤ q^{0.9}; (c) q^{0.9j̄} ≤
e^{−2.3j₀}; (d) (2^{κ₂+1}Z̄_i/(C₃′ε))^{j̄}(6eC₁)^{j̄} ≤ exp(1300j₀/log j₀).
*Proof.* (a), (b) follow from 2^{j̄+8}(κ_max + 1)²/ε ≤ q^{−0.1} (as Z̄_i ≤ 1.07 and 2^{κ₂} ≤
2^{j̄+5}C₃′(κ_max + 1)²), whose left side has log ≤ 0.6932j̄ + 2 log j₀ + 9 + log(1/ε). Small T:
q^{−0.1} ≥ exp(0.043X − 0.5), X := j₀ log j₀/log T₊ ≥ 0.99√(j₀ log j₀), and 0.6932j_T ≤
4.16 log T₊/log j₀ + 1.4 ≤ 0.02X (log j₀ ≥ 210). Large T: q^{−0.1} = T^{1/100}C_L^{−0.1} and
0.6932j_T′ ≤ 20.8j₀/log T + 0.7 ≤ 0.005 log T (log j₀ ≥ 4160). (c) The remarks after S1 and L1.
(d) The log is ≤ j̄(0.6932κ₂ + log(1/ε) + 6) ≤ 0.7j̄² + j̄(3 log j₀ + log(1/ε)) ≤ 1.4P₀ + o(P₀). ∎
From here on j₀ ≥ j₁(ε), everything is conditional on 𝒜₀, on (E1a) ∩ (E1′) ∩ (E2).
- **Step 1 (rank).** For κ < κ₂ and 1 ≤ ρ ≤ j̄: P(𝒵_i, χ^{(m)}(w) = 1, 𝒜_κ^{(m)}(w) contains an
  li ρ-tuple | 𝒜₀) ≤ x_κ^ρ ≤ q^{0.9ρ}, which is ≤ e^{−2.3j₀} for ρ = j̄. (The indicator is at most
  the number of such tuples; Markov, (V9), S1 or L1, Lemma III.8.1(a), (c).)
- **Step 2 (shared mass).** For an li tuple of sources with large parts B_b, Sh_b := the primes of
  B_b that lie in another member of *that tuple*, sh_b := log φ(Sh_b). For κ < κ₂:
  P(𝒵_i, some li tuple of size ≤ j̄ in 𝒜_κ^{(m)}(w) has Σ_bsh_b ≥ 4.6j₀ | 𝒜₀) ≤
  exp(−2.254j₀ + 1400j₀/log j₀) ≤ e^{−2.23j₀}. No core-freeness is used. *Proof.* Σ_bsh_b ≤
  Σ_{shared r}g_r log r, so 𝟙[Σ_bsh_b ≥ 4.6j₀] ≤ e^{−0.49·4.6j₀}∏_{shared r}r^{0.49g_r}
  (0.49·4.6 = 2.254). Generic pivots (5.5), (5.7), and (5.8) with W_b := ψ_{S_b}r_b^{0.49|S_b|} for
  shared marks: sup W ≤ T₊/log T₊ (|S| = 1), T₊^{0.98}/log T₊ (g = 2), T₊^{0.47} (g = 3),
  P₀^{2−0.51g} (g ≥ 4); summed over marks one pivot costs ≤ 2.3C₁ρ + 1.2C₁ρ²T^{−0.02} +
  C₁ρ³T^{−1/2}log T₊ + (2C₁log T₊/(T − 1))ρ⁴/8 ≤ 3C₁ρ, because ρ ≤ j̄ is small where T is: for
  small T, ρ ≤ j_T ≤ 6 log T₊/log j₀ + 2 with T ≥ P₀; for large T, ρ ≤ j₀ and log T ≥
  √(j₀ log j₀). So the ρ pivots with 1/ρ! give
  ≤ (3eC₁)^ρ. Remaining shared weights: ≤ exp(Σ_gC(ρ, g)P₀^{1−0.51g}/((0.51g − 1)log P₀)) ≤
  exp(51P₀/log P₀) ≤ exp(j₀/log j₀) (ρ² ≤ 2P₀). Multiply by the existence factor (Lemma
  III.8.1(d)), sum over ρ ≤ j̄, and apply Markov.

- **Step 3 (count of dependent sources; deterministic).** Assume (E1a), (E2), 𝒵_i, 𝓜_i, κ < κ₂,
  and for 𝒜_κ^{(1)}(w): (i) no li j̄-tuple; (ii) every li tuple of size ≤ j̄ has Σ_bsh_b < 4.6j₀.
  Let 𝒞 := class κ at w (⊂ 𝒜_κ^{(1)}(w) by (V8)); by (El5) its members correspond to distinct
  nonzero 0/1 vectors (their large parts). Then N_κ(w) ≤ 2^{17}(ρ_max + 1), ρ_max as in (3).
  (1) For D′ ∈ 𝒞, (4.1a) and the class give log φ(D′) = j•(D′) + c_κ + θ′ with c_κ :=
  log(M(T⁻)log T₊) − log(T − 1) + κ log 2 − log(2C₃′ε) (the same for all of 𝒞) and θ′ ∈
  [−log(2j₀), log(4C₃)]; put Δ₀ := log(2j₀) + 2.
  (2) Cut [j₀, 2j₀] into four intervals of length j₀/4; 𝒞_β := members with j• in the β-th, ℓ_β
  its lower end, L_β := max(ℓ_β + c_κ − Δ₀ − 2.2P₀, 0.92j₀). By (1), (E1a) (so log φ(D′) − 2.2P₀
  ≤ log φ(B) ≤ log φ(D′)) and (El1), (El2): log φ(B) ∈ [L_β, L_β + 0.3j₀] for all members of 𝒞_β.
  (3) Let B_1, ..., B_ρ be the large parts of a maximal li subfamily of 𝒞_β: ρ =: ρ_β ≤ j̄ − 1 by
  (i), and ρ_max := max_βρ_β. Sh_i := primes of B_i lying in another B_{i′} of this subfamily,
  sh_i := log φ(Sh_i); by (ii), Σ_ish_i < 4.6j₀. K := {i : B_i ⊂ ⋃_{i′≠i}B_{i′}} (then Sh_i = B_i)
  and H := {i : sh_i ≥ 0.3j₀}. For i ∈ K, sh_i = log φ(B_i) ≥ L_β ≥ 0.92j₀; so K ⊂ H, |K| ≤ 4 and
  |H| ≤ 15.
  (4) Every member's large part B satisfies 𝟙_B = Σ_ic_i𝟙_{B_i} (unique). For i ∉ K evaluate at
  a prime of B_i in no other B_{i′}: c_i ∈ {0, 1}. With P := {i ∉ K : c_i = 1}, the disjoint sets
  B_i ∖ Sh_i (i ∈ P) lie in B, so log φ(B) ≥ Σ_{i∈P}(log φ(B_i) − sh_i). Two indices in P ∖ H
  would give log φ(B) > 2L_β − 0.6j₀ > L_β + 0.3j₀ (L_β > 0.9j₀); so |P ∖ H| ≤ 1.
  (5) (c_i)_{i∉K} is fixed by P ∩ H (≤ 2^{|H∖K|} choices) and P ∖ H (≤ ρ + 1 choices); given it,
  the possible 𝟙_B form an affine space of dimension |K|, holding ≤ 2^{|K|} 0/1 vectors
  (III.5.8(a)). So |𝒞_β| ≤ 2^{|H∖K|}(ρ + 1)2^{|K|} = 2^{|H|}(ρ + 1) ≤ 2^{15}(ρ + 1), using K ⊂ H,
  and N_κ(w) ≤ 4·2^{15}(ρ_max + 1). ∎ (Without K ⊂ H one gets 2^{21}(ρ + 1); that would only
  enlarge N_max. The source states the weaker (2^{17} + 4)(ρ_max + 1), which is what (4.1) uses.)
- **Step 4 (sea classes κ ≥ κ₂).** For κ₂ ≤ κ ≤ κ_max and real n ≥ 1: P(𝒵_i, χ^{(m)}(w) = 1,
  #𝒜_κ^{(m)}(w) ≥ n_κ(n) | 𝒜₀) ≤ (16Z̄_i(κ + 1)²q/(εn))^{j̄} ≤ q^{0.9j̄} ≤ e^{−2.3j₀}. *Proof.*
  2^κ/(κ + 1)² increases for κ ≥ 2, so n_κ(n) ≥ 2^{κ₂}/(4C₃′(κ_max + 1)²) ≥ 2^{j̄+2}. The members
  have distinct nonzero large parts ((El5); for m = 2 they lie within 2s₀ of w), so by
  III.5.8(c) N ≥ n_κ(n) of them contain ≥ (n_κ(n)/2)^{j̄} ordered li j̄-tuples. Markov, (V9) and
  G_{j̄} ≤ q^{j̄}: P ≤ x_κ^{j̄}/(n_κ(n)/2)^{j̄} = (2x_κ/n_κ(n))^{j̄} ≤ (16Z̄_i(κ + 1)²q/(εn))^{j̄};
  then Lemma III.8.1(b), (c).
**Proposition III.8.2 (4.1).** On (E1a) ∩ (E1′) ∩ (E2), for every low-band shell, w and real
n ≥ 1: P(p̄ot_i(w) ≥ nε; χ^{(1)}(w) = 1; 𝒵_i; 𝓜_i | 𝒜₀) ≤ Cj₀²[q^{0.9 min(ρ_n,j̄)} + e^{−2.23j₀}],
ρ_n := ⌈n/(2^{21}C₃′)⌉ − 1, C absolute.
*Proof (from the potential to a tuple).* On 𝒵_i ∩ 𝓜_i each positive term lies in a class
κ ≤ κ_max and is ≤ 2^{−κ}C₃′ε, so p̄ot_i(w) ≤ Σ_κN_κ(w)2^{−κ}C₃′ε. If N_κ(w) < 2^κn/(4C₃′(κ + 1)²)
for all κ, then p̄ot_i(w) < nεΣ_κ1/(4(κ + 1)²) < 0.42nε. So p̄ot_i(w) ≥ nε gives some κ with
N_κ(w) ≥ n_κ(n) ≥ n/(9C₃′) (min_κ 2^κ/(4(κ + 1)²) = 1/9). If κ ≥ κ₂: Step 4 (m = 1). If κ < κ₂
and (i) fails: Step 1; if (ii) fails: Step 2. Otherwise Step 3: n/(9C₃′) ≤ N_κ(w) ≤
(2^{17} + 4)(ρ_max + 1), so ρ_max + 1 > n/(2^{21}C₃′) (9(2^{17} + 4) < 2^{21}), i.e. ρ_max ≥ ρ_n;
the band of rank ρ_max contains an li tuple of size min(ρ_n, j̄) in 𝒜_κ^{(1)}(w), and Step 1
bounds that by q^{0.9 min(ρ_n,j̄)} (trivial if ρ_n = 0). Sum over κ ≤ κ_max = O(j₀) and, in Step 2,
over ρ ≤ j̄. ∎
**Proposition III.9.1 (Pt-low).** A.s. for large j₀ (threshold depending on ω, ε, R), every
low-band shell and every w ∈ R̃ := R − [0, λ(31)] (core-free at level T_i if T_i ≥ T_II):
p̄ot_i(w) ≤ ε(2^{19}C₃′j̄ + 1) ≤ εN_max. By (V1) the same bound holds for pot_t(w), t ∈ S_i.
*Proof.* Grid 𝒲 := C₁u_{2j₀}ℤ ∩ (R̃ + [−1, 1]) (≤ C_Re^{2j₀} points). Steps 1, 2, 4 with m = 2 and
n = 1 at grid points, ≤ 11j₀ shells and ≤ 3j₀ classes: union ≤ 100C_Rj₀²e^{−0.23j₀}, summable;
Borel–Cantelli. For w, pick w′ ∈ 𝒲 with |w − w′| ≤ C₁u_{2j₀}: χ^{(2)}(w′) = 1 and 𝒜_κ^{(1)}(w) ⊂
𝒜_κ^{(2)}(w′) (V8), so (i), (ii) hold at w and Step 3 at w gives N_κ(w) ≤ (2^{17} + 4)j̄ for κ < κ₂,
while N_κ(w) < 2^κ/(4C₃′(κ + 1)²) for κ ≥ κ₂; summing 2^{−κ}C₃′εN_κ(w) gives the bound. ∎

## 6. Part III-B: high band, hierarchical count, proof of (C′)

*Small primes in the high band.* P_c := ρ₀⁴ (a constant), N_c := #(Π ∩ [31, P_c)), γ := least
|a_X − a_{X′}| over distinct X, X′ ⊂ 𝒫 ∩ [2, P_c) (small atoms); 𝒢(n₀, g₀) := {N_c ≤ n₀, γ > g₀},
C₀ := ρ₀^{4(n₀+10)} ≥ φ(X).
**Lemma III.10.1:** P(⋃_{n₀, rational g₀} 𝒢) = 1. (N_c < ∞ a.s.; γ > 0 a.s. as for (E2): unique
factorisation, and the Mecke integrand #{n′ : λ(t) + Σ_{p<t}n′_pλ(p) = 0} vanishes except at
finitely many t, λ being strictly decreasing.) **Lemma III.10.2:** if Σ_{j₀}P(A_{j₀} ∩ 𝒢) < ∞ for
every pair, then a.s. only finitely many A_{j₀} occur.
*Thresholds* j_H(n₀): the least integer such that for j₀ ≥ j_H: (H1) e^{δj₀/5} ≥ 80(2j₀)^{10};
(H2) e^{δj₀/10} ≥ 2.2C₁2^{ρ₀}(j₀ + 4 log(2j₀) + 1); (H3) e^{δj₀/20} ≥ 4(j₀ + 4 log(2j₀) + 1) and
≥ 6; (H4) e^{(4/5)δj₀} > C₀, i.e. j₀ > 125(n₀ + 10)log ρ₀; (H5) e^{δj₀} > T_II(j₀), i.e.
δ²j₀ > log j₀. (H1)–(H3), (H5) hold for j₀ ≥ 2·10⁵ ((H2) binds, through 2^{1100}); only (H4)
depends on n₀. On a shell with e^{δj₀} ≤ T ≤ B_{2j₀} one has log T₊ ≤ j₀ + 4 log(2j₀) + 1; with
s_T := C₁(2j₀)⁸/T² (the largest kernel radius there; s_T ≥ C₁u_{2j₀} as T ≤ B_{2j₀}) they give:
(h1) T^{1/5} ≥ 80(2j₀)^{10}, so 3s_T < 1/(2T), 3s_T ≤ 0.47R_T and T/(1.1(2j₀)^{10}) > T^{4/5}
(used in Claims B₁, B₂ and Lemma III.11.1); (h2) 2.2C₁2^{ρ₀}log T₊ ≤ T^{1/10} (cost of B₂ pivots;
also P_c = ρ₀⁴ < T^{9/10}); (h3) T^{1/20} ≥ 4 log T and ≥ 6 (type B₀); (h4) T^{4/5} > C₀ (E > 0,
nonempty large parts); (H5) makes cf_{j₀}(t, w) = 𝟙[w core-free at level T_i] on the high band.
**Lemma H.** For j₀ ≥ j_H(n₀), e^{δj₀} ≤ T ≤ B_{2j₀}, 1 ≤ ρ ≤ ρ₀, on {N_c ≤ n₀}:
G_ρ^{(m)}(w; χ_cf^{(m)}(w)) ≤ (C_HC₀^{1/4}T^{−1/10})^ρ, C_H := 16eC₁ (G conditioned on 𝒜_c).
*Proof.* As Lemma L1, with these changes. (El3) gives |Y_b − w| < 2s_T, and |w̃ − w| ≤
C₁u_{2j₀} ≤ s_T (s_T in place of s₀), and φ(𝐒_b) ≥ T/(1.1(2j₀)^{10}). Claim B₁ as in L1 gives
φ(K_b) > X_T, and
φ(X_b) ≤ C₀ on {N_c ≤ n₀}, so φ(Sh_b) > X_T/C₀; Claim B₂: φ(Sh_b) ≥ φ(𝐒_b)/C₀ > T^{4/5}/C₀ by (h1).
So no copy is charged to its small part (no set 𝔑): with E := (4/5)log T − log C₀ > 0, every
b ∈ 𝔅 has Σ_{Sh_b}log r > E, and the tilt with exponent 1/2 gives
(11.2) ∏_{b∈𝔅}𝟙[Σ_{Sh_b}log r ≥ E] ≤ e^{−|𝔅|E/4}∏_{shared r}r^{(g_r−1)/2} =
(C₀^{1/4}T^{−1/5})^{|𝔅|}∏_{shared r}r^{(g_r−1)/2}.
Pivot costs: A ≤ 4C₁T^{−1/10}; B₁, B₀ ≤ 4C₁; B₂ summed over ≤ 2^ρ ≤ 2^{ρ₀} marks, with sup
r^{(3−g)/2}/log r ≤ T₊^{1/2}: ≤ 2C₁(log T₊/(T − 1))2^{ρ₀}T₊^{1/2} ≤ T^{−2/5} by (h2). Remaining
shared points: C(ρ, g) ≤ ρ₀^g/g! and P_c^{−(g−1)/2} = ρ₀^{−2(g−1)} give E∏r^{(g−1)/2} ≤
exp((2/log P_c)Σ_{g≥2}ρ₀^{2−g}/g!) ≤ e. Type B₀: mean ≤ 0.2, so P(n′_b > T^{1/20}/2 − 1) ≤
exp(−T^{1/20}/2 + 1.35) ≤ T^{−1} by (h3). Ledger: A 4C₁T^{−1/10}; B₁ 4C₁·C₀^{1/4}T^{−1/5};
B₂ T^{−2/5}·C₀^{1/4}T^{−1/5}; B₀ 4C₁T^{−1}; each ≤ 4C₁C₀^{1/4}T^{−1/10}. With ≤ 4^ρ choices of 𝔓 and
types and the global e ≤ e^ρ: G ≤ (16eC₁C₀^{1/4}T^{−1/10})^ρ. ∎ A fixed order ρ ≤ ρ₀ suffices
because T ≥ e^{δj₀}: T^{−ρ₀/20} ≤ e^{−2.2j₀} already beats the e^{2j₀} grid points, and a
constant order keeps the number of marks (2^{ρ₀}) and the tilted shared mass (≤ e) constant.
**Lemma III.11.1:** on 𝒢, for large j₀, eligible sources at one w have distinct nonempty large
parts (gap 4s_T < g₀).
*Non-light and very light.* ε_T := C₃′εT^{−1/20}, κ_T := ⌈(1/20)log₂T⌉ − 1. A source is
non-light if e_{D′} > ε_T (then its class is ≤ κ_T), very light otherwise.
v_{D′}^{(m)}(w) := min(M(T⁻)ḡ_i^{(m)}(D′, w)/φ(D′), ε_T) and V^{(m)}(w) := Σ_{D′}v_{D′}^{(m)}(w) (no
"kept"; v > 0 only if e^{(m)}(D′, w) = 1).
**Lemma III.11.2.** Let n ≥ 18C₃′, ρ(n) := min(ρ₀, ⌊log₂(n/(18C₃′))⌋), j₀ ≥ j_G(n₀, g₀). On
𝒢 ∩ 𝒵_i, if p̄ot_i(w) ≥ nε, then for m = 1, w′ = w, and for m = 2 and every w′ with
|w − w′| ≤ C₁u_{2j₀}: (NL^{(m)}(w′, n)) some 𝒜_κ^{(m)}(w′), κ ≤ κ_T, contains an li tuple of
size ρ(n), or (VL^{(m)}(w′, n)) V^{(m)}(w′) ≥ nε/2.
*Proof.* Split p̄ot_i(w) into its non-light and very light parts; one is ≥ nε/2. Very light: each
such term is ≤ v_{D′}^{(1)}(w) ≤ v_{D′}^{(2)}(w′) (V8), so V^{(1)}(w), V^{(2)}(w′) ≥ nε/2.
Non-light: on 𝒵_i these sources lie in classes κ ≤ κ_T; with N_κ^{nl} the number in class κ, the
part is ≤
Σ_κN_κ^{nl}2^{−κ}C₃′ε. If N_κ^{nl} < 2^κn/(8C₃′(κ + 1)²) for all κ, it is < nεΣ_κ1/(8(κ + 1)²) =
(π²/48)nε < nε/2. So some κ has N_κ^{nl} ≥ 2^κn/(8C₃′(κ + 1)²) ≥ n/(18C₃′) (the minimum over κ
of 2^κ/(8(κ + 1)²) is 1/18, at κ = 2). These sources lie in 𝒜_κ^{(1)}(w) ⊂ 𝒜_κ^{(2)}(w′) (V8) and
have distinct nonzero large parts (III.11.1), so by III.5.8(b) they span dimension
≥ log₂(N + 1) > log₂(n/(18C₃′)) ≥ ρ(n), which gives an li tuple of size ρ(n). ∎

**Proposition III.11.3.** C_T := 2.2C_HC₀^{1/4}/C₃′, C_V := Σ_{k=1}^{ρ₀}Σ_{ρ′=1}^k S(ρ₀, k)C(k, ρ′)·
2^{ρ′(k−ρ′)}C₃′^{ρ₀−ρ′}(1.07C_HC₀^{1/4})^{ρ′} (S(r, k): Stirling numbers of the second kind). On 𝒢,
for j₀ ≥ j_G(n₀, g₀), a high-band shell, every w, m ∈ {1, 2}, n ≥ 18C₃′ and χ := χ_cf^{(m)}(w):
(a) P(𝒵_i; χ = 1; NL^{(m)}(w, n) | 𝒜_c) ≤ log T·(C_Tε^{−1}T^{−1/20})^{ρ(n)}. For each κ ≤ κ_T,
Markov, (V9) and Lemma H give ≤ (2^{κ+1}Z̄_i/(C₃′ε))^ρ(C_HC₀^{1/4}T^{−1/10})^ρ, ρ := ρ(n); then
2^{κ+1} ≤ 2T^{1/20}, Z̄_i ≤ 1.07, and a sum over the κ_T + 1 ≤ log T classes.
(b) P(𝒵_i; χ = 1; VL^{(m)}(w, n) | 𝒜_c) ≤ C_Vε^{−ρ₀}T^{−(ρ₀+1)/20}.
*Proof of (b).* v_D := v_D^{(m)}(w), V := V^{(m)}(w), r := ρ₀.
1. V^r = Σ_f∏_{a≤r}v_{f(a)} over maps f from [r] to the sources. The fibres of f form a partition
   of [r] into k blocks (ordered by least element); f is determined by the partition and by the
   ordered tuple (D_1, ..., D_k) of distinct sources on the blocks. As v ≤ ε_T,
   ∏_av_{f(a)} ≤ ε_T^{r−k}∏_iv_{D_i}. So V^r ≤ Σ_{k=1}^rS(r, k)ε_T^{r−k}F_k, where
   F_k := Σ over ordered k-tuples of distinct sources of ∏_{i≤k}v_{D_i}.
2. Only sources with e^{(m)}(D, w) = 1 have v_D > 0, and on 𝒢 they have distinct nonempty large
   parts (III.11.1). For distinct D_1, ..., D_k let ρ′ ≥ 1 be the rank of their large parts and
   A ⊂ [k], |A| = ρ′, the positions of the lexicographically first maximal li subfamily. Each
   other D_i has its large part among the ≤ 2^{ρ′} nonzero 0/1 vectors of the span (III.5.8(b)),
   each the large part of at most one eligible source, and v_{D_i} ≤ ε_T. Hence
   F_k ≤ Σ_{ρ′=1}^kC(k, ρ′)2^{ρ′(k−ρ′)}ε_T^{k−ρ′}F_{ρ′}^{li}, F_ρ^{li} := Σ_{ordered li
   ρ-tuples}∏_bv_{D_b}.
3. By (V3), on 𝒵_i, v_D ≤ Z̄_iν_{T₊⁻}({D})k_i^{(m)}(a_D − w)e^{(m)}(D, w); so for ρ′ ≤ ρ₀,
   E[𝟙_{𝒵_i}χF_{ρ′}^{li} | 𝒜_c] ≤ Z̄_i^{ρ′}G_{ρ′}^{(m)}(w; χ) ≤ (1.07C_HC₀^{1/4}T^{−1/10})^{ρ′}
   (Lemma H).
4. ε_T^{r−k}·ε_T^{k−ρ′}·T^{−ρ′/10} = (C₃′ε)^{r−ρ′}T^{−(r−ρ′)/20−ρ′/10} ≤ (C₃′ε)^{r−ρ′}T^{−(r+1)/20}
   (ρ′ ≥ 1). So E[𝟙_{𝒵_i}χV^r | 𝒜_c] ≤ T^{−(r+1)/20}Σ_kΣ_{ρ′}S(r, k)C(k, ρ′)2^{ρ′(k−ρ′)}C₃′^{r−ρ′}·
   ε^{r−ρ′}(1.07C_HC₀^{1/4})^{ρ′}. Markov at nε/2: (2/(nε))^rε^{r−ρ′} ≤ ε^{−ρ′} ≤ ε^{−ρ₀} (n ≥ 2,
   ε < 1). ∎
Only very light dependent sources are charged (each its own term ≤ ε_T); for non-light ones (a)
uses an li sub-tuple only. A product bound over all 2^d sources of a cube would be false.
**Corollary T (4.2):** on 𝒢, P(p̄ot_i(w) ≥ nε; w core-free; 𝒵_i | 𝒜_c) ≤ C_*·log T·T^{−ρ(n)/20},
C_* := (max(C_T, 1)^{ρ₀} + C_V)ε^{−ρ₀} (not used below).

**Proposition III.12.1 (Pt-high).** A.s. for large j₀, every shell with T_i ≥ e^{δj₀} and every
w ∈ R̃ core-free at level T_i: p̄ot_i(w) < 18C₃′2^{ρ₀}ε ≤ P_*. *Proof.* n := 18C₃′2^{ρ₀}, ρ(n) = ρ₀;
T^{−ρ₀/20} ≤ e^{−2.2j₀} since δρ₀/20 = 2.2. At grid points w′ ∈ C₁u_{2j₀}ℤ ∩ (R̃ + [−1, 1]) and
shells
i, the events 𝒵_i ∩ {χ_cf^{(2)}(w′) = 1} ∩ (NL^{(2)}(w′, n) ∪ VL^{(2)}(w′, n)) have probability
≤ C_*·2j₀e^{−2.2j₀} (III.11.3 with m = 2); union over e^{2j₀} grid points and 11j₀ shells;
Lemma III.10.2. For w core-free, χ_cf^{(2)}(w′) = 1 at a grid point w′ within C₁u_{2j₀}, and
Lemma III.11.2 with m = 2 gives the contradiction. This is what forces K₀ = 2^{1106}:
C₃K₀ ≥ 18C₃′2^{ρ₀} with ρ₀ > 4/(c′δ) = 1000.

### 6.1 The hierarchical count (III.13)
c₁ := τL₀/16; ℒ := max(0, ⌈log₂(εN_max/P_*)⌉), the number of levels (the source writes I); for
ℓ < ℒ: n_ℓ := ⌊c₁j₀/(2^ℓP_*ℒ)⌋ and g_ℓ := (n_ℓ/e)e^{−3j₀/n_ℓ}. cf_i(w) := 1 if T_i < T_II(j₀), else
𝟙[w core-free at level T_i]; so cf_{j₀}(t, w) = cf_{i(t)}(w).
**Lemma III.13.1 (arithmetic).** For j₀ ≥ j₃(ε, τ, L₀): (a) ℒ ≤ log₂ j₀; if ℒ = 0 then
εN_max ≤ P_*; if ℒ ≥ 1 then εN_max ≤ 2^ℒP_* and 2^ℓP_* < εN_max for every ℓ < ℒ. (b) n_ℓ ≥ 2 and
n_ℓ ≥ c₁j₀/(2^{ℓ+1}P_*ℒ). (c) 0 < g_ℓ < n_ℓ, (eg_ℓ/n_ℓ)^{n_ℓ} = e^{−3j₀}, and log(1/g_ℓ) ≤
1 + (6ℒ/c₁)2^ℓP_*. (d) Σ_{ℓ<ℒ}2^{ℓ+1}P_*n_ℓ ≤ 2c₁j₀ = τL₀j₀/8. (e) (6ℒ/c₁)εN_max ≤ 0.01j₀.
*Proof.* N_max ≤ 2^{25}C₃′√(j₀/log j₀) ≤ j₀/2 gives (a). x_ℓ := c₁j₀/(2^ℓP_*ℒ) > c₁j₀/(εN_max log₂
j₀)
→ ∞, so n_ℓ = ⌊x_ℓ⌋ ≥ max(2, x_ℓ/2): (b). log(1/g_ℓ) = 1 − log n_ℓ + 3j₀/n_ℓ and (b) give (c);
(d) from n_ℓ ≤ x_ℓ; (e) since N_max = O(√(j₀/log j₀)). ∎
*Counting.* For an anchor y*, w(t) := y* − λ(t) (∈ R̃), and ℓ < ℒ:
h_t^{(ℓ)} := 𝟙[t ≤ B_{2j₀}, cf_{j₀}(t, w(t)) = 1, pot_t(w(t)) > 2^ℓP_*] (predictable, values in
{0, 1}), Ξ_ℓ(y*) := Σ_{q∈Π}h_q^{(ℓ)} (landings above level ℓ) and Γ_ℓ(y*) := ∫h_t^{(ℓ)}dΛ(t).
- **Lemma III.13.2:** P(Ξ_ℓ ≥ n_ℓ, Γ_ℓ ≤ g_ℓ) ≤ e^{−3j₀}: Lemma E with s := log(n_ℓ/g_ℓ) gives
  E exp(sΞ_ℓ − (e^s − 1)Γ_ℓ) = 1; Markov: ≤ exp(−sn_ℓ + (e^s − 1)g_ℓ) ≤ (eg_ℓ/n_ℓ)^{n_ℓ}.
  **Corollary III.13.3:** union over ≤ C_R2Ke^{2j₀} anchors and ℒ levels: summable.
- **Lemma III.13.4 (anchor-free domination):** Γ_ℓ(y*) ≤ Γ̄_ℓ := Σ_{i:T_i≤B_{2j₀}}(T_{i+1}²/log
T_i)·
  Leb{w ∈ R̃ : cf_i(w) = 1, p̄ot_i(w) > 2^ℓP_*} (on S_i, t ↦ w(t) increases with
  dw/dt ≥ T_{i+1}^{−2}, 1/log t ≤ 1/log T_i, and pot_t ≤ p̄ot_i by (V1)).
- **Lemma III.13.5:** if (H5), (E1b), the conclusion of (Pt-high), and 𝒵_i, 𝓜_i on the low-band
  shells hold, then Γ̄_ℓ = Γ̄_ℓ^♭ := Σ_{i:P₀≤T_i<e^{δj₀}}(T_{i+1}²/log T_i)·Leb{w ∈ R̃ :
  cf_i(w) = 1, p̄ot_i(w) > 2^ℓP_*}·𝟙_{𝒵_i∩𝓜_i} (lower shells carry nothing by (El4); on high-band
  shells cf_i = 1 means core-free and then p̄ot_i < P_* ≤ 2^ℓP_*).
- **Lemma III.13.6 (Req):** for j₀ ≥ j₄(ε, τ, L₀), every low-band shell, w and n ∈ [C₃K₀, N_max],
  on (E1a) ∩ (E1′) ∩ (E2): T_{i+1}²·P(p̄ot_i(w) > nε; cf_i(w) = 1; 𝒵_i; 𝓜_i | 𝒜₀) ≤
  j₀^{−6}e^{−Q}, Q := (6ℒ/c₁)εn ≤ 0.01j₀ (Lemma III.13.1(e)). *Proof.* {cf_i(w) = 1} is
  {χ^{(1)}(w) = 1}, so (4.1) applies; T_{i+1}² ≤ 1.21e^{0.08j₀}. Show each term of (4.1), times
  1.21Cj₀²e^{0.08j₀}, is ≤ ½j₀^{−6}e^{−Q}. Case 1, the term e^{−2.23j₀}: clear. Case 2,
  min(ρ_n, j̄) = j̄: q^{0.9j̄} ≤ e^{−2.3j₀}, as in case 1. Case 3, min(ρ_n, j̄) = ρ_n: n ≥ C₃K₀
  gives ρ_n ≥ n/(2^{22}C₃′) ≥ 2^{1082}; write q^{0.9ρ_n} = e^{−Yρ_n}; it suffices that ½Yρ_n ≥
  2 log T_{i+1} + 8 log j₀ + log(2.42C) and ½Yρ_n ≥ Q. Small T: Y ≥ 0.378X by (6.1), and
  X ≥ 0.9 log T₊, so the first holds by ρ_n ≥ 2^{1082}, the second once X ≥ 2^{27}C₃′εℒ/c₁ (true,
  as X ≥ 0.99√(j₀ log j₀) and ℒ ≤ log₂ j₀). Large T: Y ≥ 0.089 log T; the second needs
  log T ≥ 2^{30}C₃′εℒ/c₁. ∎ All three cases occur (j̄ = j_T is small for T near P₀; for large T,
  ρ_n ≤ N_max/(2^{21}C₃′) < j̄ can hold), so case 3 is needed; see Section 9.
- **Lemma III.13.7:** for j₀ ≥ j₄, P((E1a) ∩ (E1′) ∩ (E2), Γ̄_ℓ^♭ > g_ℓ for some ℓ < ℒ) ≤
  11e|R̃|j₀^{−5}log₂ j₀. *Proof.* Fix ℓ and n := 2^ℓP_*/ε, which lies in [C₃K₀, N_max) by
  III.13.1(a). Let Ω_L := (E1a) ∩ (E1′) ∩ (E2) ∈ 𝒜₀. Tonelli: E[Γ̄_ℓ^♭; Ω_L] =
  Σ_i(T_{i+1}²/log T_i)∫_{R̃}P(cf_i(w) = 1, p̄ot_i(w) > nε, 𝒵_i, 𝓜_i, Ω_L)dw. Integrating (Req) over
  Ω_L, each T_{i+1}²·P(...) is ≤ j₀^{−6}e^{−(6ℒ/c₁)2^ℓP_*} ≤ j₀^{−6}·e·g_ℓ (III.13.1(c)); with
  ≤ 11j₀ shells and log T_i ≥ 1, E[Γ̄_ℓ^♭; Ω_L] ≤ 11e|R̃|j₀^{−5}g_ℓ. Markov:
  P(Γ̄_ℓ^♭ > g_ℓ, Ω_L) ≤ 11e|R̃|j₀^{−5}; sum over ℓ < ℒ ≤ log₂ j₀. ∎ This is summable in j₀; since
  Ω_L holds for all large j₀ (Section 5.1), Borel–Cantelli gives Γ̄_ℓ^♭ ≤ g_ℓ for all ℓ, eventually.
**Theorem III.13.8 = (C′).** For large j₀ all of the following hold a.s.: the events of
Section 5.1, (Pt-low), (Pt-high), Corollary III.13.3, Lemma III.13.7, j₀ ≥ j₄ and (H5). Then for
every anchor: Γ_ℓ ≤ Γ̄_ℓ = Γ̄_ℓ^♭ ≤ g_ℓ, hence Ξ_ℓ < n_ℓ for all ℓ < ℒ; every landing with cf = 1
has
pot ≤ max(εN_max, P_*) ≤ 2^ℒP_* ((Pt-low), (Pt-high), (El4)); one with pot_q ∈ (2^{ℓ(q)}P_*,
2^{ℓ(q)+1}P_*] counts in Ξ_ℓ for all ℓ ≤ ℓ(q); so Σ_q (pot_q − P_*)_+cf ≤ Σ_ℓ2^{ℓ+1}P_*Ξ_ℓ ≤
Σ_ℓ2^{ℓ+1}P_*n_ℓ ≤ τL₀j₀/8 (III.13.1(d)). ∎ No union over chains: Lemma 10.1(a) passes the anchor
bound to every chain with that anchor.

## 7. Dependency graph and constants

Arrows read "is used in".
- (R1′) → (2.1), Cor 2.4, Lemma P (step 3), Prop 9′(i), Lemma B1, (G2); (R2) → Lemma 1′;
  (R3) → Lemma 3′, Lemma B1, 𝒵_i; (G1) → Lemma R, Cor 8′, Part II (𝒮_j, range 1).
- Mecke → Lemma E → Lemma F, (3.0), III.13.2; Lemma F → Lemma 5′, Lemma 11′, (E1′). Mecke,
  marking, Laplace functional → Lemma J3, (E2), S1, L1, H, III.10.1.
- Lemmas II.5.1, II.5.2, J3, J4 → Prop T → Theorem J (II.3.2, II.3.1) → Lemma 5′.
- Lemma 1′, Lemma P, Lemma 3′ → Cor 5.1. Lemma 5′, Lemma 3′, Lemma P → Lemma 6′.
  Lemma 6′, 7′, R, 1′ → Cor 8′. Cor 8′, 5.1, 5′, P, 1′ → Prop 9′.
- Prop 9′, Lemma 10.2, Cor 2.4 → Lemma 10.3. Lemma F + chain count → Lemma 11′.
- Part III: events, (V1)–(V9), (5.1)–(5.10) → S1, L1 → III.8, (4.1) → (Pt-low), (Req) →
  III.13.7; 𝒢, III.10.1–2 → H, III.11.1–3 → (Pt-high) → III.13.5; with III.13.2–4 → (C′).
- Lemma 10.3, Lemma 11′, (C′), Lemma B1, Lemma 10.1(a) → Theorem.
Constants (value: role): K = 100 (windows, grids; absolute, so a′ may depend on it); C₁ = 12
(chain geometry); C₃ = e/(e − 1) (Lemma 10.1(b)); K″ = 10 (shell ratio 1.1); c = 1/10
(X_T = T^{1−2c}, R_T = T^{−1+1.5c}); c′ = 1/10 (per-copy exponent); δ = 1/25 (band boundary
e^{δj₀}); C_P = 900 = C₆′² (P₀ = 900j₀/log j₀); C₆ = 6, k₀ = 1, C₆′ = 30 (orders j_T, j_T′;
0.9·0.43·C₆ = 2.322 and 0.9·c′·C₆′ = 2.7 must exceed 2); C₃′ = 3C₃; ρ₀ = 1100 (high band, level
ρ₀⁴; δρ₀/20 = 2.2 > 2); K₀ = 2^{1106} (forced by (Pt-high); also ≥ 2^{28}C₃′). Then κ₀, u₁,
D_max, a ≥ 200, a′, κ, L₀, τ, ε ≤ ε₂, j₀ as in Section 1.7. Part II's parameters are internal.

## 8. What carries over to the real primes

For the real primes 𝒫 is deterministic and F describes φ(n)/n (Schoenberg): ν_z({a_D}) =
M(z)/φ(D) is the density of the n whose prime factors ≤ z form exactly D. Realised mass is
M(Z)Σ_{p prime}g_p; the compensator is the deterministic integral M(Z)∫g_t dt/log t.
- *Unchanged or deterministic:* Lemma 2; Lemma 7′; Lemma 1′ ((R2) from the prime number
  theorem); Lemma P (Mertens instead of (R1′)); Lemma R; Lemmas 10.1, 10.2; Lemma B1 via the
  separation |y − a_C| ≥ c_y/(φ(C)(1 + log φ(C))) at a point of differentiability.
- *Fails:* (R3) (Maier), so Lemma 3′ becomes **Claim D**: split at B′ := Z^{7/10}, pieces of
  length s^{0.57}, a short-interval prime number theorem (Guth–Maynard; in Lean an upper bound at
  some exponent β < 4/7); the dense band carries ≤ (L + κ)(3/10 + o(1))|I|. Lemmas E, F and all
  built on them have no analogue.
- *Machine-checked in Lean for the real primes:* Lemma 1′ for natural densities, Lemma P,
  Claim D, Lemma R, the real-prime forms of Lemma 6′ and Corollary 8′ with the calculus of
  Lemma 7′ they use, and **Theorem R1**: under (H-SL), the pointwise form at a flat point of the
  hypothesis (H-SL^U′) below (which implies it), at a flat point every window of
  every small scale has X^{el}(I) ≥ (c(a′)/2)L|I| (eligible hits with t ≤ Z^{0.7}). These are
  analogues, not the Poisson statements (e.g. Cor 8′ runs with factor 2.2 on θ < 7/10, margin
  0.93, without Lemma 7′(b)).
- *The two hypotheses of the reduction are exactly the two places where randomness was used.*
  (H-SL^U′) replaces Lemma 5′: at windows I ⊂ R′ around whose centre all ν_{1/v} (u ≤ v ≤ 1/30)
  have density ≤ D, super-light realised mass (hit primes ≤ Z^{0.7}, thresholds
  𝒲 ∈ [a₀ log Z, V*(u) log Z]) is ≤ 2·compensator on I⁺ (concentric, length 1.1|I|, t up to
  Z^{0.7} + (log Z)³) + |I|/log Z. (H-exc^U_w) replaces Lemma 11′ ∧ (C′): given R, τ there is
  δ > 0, and given L₀ there are ε, j₁, such that no chain 𝒞_{y′} (j₀ ≥ j₁, y′ ∈ R) has, for all
  j ∈ [j₀, 2j₀]: (S) |y′ − a_C| ≥ 1/(j₀φ(C)(1 + log φ(C))) when φ(C) ≤ e^{1.9j₀}; (A) atoms of
  ν_{e^j} within 24u_j weigh ≤ εu_j/2; (D) ν_{e^j} has density L₀(1 ± δ) on 𝒲_24(u_j);
  (B) A^{el_j}(I) ≤ 0.75L₀|I| and (X) X^{el_j}(I) ≥ τL₀|I| on windows.
- *In the Poisson model both hold almost surely* (separate note, reviewed once), even (H-SL^U),
  the form without the density premise. Super-light: Lemma 5′ for p < Z^{5/8}; above, a *padding
  lemma* from (R3) pads each source's short hit interval upward to length (log Z)³ (the window's
  left end moves by 2(log Z)³/T_lo²); the top band needs amendment A1 (the compensator integral
  runs to Z^{0.7} + (log Z)³, a weakening), else a Theorem-J bound beyond Z^{5/8} (open).
  (H-exc^U_w), δ = 1: el_j = mod_j ⊔ SL_j ⊔ band (B_j < t ≤ e^{0.7j}); super-light excess at chain
  windows ≤ j^{−1/2}A + j^{−4/3}|I_j| by Lemma 5′ (its grid window is I_j itself); band hits by
  padding and a *probe lemma* (compensator of a short window, or mass of one prime, ≤
  (|J|/H)·ν_Z of a window of length ≥ u/K; then (D)); (A) replaces Lemma 1′(b) in Lemma 10.2;
  (S) gives cf = 1; then Lemma 11′ and (C′) with τ/2.

## 9. Status and weak points

- *Nature.* A paper proof, not machine-checked, by AI agents of one model family, read by no
  human expert. Sources: PROOF50_CONSOLIDATED.md (proof), MODELCHECK_50.md (model check),
  REALPRIMES_50.md rev. 5 (real primes), HANDOFF_50.md (review log).
- *First round.* Each of the five component notes passed one independent review (the band
  lemmas twice).
- *Second pass* over the consolidated text: four blind referees (Parts 0+I, II, III-A, III-B),
  each re-deriving every numbered statement by hand: no fatal or serious error. Fixes: Part I
  nine wording points (e.g. Lemma 10.2's misuse of Cor 2.4, u_f ≤ 1/z₀, the Lemma 6′ overlap);
  Part II one missing monotonicity proof and unlisted conditions on j; III-A cosmetic; III-B one
  misquoted threshold. Referees' probabilities 0.93, 0.95, 0.93, 0.95; coordinator's estimate:
  about 75% that the Poisson theorem is correct as written. Model check: one blind review.
- *Checked only once* (second pass): the proofs of (E1a), (E1b), (E2) with gap 6s₀, Lemma
  III.10.1, the thresholds (H1)–(H5), and the source's [NEW] items (Lemma II.1.1, (G2), the
  constants of II.8). Never done: numerical inequalities by script; re-reading external theorems
  in the second pass (Lemma F is proved directly; Freedman's paper was never read); joint
  measurability beyond an outline.
- *Six overclaims were caught by review:* "routine" (an early Lemma 10); the cluster claim
  "written end to end"; the high band "closed by two independent routes" (both failed at one
  step); a count bound (false for stars); the cluster black box for all anchors (false at
  cusps; hence cf); a real-prime theorem whose pointwise hypotheses equalled its conclusion.
- *Most delicate steps (per the referees).* Theorem J range 3 (k ≫ √P_J); core-freeness inside
  marked expectations (legitimate: Claims B₁, B₂ are pointwise); copies with the true M; Step 3
  of III.8; sliding shells (Lemma P); proxies versus true weights (Lemma 10.2); Lemma 6′ overlap.
- *This writer's own check.* From the source alone I re-derived Lemmas 1′, P, 3′, Cor 8′'s
  numerics, Prop 9′, Lemmas 10.1–10.3, 11′, B1, II.5.1–2, J3, S1, L1, Steps 3–4 of III.8,
  III.8.2, III.11.2, III.11.3(b), III.13.2–13.7 and III.13.8: no gap found. Not re-derived: the
  numerical conditions (J7.1)–(J8.3), (6.1), Lemma III.8.1, Lemma H's thresholds, the (E2) count.
- *Cold-reader test* (a fresh reader with an earlier version of these notes only): Part I
  reconstructed fully, Part II in structure; Lemmas L1, H, Proposition III.8.2 and Step 4 with
  Lemma III.8.1 did not, and are now written out. The reader found no false statement. Points
  raised and settled here: the chain count (count backwards, Section 1.5); Step 3's constant
  (K ⊂ H gives 2^{15}(ρ + 1) per band); Claim B₁ when K_b has a prime in [T, T₊) (then
  φ(K_b) ≥ T − 1 > X_T, as the source says); u₇ ≤ u_f(y, 1) and the irrational b (wording).
- *A referee remark corrected.* The source's second-pass notes say case 3 of (Req) is never
  active because ρ_n > j̄. That is not so: j̄ can exceed ρ_n (large-T shells near T_II). The source
  proves case 3 anyway, so the proof stands; only the remark is wrong (the first version of these
  notes repeated it). Corollary T (4.2) is indeed not used.

## 10. Guide for a reconstructor

1. Order: Lemma 2; regularity, Lemmas E, F; Lemmas 1′, P (test by exact enumeration), 3′, 7′, R,
   6′; Cor 8′ (Lemma 5′ as a black box); Prop 9′; Section 3.10 ((C′) as a black box); Part II;
   Part III (framework and (5.8) first; S1, L1, III.8, Pt-low; 𝒢, H, Pt-high; III.13).
2. Check numerically first: r₂ = 0.661132 and c(a); sup(c̃ − 1)ℓ ≈ 10.11; the 3/4 of Lemma
   10.3; the chain count against e^{−(4+log 80K²)j₀}; 2.322, 2.7, 2.254, 2.2 against the e^{2j₀}
   grid; 54C₃2^{1100} ≤ C₃K₀.
3. Little slack: Cor 8′'s step (0.75 + 0.11 + 0.05 = 0.91; 0.93 for real primes); low-band
   exponents 2.322, 2.7, 2.254 against 2 (the last needs log j₀ ≥ 6.7·10⁴); high band 2.2;
   Theorem J range 1 (margin j^{−0.02}, so j ≥ 10^{172}); b₀(τ) in Lemma 11′; the model check's
   super-light step at chain windows (zero margin).
-/

section R2Block
-- Copied from reductions/Erdos50.erdos_50.R2.lean of lefttosolve2/open-math-agents (see that file for its author); lemma statements and proofs unchanged.

open Filter Set Topology
open scoped BigOperators

namespace R2Copy

namespace Erdos50Proof

private lemma phi_product (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

private lemma prime_factor_estimate {p : ℕ} (hp : p.Prime) :
    1 ≤ (1 + 6 / (p : ℝ)) * (1 - (p : ℝ)⁻¹) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  let u : ℝ := (p : ℝ)⁻¹
  have hu : 0 ≤ u := by positivity
  have hu' : u ≤ 1 / 2 := by
    simpa [u, one_div] using (one_div_le_one_div_of_le (by norm_num) hp')
  have hpoly : 0 ≤ u * (1 - 2 * u) * (4 - 3 * u) :=
    mul_nonneg (mul_nonneg hu (by linarith)) (by linarith)
  have h : 1 ≤ (1 + 6 * u) * (1 - u) ^ 2 := by nlinarith only [hpoly]
  simpa [u, div_eq_mul_inv] using h

private lemma phi_weight_bound {n : ℕ} (hn : n ≠ 0) :
    1 ≤ (∏ p ∈ n.primeFactors, (1 + 6 / (p : ℝ))) *
      ((n.totient : ℝ) / n) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [phi_product, mul_div_cancel_left₀ _ hn', ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simpa using (Finset.prod_le_prod (f := fun _ : ℕ => (1 : ℝ))
    (fun _ _ => zero_le_one)
    (fun p hp => prime_factor_estimate (Nat.mem_primeFactors.mp hp).1))

private lemma prime_subset_dvd (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p)
    {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  refine ⟨fun h p hp => (Finset.dvd_prod_of_mem id hp).trans h, fun h => ?_⟩
  exact (Finset.prod_dvd_prod_of_subset s n.primeFactors id
    (fun p hp => Nat.mem_primeFactors.mpr ⟨hs p hp, h p hp, hn⟩)).trans
    (Nat.prod_primeFactors_dvd n)

private lemma finite_prime_average (N : ℕ) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n ≠ 0),
      ∏ p ∈ n.primeFactors, (1 + 6 / (p : ℝ))) ≤
      (N : ℝ) * Real.exp (∑' p : ℕ, 6 / (p : ℝ) ^ 2) := by
  classical
  let P := (Finset.range (N + 1)).filter Nat.Prime
  let S := (Finset.range (N + 1)).filter (fun n => n ≠ 0)
  let w (p : ℕ) : ℝ := 6 / (p : ℝ)
  have hfactor (n : ℕ) (hn : n ∈ S) :
      n.primeFactors = P.filter (fun p => p ∣ n) := by
    obtain ⟨hnN, hn0⟩ := Finset.mem_filter.mp hn
    ext p
    simp only [Nat.mem_primeFactors, P, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans_lt
        (Finset.mem_range.mp hnN), hp⟩, hd⟩
    · rintro ⟨⟨_, hp⟩, hd⟩
      exact ⟨hp, hd, hn0⟩
  have hexpand (n : ℕ) (hn : n ∈ S) :
      (∏ p ∈ n.primeFactors, (1 + w p)) =
        ∑ s ∈ P.powerset, if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, w p else 0 := by
    rw [hfactor n hn, Finset.prod_filter]
    have hterm (p : ℕ) : (if p ∣ n then 1 + w p else 1) =
        (if p ∣ n then w p else 0) + 1 := by split_ifs <;> simp [add_comm]
    simp_rw [hterm]
    rw [Finset.prod_add_one]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.prod_ite_zero]
    simp only [prime_subset_dvd s
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hs hp)).2)
      (Finset.mem_filter.mp hn).2]
  have hcount (s : Finset ℕ) :
      (∑ n ∈ S, if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, w p else 0) =
        ((N / ∏ p ∈ s, p : ℕ) : ℝ) * ∏ p ∈ s, w p := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter,
      Nat.card_multiples']
  change (∑ n ∈ S, ∏ p ∈ n.primeFactors, (1 + w p)) ≤ _
  calc
    _ = ∑ s ∈ P.powerset, ((N / ∏ p ∈ s, p : ℕ) : ℝ) * ∏ p ∈ s, w p := by
      rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => hcount s
    _ ≤ ∑ s ∈ P.powerset, (N : ℝ) * ∏ p ∈ s, (6 / (p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun s _ => ?_
      calc
        _ ≤ ((N : ℝ) / (∏ p ∈ s, p : ℕ)) * ∏ p ∈ s, w p :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (Finset.prod_nonneg fun p _ => by
            dsimp [w]
            positivity)
        _ = _ := by
          rw [Nat.cast_prod, div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
          refine congrArg ((N : ℝ) * ·) (Finset.prod_congr rfl fun p _ => ?_)
          simp [w, div_div, pow_two]
    _ = (N : ℝ) * ∏ p ∈ P, (6 / (p : ℝ) ^ 2 + 1) := by
      rw [Finset.prod_add_one, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      calc
        _ ≤ ∏ p ∈ P, Real.exp (6 / (p : ℝ) ^ 2) :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun _ _ => Real.add_one_le_exp _)
        _ = Real.exp (∑ p ∈ P, 6 / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have hsum : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
            Real.summable_one_div_nat_pow.mpr (by decide)
          have hsum' : Summable (fun p : ℕ => 6 / (p : ℝ) ^ 2) := by
            simpa [div_eq_mul_inv, mul_assoc] using hsum.mul_left (6 : ℝ)
          exact hsum'.sum_le_tsum P (fun _ _ => by positivity)

private lemma quadratic_density_bound {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    f c ≤ Real.exp (∑' p : ℕ, 6 / (p : ℝ) ^ 2) * c ^ 2 := by
  classical
  let K := Real.exp (∑' p : ℕ, 6 / (p : ℝ) ^ 2)
  let A : Set ℕ := {n | (n.totient : ℝ) < c * n}
  have hlim : A.HasDensity (f c) := hf c hc
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  let B := (Finset.range (N + 1)).filter (fun n => n ∈ A)
  let S := (Finset.range (N + 1)).filter (fun n => n ≠ 0)
  let W (n : ℕ) := ∏ p ∈ n.primeFactors, (1 + 6 / (p : ℝ))
  have hsub : B ⊆ S := by
    intro n hn
    have ⟨hb, hA⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hb, ?_⟩
    rintro rfl
    simp [A] at hA
  have hW (n : ℕ) : 0 ≤ W n := Finset.prod_nonneg fun p _ => by positivity
  have hterm (n : ℕ) (hn : n ∈ B) : 1 ≤ c ^ 2 * W n := by
    have hn0 : n ≠ 0 := (Finset.mem_filter.mp (hsub hn)).2
    have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hratio : (n.totient : ℝ) / n < c := (div_lt_iff₀ hnp).mpr
      (Finset.mem_filter.mp hn).2
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (n.totient : ℝ) / n) hratio.le 2
    rw [mul_comm]
    exact (phi_weight_bound hn0).trans (mul_le_mul_of_nonneg_left hsq (hW n))
  have hcount : (B.card : ℝ) ≤ (K * c ^ 2) * (N + 1 : ℕ) := calc
    _ = ∑ _n ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ B, c ^ 2 * W n := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ S, c ^ 2 * W n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => mul_nonneg (sq_nonneg c) (hW n)
    _ ≤ c ^ 2 * ((N : ℝ) * K) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (finite_prime_average N) (sq_nonneg c)
    _ = (K * c ^ 2) * (N : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ N) (by dsimp [K]; positivity)
  have hB : A ∩ Iio (N + 1) = (B : Set ℕ) := by
    ext n
    simp [B, and_comm]
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  simpa only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hB, Set.ncard_coe_finset,
    Nat.ncard_Iio] using (div_le_iff₀ hpos).mpr hcount

private lemma derivative_at_zero_nonpos {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {y : ℝ} (hd : HasDerivWithinAt f y (Icc 0 1) 0) : y ≤ 0 := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hf0 : f 0 = 0 :=
    le_antisymm (by simpa using quadratic_density_bound hf hz) (hf 0 hz).nonneg
  let K := Real.exp (∑' p : ℕ, 6 / (p : ℝ) ^ 2)
  have hs : Tendsto (slope f 0) (𝓝[Ioo 0 1] 0) (𝓝 y) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 (by
      intro z hz
      exact ⟨Ioo_subset_Icc_self hz, by simpa using hz.1.ne'⟩))
  have ht : Tendsto (fun z : ℝ => K * z) (𝓝[Ioo 0 1] 0) (𝓝 0) := by
    have hid :
        Tendsto id (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := K)).mul hid
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact nhdsGT_neBot _
  refine le_of_tendsto_of_tendsto hs ht ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [slope_def_field, hf0, sub_zero, sub_zero, div_le_iff₀ hz.1]
  simpa [K, pow_two, mul_assoc] using quadratic_density_bound hf (Ioo_subset_Icc_self hz)

private lemma avoidance_count (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {N : ℕ} (hN : (∏ p ∈ P, p) ∣ N) :
    (((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ ∀ p ∈ P, ¬p ∣ n)).card : ℝ) =
      (N : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  classical
  let S := (Finset.range (N + 1)).filter (fun n => n ≠ 0)
  have hexpand (n : ℕ) (hn : n ∈ S) :
      (if ∀ p ∈ P, ¬p ∣ n then (1 : ℝ) else 0) =
        ∑ s ∈ P.powerset, (-1 : ℝ) ^ s.card * (if (∏ p ∈ s, p) ∣ n then 1 else 0) := by
    have hterm (p : ℕ) : (if ¬p ∣ n then (1 : ℝ) else 0) =
        1 - (if p ∣ n then 1 else 0) := by by_cases hp : p ∣ n <;> simp [hp]
    have heq : (if ∀ p ∈ P, ¬p ∣ n then (1 : ℝ) else 0) =
        ∏ p ∈ P, (if ¬p ∣ n then (1 : ℝ) else 0) := by
      symm
      simpa only [Finset.prod_const_one] using
        (Finset.prod_ite_zero (s := P) (p := fun p => ¬p ∣ n) (f := fun _ => (1 : ℝ)))
    rw [heq]
    simp only [hterm, Finset.prod_sub, Finset.prod_const_one, mul_one]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    simp only [prime_subset_dvd s (fun p hp => hP p (Finset.mem_powerset.mp hs hp))
      (Finset.mem_filter.mp hn).2]
  have hcount (s : Finset ℕ) (hs : s ∈ P.powerset) :
      (∑ n ∈ S, (-1 : ℝ) ^ s.card * (if (∏ p ∈ s, p) ∣ n then 1 else 0)) =
        (N : ℝ) * ((-1 : ℝ) ^ s.card * ∏ p ∈ s, (p : ℝ)⁻¹) := by
    have hd : (∏ p ∈ s, p) ∣ N :=
      (Finset.prod_dvd_prod_of_subset s P id (Finset.mem_powerset.mp hs)).trans hN
    rw [← Finset.mul_sum, Finset.sum_boole, Finset.filter_filter, Nat.card_multiples',
      Nat.cast_div_charZero hd, Nat.cast_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    ring
  rw [← Finset.filter_filter, ← Finset.sum_boole]
  change (∑ n ∈ S, _) = _
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  simp only [Finset.prod_sub, Finset.prod_const_one, mul_one, Finset.mul_sum]
  exact Finset.sum_congr rfl hcount

private lemma totient_gap_le {n : ℕ} (hn : n ≠ 0) :
    1 - (n.totient : ℝ) / n ≤ ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [phi_product, mul_div_cancel_left₀ _ hn']
  suffices ∀ s : Finset ℕ, 1 - ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∑ p ∈ s, (p : ℝ)⁻¹ by
    exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hle (q : ℕ) : (q : ℝ)⁻¹ ≤ 1 := by
      by_cases hq : q = 0
      · simp [hq]
      · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq
        simpa [one_div] using (one_div_le_one_div_of_le (by norm_num) hq')
    have hprod : (∏ q ∈ s, (1 - (q : ℝ)⁻¹)) ≤ 1 :=
      Finset.prod_le_one (fun q _ => sub_nonneg.mpr (hle q)) (fun q _ => sub_le_self _ (by positivity))
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (p : ℝ)⁻¹ by positivity)
    nlinarith only [ih, h]

private lemma reciprocal_square_tail {m N : ℕ} (hm : m ≤ N) (hm0 : m ≠ 0) :
    (∑ p ∈ Finset.Ico (m + 1) (N + 1), (p : ℝ)⁻¹ ^ 2) ≤ (m : ℝ)⁻¹ := by
  let u (p : ℕ) := -((p - 1 : ℕ) : ℝ)⁻¹
  calc
    _ ≤ ∑ p ∈ Finset.Ico (m + 1) (N + 1), (u (p + 1) - u p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h1 : 0 < p - 1 := by have := (Finset.mem_Ico.mp hp).1; omega
      have h1' : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast h1
      have h2 : (0 : ℝ) < p := by have := (Finset.mem_Ico.mp hp).1; exact_mod_cast (by omega : 0 < p)
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      simp only [u, Nat.add_sub_cancel, hcast]
      rw [inv_pow, ← one_div]
      apply (div_le_iff₀ (sq_pos_of_pos h2)).mpr
      have hpos : 0 < (p : ℝ) - 1 := by linarith
      field_simp [hpos.ne', h2.ne']
      nlinarith
    _ = (m : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      rw [Finset.sum_Ico_sub (f := u) (Nat.succ_le_succ hm)]
      simp [u, sub_eq_add_neg, add_comm]
    _ ≤ _ := sub_le_self _ (by positivity)

private lemma finite_large_divisor_average {m N : ℕ} (hm : m ≤ N) (hm0 : m ≠ 0) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n ≠ 0),
      ∑ p ∈ Finset.Ico (m + 1) (N + 1), if p ∣ n then (p : ℝ)⁻¹ else 0)
      ≤ (N : ℝ) * (m : ℝ)⁻¹ := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ Finset.Ico (m + 1) (N + 1), ((N / p : ℕ) : ℝ) * (p : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter,
        Nat.card_multiples']
    _ ≤ ∑ p ∈ Finset.Ico (m + 1) (N + 1), (N : ℝ) * (p : ℝ)⁻¹ ^ 2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      calc
        _ ≤ ((N : ℝ) / p) * (p : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_tail hm hm0) (by positivity)

private lemma mem_smallPrimes {m p : ℕ} : p ∈ ((Finset.range (m + 1)).filter Nat.Prime) ↔ p ≤ m ∧ p.Prime := by
  simp

private lemma one_sub_inv_nonneg (p : ℕ) : 0 ≤ 1 - (p : ℝ)⁻¹ := by
  by_cases hp : p = 0
  · simp [hp]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp'
  simpa [one_div, sub_nonneg] using h

private lemma wheel_step (k : ℕ) :
    (6 * (k : ℝ) + 1) / (6 * k + 7) ≤
      ((1 - (6 * k + 5 : ℝ)⁻¹) * (1 - (6 * k + 7 : ℝ)⁻¹)) ^ 3 := by
  let a := 6 * (k : ℝ)
  have ha : 0 ≤ a := by positivity
  have hcube (t : ℝ) (ht : 1 ≤ t) : 1 - 3 * t⁻¹ ≤ (1 - t⁻¹) ^ 3 := by
    have htinv : t⁻¹ ≤ 1 := by
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) ht
    have hp : 0 ≤ t⁻¹ ^ 2 * (3 - t⁻¹) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [hp]
  have h1 : (a + 1) / (a + 4) ≤ (1 - (a + 5)⁻¹) ^ 3 := by
    calc
      _ = 1 - 3 * (a + 4)⁻¹ := by field_simp; ring
      _ ≤ 1 - 3 * (a + 5)⁻¹ := by
        have h : (a + 5)⁻¹ ≤ (a + 4)⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le (by linarith : 0 < a + 4)
            (by linarith : a + 4 ≤ a + 5)
        linarith
      _ ≤ _ := hcube _ (by linarith)
  have h2 : (a + 4) / (a + 7) ≤ (1 - (a + 7)⁻¹) ^ 3 := by
    calc
      _ = 1 - 3 * (a + 7)⁻¹ := by field_simp; ring
      _ ≤ _ := hcube _ (by linarith)
  change (a + 1) / (a + 7) ≤ _
  rw [mul_pow]
  calc
    _ = ((a + 1) / (a + 4)) * ((a + 4) / (a + 7)) := by field_simp
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

private lemma wheel_product_bound (k : ℕ) :
    1 / (27 * (6 * (k : ℝ) + 1)) ≤
      (∏ p ∈ ((Finset.range ((6 * k + 3) + 1)).filter Nat.Prime), (1 - (p : ℝ)⁻¹)) ^ 3 := by
  induction k with
  | zero =>
    have h : ((Finset.range (3 + 1)).filter Nat.Prime) = {2, 3} := by decide
    norm_num [h, Finset.prod_insert, Finset.prod_singleton]
  | succ k ih =>
    let g (p : ℕ) : ℝ := 1 - (p : ℝ)⁻¹
    let P := ((Finset.range ((6*k+3) + 1)).filter Nat.Prime)
    let P' := ((Finset.range ((6*(k+1)+3) + 1)).filter Nat.Prime)
    have hsub : P ⊆ P' := by
      intro p hp
      have := mem_smallPrimes.mp hp
      exact mem_smallPrimes.mpr ⟨by omega, this.2⟩
    have hcand : P' \ P ⊆ ({6*k+5, 6*k+7} : Finset ℕ) := by
      intro p hp
      obtain ⟨hp', hp⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hhi, hprime⟩ := mem_smallPrimes.mp hp'
      have hlo : 6*k+3 < p := by
        by_contra! h
        exact hp (mem_smallPrimes.mpr ⟨h, hprime⟩)
      have hodd : p % 2 = 1 := by
        rcases hprime.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have hnot3 : ¬3 ∣ p := by
        intro h
        rcases hprime.eq_one_or_self_of_dvd 3 h with hfalse | heq <;> omega
      have hmod : p % 3 ≠ 0 := fun h => hnot3 (Nat.dvd_iff_mod_eq_zero.mpr h)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hg (p : ℕ) : 0 ≤ g p := one_sub_inv_nonneg p
    have hprod : ∏ p ∈ ({6*k+5, 6*k+7} : Finset ℕ), g p ≤ ∏ p ∈ P' \ P, g p :=
      Finset.prod_le_prod_of_subset_of_le_one hcand (fun p _ => hg p)
        (fun p _ _ => sub_le_self _ (by positivity))
    have heq : ∏ p ∈ ({6*k+5, 6*k+7} : Finset ℕ), g p = g (6*k+5) * g (6*k+7) := by
      rw [Finset.prod_insert (by simp), Finset.prod_singleton]
    rw [heq] at hprod
    have hpow : (6 * (k : ℝ) + 1) / (6 * k + 7) ≤
        (∏ p ∈ P' \ P, g p) ^ 3 := by
      apply le_trans (wheel_step k)
      have hpow' := pow_le_pow_left₀ (mul_nonneg (hg (6*k+5)) (hg (6*k+7))) hprod 3
      simpa [g, Nat.cast_add, Nat.cast_mul] using hpow'
    change 1 / (27 * (6 * ((k + 1 : ℕ) : ℝ) + 1)) ≤ (∏ p ∈ P', g p) ^ 3
    rw [← Finset.prod_sdiff hsub, mul_pow]
    have hpos : 0 ≤ (∏ p ∈ P' \ P, g p) ^ 3 := pow_nonneg (Finset.prod_nonneg fun p _ => hg p) _
    calc
      _ = ((6 * (k : ℝ) + 1) / (6 * k + 7)) * (1 / (27 * (6 * k + 1))) := by
        push_cast
        have ht : 0 < 6 * (k : ℝ) + 1 := by positivity
        have ht' : 0 < 6 * (k : ℝ) + 7 := by positivity
        field_simp
        ring
      _ ≤ _ := mul_le_mul hpow ih (by positivity) hpos

private lemma partialDensity_count (A : Set ℕ) [DecidablePred (· ∈ A)] (b : ℕ) :
    A.partialDensity Set.univ b =
      (((Finset.range b).filter (fun n => n ∈ A)).card : ℝ) / b := by
  classical
  have hs : A ∩ Set.Iio b = ((Finset.range b).filter (fun n => n ∈ A) : Set ℕ) := by
    ext n
    simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hs,
    Set.ncard_coe_finset, Nat.ncard_Iio]

private lemma density_at_one {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) : f 1 = 1 := by
  classical
  let A : Set ℕ := {n | (n.totient : ℝ) < 1 * n}
  have hfin : Aᶜ.Finite := by
    refine (Set.finite_Iio 2).subset ?_
    intro n hn
    by_contra! h
    apply hn
    have hlt := Nat.totient_lt n (by simpa using h : 1 < n)
    simpa [A] using (show (n.totient : ℝ) < n by exact_mod_cast hlt)
  have ha : A.HasDensity (f 1) := hf 1 ⟨zero_le_one, le_rfl⟩
  have hb : Aᶜ.HasDensity 0 := Nat.hasDensity_zero_of_finite hfin
  unfold Set.HasDensity at ha hb
  refine tendsto_nhds_unique ha (Tendsto.congr' ?_ (by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hb))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with b hb'
  rw [partialDensity_count, partialDensity_count]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range b) (p := fun n => n ∈ A)
  rw [Finset.card_range] at h
  have hpos : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  simp only [Set.mem_compl_iff]
  apply (eq_div_iff hpos).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos]
  have h' : (((Finset.range b).filter (fun n => n ∈ A)).card : ℝ) +
      (((Finset.range b).filter (fun n => n ∉ A)).card : ℝ) = b := by exact_mod_cast h
  linarith

private lemma density_near_one {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {m : ℕ} (hm : m ≠ 0) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    (∏ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), (1 - (p : ℝ)⁻¹)) - (m : ℝ)⁻¹ / h ≤ 1 - f (1 - h) := by
  classical
  let P := ((Finset.range (m + 1)).filter Nat.Prime)
  let Q := ∏ p ∈ P, p
  let D := ∏ p ∈ P, (1 - (p : ℝ)⁻¹)
  let E := (m : ℝ)⁻¹ / h
  let A : Set ℕ := {n | (n.totient : ℝ) < (1 - h) * n}
  have hQ : 0 < Q := Finset.prod_pos fun p hp => (mem_smallPrimes.mp hp).2.pos
  have hseq : Tendsto (fun k : ℕ => k * Q + 1) atTop atTop := by
    refine tendsto_atTop_mono' _ (.of_forall fun k => ?_) tendsto_id
    exact (Nat.le_mul_of_pos_right k hQ).trans (Nat.le_succ _)
  have hlim : A.HasDensity (f (1 - h)) := hf _ ⟨by linarith, by linarith⟩
  have hlim' : Tendsto (fun k : ℕ => A.partialDensity Set.univ (k * Q + 1))
      atTop (𝓝 (f (1 - h))) := hlim.comp hseq
  have hlim'' : Tendsto (fun k : ℕ => 1 - (D - E) + (D - E) / (k * Q + 1 : ℕ))
      atTop (𝓝 (1 - (D - E))) := by
    simpa using (tendsto_const_nhds (x := 1 - (D - E))).add
      ((tendsto_const_div_atTop_nhds_zero_nat (D - E)).comp hseq)
  suffices f (1 - h) ≤ 1 - (D - E) by
    change D - E ≤ 1 - f (1 - h)
    linarith
  refine le_of_tendsto_of_tendsto hlim' hlim'' ?_
  filter_upwards [hseq.eventually (eventually_ge_atTop (m + 1))] with k hk
  let N := k * Q
  have hmN : m ≤ N := Nat.le_of_succ_le_succ hk
  let R := Finset.range (N + 1)
  let B := R.filter (fun n => n ∈ A)
  let U := R.filter (fun n => n ≠ 0 ∧ ∀ p ∈ P, ¬p ∣ n)
  let S := R.filter (fun n => n ≠ 0)
  let W (n : ℕ) := ∑ p ∈ Finset.Ico (m + 1) (N + 1), if p ∣ n then (p : ℝ)⁻¹ else 0
  have hterm (n : ℕ) (hn : n ∈ B ∩ U) : h ≤ W n := by
    obtain ⟨hnB, hnU⟩ := Finset.mem_inter.mp hn
    obtain ⟨hnN, hn0, hnP⟩ := Finset.mem_filter.mp hnU
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnA : (n.totient : ℝ) / n < 1 - h :=
      (div_lt_iff₀ hnpos).mpr (Finset.mem_filter.mp hnB).2
    have hsub : n.primeFactors ⊆ Finset.Ico (m + 1) (N + 1) := by
      intro p hp
      obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      have hgt : m < p := lt_of_not_ge fun h => hnP p (mem_smallPrimes.mpr ⟨h, hpp⟩) hpd
      exact Finset.mem_Ico.mpr ⟨hgt, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd).trans_lt
        (Finset.mem_range.mp hnN)⟩
    calc
      _ ≤ 1 - (n.totient : ℝ) / n := by linarith
      _ ≤ ∑ p ∈ n.primeFactors, (p : ℝ)⁻¹ := totient_gap_le hn0
      _ = ∑ p ∈ n.primeFactors, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
        exact Finset.sum_congr rfl fun p hp => (if_pos (Nat.mem_primeFactors.mp hp).2.1).symm
      _ ≤ W n := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by split_ifs <;> positivity
  have hbad : ((B ∩ U).card : ℝ) ≤ (N : ℝ) * E := by
    rw [show (N : ℝ) * E = ((N : ℝ) * (m : ℝ)⁻¹) / h by simp [E, mul_div_assoc]]
    apply (le_div_iff₀ hh).mpr
    calc
      _ = ∑ _n ∈ B ∩ U, h := by simp
      _ ≤ ∑ n ∈ B ∩ U, W n := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ S, W n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).1,
            (Finset.mem_filter.mp (Finset.mem_inter.mp hn).2).2.1⟩
        · intro n _ _
          exact Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
      _ ≤ _ := finite_large_divisor_average hmN hm
  have hU : (U.card : ℝ) = (N : ℝ) * D :=
    avoidance_count P (fun p hp => (mem_smallPrimes.mp hp).2) (dvd_mul_left Q k)
  have hBU : (B ∪ U).card ≤ N + 1 := by
    simpa [R] using Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ R) (Finset.filter_subset _ R) :
        B ∪ U ⊆ R)
  have hcount : (B.card : ℝ) + (N : ℝ) * D ≤ (N + 1 : ℕ) + (N : ℝ) * E := calc
    _ = (B.card : ℝ) + U.card := by rw [hU]
    _ = ((B ∪ U).card : ℝ) + (B ∩ U).card := by
      exact_mod_cast (Finset.card_union_add_card_inter B U).symm
    _ ≤ _ := add_le_add (by exact_mod_cast hBU) hbad
  rw [partialDensity_count]
  change (B.card : ℝ) / (N + 1 : ℕ) ≤ 1 - (D - E) + (D - E) / (N + 1 : ℕ)
  have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  apply (div_le_iff₀ hpos).mpr
  rw [add_mul, div_mul_cancel₀ _ hpos.ne']
  push_cast at hcount ⊢
  nlinarith only [hcount]

private lemma endpoint_growth_unbounded {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ h : ℝ, 0 < h → h ≤ 1 → h < δ → 1 - f (1 - h) ≤ C * h) : False := by
  let M : ℝ := max 1 (C + 1)
  obtain ⟨j, hj⟩ := exists_nat_gt (max 1 (max δ⁻¹ (189 * M ^ 3)))
  have hj1 : (1 : ℝ) < j := (le_max_left _ _).trans_lt hj
  have hjδ : δ⁻¹ < j := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hj
  have hjM : 189 * M ^ 3 < j := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hj
  let h : ℝ := ((j : ℝ) + 1)⁻¹
  have hjp : 0 < (j : ℝ) + 1 := by linarith
  have hp : 0 < h := inv_pos.mpr hjp
  have hh1 : h ≤ 1 := by
    simpa [h, one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (by linarith : (1 : ℝ) ≤ (j : ℝ) + 1)
  have hhδ : h < δ := by
    have hδi : 0 < δ⁻¹ := inv_pos.mpr hδ
    have hi : ((j : ℝ) + 1)⁻¹ < (δ⁻¹)⁻¹ :=
      (inv_lt_inv₀ hjp hδi).mpr (by linarith)
    simpa [h] using hi
  have hgap := hbound h hp hh1 hhδ
  let m : ℕ := 6 * (j * j) + 3
  have hm : m ≠ 0 := by dsimp [m]; omega
  have htail := density_near_one hf hm hp hh1
  have hmsq : ((j : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    nlinarith only [sq_nonneg ((j : ℝ) - 1), sq_nonneg (j : ℝ)]
  have he : (m : ℝ)⁻¹ / h ≤ h := by
    apply (div_le_iff₀ hp).mpr
    rw [← pow_two, show h = ((j : ℝ) + 1)⁻¹ by rfl, inv_pow]
    exact inv_anti₀ (by positivity) hmsq
  let D := ∏ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), (1 - (p : ℝ)⁻¹)
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun p _ => one_sub_inv_nonneg p
  have hD : D ≤ M * h := by
    have hmul := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C + 1)) hp.le
    change D - (m : ℝ)⁻¹ / h ≤ _ at htail
    linarith only [htail, hgap, he, hmul]
  have hpow : 1 / (27 * (6 * ((j * j : ℕ) : ℝ) + 1)) ≤ (M * h) ^ 3 :=
    (wheel_product_bound (j * j)).trans (pow_le_pow_left₀ hD0 hD 3)
  have hden : 27 * (6 * ((j * j : ℕ) : ℝ) + 1) ≤ 189 * ((j : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith only [hj1, sq_nonneg (j : ℝ)]
  have hlow : 1 / (189 * ((j : ℝ) + 1) ^ 2) ≤ (M * h) ^ 3 :=
    (one_div_le_one_div_of_le (by positivity) hden).trans hpow
  rw [show h = ((j : ℝ) + 1)⁻¹ by rfl, mul_pow, inv_pow, ← div_eq_mul_inv] at hlow
  have hden' : 0 < 189 * ((j : ℝ) + 1) ^ 2 := by positivity
  have hcross := (div_le_div_iff₀ hden' (pow_pos hjp 3)).mp hlow
  have hjlt : 189 * M ^ 3 < (j : ℝ) + 1 := by linarith
  have hcontra := mul_lt_mul_of_pos_right hjlt (pow_pos hjp 2)
  nlinarith only [hcross, hcontra]

private lemma no_derivative_at_one {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {y : ℝ} (hd : HasDerivWithinAt f y (Icc 0 1) 1) : False := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp hd
  obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht 1 zero_lt_one
  apply endpoint_growth_unbounded hf (C := y + 1) hδ
  intro h hp hh1 hhδ
  have hmem : 1 - h ∈ Icc (0 : ℝ) 1 \ {1} := by
    exact ⟨⟨by linarith, by linarith⟩, by
      simp
      linarith⟩
  have hdist : dist (1 - h) 1 < δ := by
    rw [Real.dist_eq, show 1 - h - 1 = -h by ring, abs_neg, abs_of_pos hp]
    exact hhδ
  have hsl := hlim hmem hdist
  rw [Real.dist_eq, slope_def_field, show 1 - h - 1 = -h by ring, div_neg, ← neg_div,
    neg_sub] at hsl
  apply (div_le_iff₀ hp).mp
  have htop := (abs_lt.mp hsl).2
  rw [density_at_one hf] at htop
  linarith


private lemma density_difference {A B : Set ℕ} {a b : ℝ} (hs : A ⊆ B)
    (ha : A.HasDensity a) (hb : B.HasDensity b) : (B \ A).HasDensity (b - a) := by
  classical
  unfold Set.HasDensity at ha hb ⊢
  refine (hb.sub ha).congr fun N => ?_
  simp only [partialDensity_count]
  have hsub : (Finset.range N).filter (fun n => n ∈ A) ⊆
      (Finset.range N).filter (fun n => n ∈ B) := by
    intro n hn
    obtain ⟨hN, hA⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hN, hs hA⟩
  have heq : (Finset.range N).filter (fun n => n ∈ B \ A) =
      ((Finset.range N).filter (fun n => n ∈ B)) \
        ((Finset.range N).filter (fun n => n ∈ A)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_sdiff, Set.mem_sdiff]
    tauto
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), sub_div]

private lemma phi_ratio_mul_upper {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ((d*n).totient : ℝ) / (d*n : ℕ) ≤ (d.totient : ℝ) / d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdn' : ((d*n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hd hn).ne'
  simp only [phi_product, mul_div_cancel_left₀ _ hd', mul_div_cancel_left₀ _ hdn']
  refine Finset.prod_le_prod_of_subset_of_le_one ?_ (fun p _ => one_sub_inv_nonneg p)
    (fun p _ _ => sub_le_self _ (by positivity))
  intro p hp
  obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (dvd_mul_right d n), (Nat.mul_pos hd hn).ne'⟩

private lemma scaled_tail_le_increment {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {d : ℕ} (hd : 0 < d) {r h : ℝ} (hr : r = (d.totient : ℝ) / d)
    (hh : 0 < h) (hh1 : h ≤ 1) (hupper : r + h ≤ 1) :
    (1 - f (1 - h)) / d ≤ f (r + h) - f (r * (1 - h)) := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by linarith
  have hl0 : 0 ≤ r * (1 - h) := mul_nonneg hr0 (by linarith)
  have hlr : r * (1 - h) ≤ r := by nlinarith only [mul_nonneg hr0 hh.le]
  let A (t : ℝ) : Set ℕ := {n | (n.totient : ℝ) < t * n}
  have hmono {a b : ℝ} (hab : a ≤ b) : A a ⊆ A b :=
    fun n hn => lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n))
  let S := A 1 \ A (1 - h)
  let T := A (r + h) \ A (r * (1 - h))
  have hS : S.HasDensity (1 - f (1 - h)) := by
    have hs : S.HasDensity (f 1 - f (1 - h)) := density_difference
      (hmono (show 1 - h ≤ 1 by linarith)) (hf (1 - h) ⟨by linarith, by linarith⟩)
      (hf 1 ⟨zero_le_one, le_rfl⟩)
    simpa only [density_at_one hf] using hs
  have hT : T.HasDensity (f (r + h) - f (r * (1 - h))) :=
    density_difference (hmono (by linarith)) (hf _ ⟨hl0, hlr.trans hr1⟩)
      (hf _ ⟨by linarith, hupper⟩)
  have hmaps : ∀ n ∈ S, d*n ∈ T := by
    intro n hn
    have hn0 : 0 < n := by
      by_contra! hn0
      have : n = 0 := by omega
      subst n
      have hb := hn.1
      simp [A] at hb
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hdn' : (0 : ℝ) < ((d*n : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hn0
    refine ⟨?_, ?_⟩
    · apply (div_lt_iff₀ hdn').mp
      exact (phi_ratio_mul_upper hd hn0).trans_lt (by rw [← hr]; linarith)
    · intro hbad
      have ht : 1 - h ≤ (n.totient : ℝ) / n :=
        (le_div_iff₀ hn').mpr (le_of_not_gt hn.2)
      have hl : r * (1 - h) ≤ ((d*n).totient : ℝ) / (d*n : ℕ) := calc
        _ ≤ r * ((n.totient : ℝ) / n) := mul_le_mul_of_nonneg_left ht hr0
        _ = ((d.totient * n.totient : ℕ) : ℝ) / (d*n : ℕ) := by
          rw [hr, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]
        _ ≤ _ := div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.totient_super_multiplicative d n) hdn'.le
      exact (not_lt_of_ge hl) ((div_lt_iff₀ hdn').mpr hbad)
  have hseq : Tendsto (fun N : ℕ => d * N) atTop atTop := by
    refine tendsto_atTop_mono' _ (.of_forall fun N => ?_) tendsto_id
    simpa [mul_comm] using Nat.le_mul_of_pos_right N hd
  unfold Set.HasDensity at hS hT
  refine le_of_tendsto_of_tendsto' (hS.div_const (d : ℝ)) (hT.comp hseq) fun N => ?_
  change S.partialDensity univ N / (d : ℝ) ≤ T.partialDensity univ (d*N)
  rw [partialDensity_count, partialDensity_count, div_div, Nat.cast_mul, mul_comm (N : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine Finset.card_le_card_of_injOn (fun n => d*n) ?_ ?_
  · intro n hn
    obtain ⟨hnN, hnS⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hnN) hd), hmaps n hnS⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab

private lemma derivative_increment_bound {f : ℝ → ℝ} {r y : ℝ}
    (hd : HasDerivWithinAt f y (Icc 0 1) r) :
    ∃ δ > 0, ∀ z ∈ Icc (0 : ℝ) 1, |z-r| < δ → |f z - f r| ≤ (|y| + 1) * |z-r| := by
  obtain ⟨δ, hδ, hlim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivWithinAt_iff_tendsto_slope.mp hd) 1 zero_lt_one
  refine ⟨δ, hδ, fun z hz hdist => ?_⟩
  by_cases heq : z = r
  · subst z
    simp
  have hmem : z ∈ Icc (0 : ℝ) 1 \ {r} := ⟨hz, by simpa using heq⟩
  have hs := hlim hmem (by simpa [Real.dist_eq] using hdist)
  rw [Real.dist_eq] at hs
  have hab : |slope f r z| ≤ |y| + 1 := by
    calc
      _ = |(slope f r z - y) + y| := by rw [sub_add_cancel]
      _ ≤ |slope f r z - y| + |y| := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [slope_def_field, abs_div] at hab
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr heq))).mp hab

private lemma no_derivative_at_finite_ratio {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {d : ℕ} (hd : 0 < d) {r y : ℝ} (hr : r = (d.totient : ℝ) / d) (hr1 : r < 1)
    (hder : HasDerivWithinAt f y (Icc 0 1) r) : False := by
  obtain ⟨δ, hδ, hinc⟩ := derivative_increment_bound hder
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  let C := |y| + 1
  apply endpoint_growth_unbounded hf (C := (d : ℝ) * (2 * C))
    (δ := min δ (1 - r)) (lt_min hδ (by linarith))
  intro h hh hh1 hsmall
  have hhδ : h < δ := hsmall.trans_le (min_le_left _ _)
  have hright : r + h ≤ 1 := by
    have := hsmall.trans_le (min_le_right _ _)
    linarith
  have hleft : r * (1 - h) ≤ r := by nlinarith only [mul_nonneg hr0 hh.le]
  have hleftdist : |r * (1 - h) - r| = r*h := by
    rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
    ring
  have hrightdist : |r + h - r| = h := by
    rw [show r + h - r = h by ring, abs_of_pos hh]
  have hmul : r*h ≤ h := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr1.le) hh.le]
  have hincr := hinc (r+h) ⟨by linarith, hright⟩ (by rwa [hrightdist])
  have hincl := hinc (r*(1-h)) ⟨mul_nonneg hr0 (by linarith), hleft.trans hr1.le⟩
    (by rw [hleftdist]; exact hmul.trans_lt hhδ)
  rw [hleftdist] at hincl
  rw [hrightdist] at hincr
  have ht : f (r+h) - f (r*(1-h)) ≤ 2*C*h := by
    have h1 := (abs_le.mp hincr).2
    have h2 := (abs_le.mp hincl).1
    dsimp [C]
    nlinarith only [h1, h2, mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ |y| + 1)]
  have hgap := (scaled_tail_le_increment hf hd hr hh hh1 hright).trans ht
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hf' := (div_le_iff₀ hdp).mp hgap
  linarith only [hf']

private lemma derivative_band_error {f : ℝ → ℝ} {x y : ℝ}
    (hd : HasDerivWithinAt f y (Icc 0 1) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |u - x| < δ → |v - x| < δ →
      |f v - f u - y * (v - u)| ≤ ε * (|u - x| + |v - x|) := by
  obtain ⟨δ, hδ, hloc⟩ := Metric.mem_nhdsWithin_iff.mp (hd.isLittleO.def hε)
  have herror (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) (hzδ : |z - x| < δ) :
      |f z - f x - (z - x) * y| ≤ ε * |z - x| := by
    have hb : z ∈ Metric.ball x δ := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hzδ
    have h := hloc ⟨hb, hz⟩
    change ‖f z - f x - (z - x) • y‖ ≤ ε * ‖z - x‖ at h
    simpa only [Real.norm_eq_abs, smul_eq_mul] using h
  refine ⟨δ, hδ, fun u hu v hv huδ hvδ => ?_⟩
  calc
    _ = |(f v - f x - (v - x) * y) - (f u - f x - (u - x) * y)| := by
      congr 1
      ring
    _ ≤ |f v - f x - (v - x) * y| + |f u - f x - (u - x) * y| :=
      abs_sub _ _
    _ ≤ _ := by
      rw [mul_add, add_comm (ε * |u - x|)]
      exact add_le_add (herror v hv hvδ) (herror u hu huδ)

private lemma nearby_ratio_bound {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {x y : ℝ} (hd : HasDerivWithinAt f y (Icc 0 1) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℕ, 0 < d → ∀ r h : ℝ, r = (d.totient : ℝ) / d →
      0 < h → h ≤ 1 → r + h ≤ 1 → |r - x| + h < δ →
      (1 - f (1 - h)) / d ≤ y * ((1 + r) * h) + 2 * ε * (|r - x| + h) := by
  obtain ⟨δ, hδ, he⟩ := derivative_band_error hd hε
  refine ⟨δ, hδ, fun d hdpos r h hr hh hh1 hrh hnear => ?_⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by linarith
  have hrmul : 0 ≤ r * h := mul_nonneg hr0 hh.le
  have hsmall : r * h ≤ h := by nlinarith only [mul_nonneg (sub_nonneg.mpr hr1) hh.le]
  have hu : r * (1 - h) ∈ Icc (0 : ℝ) 1 := by
    exact ⟨mul_nonneg hr0 (by linarith), by nlinarith only [hr1, hrmul]⟩
  have hv : r + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hrh⟩
  have hud : |r * (1 - h) - x| ≤ |r - x| + h := by
    rw [show r * (1 - h) - x = (r - x) - r * h by ring]
    calc
      _ ≤ |r - x| + |r * h| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hrmul]; linarith
  have hvd : |r + h - x| ≤ |r - x| + h := by
    rw [show r + h - x = (r - x) + h by ring]
    simpa [abs_of_pos hh] using abs_add_le (r - x) h
  have ha := he _ hu _ hv (hud.trans_lt hnear) (hvd.trans_lt hnear)
  have hbound := le_trans (le_abs_self _) ha
  have hwidth : r + h - r * (1 - h) = (1 + r) * h := by ring
  rw [hwidth] at hbound
  have hgap := scaled_tail_le_increment hf hdpos hr hh hh1 hrh
  nlinarith only [hgap, hbound, mul_le_mul_of_nonneg_left hud hε.le,
    mul_le_mul_of_nonneg_left hvd hε.le]

-- Balance the mod-6 product bound and the large-divisor error at m of order j³.
private lemma tail_at_inverse_square {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {j : ℕ} (hj : 2 ≤ j) :
    1 / (8 * (j : ℝ)) ≤ 1 - f (1 - 4 / (j : ℝ) ^ 2) := by
  let J : ℝ := j
  let h : ℝ := 4 / J ^ 2
  let m : ℕ := 6 * j ^ 3 + 3
  let D := ∏ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), (1 - (p : ℝ)⁻¹)
  have hJ : (2 : ℝ) ≤ J := by dsimp [J]; exact_mod_cast hj
  have hJp : 0 < J := by linarith
  have hJsq : 4 ≤ J ^ 2 := by nlinarith only [hJ, sq_nonneg (J - 2)]
  have hJcube : 1 ≤ J ^ 3 := by
    calc
      1 ≤ 4 * J := by linarith
      _ ≤ J ^ 2 * J := mul_le_mul_of_nonneg_right hJsq hJp.le
      _ = J ^ 3 := by ring
  have hh : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hJsq)
  have hm : m ≠ 0 := by dsimp [m]; omega
  have htail := density_near_one hf hm hh hh1
  change D - (m : ℝ)⁻¹ / h ≤ _ at htail
  have hmreal : (m : ℝ) = 6 * J ^ 3 + 3 := by dsimp [m, J]; push_cast; rfl
  have hD : 1 / (6 * J) ≤ D := by
    have hb := wheel_product_bound (j ^ 3)
    change 1 / (27 * (6 * ((j ^ 3 : ℕ) : ℝ) + 1)) ≤ D ^ 3 at hb
    push_cast at hb
    change 1 / (27 * (6 * J ^ 3 + 1)) ≤ D ^ 3 at hb
    have hden : 27 * (6 * J ^ 3 + 1) ≤ (6 * J) ^ 3 := by
      nlinarith only [hJcube]
    have hc := (one_div_le_one_div_of_le (by positivity) hden).trans hb
    have hD0 : 0 ≤ D := Finset.prod_nonneg fun p _ => one_sub_inv_nonneg p
    have hpow : (1 / (6 * J)) ^ 3 ≤ D ^ 3 := by
      simpa only [div_pow, one_pow] using hc
    exact (pow_le_pow_iff_left₀ (by positivity) hD0 (by decide : 3 ≠ 0)).mp hpow
  have hE : (m : ℝ)⁻¹ / h ≤ 1 / (24 * J) := by
    rw [hmreal, show h = 4 / J ^ 2 by rfl, ← one_div, div_div_eq_mul_div, div_mul_eq_mul_div, div_div, one_mul]
    have hden : 0 < (6 * J ^ 3 + 3) * 4 := by positivity
    apply (div_le_div_iff₀ hden (by positivity : 0 < 24 * J)).mpr
    nlinarith only
  change 1 / (8 * J) ≤ 1 - f (1 - h)
  have hid : 1 / (6 * J) - 1 / (24 * J) = 1 / (8 * J) := by
    field_simp
    ring
  linarith only [htail, hD, hE, hid]

private lemma finite_ratio_separation {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx : x < 1) (hd : HasDerivWithinAt f y (Icc 0 1) x) :
    ∃ c > 0, ∀ d : ℕ, 0 < d → c / (d : ℝ) ^ 2 < |(d.totient : ℝ) / d - x| := by
  obtain ⟨δ, hδ, hlocal⟩ := nearby_ratio_bound hf hd zero_lt_one
  let C : ℝ := 2 * |y| + 4
  have hC : 0 < C := by positivity
  let a := min δ (1 - x)
  have ha : 0 < a := lt_min hδ (sub_pos.mpr hx)
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (max (32 * C) (8 / a)))
  have hK2 : (2 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hKC : 32 * C < K := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK
  have hKa : 8 / a < K := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK
  let c : ℝ := 4 / (K : ℝ) ^ 2
  refine ⟨c, by positivity, fun d hdpos => ?_⟩
  let r : ℝ := (d.totient : ℝ) / d
  let j : ℕ := K * d
  let J : ℝ := j
  let h : ℝ := 4 / J ^ 2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  have hdp : (0 : ℝ) < d := by positivity
  have hJ : J = (K : ℝ) * (d : ℝ) := by simp [J, j]
  have hKJ : (K : ℝ) ≤ J := by
    rw [hJ]
    exact le_mul_of_one_le_right (by positivity) hd1
  have hJ2 : (2 : ℝ) ≤ J := hK2.le.trans hKJ
  have hJp : 0 < J := by linarith
  have hj : 2 ≤ j := by dsimp [J] at hJ2; exact_mod_cast hJ2
  have hh : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < J ^ 2)).mpr
    nlinarith only [hJ2, sq_nonneg (J - 2)]
  have heqh : c / (d : ℝ) ^ 2 = h := by rw [show h = 4 / J ^ 2 by rfl, hJ, mul_pow]; simp [c, div_div]
  rw [heqh]
  by_contra! hdist
  have hha : 2 * h < a := by
    have hs : J ≤ J ^ 2 := by nlinarith only [hJ2, sq_nonneg (J - 1)]
    have h8 : 8 < a * J := by
      have := (div_lt_iff₀ ha).mp (hKa.trans_le hKJ)
      simpa [mul_comm] using this
    have h8' := h8.trans_le (mul_le_mul_of_nonneg_left hs ha.le)
    dsimp [h]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mpr (by norm_num; exact h8')
  have hrx := (abs_le.mp hdist).2
  have hrh : r + h ≤ 1 := by
    have := hha.trans_le (min_le_right _ _)
    linarith
  have hnear : |r - x| + h < δ := by
    have := hha.trans_le (min_le_left _ _)
    linarith
  have hupper := hlocal d hdpos r h rfl hh hh1 hrh hnear
  have hcoeff : y * ((1 + r) * h) ≤ (2 * |y|) * h := calc
    _ ≤ |y| * ((1 + r) * h) := by
      apply mul_le_mul_of_nonneg_right (le_abs_self _)
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      positivity
    _ ≤ _ := by
      have hr1 : r ≤ 1 := by linarith
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show 1 + r ≤ 2 by linarith)
        hh.le) (abs_nonneg y)
      linarith only [this]
  have htail := tail_at_inverse_square hf hj
  change 1 / (8 * J) ≤ 1 - f (1 - h) at htail
  have hchain : (1 / (8 * J)) / (d : ℝ) ≤ C * h := by
    have hmain := (div_le_div_of_nonneg_right htail hdp.le).trans hupper
    dsimp [C]
    linarith only [hmain, hcoeff, hdist]
  have hcross : J ^ 2 ≤ (C * 4) * (8 * J * (d : ℝ)) := by
    rw [div_div, show h = 4 / J ^ 2 by rfl, ← mul_div_assoc] at hchain
    have := (div_le_div_iff₀ (by positivity : 0 < 8 * J * (d : ℝ))
      (by positivity : 0 < J ^ 2)).mp hchain
    simpa using this
  have hstrict : 32 * C * (d : ℝ) < J := by
    rw [hJ]
    exact mul_lt_mul_of_pos_right hKC hdp
  nlinarith only [hcross, mul_pos (sub_pos.mpr hstrict) hJp]

private lemma prime_product_ratio (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∃ d : ℕ, 0 < d ∧ (d.totient : ℝ) / d = ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  let d := ∏ p ∈ P, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (hP p hp).pos
  have hfac : d.primeFactors = P := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hpd, _⟩
      obtain ⟨q, hq, hdvd⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpd
      rcases (Nat.dvd_prime (hP q hq)).mp hdvd with he | he
      · exact (hp.ne_one he).elim
      · rwa [he]
    · intro hp
      exact ⟨hP p hp, Finset.dvd_prod_of_mem id hp, hd.ne'⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  exact ⟨d, hd, by rw [phi_product, mul_div_cancel_left₀ _ hd', hfac]⟩

private lemma finite_ratio_between {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ (d.totient : ℝ) / d ∈ Ioo a b := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (b - a)⁻¹
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hmp : 0 < (m : ℝ) := (inv_pos.mpr hgap).trans hm
  have hm' : (m : ℝ)⁻¹ < b - a := by
    have hi := (inv_lt_inv₀ hmp (inv_pos.mpr hgap)).mpr hm
    simpa using hi
  let P (n : ℕ) := (Finset.range n).filter (fun p => p.Prime ∧ m < p)
  let g (n : ℕ) := ∏ p ∈ P n, (1 - (p : ℝ)⁻¹)
  let w (p : ℕ) : ℝ := if p.Prime then (p : ℝ)⁻¹ else 0
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; split_ifs <;> positivity
  have hunbounded (B : ℝ) : ∃ n, B < ∑ p ∈ P n, (p : ℝ)⁻¹ := by
    by_contra! hbound
    apply not_summable_one_div_on_primes
    have heq : Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) = w := by
      funext n
      simp [w, Set.indicator, one_div]
    rw [heq]
    apply summable_of_sum_range_le hw (c := B + ∑ p ∈ Finset.range (m + 1), w p)
    intro n
    let t := (Finset.range n).filter (fun p => m < p)
    let u := (Finset.range n).filter (fun p => p ≤ m)
    have hsum : (∑ p ∈ t, w p) = ∑ p ∈ P n, (p : ℝ)⁻¹ := by
      simp only [w, ← Finset.sum_filter, t, Finset.filter_filter, P, and_comm]
    have hu : u ⊆ Finset.range (m + 1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
    have hsplit : (∑ p ∈ t, w p) + ∑ p ∈ u, w p = ∑ p ∈ Finset.range n, w p := by
      simpa only [t, u, not_lt] using
        (Finset.sum_filter_add_sum_filter_not (s := Finset.range n) (p := fun p => m < p) w)
    rw [← hsplit, hsum]
    exact add_le_add (hbound n) (Finset.sum_le_sum_of_subset_of_nonneg hu fun i _ _ => hw i)
  have hexists : ∃ n, g n < b := by
    obtain ⟨n, hn⟩ := hunbounded (-Real.log b)
    refine ⟨n, lt_of_le_of_lt ?_ ((Real.exp_lt_exp.mpr (by linarith : -(∑ p ∈ P n, (p : ℝ)⁻¹) <
      Real.log b)).trans_le (le_of_eq (Real.exp_log (ha.trans hab))))⟩
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod (fun p _ => one_sub_inv_nonneg p)
      (fun p _ => Real.one_sub_le_exp_neg _)
  let n := Nat.find hexists
  have hn : g n < b := Nat.find_spec hexists
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, show g 0 = 1 by simp [g, P]] at hn
    exact (not_lt_of_ge hb) hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hprev : b ≤ g k := le_of_not_gt (Nat.find_min hexists (show k < n by omega))
  have hstep : g k - g n ≤ (m : ℝ)⁻¹ := by
    rw [hk]
    have hle : g k ≤ 1 := Finset.prod_le_one
      (fun p _ => one_sub_inv_nonneg p) (fun p _ => sub_le_self _ (by positivity))
    by_cases hp : k.Prime ∧ m < k
    · have hnext : g (k + 1) = (1 - (k : ℝ)⁻¹) * g k := by
        simp [g, P, Finset.range_add_one, Finset.filter_insert, hp,
          Finset.prod_insert]
      rw [hnext]
      calc
        _ = (k : ℝ)⁻¹ * g k := by ring
        _ ≤ (k : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact inv_anti₀ hmp (by exact_mod_cast hp.2.le)
    · have hnext : g (k + 1) = g k := by
        simp [g, P, Finset.range_add_one, Finset.filter_insert, hp]
      rw [hnext, sub_self]
      positivity
  obtain ⟨d, hd, hdg⟩ := prime_product_ratio (P n) fun p hp => (Finset.mem_filter.mp hp).2.1
  exact ⟨d, hd, by rw [hdg]; exact ⟨by linarith, hn⟩⟩

private lemma dense_nondifferentiability {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) :
    ∃ S : Set (Ioo (0 : ℝ) 1), Dense S ∧ IsGδ S ∧
      ∀ x ∈ S, ∀ y : ℝ, ¬ HasDerivWithinAt f y (Icc 0 1) (x : ℝ) := by
  let I := Ioo (0 : ℝ) 1
  let : BaireSpace I := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).baireSpace
  let r (d : ℕ) : ℝ := (d.totient : ℝ) / d
  let U (k : ℕ) : Set I :=
    ⋃ (d : ℕ) (_ : 0 < d), (fun x : I => (x : ℝ)) ⁻¹'
      Metric.ball (r d) ((1 / ((k : ℝ) + 1)) / (d : ℝ) ^ 2)
  have hopen (k : ℕ) : IsOpen (U k) :=
    isOpen_iUnion fun d => isOpen_iUnion fun _ => Metric.isOpen_ball.preimage continuous_subtype_val
  have hU (k : ℕ) : Dense (U k) := by
    rw [Metric.dense_iff]
    intro x ε hε
    let a := max 0 ((x : ℝ) - ε)
    let b := min 1 ((x : ℝ) + ε)
    have hax : a < (x : ℝ) := max_lt x.property.1 (by linarith)
    have hxb : (x : ℝ) < b := lt_min x.property.2 (by linarith)
    obtain ⟨d, hd, hda, hdb⟩ := finite_ratio_between
      (show 0 < (a + x) / 2 by
        have := le_max_left (0 : ℝ) ((x : ℝ) - ε)
        have := x.property.1
        linarith)
      (show (a + x) / 2 < b by linarith)
      (min_le_left _ _)
    have hra : a < r d := by change (a + (x : ℝ)) / 2 < r d at hda; linarith
    have hrb : r d < b := hdb
    let z : I := ⟨r d, (le_max_left _ _).trans_lt hra, hrb.trans_le (min_le_left _ _)⟩
    refine ⟨z, ?_, ?_⟩
    · change dist (r d) (x : ℝ) < ε
      rw [Real.dist_eq, abs_lt]
      exact ⟨by have := (le_max_right _ _).trans_lt hra; linarith,
        by have := hrb.trans_le (min_le_right _ _); linarith⟩
    · change z ∈ ⋃ (d : ℕ) (_ : 0 < d), (fun x : I => (x : ℝ)) ⁻¹'
        Metric.ball (r d) ((1 / ((k : ℝ) + 1)) / (d : ℝ) ^ 2)
      simp only [Set.mem_iUnion]
      refine ⟨d, hd, ?_⟩
      change dist (r d) (r d) < (1 / ((k : ℝ) + 1)) / (d : ℝ) ^ 2
      rw [dist_self]
      positivity
  refine ⟨⋂ k, U k, dense_iInter_of_isOpen_nat hopen hU, IsGδ.iInter (fun k => (hopen k).isGδ), ?_⟩
  intro x hx y hd
  obtain ⟨c, hc, hsep⟩ := finite_ratio_separation hf x.property.2 hd
  obtain ⟨k, hk⟩ := exists_nat_gt c⁻¹
  have hmem := Set.mem_iInter.mp hx k
  dsimp only [U] at hmem
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨d, hd', hz⟩ := hmem
  have hz' : dist (x : ℝ) (r d) < (1 / ((k : ℝ) + 1)) / (d : ℝ) ^ 2 := hz
  have hsmall : 1 / ((k : ℝ) + 1) ≤ c := by
    rw [one_div, ← inv_inv c]
    exact inv_anti₀ (inv_pos.mpr hc) (by linarith)
  rw [dist_comm, Real.dist_eq] at hz'
  exact (not_lt.mpr ((div_le_div_of_nonneg_right hsmall (by positivity)).trans
    (hsep d hd').le)) hz'

-- Count occurrences of a prime divisor among the integers up to m.
private lemma weighted_prime_reciprocals {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), Real.log (p : ℝ) / p) ≤ 2 * Real.log (m : ℝ) := by
  classical
  let P := ((Finset.range (m + 1)).filter Nat.Prime)
  let S := (Finset.range (m + 1)).filter (fun n => n ≠ 0)
  let w (p : ℕ) := Real.log (p : ℝ)
  have hupper : (∑ p ∈ P, ((m / p : ℕ) : ℝ) * w p) ≤ m * w m := by
    calc
      _ = ∑ p ∈ P, ∑ n ∈ S, if p ∣ n then w p else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter,
          Nat.card_multiples']
      _ = ∑ n ∈ S, ∑ p ∈ P, if p ∣ n then w p else 0 := Finset.sum_comm
      _ ≤ ∑ _n ∈ S, w m := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hnm, hn0⟩ := Finset.mem_filter.mp hn
        have hnm' : n ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hnm)
        have hP : P.filter (fun p => p ∣ n) = n.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.mem_primeFactors, P]
          exact ⟨fun ⟨⟨_, hp⟩, hpd⟩ => ⟨hp, hpd, hn0⟩,
            fun ⟨hp, hpd, _⟩ => ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd).trans hnm', hp⟩, hpd⟩⟩
        rw [← Finset.sum_filter, hP]
        have hprod : 0 < ∏ p ∈ n.primeFactors, p :=
          Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
        have hle : (∏ p ∈ n.primeFactors, p) ≤ m :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n)).trans hnm'
        have hlog := Real.log_le_log (Nat.cast_pos.mpr hprod : 0 < (((∏ p ∈ n.primeFactors, p) : ℕ) : ℝ))
          (Nat.cast_le.mpr hle : (((∏ p ∈ n.primeFactors, p) : ℕ) : ℝ) ≤ m)
        push_cast at hlog
        rwa [Real.log_prod (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)] at hlog
      _ = _ := by simp [S, Finset.filter_ne']
  have hlower : ((m : ℝ) / 2) * (∑ p ∈ P, w p / p) ≤
      ∑ p ∈ P, ((m / p : ℕ) : ℝ) * w p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpm, hprime⟩ := mem_smallPrimes.mp hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hfloor : (m : ℝ) ≤ 2 * ((m / p : ℕ) : ℝ) * p := by
      have hmod := Nat.mod_lt m hprime.pos
      have hquot : 1 ≤ m / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa using hpm)
      have hmle : m ≤ 2 * (m / p) * p := by
        have hterm := Nat.mul_le_mul_right p hquot
        have hdiv := Nat.mod_add_div m p
        nlinarith only [hterm, hdiv, hmod]
      exact_mod_cast hmle
    have hbound := (div_le_iff₀ hp').mpr (show (m : ℝ) / 2 ≤ ((m / p : ℕ) : ℝ) * p by linarith)
    calc
      _ = ((m : ℝ) / 2 / p) * w p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound
        (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le : (1 : ℝ) ≤ p))
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left ?_ (show 0 < (m : ℝ) / 2 by positivity)
  convert hlower.trans hupper using 1
  change (m : ℝ) / 2 * (2 * Real.log (m : ℝ)) = (m : ℝ) * Real.log (m : ℝ)
  ring

private lemma inverse_zeta_bound {t : ℝ} (ht : 0 < t) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (1 + t⁻¹)⁻¹ ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - t)) := by
  let s : ℝ := -1 - t
  have hs : s < -1 := by dsimp [s]; linarith
  let F : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by intro a b; push_cast; exact Real.mul_rpow (by positivity) (by positivity) }
  have hsum : Summable F := by
    change Summable (fun n : ℕ => (n : ℝ) ^ s)
    have h := Real.summable_one_div_nat_rpow.mpr (show 1 < -s by linarith)
    simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _), neg_neg, inv_inv] using h
  have hnorm {p : ℕ} (hp : p.Prime) : ‖F p‖ < 1 := by
    rw [Real.norm_of_nonneg (by change 0 ≤ (p : ℝ) ^ s; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have heq := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := F) hnorm P).2.tsum_eq
  rw [Finset.filter_eq_self.mpr hP] at heq
  have htsum : (∑' n : ℕ, F n) ≤ 1 + t⁻¹ := by
    have hant : AntitoneOn (fun x : ℝ => x ^ s) (Ici ((1 : ℕ) : ℝ)) :=
      fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos
        (zero_lt_one.trans_le (by simpa only [Nat.cast_one] using mem_Ici.mp hx)) hxy (by linarith)
    have htail := hant.tsum_comp_add_le_integral 1
      (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
      (fun x hx => Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) s)
    rw [integral_Ioi_rpow_of_lt hs (by norm_num)] at htail
    have hshift : Summable (fun n : ℕ => F (n + 1)) :=
      hsum.comp_injective (fun _ _ hab => Nat.add_right_cancel hab)
    rw [hsum.tsum_eq_zero_add, hshift.tsum_eq_zero_add]
    change ((0 : ℕ) : ℝ) ^ s +
      (((0 + 1 : ℕ) : ℝ) ^ s + ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ s) ≤ _
    rw [Nat.zero_add, Nat.cast_zero, Nat.cast_one, Real.zero_rpow (by linarith), Real.one_rpow, zero_add]
    have hs1 : s + 1 = -t := by dsimp [s]; ring
    rw [hs1] at htail
    exact add_le_add le_rfl (by
      simpa only [Nat.cast_one, Real.one_rpow, neg_div, div_neg, neg_neg, one_div] using htail)
  have hsub : (∑' n : Nat.factoredNumbers P, F n) ≤ ∑' n : ℕ, F n :=
    hsum.tsum_subtype_le F (Nat.factoredNumbers P) (fun n => by change 0 ≤ (n : ℝ) ^ s; positivity)
  have hp : ∀ p ∈ P, 0 < 1 - F p := by
    intro p hp
    have h := hnorm (hP p hp)
    rw [Real.norm_of_nonneg (by change 0 ≤ (p : ℝ) ^ s; positivity)] at h
    exact sub_pos.mpr h
  have hprod : 0 < ∏ p ∈ P, (1 - F p) := Finset.prod_pos hp
  have hle := hsub.trans htsum
  rw [heq, Finset.prod_inv_distrib] at hle
  exact (inv_le_comm₀ (by positivity) hprod).mpr hle

-- Compare with the absolutely convergent Euler product at 1 + t.
private lemma prime_product_log_bound {m : ℕ} (hm : 0 < m) :
    Real.exp (-4) / (2 + Real.log (m : ℝ)) ≤
      ∏ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), (1 - (p : ℝ)⁻¹) := by
  let P := ((Finset.range (m + 1)).filter Nat.Prime)
  let t := (1 + Real.log (m : ℝ))⁻¹
  let D := ∏ p ∈ P, (1 - (p : ℝ)⁻¹)
  let v (p : ℕ) := 2 * t * (Real.log (p : ℝ) / p)
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have ht : 0 < t := by dsimp [t]; positivity
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_smallPrimes.mp hp).2
  have hlocal (p : ℕ) (hp : p ∈ P) :
      1 - (p : ℝ) ^ (-1 - t) ≤ (1 - (p : ℝ)⁻¹) * Real.exp (v p) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have hpp : (0 : ℝ) < p := by linarith
    let a := (p : ℝ)⁻¹
    let b := t * Real.log (p : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha2 : a ≤ 1 / 2 := by
      simpa [a, one_div] using inv_anti₀ (by norm_num : 0 < (2 : ℝ)) hp2
    have hb : 0 ≤ b := by
      exact mul_nonneg ht.le (Real.log_nonneg (by linarith))
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hv : v p = 2 * (a * b) := by dsimp [v, a, b]; rw [div_eq_mul_inv]; ring
    have hpow : (p : ℝ) ^ (-1 - t) = a * Real.exp (-b) := by
      rw [sub_eq_add_neg, Real.rpow_add hpp, Real.rpow_neg_one, Real.rpow_def_of_pos hpp]
      congr 2
      dsimp [b]
      ring
    rw [hpow, hv]
    have hexp : 1 + 2 * (a * b) ≤ Real.exp (2 * (a * b)) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * (a * b))
    calc
      _ = 1 - a + a * (1 - Real.exp (-b)) := by ring
      _ ≤ 1 - a + a * b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (show 1 - Real.exp (-b) ≤ b by linarith [Real.one_sub_le_exp_neg b]) ha)
      _ ≤ (1 - a) * (1 + 2 * (a * b)) := by
        nlinarith only [mul_nonneg (show 0 ≤ 1 - 2 * a by linarith) hab]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp
        (by linarith)
  have hsum : (∑ p ∈ P, v p) ≤ 4 := by
    dsimp only [v]
    rw [← Finset.mul_sum]
    have htlog : t * Real.log (m : ℝ) ≤ 1 := by
      rw [show t = (1 + Real.log (m : ℝ))⁻¹ by rfl, ← div_eq_inv_mul]
      exact (div_le_one₀ (by positivity)).mpr (by linarith)
    have h := mul_le_mul_of_nonneg_left (weighted_prime_reciprocals hm) (by positivity : 0 ≤ 2 * t)
    nlinarith only [h, htlog]
  have hD : 0 ≤ D := Finset.prod_nonneg fun p _ => one_sub_inv_nonneg p
  have hprod : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - t))) ≤ D * Real.exp 4 := by
    calc
      _ ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) * Real.exp (v p) := by
        refine Finset.prod_le_prod (fun p hp => sub_nonneg.mpr ?_) hlocal
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
        exact (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)).le
      _ = D * Real.exp (∑ p ∈ P, v p) := by rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hD
  have hz := (inverse_zeta_bound ht P hprime).trans hprod
  rw [show t⁻¹ = 1 + Real.log (m : ℝ) by simp [t],
    show (1 : ℝ) + (1 + Real.log (m : ℝ)) = 2 + Real.log (m : ℝ) by ring] at hz
  change Real.exp (-4) / (2 + Real.log (m : ℝ)) ≤ D
  rw [Real.exp_neg, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos 4)).mpr hz

private lemma small_scale_log_limit :
    Tendsto (fun h : ℝ => h * (1 + Real.log h⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one
  simp only [Real.rpow_one] at hlog
  have h := (tendsto_id.mono_left nhdsWithin_le_nhds).sub hlog
  have heq (h : ℝ) : h - Real.log h * h = h * (1 + Real.log h⁻¹) := by
    rw [Real.log_inv]
    ring
  simpa only [id_eq, sub_zero, heq] using h

private lemma logarithmic_tail_lower {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → h < δ →
      (Real.exp (-4) / 6) / (1 + Real.log h⁻¹) ≤ 1 - f (1 - h) := by
  have hc : 0 < Real.exp (-4) / 6 := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (small_scale_log_limit.eventually (gt_mem_nhds hc))
  refine ⟨δ, hδ, fun h hh hh1 hhδ => ?_⟩
  have hmem : h ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    exact ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hh] using hhδ, hh⟩
  have he : h * (1 + Real.log h⁻¹) < Real.exp (-4) / 6 := hsmall hmem
  have hi : 1 ≤ h⁻¹ := by simpa using inv_anti₀ hh hh1
  have hi0 : 0 < h⁻¹ := inv_pos.mpr hh
  have hlog0 : 0 ≤ Real.log h⁻¹ := Real.log_nonneg hi
  have hlam : 0 < 1 + Real.log h⁻¹ := by linarith
  have he' : h ≤ (Real.exp (-4) / 6) / (1 + Real.log h⁻¹) :=
    (le_div_iff₀ hlam).mpr he.le
  let m := ⌈h⁻¹ ^ 2⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hml : h⁻¹ ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : (m : ℝ) ≤ 2 * h⁻¹ ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (sq_nonneg h⁻¹)
    change (m : ℝ) < h⁻¹ ^ 2 + 1 at hceil
    nlinarith only [hceil, hi, sq_nonneg (h⁻¹ - 1)]
  have hE : (m : ℝ)⁻¹ / h ≤ h := by
    apply (div_le_iff₀ hh).mpr
    have h := inv_anti₀ (by positivity : 0 < h⁻¹ ^ 2) hml
    rw [inv_pow, inv_inv] at h
    simpa only [pow_two] using h
  have hlog := Real.log_le_log (by exact_mod_cast hm : 0 < (m : ℝ)) hmu
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_pow] at hlog
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hden : 2 + Real.log (m : ℝ) ≤ 3 * (1 + Real.log h⁻¹) := by
    norm_num at hlog hlog2 hlog0 ⊢
    linarith only [hlog, hlog2, hlog0]
  have hD : 2 * ((Real.exp (-4) / 6) / (1 + Real.log h⁻¹)) ≤
      ∏ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), (1 - (p : ℝ)⁻¹) := by
    have hp : 0 < 2 + Real.log (m : ℝ) := by
      have hlogm := Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m)
      linarith
    have hprod := (div_le_div_of_nonneg_left (Real.exp_pos (-4)).le hp hden).trans
      (prime_product_log_bound hm)
    calc
      _ = Real.exp (-4) / (3 * (1 + Real.log h⁻¹)) := by
        field_simp [hlam.ne']
        ring
      _ ≤ _ := hprod
  have htail := density_near_one hf hm.ne' hh hh1
  linarith only [htail, hD, hE, he']

private lemma logarithmic_ratio_separation {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx : x < 1) (hd : HasDerivWithinAt f y (Icc 0 1) x) :
    ∃ c > 0, ∃ δ > 0, ∀ d : ℕ, 0 < d →
      let h := |(d.totient : ℝ) / d - x|
      0 < h → h < δ → c ≤ (d : ℝ) * h * (1 + Real.log h⁻¹) := by
  obtain ⟨δ₁, hδ₁, htail⟩ := logarithmic_tail_lower hf
  obtain ⟨δ₂, hδ₂, hlocal⟩ := nearby_ratio_bound hf hd zero_lt_one
  let C := 2 * |y| + 4
  have hC : 0 < C := by positivity
  let δ := min 1 (min δ₁ (min (δ₂ / 2) ((1 - x) / 2)))
  have hδ : 0 < δ := lt_min one_pos (lt_min hδ₁ (lt_min (by positivity) (by linarith)))
  let K := Real.exp (-4) / 6
  refine ⟨K / C, by positivity, δ, hδ, fun d hdpos => ?_⟩
  dsimp only
  let r : ℝ := (d.totient : ℝ) / d
  let h := |r - x|
  change 0 < h → h < δ → K / C ≤ (d : ℝ) * h * (1 + Real.log h⁻¹)
  intro hh hhδ
  have hh1 := hhδ.le.trans (min_le_left _ _)
  have hhδ₁ := hhδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhδ₂ := hhδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhx := hhδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrx : r - x ≤ h := le_abs_self _
  have hrh : r + h ≤ 1 := by linarith
  have hupper := hlocal d hdpos r h rfl hh hh1 hrh (show |r - x| + h < δ₂ by change h + h < δ₂; linarith)
  have hcoeff : y * ((1 + r) * h) ≤ (2 * |y|) * h := calc
    _ ≤ |y| * ((1 + r) * h) := by
      apply mul_le_mul_of_nonneg_right (le_abs_self _)
      have hr0 : 0 ≤ r := by dsimp [r]; positivity
      positivity
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show 1 + r ≤ 2 by linarith) hh.le) (abs_nonneg y)
      linarith only [hb]
  have htop : (1 - f (1 - h)) / d ≤ C * h := by
    change (1 - f (1 - h)) / d ≤ y * ((1 + r) * h) + 2 * 1 * (h + h) at hupper
    dsimp [C]
    linarith only [hupper, hcoeff]
  have hb := htail h hh hh1 hhδ₁
  have hi : 1 ≤ h⁻¹ := by simpa using inv_anti₀ hh hh1
  have hlog : 0 < 1 + Real.log h⁻¹ := by linarith [Real.log_nonneg hi]
  have hdp : 0 < (d : ℝ) := by positivity
  change K / (1 + Real.log h⁻¹) ≤ _ at hb
  have hbound := hb.trans ((div_le_iff₀ hdp).mp htop)
  have hcross := (div_le_iff₀ hlog).mp hbound
  apply (div_le_iff₀ hC).mpr
  linarith only [hcross]

private lemma scale_log_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    a * (1 + Real.log a⁻¹) ≤ b * (1 + Real.log b⁻¹) := by
  have hb0 := ha.trans_le hab
  have hdiv := Real.log_le_sub_one_of_pos (div_pos hb0 ha)
  rw [Real.log_div hb0.ne' ha.ne'] at hdiv
  have hmul := mul_le_mul_of_nonneg_left hdiv ha.le
  rw [mul_sub, mul_sub, mul_one, ← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne'] at hmul
  have hl := mul_nonneg (sub_nonneg.mpr hab) (neg_nonneg.mpr (Real.log_nonpos hb0.le hb))
  simp only [Real.log_inv]
  nlinarith only [hmul, hl]

private lemma finite_ratio_log_separation {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx : x < 1) (hd : HasDerivWithinAt f y (Icc 0 1) x) :
    ∃ c > 0, ∀ d : ℕ, 0 < d →
      c / ((d : ℝ) * (1 + Real.log (d : ℝ))) < |(d.totient : ℝ) / d - x| := by
  obtain ⟨K, hK, δ, hδ, hsep⟩ := logarithmic_ratio_separation hf hx hd
  obtain ⟨u, hu, hnonzero⟩ := finite_ratio_separation hf hx hd
  have hlim : Tendsto (fun c : ℝ => c * (2 + Real.log c⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    have h := small_scale_log_limit.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    simp only [add_zero] at h
    refine h.congr fun c => ?_
    simp only [id_eq]
    ring
  obtain ⟨η, hη, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (gt_mem_nhds hK))
  let c := min (η / 2) (min (δ / 2) 1)
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hcη : c < η := (min_le_left _ _).trans_lt (by linarith)
  have hcδ : c < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hm : c ∈ Metric.ball (0 : ℝ) η ∩ Ioi 0 :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hc] using hcη, hc⟩
  have hconstant : c * (2 + Real.log c⁻¹) < K := hsmall hm
  refine ⟨c, hc, fun d hdpos => ?_⟩
  let D : ℝ := d
  let L := 1 + Real.log D
  let h := |(d.totient : ℝ) / d - x|
  let H := c / (D * L)
  change H < h
  by_contra! hclose
  have hD1 : 1 ≤ D := by dsimp [D]; exact_mod_cast hdpos
  have hDp : 0 < D := zero_lt_one.trans_le hD1
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hD1]
  have hLp : 0 < L := zero_lt_one.trans_le hL1
  have hDL : 0 < D * L := mul_pos hDp hLp
  have hHc : H ≤ c := by
    apply (div_le_iff₀ hDL).mpr
    calc
      c = c * 1 := by ring
      _ ≤ c * (D * L) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hD1 hL1) hc.le
  have hHp : 0 < H := div_pos hc hDL
  have hH1 : H ≤ 1 := hHc.trans hc1
  have hh : 0 < h := (by positivity : 0 < u / (d : ℝ) ^ 2).trans (hnonzero d hdpos)
  have hhδ : h < δ := (hclose.trans hHc).trans_lt hcδ
  have hlow := hsep d hdpos hh hhδ
  have hmomo := mul_le_mul_of_nonneg_left (scale_log_mono hh hclose hH1) hDp.le
  have hLlog : Real.log L ≤ Real.log D := by
    have h := Real.log_le_sub_one_of_pos hLp
    dsimp [L] at h
    linarith only [h]
  have hci : 1 ≤ c⁻¹ := by simpa using inv_anti₀ hc hc1
  have hclog : 0 ≤ Real.log c⁻¹ := Real.log_nonneg hci
  have hHlog : 1 + Real.log H⁻¹ ≤ (2 + Real.log c⁻¹) * L := by
    rw [show H⁻¹ = D * L * c⁻¹ by simp [H, div_eq_mul_inv, mul_comm],
      Real.log_mul hDL.ne' (inv_ne_zero hc.ne'), Real.log_mul hDp.ne' hLp.ne']
    have h := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ Real.log c⁻¹ by exact hclog)
    dsimp [L] at h ⊢
    nlinarith only [h, hLlog]
  have hupper : D * (H * (1 + Real.log H⁻¹)) ≤ c * (2 + Real.log c⁻¹) := calc
    _ ≤ D * (H * ((2 + Real.log c⁻¹) * L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHlog hHp.le) hDp.le
    _ = _ := by dsimp only [H]; field_simp
  have hcross : K ≤ D * (h * (1 + Real.log h⁻¹)) := by
    simpa only [mul_assoc] using hlow
  exact (not_lt_of_ge (hcross.trans (hmomo.trans hupper))) hconstant


end Erdos50Proof

end R2Copy


/-- Separation: the statement of the private lemma `finite_ratio_log_separation` of the merged
reduction `Erdos50.erdos_50.R2`. -/
theorem sep_of_flat {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) {x D : ℝ} (hx : x < 1)
    (hd : HasDerivWithinAt f D (Set.Icc 0 1) x) :
    ∃ c > 0, ∀ d : ℕ, 0 < d →
      c / ((d : ℝ) * (1 + Real.log (d : ℝ))) < |(d.totient : ℝ) / d - x| := by
  exact R2Copy.Erdos50Proof.finite_ratio_log_separation hf hx hd

/-- Endpoints: the statements of the private lemmas `derivative_at_zero_nonpos` and
`no_derivative_at_one` of the same reduction. -/
theorem endpoints {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) :
    (∀ D : ℝ, HasDerivWithinAt f D (Set.Icc 0 1) 0 → D ≤ 0) ∧
    (∀ D : ℝ, ¬ HasDerivWithinAt f D (Set.Icc 0 1) 1) := by
  exact ⟨fun D hD => R2Copy.Erdos50Proof.derivative_at_zero_nonpos hf hD, fun D hD => R2Copy.Erdos50Proof.no_derivative_at_one hf hD⟩

end R2Block

-- Candidate reduction Erdos50.erdos_50.R3, revision 3 (design gamma; DRAFT, main not yet proved).
-- H1 = (H-SL^U'), H2 = (H-exc^U_w) (texts unchanged since revision 2); H3 = short intervals (ShortPNT);
-- H4 = Core = FlatTransfer and CoreR1', split further by reductions/Erdos50.erdos_50.R3.H4.R1.lean.
-- FlatTransfer: Lemma 1' for natural densities (flatness of f at x gives the transfer bounds at -log x);
-- CoreR1': Theorem R1 of REALPRIMES_50 with the pointwise hypothesis (H-SL), without the Mertens premise
-- (Mertens' third theorem is proved). Both are proved or provable in proof files, where definitions are allowed.
-- Notation (real primes): l t = -log(1 - 1/t); F D = prod (p - 1); a D = sum l p; P z = primes <= z;
-- M z = prod_{p <= z} (1 - 1/p); nu z S = sum_{D subset P z, a D in S} M z / F D; g Phi t B = sum over
-- D subset (primes < t) with F D (t - 1) >= Phi and a D + l t in B of 1/(F D (t - 1)); V s t = the four
-- intervals with endpoints s, t; Q y L = the transfer bounds (P1), (P2) at y with density L, levels z = 1/v.

open Real Set Filter
open scoped Classical

namespace OMA.R_Erdos50_erdos_50_R3
lemma one_le_F_gen (F : Finset ℕ → ℝ) (hF : ∀ D, F D = ∏ p ∈ D, ((p : ℝ) - 1)) :
    ∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) → 1 ≤ F C := by
  intro C hC
  rw [hF]
  refine Finset.prod_induction _ (fun x => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun p hp => ?_)
  have : (2 : ℝ) ≤ p := by exact_mod_cast (hC p hp).two_le
  linarith

lemma M_nonneg_gen (P : ℝ → Finset ℕ) (M : ℝ → ℝ) (hP : ∀ z, P z = Nat.primesBelow (⌊z⌋₊ + 1))
    (hM : ∀ z, M z = ∏ p ∈ P z, (1 - 1 / (p : ℝ))) (z : ℝ) : 0 ≤ M z := by
  rw [hM]
  refine Finset.prod_nonneg fun p hp => ?_
  rw [hP] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  linarith

lemma nu_le_one_gen (F a : Finset ℕ → ℝ) (P : ℝ → Finset ℕ) (M : ℝ → ℝ) (ν : ℝ → Set ℝ → ℝ)
    (hF : ∀ D, F D = ∏ p ∈ D, ((p : ℝ) - 1)) (hP : ∀ z, P z = Nat.primesBelow (⌊z⌋₊ + 1))
    (hM : ∀ z, M z = ∏ p ∈ P z, (1 - 1 / (p : ℝ)))
    (hν : ∀ z S, ν z S = ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0)
    (z : ℝ) (S : Set ℝ) : ν z S ≤ 1 := by
  have hF1 : ∀ D ∈ (P z).powerset, 1 ≤ F D := fun D hD =>
    one_le_F_gen F hF D (fun p hp => by
      have := Finset.mem_powerset.mp hD hp
      rw [hP] at this
      exact Nat.prime_of_mem_primesBelow this)
  have hM0 := M_nonneg_gen P M hP hM z
  have htot : ∑ D ∈ (P z).powerset, M z / F D = 1 := by
    have key : ∑ D ∈ (P z).powerset, (1 / F D) =
        ∏ p ∈ P z, (1 + 1 / ((p : ℝ) - 1)) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [hF, Finset.prod_div_distrib, Finset.prod_const_one]
    have h1 : ∑ D ∈ (P z).powerset, M z / F D = M z * ∑ D ∈ (P z).powerset, (1 / F D) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
    rw [h1, key, hM, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    rw [hP] at hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  calc ν z S = ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0 := hν z S
    _ ≤ ∑ D ∈ (P z).powerset, M z / F D := by
        refine Finset.sum_le_sum fun D hD => ?_
        split_ifs
        · exact le_rfl
        · exact div_nonneg hM0 (by linarith [hF1 D hD])
    _ = 1 := htot

lemma g_mono_gen (l : ℝ → ℝ) (F a : Finset ℕ → ℝ) (g : ℝ → ℝ → Set ℝ → ℝ)
    (hF : ∀ D, F D = ∏ p ∈ D, ((p : ℝ) - 1))
    (hg : ∀ Φ t B, g Φ t B = ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
      if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0)
    {Φ t : ℝ} (ht : 2 ≤ t) {B B' : Set ℝ} (h : B ⊆ B') : g Φ t B ≤ g Φ t B' := by
  rw [hg, hg]
  refine Finset.sum_le_sum fun D hD => ?_
  have h1 : 1 ≤ F D := one_le_F_gen F hF D (fun p hp => by
    have := Finset.mem_powerset.mp hD hp
    exact Nat.prime_of_mem_primesBelow this)
  have hnn : 0 ≤ 1 / (F D * (t - 1)) := by
    have : 0 ≤ t - 1 := by linarith
    have : 0 ≤ F D := by linarith
    positivity
  by_cases h1 : Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B
  · rw [if_pos h1, if_pos ⟨h1.1, h h1.2⟩]
  · rw [if_neg h1]; split_ifs
    · exact hnn
    · exact le_refl 0

lemma hit_mono_gen (l : ℝ → ℝ) (F a : Finset ℕ → ℝ) (P : ℝ → Finset ℕ) (M : ℝ → ℝ)
    (g : ℝ → ℝ → Set ℝ → ℝ)
    (hF : ∀ D, F D = ∏ p ∈ D, ((p : ℝ) - 1)) (hP : ∀ z, P z = Nat.primesBelow (⌊z⌋₊ + 1))
    (hM : ∀ z, M z = ∏ p ∈ P z, (1 - 1 / (p : ℝ)))
    (hg : ∀ Φ t B, g Φ t B = ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
      if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0)
    (Φ Z : ℝ) {B B' : Set ℝ} (h : B ⊆ B') :
    M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g Φ p B ≤
      M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g Φ p B' := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (M_nonneg_gen P M hP hM Z)
  have h31 := (Finset.mem_filter.mp hp).2
  exact g_mono_gen l F a g hF hg (by exact_mod_cast (show 2 ≤ p by omega)) h

lemma lam_nonneg_gen (l : ℝ → ℝ) (hl : ∀ t, l t = -log (1 - 1 / t)) {p : ℕ} (hp : p.Prime) :
    0 ≤ l p := by
  rw [hl]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have h3 : 1 - 1 / (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  have := Real.log_nonpos h1.le h3
  linarith

lemma exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    exp (-a) - exp (-b) ≤ b - a := by
  have h3 : exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : exp (-b) = exp (-a) * exp (-(b - a)) := by rw [← Real.exp_add]; ring_nf
  have h5 : exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 - exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  rw [h4]
  nlinarith [Real.exp_pos (-a)]

lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |exp (-a) - exp (-b)| ≤ |b - a| := by
  rcases le_total a b with h | h
  · have h1 : exp (-b) ≤ exp (-a) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact exp_neg_sub_le ha h
  · have h1 : exp (-a) ≤ exp (-b) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have := exp_neg_sub_le hb h
    linarith

lemma exp_neg_a_gen (l : ℝ → ℝ) (a : Finset ℕ → ℝ) (hl : ∀ t, l t = -log (1 - 1 / t))
    (haE : ∀ D, a D = ∑ p ∈ D, l p) (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    exp (-a D) = ∏ p ∈ D, (1 - 1 / (p : ℝ)) := by
  rw [haE, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hD p hp).two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  rw [hl, neg_neg, Real.exp_log hpos]

lemma exp_neg_a_totient_gen (l : ℝ → ℝ) (a : Finset ℕ → ℝ) (hl : ∀ t, l t = -log (1 - 1 / t))
    (haE : ∀ D, a D = ∑ p ∈ D, l p) (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    exp (-a D) = (Nat.totient (∏ p ∈ D, p) : ℝ) / (∏ p ∈ D, p : ℕ) := by
  rw [exp_neg_a_gen l a hl haE D hD]
  have hpf : (∏ p ∈ D, p).primeFactors = D := Nat.primeFactors_prod hD
  have hne : (∏ p ∈ D, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hD p hp).ne_zero
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (∏ p ∈ D, p))
  push_cast at h
  rw [h, hpf]
  have hne' : ((∏ p ∈ D, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hne
  push_cast at hne' ⊢
  field_simp

theorem P3_gen (l : ℝ → ℝ) (F a : Finset ℕ → ℝ) (hl : ∀ t, l t = -log (1 - 1 / t))
    (hF : ∀ D, F D = ∏ p ∈ D, ((p : ℝ) - 1)) (haE : ∀ D, a D = ∑ p ∈ D, l p)
    (y : ℝ) (hy : 0 < y) (c : ℝ) (hc : 0 < c)
    (hsep : ∀ d : ℕ, 0 < d → c / (d * (1 + log d)) < |(Nat.totient d : ℝ) / d - exp (-y)|) :
    ∃ cy > (0 : ℝ), ∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) →
        cy / (F C * (1 + log (F C))) ≤ |y - a C| := by
  set cy : ℝ := min 1 (c * exp (-y - 1) / (2 + y)) with hcy
  have h2y : (2 + y) ≠ 0 := ne_of_gt (by linarith)
  have hcy0 : 0 < cy := lt_min one_pos (div_pos (mul_pos hc (Real.exp_pos _)) (by linarith))
  refine ⟨cy, hcy0, fun C hC => ?_⟩
  have hφ := one_le_F_gen F hF C hC
  have hlog : 0 ≤ log (F C) := Real.log_nonneg hφ
  set X := F C * (1 + log (F C)) with hX_def
  have hX1 : 1 ≤ X := by rw [hX_def]; nlinarith
  have hX : 0 < X := by linarith
  have ha : 0 ≤ a C := by
    rw [haE]; exact Finset.sum_nonneg fun p hp => lam_nonneg_gen l hl (hC p hp)
  by_cases hbig : y + 1 < a C
  · have h1 : cy / X ≤ 1 := (div_le_one hX).mpr (le_trans (min_le_left _ _) hX1)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · push Not at hbig
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ∏ p ∈ C, p = d := ⟨_, rfl⟩
    have hdpos : 0 < d := hd ▸ Finset.prod_pos fun p hp => (hC p hp).pos
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hrat := exp_neg_a_totient_gen l a hl haE C hC
    rw [hd] at hrat
    have hprod : ∏ p ∈ C, (1 - 1 / (p : ℝ)) = F C / (d : ℝ) := by
      rw [← hd, Nat.cast_prod, hF, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (hC p hp).ne_zero
      field_simp
    have hexp := exp_neg_a_gen l a hl haE C hC
    rw [hprod] at hexp
    have hexp' : exp (-a C) * d = F C := (eq_div_iff hd0).mp hexp
    have hdφ : (d : ℝ) = F C * exp (a C) := by
      rw [← hexp', mul_comm (exp _) _, mul_assoc, ← Real.exp_add]; simp
    have hsepd := hsep d hdpos
    rw [← hrat] at hsepd
    have hlip := abs_exp_neg_sub_le ha hy.le
    have hlogd : log (d : ℝ) = log (F C) + a C := by
      rw [hdφ, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    have hdle : (d : ℝ) ≤ F C * exp (y + 1) := by
      rw [hdφ]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbig) (by linarith)
    have hlogd' : 1 + log (d : ℝ) ≤ (2 + y) * (1 + log (F C)) := by
      rw [hlogd]; nlinarith
    have h0 : 0 ≤ 1 + log (d : ℝ) := by linarith [Real.log_nonneg hd1]
    have hD0 : 0 < (d : ℝ) * (1 + log d) := mul_pos (by linarith) (by linarith [Real.log_nonneg hd1])
    have hDle : (d : ℝ) * (1 + log d) ≤ exp (y + 1) * (2 + y) * X := by
      calc (d : ℝ) * (1 + log d) ≤ (F C * exp (y + 1)) * ((2 + y) * (1 + log (F C))) :=
            mul_le_mul hdle hlogd' h0 (mul_nonneg (by linarith) (Real.exp_pos _).le)
        _ = exp (y + 1) * (2 + y) * X := by rw [hX_def]; ring
    have he : exp (-y - 1) * exp (y + 1) = 1 := by
      rw [← Real.exp_add, show -y - 1 + (y + 1) = 0 by ring, Real.exp_zero]
    have hkey : cy / X ≤ c / ((d : ℝ) * (1 + log d)) := by
      have h1 : cy ≤ c * exp (-y - 1) / (2 + y) := min_le_right _ _
      rw [div_le_div_iff₀ hX hD0]
      calc cy * ((d : ℝ) * (1 + log d))
          ≤ (c * exp (-y - 1) / (2 + y)) * (exp (y + 1) * (2 + y) * X) :=
            mul_le_mul h1 hDle hD0.le (le_trans hcy0.le h1)
        _ = c * X * (exp (-y - 1) * exp (y + 1)) * ((2 + y) / (2 + y)) := by ring
        _ = c * X := by rw [he, div_self h2y]; ring
    calc cy / X ≤ c / ((d : ℝ) * (1 + log d)) := hkey
      _ ≤ |exp (-a C) - exp (-y)| := hsepd.le
      _ ≤ |y - a C| := hlip

theorem propUw_gen (ν : ℝ → Set ℝ → ℝ) (F a : Finset ℕ → ℝ) (A X : ℝ → Set ℝ → ℝ)
    (hF : ∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) → 1 ≤ F C)
    (hH2 : ∀ m : ℝ, 1 ≤ m → ∀ τ : ℚ, 0 < τ → τ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ L₀ : ℚ, 0 < L₀ →
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ j₁ : ℕ, ∀ j₀ : ℕ, j₁ ≤ j₀ → ∀ y : ℝ, m⁻¹ ≤ y → y ≤ m →
      ¬((∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) → F C ≤ exp (1.9 * j₀) →
          1 / (j₀ * F C * (1 + log (F C))) ≤ |y - a C|) ∧
        ∀ j : ℕ, j₀ ≤ j → j ≤ 2 * j₀ →
          (∀ x : ℝ, |x - y| < 24 * (exp j)⁻¹ → ν (exp j) {x} ≤ ε * (exp j)⁻¹ / 2) ∧
          (∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
            J ⊆ Ioo (y - 24 * (exp j)⁻¹) (y + 24 * (exp j)⁻¹) → (exp j)⁻¹ / 100 ≤ t - s →
            t - s ≤ 48 * (exp j)⁻¹ → |ν (exp j) J - L₀ * (t - s)| ≤ δ * L₀ * (t - s)) ∧
          ∀ s t : ℝ, ∀ I ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
            I ⊆ Ioo (y - 4 * (exp j)⁻¹) (y + 4 * (exp j)⁻¹) → (exp j)⁻¹ / 100 ≤ t - s →
            t - s ≤ 8 * (exp j)⁻¹ →
            A (exp j) I ≤ 0.75 * L₀ * (t - s) ∧ τ * L₀ * (t - s) ≤ X (exp j) I - A (exp j) I))
    (y L : ℝ) (hy : 0 < y) (hL : 0 < L)
    (hT : ∀ κ > (0 : ℝ), ∃ v₀ > (0 : ℝ), ∀ v : ℝ, 0 < v → v < v₀ →
      (∀ x : ℝ, |x - y| < 24 * v → ν v⁻¹ {x} ≤ κ * v) ∧
      ∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s → t - s ≤ 48 * v →
        |ν v⁻¹ J - L * (t - s)| ≤ κ * (t - s))
    (hR : ∃ c > (0 : ℝ), ∃ j₁ : ℕ, ∀ j ≥ j₁,
      ∀ s t : ℝ, ∀ I ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        I ⊆ Ioo (y - 4 * (exp j)⁻¹) (y + 4 * (exp j)⁻¹) →
        (exp j)⁻¹ / 100 ≤ t - s → t - s ≤ 8 * (exp j)⁻¹ →
        A (exp j) I ≤ 0.7 * L * (t - s) ∧ c * L * (t - s) ≤ X (exp j) I - A (exp j) I)
    (hP3 : ∃ cy > (0 : ℝ), ∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) →
        cy / (F C * (1 + log (F C))) ≤ |y - a C|) : False := by
  obtain ⟨c, hc, j₁', hR⟩ := hR
  obtain ⟨cy, hcy, hP3⟩ := hP3
  set m : ℝ := max y y⁻¹ + 1 with hm_def
  have hm1 : 1 ≤ m := by
    have : 0 ≤ max y y⁻¹ := le_trans hy.le (le_max_left _ _)
    linarith
  have hym : y ≤ m := by linarith [le_max_left y y⁻¹]
  have hmy : m⁻¹ ≤ y := by
    have h1 : y⁻¹ ≤ m := by linarith [le_max_right y y⁻¹]
    exact inv_le_of_inv_le₀ hy h1
  obtain ⟨τ, hτ0, hτc⟩ : ∃ τ : ℚ, (0 : ℝ) < τ ∧ (τ : ℝ) < min c 1 :=
    exists_rat_btwn (lt_min hc one_pos)
  have hτ0' : (0 : ℚ) < τ := by exact_mod_cast hτ0
  have hτ1 : τ ≤ 1 := by
    have : (τ : ℝ) ≤ 1 := le_trans hτc.le (min_le_right _ _)
    exact_mod_cast this
  have hτc' : (τ : ℝ) < c := lt_of_lt_of_le hτc (min_le_left _ _)
  obtain ⟨δ, hδ, H⟩ := hH2 m hm1 τ hτ0' hτ1
  set δ₁ : ℝ := min δ (1 / 10) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁s : δ₁ ≤ 1 / 10 := min_le_right _ _
  have hLd : L * δ₁ ≤ L * (1 / 10) := mul_le_mul_of_nonneg_left hδ₁s hL.le
  have hLd0 : 0 < L * δ₁ := mul_pos hL hδ₁0
  obtain ⟨L₀, hL₀1, hL₀2⟩ : ∃ L₀ : ℚ, L * (1 - δ₁ / 2) < L₀ ∧ (L₀ : ℝ) < L := by
    refine exists_rat_btwn ?_
    linarith
  have hL₀95 : 19 / 20 * L ≤ (L₀ : ℝ) := by linarith
  have hL₀pos : (0 : ℝ) < L₀ := by linarith
  have hL₀pos' : (0 : ℚ) < L₀ := by exact_mod_cast hL₀pos
  obtain ⟨ε, hε0, _hε1, j₁, H⟩ := H L₀ hL₀pos'
  obtain ⟨v₁, hv₁, hA⟩ := hT (ε / 2) (half_pos hε0)
  obtain ⟨v₂, hv₂, hD⟩ := hT (2 / 5 * δ₁ * L) (mul_pos (mul_pos (by norm_num) hδ₁0) hL)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / cy) (max (-log v₁) (-log v₂)))
  set j₀ : ℕ := max (max j₁ j₁') N with hj₀
  have hNj : (N : ℝ) ≤ j₀ := by exact_mod_cast le_max_right _ _
  have hM1 : 1 / cy < j₀ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN hNj)
  have hM2 : -log v₁ < j₀ :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (lt_of_lt_of_le hN hNj)
  have hM3 : -log v₂ < j₀ :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (lt_of_lt_of_le hN hNj)
  have hj₀c : 1 ≤ (j₀ : ℝ) * cy := by
    have := hM1
    rw [div_lt_iff₀ hcy] at this; linarith
  have hj₀pos : (0 : ℝ) < j₀ := by
    rcases (Nat.cast_nonneg j₀ : (0 : ℝ) ≤ j₀).lt_or_eq with h | h
    · exact h
    · rw [← h] at hj₀c; simp at hj₀c; linarith
  have hscale : ∀ j : ℕ, j₀ ≤ j → (exp j)⁻¹ < v₁ ∧ (exp j)⁻¹ < v₂ ∧ 0 < (exp j)⁻¹ := by
    intro j hj
    have hjr : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
    have e : (exp j)⁻¹ = exp (-(j : ℝ)) := by rw [Real.exp_neg]
    refine ⟨?_, ?_, by rw [e]; exact Real.exp_pos _⟩
    · rw [e, ← Real.exp_log hv₁]; exact Real.exp_lt_exp.mpr (by linarith)
    · rw [e, ← Real.exp_log hv₂]; exact Real.exp_lt_exp.mpr (by linarith)
  refine H j₀ (le_trans (le_max_left j₁ j₁') (le_max_left _ N)) y hmy hym
    ⟨?_, fun j hj1 _ => ⟨?_, ?_, ?_⟩⟩
  · -- (S) from (P3)
    intro C hC _
    have hφ := hF C hC
    have hlog : 0 ≤ log (F C) := Real.log_nonneg hφ
    have hX : 0 < F C * (1 + log (F C)) := mul_pos (by linarith) (by linarith)
    refine le_trans ?_ (hP3 C hC)
    rw [mul_assoc, div_le_div_iff₀ (mul_pos hj₀pos hX) hX]
    nlinarith
  · -- (A) from (P2)
    obtain ⟨h1, -, h0⟩ := hscale j hj1
    intro x hx
    have := (hA (exp j)⁻¹ h0 h1).1 x hx
    rw [inv_inv] at this
    linarith
  · -- (D) from (P1) and L₀ close to L
    obtain ⟨-, h2, h0⟩ := hscale j hj1
    intro s t J hJ hsub hl1 hl2
    have hts : 0 < t - s := lt_of_lt_of_le (div_pos h0 (by norm_num)) hl1
    have hb := (hD (exp j)⁻¹ h0 h2).2 s t J hJ hsub hl1 hl2
    rw [inv_inv] at hb
    have hsplit : ν (exp j) J - L₀ * (t - s) =
        (ν (exp j) J - L * (t - s)) + (L - L₀) * (t - s) := by ring
    have hpos : 0 ≤ (L - L₀) * (t - s) := mul_nonneg (by linarith) hts.le
    have hdiff : |ν (exp j) J - L₀ * (t - s)| ≤
        |ν (exp j) J - L * (t - s)| + (L - L₀) * (t - s) := by
      rw [hsplit]; exact le_trans (abs_add_le _ _) (by rw [abs_of_nonneg hpos])
    have k1 : (L - L₀) * (t - s) ≤ (δ₁ / 2 * L) * (t - s) :=
      mul_le_mul_of_nonneg_right (by linarith) hts.le
    have k2 : δ₁ * (9 / 10 * L) ≤ δ * L₀ := by
      have a1 : δ₁ * (9 / 10 * L) ≤ δ₁ * L₀ :=
        mul_le_mul_of_nonneg_left (by linarith) hδ₁0.le
      have a2 : δ₁ * L₀ ≤ δ * L₀ := mul_le_mul_of_nonneg_right hδ₁δ hL₀pos.le
      linarith
    have k3 := mul_le_mul_of_nonneg_right k2 hts.le
    nlinarith
  · -- (B), (X) from R1Concl
    obtain ⟨-, -, h0⟩ := hscale j hj1
    intro s t I hI hsub hl1 hl2
    have hts : 0 < t - s := lt_of_lt_of_le (div_pos h0 (by norm_num)) hl1
    have hjj : j₁' ≤ j := le_trans (le_trans (le_max_right j₁ j₁') (le_max_left _ N)) hj1
    obtain ⟨hB, hX⟩ := hR j hjj s t I hI hsub hl1 hl2
    constructor
    · have e1 : (0.7 : ℝ) * L ≤ 0.75 * (L₀ : ℝ) := by norm_num; linarith
      exact le_trans hB (mul_le_mul_of_nonneg_right e1 hts.le)
    · have e2 : (τ : ℝ) * L₀ ≤ c * L := mul_le_mul hτc'.le hL₀2.le hL₀pos.le hc.le
      exact le_trans (mul_le_mul_of_nonneg_right e2 hts.le) hX

theorem HSLat_gen (ν : ℝ → Set ℝ → ℝ) (hit cmp : ℝ → ℝ → Set ℝ → ℝ)
    (hν1 : ∀ z S, ν z S ≤ 1)
    (hmono : ∀ Φ Z : ℝ, ∀ B B' : Set ℝ, B ⊆ B' → hit Φ Z B ≤ hit Φ Z B')
    (h : ∀ m : ℝ, 1 ≤ m → ∀ D : ℝ, ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ →
      ∀ x y : ℝ, m⁻¹ ≤ x → y ≤ m → u / 100 ≤ y - x → y - x ≤ 8 * u →
      (∀ v : ℝ, u ≤ v → v ≤ 1 / 30 → ∀ s t : ℝ,
        ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        J ⊆ Ioo ((x + y) / 2 - 20 * v) ((x + y) / 2 + 20 * v) → v / 100 ≤ t - s →
        t - s ≤ 40 * v → ν v⁻¹ J ≤ D * (t - s)) →
      ∀ W : ℤ, a₀ * log u⁻¹ ≤ W → W ≤ 3 * log u⁻¹ / log (log u⁻¹) * log u⁻¹ →
        hit (exp W) u⁻¹ (Icc x y) ≤
          2 * cmp (exp W) u⁻¹ (Icc (x - (y - x) / 20) (y + (y - x) / 20)) + (y - x) / log u⁻¹)
    {y L : ℝ} (hy : 0 < y) (hL : 0 < L)
    (hT : ∀ κ > (0 : ℝ), ∃ v₀ > (0 : ℝ), ∀ v : ℝ, 0 < v → v < v₀ →
      (∀ x : ℝ, |x - y| < 24 * v → ν v⁻¹ {x} ≤ κ * v) ∧
      ∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s → t - s ≤ 48 * v →
        |ν v⁻¹ J - L * (t - s)| ≤ κ * (t - s)) :
    ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ →
      ∀ s t : ℝ, ∀ I ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
      I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
      ∀ W : ℤ, a₀ * log u⁻¹ ≤ W → W ≤ 3 * log u⁻¹ / log (log u⁻¹) * log u⁻¹ →
        hit (exp W) u⁻¹ I ≤
          2 * cmp (exp W) u⁻¹ (Icc (s - (t - s) / 20) (t + (t - s) / 20)) +
            L * (t - s) * log (log u⁻¹) / log u⁻¹ := by
  obtain ⟨v₀, hv₀, hT'⟩ := hT L hL
  set m : ℝ := max (2 * y) (2 / y) + 1 with hm
  have hm1 : 1 ≤ m := by
    have : 0 ≤ max (2 * y) (2 / y) := le_trans (by positivity) (le_max_left _ _)
    linarith
  have hm2 : 2 * y ≤ m := by linarith [le_max_left (2 * y) (2 / y)]
  have hm3 : m⁻¹ ≤ y / 2 := by
    have h2 : 2 / y ≤ m := by linarith [le_max_right (2 * y) (2 / y)]
    have hpos : 0 < 2 / y := by positivity
    calc m⁻¹ ≤ (2 / y)⁻¹ := inv_anti₀ hpos h2
      _ = y / 2 := by rw [inv_div]
  set D : ℝ := max (2 * L) (100 / v₀) with hD
  obtain ⟨a₀, u₅, hu₅, H⟩ := h m hm1 D
  set uL : ℝ := exp (-exp (1 / L)) with huL
  refine ⟨a₀, min (min u₅ (y / 8)) uL, lt_min (lt_min hu₅ (by positivity)) (exp_pos _), ?_⟩
  intro u hu hu' s t I hI hsub hl1 hl2 W hW1 hW2
  have hu5 : u < u₅ := lt_of_lt_of_le hu' (le_trans (min_le_left _ _) (min_le_left _ _))
  have huy : u < y / 8 := lt_of_lt_of_le hu' (le_trans (min_le_left _ _) (min_le_right _ _))
  have huL' : u < uL := lt_of_lt_of_le hu' (min_le_right _ _)
  have hts : 0 < t - s := lt_of_lt_of_le (by positivity) hl1
  have hIoo : Ioo s t ⊆ I := by
    simp only [mem_insert_iff, mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact Ioo_subset_Icc_self
    · exact Ioo_subset_Ico_self
    · exact Ioo_subset_Ioc_self
    · exact subset_rfl
  have hIcc : I ⊆ Icc s t := by
    simp only [mem_insert_iff, mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact subset_rfl
    · exact Ico_subset_Icc_self
    · exact Ioc_subset_Icc_self
    · exact Ioo_subset_Icc_self
  have hsub' : Ioo s t ⊆ Ioo (y - 4 * u) (y + 4 * u) := hIoo.trans hsub
  rw [Set.Ioo_subset_Ioo_iff (by linarith)] at hsub'
  obtain ⟨hs, ht⟩ := hsub'
  have hxm : m⁻¹ ≤ s := by linarith
  have hym : t ≤ m := by linarith
  have hc1 : y - 4 * u < (s + t) / 2 := by linarith
  have hc2 : (s + t) / 2 < y + 4 * u := by linarith
  have hDens : ∀ v : ℝ, u ≤ v → v ≤ 1 / 30 → ∀ s' t' : ℝ,
      ∀ J ∈ ({Icc s' t', Ico s' t', Ioc s' t', Ioo s' t'} : Set (Set ℝ)),
      J ⊆ Ioo ((s + t) / 2 - 20 * v) ((s + t) / 2 + 20 * v) → v / 100 ≤ t' - s' →
      t' - s' ≤ 40 * v → ν v⁻¹ J ≤ D * (t' - s') := by
    intro v hv1 _ s' t' J hJ hJsub hl1' hl2'
    have hv : 0 < v := lt_of_lt_of_le hu hv1
    have hts' : 0 < t' - s' := lt_of_lt_of_le (by positivity) hl1'
    by_cases hvv : v < v₀
    · have hsubJ : J ⊆ Ioo (y - 24 * v) (y + 24 * v) := by
        refine hJsub.trans (Ioo_subset_Ioo ?_ ?_) <;> linarith
      have hb := (hT' v hv hvv).2 s' t' J hJ hsubJ hl1' (by linarith)
      have h1 : ν v⁻¹ J ≤ 2 * L * (t' - s') := by
        have := (abs_le.mp hb).2; linarith
      have h2 : 2 * L * (t' - s') ≤ D * (t' - s') :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hts'.le
      linarith
    · push Not at hvv
      have h1 := hν1 v⁻¹ J
      have h2 : 1 ≤ 100 / v₀ * (t' - s') := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hv₀]; linarith
      have h3 : 100 / v₀ * (t' - s') ≤ D * (t' - s') :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hts'.le
      linarith
  have hmain := H u hu hu5 s t hxm hym hl1 hl2 hDens W hW1 hW2
  have hmono : hit (exp W) u⁻¹ I ≤ hit (exp W) u⁻¹ (Icc s t) :=
    hmono _ _ _ _ hIcc
  have hlu : log u < -exp (1 / L) := by
    have := Real.log_lt_log hu huL'
    rwa [huL, Real.log_exp] at this
  have hlogZ : exp (1 / L) < log u⁻¹ := by rw [Real.log_inv]; linarith
  have hlogpos : 0 < log u⁻¹ := lt_trans (exp_pos _) hlogZ
  have hll : 1 / L < log (log u⁻¹) := by
    have := Real.log_lt_log (exp_pos _) hlogZ
    rwa [Real.log_exp] at this
  have hLll : 1 ≤ L * log (log u⁻¹) := by
    have := mul_lt_mul_of_pos_left hll hL
    rw [mul_one_div_cancel hL.ne'] at this; linarith
  have hadd : (t - s) / log u⁻¹ ≤ L * (t - s) * log (log u⁻¹) / log u⁻¹ := by
    apply div_le_div_of_nonneg_right _ hlogpos.le
    nlinarith [mul_le_mul_of_nonneg_left hLll hts.le]
  linarith

theorem main_gen (l : ℝ → ℝ) (F a : Finset ℕ → ℝ) (P : ℝ → Finset ℕ) (M : ℝ → ℝ)
    (ν : ℝ → Set ℝ → ℝ) (g : ℝ → ℝ → Set ℝ → ℝ)
    (hl : ∀ t, l t = -log (1 - 1 / t)) (hF : ∀ D, F D = ∏ p ∈ D, ((p : ℝ) - 1))
    (haE : ∀ D, a D = ∑ p ∈ D, l p) (hP : ∀ z, P z = Nat.primesBelow (⌊z⌋₊ + 1))
    (hM : ∀ z, M z = ∏ p ∈ P z, (1 - 1 / (p : ℝ)))
    (hν : ∀ z S, ν z S = ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0)
    (hg : ∀ Φ t B, g Φ t B = ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
      if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0)
    (h1 :
  ∀ m : ℝ, 1 ≤ m → ∀ D : ℝ, ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ → let Z := u⁻¹;
    ∀ x y : ℝ, m⁻¹ ≤ x → y ≤ m → u / 100 ≤ y - x → y - x ≤ 8 * u →
    (∀ v : ℝ, u ≤ v → v ≤ 1 / 30 → ∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
      J ⊆ Ioo ((x + y) / 2 - 20 * v) ((x + y) / 2 + 20 * v) → v / 100 ≤ t - s → t - s ≤ 40 * v →
      ν v⁻¹ J ≤ D * (t - s)) →
    ∀ W : ℤ, a₀ * log Z ≤ W → W ≤ 3 * log Z / log (log Z) * log Z →
      M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g (exp W) p (Icc x y) ≤
        2 * (M Z * ∫ t in (31 : ℝ)..(Z ^ (0.7 : ℝ) + log Z ^ 3),
          g (exp W) t (Icc (x - (y - x) / 20) (y + (y - x) / 20)) / log t) + (y - x) / log Z
    )
    (h2 :
  ∀ m : ℝ, 1 ≤ m → ∀ τ : ℚ, 0 < τ → τ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ L₀ : ℚ, 0 < L₀ →
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ j₁ : ℕ, ∀ j₀ : ℕ, j₁ ≤ j₀ → ∀ y : ℝ, m⁻¹ ≤ y → y ≤ m →
  ¬((∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) → F C ≤ exp (1.9 * j₀) →
      1 / (j₀ * F C * (1 + log (F C))) ≤ |y - a C|) ∧
    ∀ j : ℕ, j₀ ≤ j → j ≤ 2 * j₀ →
      let Z := exp j; let u := Z⁻¹; let Φ := Z / log Z ^ 2; let T := Z ^ (0.7 : ℝ);
      (∀ x : ℝ, |x - y| < 24 * u → ν Z {x} ≤ ε * u / 2) ∧
      (∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        J ⊆ Ioo (y - 24 * u) (y + 24 * u) → u / 100 ≤ t - s → t - s ≤ 48 * u →
        |ν Z J - L₀ * (t - s)| ≤ δ * L₀ * (t - s)) ∧
      ∀ s t : ℝ, ∀ I ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
        let A := M Z * ∫ r in (31 : ℝ)..T, g Φ r I / log r;
        A ≤ 0.75 * L₀ * (t - s) ∧ τ * L₀ * (t - s) ≤ M Z * ∑ p ∈ P T with 31 ≤ p, g Φ p I - A)
    )
    (h3 : ∃ β : ℝ, β < 4 / 7 ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x h : ℝ, x₀ ≤ x → x ^ β ≤ h → h ≤ 3 * x ^ β →
      (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + ε) * h / log x)
    (h4 :
  let V := fun s t : ℝ => ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ))
  let Q := fun y L : ℝ => ∀ κ > 0, ∃ v₀ > 0, ∀ v : ℝ, 0 < v → v < v₀ →
    (∀ x, |x - y| < 24 * v → ν v⁻¹ {x} ≤ κ * v) ∧
    ∀ s t, ∀ J ∈ V s t, J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s →
    t - s ≤ 48 * v → |ν v⁻¹ J - L * (t - s)| ≤ κ * (t - s)
  (∀ f, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo 0 1 → 0 < D →
    HasDerivWithinAt f D (Icc 0 1) x → Q (-log x) (x * D)) ∧
  ((∃ β : ℝ, β < 4 / 7 ∧ ∀ ε > 0, ∃ x₀, ∀ x h : ℝ, x₀ ≤ x → x ^ β ≤ h → h ≤ 3 * x ^ β →
    (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + ε) * h / log x) →
  ∀ y L, 0 < y → 0 < L → Q y L →
  (∃ a₀ u₅, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ → let Z := u⁻¹;
    ∀ s t, ∀ I ∈ V s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    ∀ W : ℤ, a₀ * log Z ≤ W → W ≤ 3 * log Z / log (log Z) * log Z →
    M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g (exp W) p I ≤
    2 * (M Z * ∫ r in (31 : ℝ)..(Z ^ (0.7 : ℝ) + log Z ^ 3),
    g (exp W) r (Icc (s - (t - s) / 20) (t + (t - s) / 20)) / log r) +
    L * (t - s) * log (log Z) / log Z) →
  ∃ c > 0, ∃ j₁ : ℕ, ∀ j ≥ j₁,
    let Z := exp j; let u := Z⁻¹; let Φ := Z / log Z ^ 2; let T := Z ^ (0.7 : ℝ);
    ∀ s t, ∀ I ∈ V s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    let A := M Z * ∫ r in (31 : ℝ)..T, g Φ r I / log r;
    A ≤ 0.7 * L * (t - s) ∧ c * L * (t - s) ≤ M Z * ∑ p ∈ P T with 31 ≤ p, g Φ p I - A)
    )
    (hSep : ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x < 1 →
      HasDerivWithinAt f D (Set.Icc 0 1) x →
      ∃ c > 0, ∀ d : ℕ, 0 < d → c / ((d : ℝ) * (1 + Real.log (d : ℝ))) < |(d.totient : ℝ) / d - x|)
    (hEnd : ∀ f : ℝ → ℝ, Erdos50.IsDistributionOfPhiRatio f →
      (∀ D : ℝ, HasDerivWithinAt f D (Set.Icc 0 1) 0 → D ≤ 0) ∧
      (∀ D : ℝ, ¬ HasDerivWithinAt f D (Set.Icc 0 1) 1))
    (f : ℝ → ℝ) (hf : Erdos50.IsDistributionOfPhiRatio f) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (D : ℝ) (hD : D > 0) (hd : HasDerivWithinAt f D (Set.Icc 0 1) x) : False := by
  obtain ⟨hTr, hR1⟩ := h4
  obtain ⟨h0, h1'⟩ := hEnd f hf
  by_cases hx0 : x = 0
  · subst hx0; exact absurd (h0 D hd) (not_le.mpr hD)
  by_cases hx1 : x = 1
  · subst hx1; exact h1' D hd
  have hxI : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
  have hy : 0 < -log x := by have := Real.log_neg hxI.1 hxI.2; linarith
  have hL : 0 < x * D := mul_pos hxI.1 hD
  have hT := hTr f hf x D hxI hD hd
  have hS := HSLat_gen ν (fun Φ Z B => M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g Φ p B)
    (fun Φ Z B => M Z * ∫ r in (31 : ℝ)..(Z ^ (0.7 : ℝ) + log Z ^ 3), g Φ r B / log r)
    (nu_le_one_gen F a P M ν hF hP hM hν)
    (fun Φ Z B B' h => hit_mono_gen l F a P M g hF hP hM hg Φ Z h) h1 hy hL hT
  have hR := hR1 h3 (-log x) (x * D) hy hL hT hS
  obtain ⟨c, hc, hsep⟩ := hSep f hf x D hxI.2 hd
  have hex : exp (-(-log x)) = x := by rw [neg_neg, Real.exp_log hxI.1]
  have hsep' : ∀ d : ℕ, 0 < d →
      c / (d * (1 + log d)) < |(Nat.totient d : ℝ) / d - exp (-(-log x))| := by
    intro d hd0; rw [hex]; exact hsep d hd0
  exact propUw_gen ν F a
    (fun Z I => M Z * ∫ r in (31 : ℝ)..(Z ^ (0.7 : ℝ)), g (Z / log Z ^ 2) r I / log r)
    (fun Z I => M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g (Z / log Z ^ 2) p I)
    (one_le_F_gen F hF) h2 (-log x) (x * D) hy hL hT hR (P3_gen l F a hl hF haE (-log x) hy c hc hsep')



/-- (H-SL^U'): for R' = [1/m, m] and every density bound D there are a0, u5 > 0 such that for every scale
u < u5 (Z = 1/u) and every closed window I = [x, y] in R' with u/100 <= |I| <= 8u around whose centre c the
measures have density at most D (nu_{1/v}(J) <= D |J| for all u <= v <= 1/30 and all intervals J in
(c - 20v, c + 20v) with v/100 <= |J| <= 40v), and every integer W in [a0 log Z, V*(u) log Z],
V* = 3 log Z / log log Z: the realised super-light hit mass (hit primes 31 <= p <= Z^0.7, rule phi(H) >= e^W)
is at most twice the compensator over 31 <= t <= Z^0.7 + (log Z)^3 on I+ (concentric, length 1.1|I|), plus
|I| / log Z. -/
def H1 : Prop :=
  let l : ℝ → ℝ := fun t => -log (1 - 1 / t)
  let F : Finset ℕ → ℝ := fun D => ∏ p ∈ D, ((p : ℝ) - 1)
  let a : Finset ℕ → ℝ := fun D => ∑ p ∈ D, l p
  let P : ℝ → Finset ℕ := fun z => Nat.primesBelow (⌊z⌋₊ + 1)
  let M : ℝ → ℝ := fun z => ∏ p ∈ P z, (1 - 1 / (p : ℝ))
  let ν : ℝ → Set ℝ → ℝ := fun z S => ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0
  let g : ℝ → ℝ → Set ℝ → ℝ := fun Φ t B => ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
    if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0
  ∀ m : ℝ, 1 ≤ m → ∀ D : ℝ, ∃ a₀ u₅ : ℝ, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ → let Z := u⁻¹;
    ∀ x y : ℝ, m⁻¹ ≤ x → y ≤ m → u / 100 ≤ y - x → y - x ≤ 8 * u →
    (∀ v : ℝ, u ≤ v → v ≤ 1 / 30 → ∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
      J ⊆ Ioo ((x + y) / 2 - 20 * v) ((x + y) / 2 + 20 * v) → v / 100 ≤ t - s → t - s ≤ 40 * v →
      ν v⁻¹ J ≤ D * (t - s)) →
    ∀ W : ℤ, a₀ * log Z ≤ W → W ≤ 3 * log Z / log (log Z) * log Z →
      M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g (exp W) p (Icc x y) ≤
        2 * (M Z * ∫ t in (31 : ℝ)..(Z ^ (0.7 : ℝ) + log Z ^ 3),
          g (exp W) t (Icc (x - (y - x) / 20) (y + (y - x) / 20)) / log t) + (y - x) / log Z

/-- (H-exc^U_w): for R = [1/m, m] and rational tau in (0, 1] there is delta > 0, and for rational L0 > 0 there are
eps in (0, 1) and j1, such that for no j0 >= j1 and y in R do (S) and, for every integer j in [j0, 2 j0] with
Z = e^j, u = 1/Z, (A), (D), (B), (X) all hold. el_j: rule phi(H) >= Z/(log Z)^2, hit primes and compensator
both over 31 <= t <= Z^0.7. Windows: intervals of any of the four endpoint types. -/
def H2 : Prop :=
  let l : ℝ → ℝ := fun t => -log (1 - 1 / t)
  let F : Finset ℕ → ℝ := fun D => ∏ p ∈ D, ((p : ℝ) - 1)
  let a : Finset ℕ → ℝ := fun D => ∑ p ∈ D, l p
  let P : ℝ → Finset ℕ := fun z => Nat.primesBelow (⌊z⌋₊ + 1)
  let M : ℝ → ℝ := fun z => ∏ p ∈ P z, (1 - 1 / (p : ℝ))
  let ν : ℝ → Set ℝ → ℝ := fun z S => ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0
  let g : ℝ → ℝ → Set ℝ → ℝ := fun Φ t B => ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
    if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0
  ∀ m : ℝ, 1 ≤ m → ∀ τ : ℚ, 0 < τ → τ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∀ L₀ : ℚ, 0 < L₀ →
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ j₁ : ℕ, ∀ j₀ : ℕ, j₁ ≤ j₀ → ∀ y : ℝ, m⁻¹ ≤ y → y ≤ m →
  ¬((∀ C : Finset ℕ, (∀ p ∈ C, p.Prime) → F C ≤ exp (1.9 * j₀) →
      1 / (j₀ * F C * (1 + log (F C))) ≤ |y - a C|) ∧
    ∀ j : ℕ, j₀ ≤ j → j ≤ 2 * j₀ →
      let Z := exp j; let u := Z⁻¹; let Φ := Z / log Z ^ 2; let T := Z ^ (0.7 : ℝ);
      (∀ x : ℝ, |x - y| < 24 * u → ν Z {x} ≤ ε * u / 2) ∧
      (∀ s t : ℝ, ∀ J ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        J ⊆ Ioo (y - 24 * u) (y + 24 * u) → u / 100 ≤ t - s → t - s ≤ 48 * u →
        |ν Z J - L₀ * (t - s)| ≤ δ * L₀ * (t - s)) ∧
      ∀ s t : ℝ, ∀ I ∈ ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ)),
        I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
        let A := M Z * ∫ r in (31 : ℝ)..T, g Φ r I / log r;
        A ≤ 0.75 * L₀ * (t - s) ∧ τ * L₀ * (t - s) ≤ M Z * ∑ p ∈ P T with 31 ≤ p, g Φ p I - A)

/-- Short intervals, upper bound (implied by Guth-Maynard Cor. 1.3 with beta = 0.57): some exponent beta < 4/7
such that pi(x + h) - pi(x) <= (1 + eps) h / log x for x^beta <= h <= 3 x^beta and x large. -/
def H3 : Prop :=
  ∃ β : ℝ, β < 4 / 7 ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, ∀ x h : ℝ, x₀ ≤ x → x ^ β ≤ h → h ≤ 3 * x ^ β →
    (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + ε) * h / log x

/-- Core = FlatTransfer and CoreR1'. FlatTransfer: if the distribution function f of phi(n)/n has a positive
derivative D at x in (0, 1), the transfer bounds Q hold at -log x with density x D. CoreR1' (Theorem R1): given
ShortPNT, a point y > 0, L > 0, the transfer bounds Q y L and the pointwise (H-SL) at y with A1, there are c > 0
and j1 such that at every level Z = e^j, j >= j1, every window I of W(1/Z, y) has A^el(I) <= 0.7 L|I| and
X^el(I) >= c L|I|. -/
def H4 : Prop :=
  let l := fun t : ℝ => -log (1 - 1 / t)
  let F := fun D : Finset ℕ => ∏ p ∈ D, ((p : ℝ) - 1)
  let a := fun D : Finset ℕ => ∑ p ∈ D, l p
  let P := fun z : ℝ => Nat.primesBelow (⌊z⌋₊ + 1)
  let M := fun z : ℝ => ∏ p ∈ P z, (1 - 1 / (p : ℝ))
  let ν := fun (z : ℝ) (S : Set ℝ) => ∑ D ∈ (P z).powerset, if a D ∈ S then M z / F D else 0
  let g := fun (Φ t : ℝ) (B : Set ℝ) => ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
    if Φ ≤ F D * (t - 1) ∧ a D + l t ∈ B then 1 / (F D * (t - 1)) else 0
  let V := fun s t : ℝ => ({Icc s t, Ico s t, Ioc s t, Ioo s t} : Set (Set ℝ))
  let Q := fun y L : ℝ => ∀ κ > 0, ∃ v₀ > 0, ∀ v : ℝ, 0 < v → v < v₀ →
    (∀ x, |x - y| < 24 * v → ν v⁻¹ {x} ≤ κ * v) ∧
    ∀ s t, ∀ J ∈ V s t, J ⊆ Ioo (y - 24 * v) (y + 24 * v) → v / 100 ≤ t - s →
    t - s ≤ 48 * v → |ν v⁻¹ J - L * (t - s)| ≤ κ * (t - s)
  (∀ f, Erdos50.IsDistributionOfPhiRatio f → ∀ x D : ℝ, x ∈ Ioo 0 1 → 0 < D →
    HasDerivWithinAt f D (Icc 0 1) x → Q (-log x) (x * D)) ∧
  ((∃ β : ℝ, β < 4 / 7 ∧ ∀ ε > 0, ∃ x₀, ∀ x h : ℝ, x₀ ≤ x → x ^ β ≤ h → h ≤ 3 * x ^ β →
    (Nat.primeCounting ⌊x + h⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ (1 + ε) * h / log x) →
  ∀ y L, 0 < y → 0 < L → Q y L →
  (∃ a₀ u₅, 0 < u₅ ∧ ∀ u : ℝ, 0 < u → u < u₅ → let Z := u⁻¹;
    ∀ s t, ∀ I ∈ V s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    ∀ W : ℤ, a₀ * log Z ≤ W → W ≤ 3 * log Z / log (log Z) * log Z →
    M Z * ∑ p ∈ P (Z ^ (0.7 : ℝ)) with 31 ≤ p, g (exp W) p I ≤
    2 * (M Z * ∫ r in (31 : ℝ)..(Z ^ (0.7 : ℝ) + log Z ^ 3),
    g (exp W) r (Icc (s - (t - s) / 20) (t + (t - s) / 20)) / log r) +
    L * (t - s) * log (log Z) / log Z) →
  ∃ c > 0, ∃ j₁ : ℕ, ∀ j ≥ j₁,
    let Z := exp j; let u := Z⁻¹; let Φ := Z / log Z ^ 2; let T := Z ^ (0.7 : ℝ);
    ∀ s t, ∀ I ∈ V s t, I ⊆ Ioo (y - 4 * u) (y + 4 * u) → u / 100 ≤ t - s → t - s ≤ 8 * u →
    let A := M Z * ∫ r in (31 : ℝ)..T, g Φ r I / log r;
    A ≤ 0.7 * L * (t - s) ∧ c * L * (t - s) ≤ M Z * ∑ p ∈ P T with 31 ≤ p, g Φ p I - A)

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos50.erdos_50 := by
  intro h1 h2 h3 h4 f hf
  rintro ⟨x, hx, D, hD, hd⟩
  exact main_gen (fun t => -log (1 - 1 / t)) (fun D => ∏ p ∈ D, ((p : ℝ) - 1))
    (fun D => ∑ p ∈ D, -log (1 - 1 / (p : ℝ))) (fun z => Nat.primesBelow (⌊z⌋₊ + 1))
    (fun z => ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - 1 / (p : ℝ)))
    (fun z S => ∑ D ∈ (Nat.primesBelow (⌊z⌋₊ + 1)).powerset,
      if (∑ p ∈ D, -log (1 - 1 / (p : ℝ))) ∈ S
        then (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 - 1 / (p : ℝ))) / ∏ p ∈ D, ((p : ℝ) - 1) else 0)
    (fun Φ t B => ∑ D ∈ (Nat.primesBelow ⌈t⌉₊).powerset,
      if Φ ≤ (∏ p ∈ D, ((p : ℝ) - 1)) * (t - 1) ∧ (∑ p ∈ D, -log (1 - 1 / (p : ℝ))) + -log (1 - 1 / t) ∈ B
        then 1 / ((∏ p ∈ D, ((p : ℝ) - 1)) * (t - 1)) else 0)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) h1 h2 h3 h4
    (fun f hf x D hx hd => sep_of_flat hf hx hd) (fun f hf => endpoints hf) f hf x hx D hD hd

end OMA.R_Erdos50_erdos_50_R3
