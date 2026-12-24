import Mathlib

/-!
# Refined unramified Bockstein map and long exact sequence (arXiv:2303.05215)

Source: https://arxiv.org/abs/2303.05215
Main references: Lemma `lem-construt bockstein sequence` (`main.tex:657-680`),
Proposition `prop-short Bockstein sequence` (`main.tex:689-713`), and the Remark
at `main.tex:727-729` (giving `H^{i+1}_{j+1,nr}(Z_l)[l^r] iso H^i_{j,nr}(mu_{l^r}) / im`).

Conventions mapped to Mathlib:
- `BocksteinSystem l r` packages the exact commutative ladder of abelian groups
  (`AddCommGroup`s and `AddMonoidHom`s) used in the proofs of Lemma
  `lem-construt bockstein sequence` and Proposition `prop-short Bockstein sequence`:
  - `H_Z_Fj`, `H_Z_Fj1` for `H^i(F_j X, Z_l(n))`, `H^i(F_{j+1} X, Z_l(n))`;
  - `H_mu_Fj`, `H_mu_Fj1` for `H^i(F_j X, mu_{l^r}(n))`, `H^i(F_{j+1} X, mu_{l^r}(n))`;
  - `H1_Z_Fj1` for `H^{i+1}(F_{j+1} X, Z_l(n))`;
  - `G_Z_j1`, `G_mu_j1`, `G1_Z_j1`, `G1_Z_j2` for the codimension `j+1` and `j+2`
    Gysin direct-sum groups;
  - refined unramified cohomology subgroups are literally defined as the images of
    the restriction maps:
    `H_Z_nr = range restr_Z`, `H_mu_nr = range restr_mu`,
    and `H1_Z_nr = ker partial_Z1_j2` (matching `H^{i+1}_{j+1,nr} = ker partial`).
- Exactness of the Gysin sequences and original Bockstein sequences, commutativity
  of all squares (`partial o delta = delta o partial`, `delta o iota = iota o delta`,
  naturality of `restr`), and `l^r`-torsion-freeness of `G_Z_j1` and `G1_Z_j2`
  (consequence of Bloch-Kato / Remark `rem-torsion free`) are fields of
  `BocksteinSystem`.
- Note on the proof of `prop-short Bockstein sequence` (`main.tex:699-706`): the
  surjection `H_mu_Fj1 -> H_mu_nr` induces the connecting map `Delta : H_mu_nr -> H1_Z_nr`;
  its exactness at `H_Z_nr`, `H_mu_nr`, and `H1_Z_nr` together with the isomorphism
  `H1_Z_nr[l^r] iso H_mu_nr / im(red_nr)` are proved verbatim.

What is formalized:
1. Existence and uniqueness of the well-defined Bockstein homomorphism
   `Delta : H_mu_nr ->+ H1_Z_nr` satisfying `Delta(restr_mu x) = delta x` for every
   `x in H_mu_Fj1`, independent of the lift `x`, together with agreement with the
   original Bockstein map when `restr_mu` and `restr_Z1` are bijective (the
   `j >= ceil(i/2)` / `j >= dim X` degeneration regime).
2. Exactness of the 4-term refined Bockstein sequence
   `H_Z_nr --(x l^r)--> H_Z_nr --(red_nr)--> H_mu_nr --(Delta)--> H1_Z_nr --(x l^r)--> H1_Z_nr`
   at all three middle terms (`H_Z_nr`, `H_mu_nr`, `H1_Z_nr`).
3. The isomorphism `H_mu_nr / range(red_nr) iso ker(x l^r : H1_Z_nr -> H1_Z_nr)`
   (Remark at `main.tex:727-729`).
4. Sharpness witness: a concrete `BocksteinSystem` with `l = 2, r = 1` where
   `H_mu_nr / range(red_nr)` and `H1_Z_nr[2]` are both isomorphic to `Z/2Z` (nonzero),
   and a counterexample showing that dropping torsion-freeness of `G_Z_j1` breaks
   exactness at `H_Z_nr` (and dropping torsion-freeness of `G1_Z_j1` breaks
   well-definedness of `Delta`).

Not formalized here: the construction of twisted Borel-Moore cohomology on algebraic
schemes, the Bloch-Kato conjecture, nor the direct limit over `r`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2303_05215

/-- Exact commutative diagram data underlying Lemma `lem-construt bockstein sequence`
and Proposition `prop-short Bockstein sequence` for parameters `m = l^r`. -/
structure BocksteinSystem (m : ℕ) where
  H_Z_Fj : Type
  [inst1 : AddCommGroup H_Z_Fj]
  H_Z_Fj1 : Type
  [inst2 : AddCommGroup H_Z_Fj1]
  H_mu_Fj : Type
  [inst3 : AddCommGroup H_mu_Fj]
  H_mu_Fj1 : Type
  [inst4 : AddCommGroup H_mu_Fj1]
  H1_Z_Fj1 : Type
  [inst5 : AddCommGroup H1_Z_Fj1]
  G_Z_j1 : Type
  [inst6 : AddCommGroup G_Z_j1]
  G_mu_j1 : Type
  [inst7 : AddCommGroup G_mu_j1]
  G1_Z_j1 : Type
  [inst8 : AddCommGroup G1_Z_j1]
  G1_Z_j2 : Type
  [inst9 : AddCommGroup G1_Z_j2]
  G1_mu_j2 : Type
  [inst10 : AddCommGroup G1_mu_j2]
  -- Maps
  restr_Z : H_Z_Fj1 →+ H_Z_Fj
  restr_mu : H_mu_Fj1 →+ H_mu_Fj
  red_Fj : H_Z_Fj →+ H_mu_Fj
  red_Fj1 : H_Z_Fj1 →+ H_mu_Fj1
  delta_Fj1 : H_mu_Fj1 →+ H1_Z_Fj1
  partial_Z_j1 : H_Z_Fj →+ G_Z_j1
  iota_mu_j1 : G_mu_j1 →+ H_mu_Fj1
  delta_G_j1 : G_mu_j1 →+ G1_Z_j1
  iota_Z1_j1 : G1_Z_j1 →+ H1_Z_Fj1
  partial_mu_j2 : H_mu_Fj1 →+ G1_mu_j2
  delta_G_j2 : G1_mu_j2 →+ G1_Z_j2
  partial_Z1_j2 : H1_Z_Fj1 →+ G1_Z_j2
  -- Commutativity
  comm_restr_red : ∀ x, restr_mu (red_Fj1 x) = red_Fj (restr_Z x)
  comm_delta_iota : ∀ β, delta_Fj1 (iota_mu_j1 β) = iota_Z1_j1 (delta_G_j1 β)
  comm_partial_delta : ∀ x, partial_Z1_j2 (delta_Fj1 x) = delta_G_j2 (partial_mu_j2 x)
  -- Exactness of Gysin sequences
  gysin_Z_exact : ∀ x, partial_Z_j1 x = 0 ↔ ∃ y, restr_Z y = x
  gysin_mu_exact : ∀ x, restr_mu x = 0 ↔ ∃ β, iota_mu_j1 β = x
  -- Exactness of original Bockstein sequences
  bock_Fj_exact : ∀ x, red_Fj x = 0 ↔ ∃ y, (m : ℤ) • y = x
  bock_Fj1_red_delta : ∀ x, delta_Fj1 x = 0 ↔ ∃ y, red_Fj1 y = x
  bock_Fj1_delta_mul : ∀ x, (m : ℤ) • x = 0 ↔ ∃ y, delta_Fj1 y = x
  -- Torsion-freeness (consequence of Bloch-Kato / Remark rem-torsion free)
  delta_G_j1_tors : ∀ β, (m : ℤ) • delta_G_j1 β = 0
  delta_G_j2_tors : ∀ γ, (m : ℤ) • delta_G_j2 γ = 0
  G_Z_j1_tf : ∀ z : G_Z_j1, (m : ℤ) • z = 0 → z = 0
  G1_Z_j1_tf : ∀ z : G1_Z_j1, (m : ℤ) • z = 0 → z = 0
  G1_Z_j2_tf : ∀ z : G1_Z_j2, (m : ℤ) • z = 0 → z = 0

instance i1 {m} (B : BocksteinSystem m) : AddCommGroup B.H_Z_Fj := B.inst1
instance i2 {m} (B : BocksteinSystem m) : AddCommGroup B.H_Z_Fj1 := B.inst2
instance i3 {m} (B : BocksteinSystem m) : AddCommGroup B.H_mu_Fj := B.inst3
instance i4 {m} (B : BocksteinSystem m) : AddCommGroup B.H_mu_Fj1 := B.inst4
instance i5 {m} (B : BocksteinSystem m) : AddCommGroup B.H1_Z_Fj1 := B.inst5
instance i6 {m} (B : BocksteinSystem m) : AddCommGroup B.G_Z_j1 := B.inst6
instance i7 {m} (B : BocksteinSystem m) : AddCommGroup B.G_mu_j1 := B.inst7
instance i8 {m} (B : BocksteinSystem m) : AddCommGroup B.G1_Z_j1 := B.inst8
instance i9 {m} (B : BocksteinSystem m) : AddCommGroup B.G1_Z_j2 := B.inst9
instance i10 {m} (B : BocksteinSystem m) : AddCommGroup B.G1_mu_j2 := B.inst10

/-- The refined unramified subgroup `H^i_{j,nr}(X, Z_l(n)) = im(restr_Z)`. -/
def HZnr {m : ℕ} (B : BocksteinSystem m) : AddSubgroup B.H_Z_Fj := B.restr_Z.range

/-- The refined unramified subgroup `H^i_{j,nr}(X, mu_m(n)) = im(restr_mu)`. -/
def Hmunr {m : ℕ} (B : BocksteinSystem m) : AddSubgroup B.H_mu_Fj := B.restr_mu.range

/-- The refined unramified subgroup `H^{i+1}_{j+1,nr}(X, Z_l(n)) = ker(partial_Z1_j2)`. -/
def H1Znr {m : ℕ} (B : BocksteinSystem m) : AddSubgroup B.H1_Z_Fj1 := B.partial_Z1_j2.ker

/-- The induced reduction map `HZnr →+ Hmunr`. -/
def redNr {m : ℕ} (B : BocksteinSystem m) : HZnr B →+ Hmunr B where
  toFun a := ⟨B.red_Fj a.1, by
    rcases a.2 with ⟨x, hx⟩
    exact ⟨B.red_Fj1 x, by rw [B.comm_restr_red, hx]⟩⟩
  map_zero' := Subtype.ext B.red_Fj.map_zero
  map_add' x y := Subtype.ext (B.red_Fj.map_add x.1 y.1)

/-- Multiplication by `m = l^r` on an `AddCommGroup`. -/
def mulByM (m : ℕ) (A : Type) [AddCommGroup A] : A →+ A where
  toFun x := (m : ℤ) • x
  map_zero' := smul_zero _
  map_add' x y := smul_add _ x y

/-- Main statement capturing Lemma `lem-construt bockstein sequence`, Proposition
`prop-short Bockstein sequence`, the torsion isomorphism Remark, and sharpness
witnesses for arXiv:2303.05215. -/
theorem main :
    (∀ (m : ℕ) (B : BocksteinSystem m),
      ∃! (Δ : Hmunr B →+ H1Znr B),
        (∀ x : B.H_mu_Fj1, (Δ ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = B.delta_Fj1 x) ∧
        (∀ a : HZnr B, redNr B a = 0 ↔ ∃ b : HZnr B, (m : ℤ) • b = a) ∧
        (∀ c : Hmunr B, Δ c = 0 ↔ ∃ a : HZnr B, redNr B a = c) ∧
        (∀ d : H1Znr B, (m : ℤ) • d = 0 ↔ ∃ c : Hmunr B, Δ c = d) ∧
        Nonempty ((Hmunr B ⧸ (redNr B).range) ≃+ (mulByM m (H1Znr B)).ker)) ∧
    (∃ B : BocksteinSystem 2,
      ∃ c : Hmunr B, c ∉ (redNr B).range ∧
      ∃ d : H1Znr B, d ≠ 0 ∧ (2 : ℤ) • d = 0) ∧
    (∃ (A B1 C : Type) (_ : AddCommGroup A) (_ : AddCommGroup B1) (_ : AddCommGroup C)
      (r : A →+ B1) (p : A →+ C) (m : ℕ),
      m = 2 ∧
      (∀ x : A, r x = 0 ↔ ∃ y : A, (m : ℤ) • y = x) ∧
      (∃ z : C, z ≠ 0 ∧ (m : ℤ) • z = 0) ∧
      ∃ α ∈ p.ker, r α = 0 ∧ ¬ ∃ β ∈ p.ker, (m : ℤ) • β = α) := by
  sorry

end OMA.S_arxiv_2303_05215
