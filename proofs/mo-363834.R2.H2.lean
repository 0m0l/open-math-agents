import OMAReductions.R_mo_363834_R2
import Mathlib

-- Problem: mo-363834.R2.H2
-- Credit: @mjkang-estrella
-- Known: https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21_130.pdf

/-!
Proof of the circular sum conjecture for finite abelian groups of odd order, following the
Kourovka notebook solution cited above.  For an abelian group `H` of odd order, a set `A` with
more than two elements and a subgroup quotient, the arrangement is lifted fibre by fibre; the
remaining configurations are handled with a polynomial in characteristic two whose nonvanishing
is reduced to a determinant (permanent) identity and a cycle cancellation argument.  The final
theorem is `K363.final`; the statement below is a restatement of it.
-/

section
/-! Definitions shared by all parts of the proof. -/

namespace K363
open Finset
open scoped Classical

/-- The registered conclusion: a cyclic ordering with pairwise distinct adjacent sums. -/
def Rainbow {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

/-- No involutions. -/
def Odd2 (Y : Type*) [AddCommGroup Y] : Prop := ∀ y : Y, y + y = 0 → y = 0

/-- Abstract fibre data.  `Y` is the label group `H/K`, `m y` the size of the fibre over `y`,
`ρ y e i` the coefficient of the basis vector `y_i = χ^i 1_{A_y}` in `χ^e 1_{A_y}`. -/
structure Cfg (k Y : Type) [Field k] [AddCommGroup Y] where
  m : Y → ℕ
  ρ : Y → ℕ → ℕ → k
  ρ_lt : ∀ y e i, e < m y → ρ y e i = if i = e then 1 else 0
  ρ_out : ∀ y e i, m y ≤ i → ρ y e i = 0
  ρ_bot : ∀ y, 0 < m y → ρ y (m y) 0 ≠ 0

variable {k Y : Type} [Field k] [AddCommGroup Y]

/-- Basis vertices `y_i`, `i < m y`: `v.1` is the label and `(v.2 : ℕ)` the level. -/
abbrev Cfg.V (C : Cfg k Y) : Type := Σ y : Y, Fin (C.m y)

/-- Labels present at level `j`. -/
noncomputable def Cfg.D [Fintype Y] (C : Cfg k Y) (j : ℕ) : Finset Y :=
  univ.filter fun y => j < C.m y

/-- A choice of modes, allowed marks and number of marks.  Modes are indexed by the basis
vertices themselves (the mode of `x` is the one that leaves `x` in the intended cycle). -/
structure Plan (C : Cfg k Y) where
  hue : C.V → Y
  pow : C.V → ℕ
  /-- `ε y y'`: a mark is allowed at the endpoint of label `y` opposite label `y'` -/
  ε : Y → Y → Prop
  t : ℕ

variable {C : Cfg k Y}

/-- the ordinary entry of mode `x` at `v, w` is nonzero -/
def Plan.ordNZ (P : Plan C) (x v w : C.V) : Prop :=
  v.1 ≠ w.1 ∧ v.1 + w.1 = P.hue x ∧ C.ρ v.1 (P.pow x) v.2 ≠ 0 ∧ C.ρ w.1 (P.pow x) w.2 ≠ 0

/-- the marked entry of mode `x` at `v, w` -/
noncomputable def Plan.mrk (P : Plan C) (x v w : C.V) : k :=
  if v.1 + w.1 = P.hue x then
    (if P.ε v.1 w.1 then C.ρ v.1 (P.pow x + 1) v.2 * C.ρ w.1 (P.pow x) w.2 else 0) +
    (if P.ε w.1 v.1 then C.ρ v.1 (P.pow x) v.2 * C.ρ w.1 (P.pow x + 1) w.2 else 0)
  else 0

/-- the ordinary entry -/
noncomputable def Plan.ord (P : Plan C) (x v w : C.V) : MvPolynomial (Sym2 Y) k :=
  if v.1 ≠ w.1 ∧ v.1 + w.1 = P.hue x then
    MvPolynomial.X s(v.1, w.1) * MvPolynomial.C (C.ρ v.1 (P.pow x) v.2 * C.ρ w.1 (P.pow x) w.2)
  else 0

/-- the full entry `ordinary + z * marked` -/
noncomputable def Plan.W (P : Plan C) (x v w : C.V) : Polynomial (MvPolynomial (Sym2 Y) k) :=
  Polynomial.C (P.ord x v w) + Polynomial.X * Polynomial.C (MvPolynomial.C (P.mrk x v w))

/-- sum over all pairs of bijections: the multilinear coefficient of `det (∑ x_M N_M)` -/
noncomputable def Sall {M V R : Type*} [Fintype M] [Fintype V] [CommRing R]
    (N : M → V → V → R) : R :=
  ∑ σ : M ≃ V, ∑ τ : M ≃ V, ∏ x, N x (σ x) (τ x)

/-- the edges `σ x → τ x` form a single directed cycle -/
def Conn {M V : Type*} (σ τ : M ≃ V) : Prop :=
  ∀ U : Set V, (∀ x, σ x ∈ U → τ x ∈ U) → U = ∅ ∨ U = Set.univ

/-- The cycle polynomial of the plan does not vanish (`N₀` is half of the root mode `x₀`). -/
def Plan.HamNZ [Fintype Y] (P : Plan C) : Prop :=
  ∃ (x₀ : C.V) (N₀ : C.V → C.V → Polynomial (MvPolynomial (Sym2 Y) k)),
    (∀ v w, N₀ v w + N₀ w v = P.W x₀ v w) ∧ Sall (Function.update P.W x₀ N₀) ≠ 0

/-- Stages of the intended cycle.  Stage `i < R` has the vertices `sv v = i`, is entered at `en i`
and left to `en (i+1)`; the leaving edge is marked iff `mkd i`.  The mode `x` belongs to the stage
of the vertex `x`. -/
structure Chain (P : Plan C) where
  R : ℕ
  two_le : 2 ≤ R
  sv : C.V → ℕ
  en : ℕ → C.V
  mkd : ℕ → Prop
  sv_lt : ∀ v, sv v < R
  sv_en : ∀ i, i < R → sv (en i) = i
  en_R : en R = en 0
  t_eq : ((range R).filter mkd).card = P.t

/-- the oriented cycle `σ x → τ x` with marked set `S` follows the stages -/
def Chain.Good {P : Plan C} (Ch : Chain P) (σ τ : C.V ≃ C.V) (S : Finset C.V) : Prop :=
  ∀ x, Ch.sv (σ x) = Ch.sv x ∧
    ((Ch.sv (τ x) = Ch.sv x ∧ x ∉ S) ∨
     (τ x = Ch.en (Ch.sv x + 1) ∧ (x ∈ S ↔ Ch.mkd (Ch.sv x))))

/-- stage `i` has an admissible path `p 0 = en i, …, p n`, edge `p j → p (j+1)` by mode `p j`,
and mode `p n` leaves it -/
def Chain.Local {P : Plan C} (Ch : Chain P) (i : ℕ) : Prop :=
  ∃ (n : ℕ) (p : ℕ → C.V),
    (∀ a ≤ n, ∀ b ≤ n, p a = p b → a = b) ∧
    (∀ v, Ch.sv v = i ↔ ∃ a ≤ n, p a = v) ∧ p 0 = Ch.en i ∧
    (∀ a < n, P.ordNZ (p a) (p a) (p (a + 1))) ∧
    (Ch.mkd i → P.mrk (p n) (p n) (Ch.en (i + 1)) ≠ 0) ∧
    (¬ Ch.mkd i → P.ordNZ (p n) (p n) (Ch.en (i + 1)) ∧
      ∀ x v, Ch.sv x = i → Ch.sv v = i → x ≠ p n → ¬ P.ordNZ x v (Ch.en (i + 1))) ∧
    (∀ v w, Ch.sv v = i → Ch.sv w = i → P.hue v = P.hue w → v = w) ∧
    (∀ v w : C.V, Ch.sv v = i → Ch.sv w = i → v.1 = w.1 → v = w)

/-- every contributing cycle follows the stages (in one of its two orientations) -/
def Chain.Force {P : Plan C} (Ch : Chain P) : Prop :=
  ∀ (σ τ : C.V ≃ C.V) (S : Finset C.V), Conn σ τ → S.card = P.t →
    (∀ x ∈ S, P.mrk x (σ x) (τ x) ≠ 0) → (∀ x ∉ S, P.ordNZ x (σ x) (τ x)) →
    Ch.Good σ τ S ∨ Ch.Good τ σ S

/-- `a, b` carry the second and the largest fibre (sizes `h ≤ r`), `m₀` is the third size -/
structure Tall [Fintype Y] (C : Cfg k Y) (a b : Y) (m₀ h r : ℕ) : Prop where
  ab : a ≠ b
  ma : C.m a = h
  mb : C.m b = r
  hr : h ≤ r
  mh : m₀ ≤ h
  one : 1 ≤ m₀
  le : ∀ y, y ≠ a → y ≠ b → C.m y ≤ m₀
  ex : ∃ y, y ≠ a ∧ y ≠ b ∧ C.m y = m₀

/-- rainbow cycles are available on all large levels -/
def Levels [Fintype Y] (C : Cfg k Y) : Prop := ∀ j, 3 ≤ (C.D j).card → Rainbow (C.D j)

end K363
end

section
/-! CUT: shared combinatorial lemmas. -/

namespace K363
open Finset
open scoped Classical

section Cut
variable {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y}

/-- the leg at `v` of a mode with tag `e` rises over the cut `i` / drops over it -/
def Up (e i : ℕ) (v : C.V) : Prop := e ≤ i ∧ i < v.2
def Dn (e i : ℕ) (v : C.V) : Prop := (v.2 : ℕ) ≤ i ∧ i < e

/-- The pointwise identity behind the counting at a cut: a leg counts `+f` when its tag is through
the cut and its vertex above it, `-f` in the converse case, and that difference is the difference of
the two plain indicators. -/
private lemma leg_diff {G : Type*} [AddCommGroup G] (f : Y → G) (e i : ℕ) (v : C.V) :
    (if Up e i v then f v.1 else 0) - (if Dn e i v then f v.1 else 0)
      = (if e ≤ i then f v.1 else 0) - (if (v.2 : ℕ) ≤ i then f v.1 else 0) := by
  by_cases h1 : e ≤ i
  · by_cases h2 : (v.2 : ℕ) ≤ i
    · simp [Up, Dn, h1, h2, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]
    · simp [Up, Dn, h1, h2, Nat.not_lt.mpr h1, not_le.mp h2]
  · by_cases h2 : (v.2 : ℕ) ≤ i
    · simp [Up, Dn, h1, h2, not_le.mp h1]
    · simp [Up, Dn, h1, h2]

/-- the count for a single bijection -/
private lemma half [Fintype Y] {G : Type*} [AddCommGroup G] (f : Y → G) (tag : C.V → ℕ)
    (σ : C.V ≃ C.V) (i : ℕ) :
    (∑ x, if Up (tag x) i (σ x) then f (σ x).1 else 0)
      - (∑ x, if Dn (tag x) i (σ x) then f (σ x).1 else 0)
      = (∑ x, if tag x ≤ i then f (σ x).1 else 0)
        - ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), f v.1 := by
  rw [← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun x _ => leg_diff f (tag x) i (σ x)), Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_filter]
  exact σ.sum_comp fun v => if ((v.2 : ℕ) ≤ i) then f v.1 else 0

private lemma combine {G : Type*} [AddCommGroup G] (a1 a2 b1 b2 c1 c2 d : G)
    (h1 : a1 - b1 = c1 - d) (h2 : a2 - b2 = c2 - d) :
    (a1 + a2) - (b1 + b2) = (c1 + c2) - 2 • d := by
  have h3 : (a1 - b1) + (a2 - b2) = (c1 - d) + (c2 - d) := by rw [h1, h2]
  have h4 : (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) := by abel
  have h5 : (c1 - d) + (c2 - d) = (c1 + c2) - 2 • d := by rw [two_nsmul]; abel
  rw [h4, h3, h5]

/-- equations (2), (3): with `f = 1` count, with `f = id` labels -/
theorem cut_sum [Fintype Y] {G : Type*} [AddCommGroup G] (f : Y → G) (tag : C.V → ℕ)
    (σ τ : C.V ≃ C.V) (i : ℕ) :
    ∑ x, ((if Up (tag x) i (σ x) then f (σ x).1 else 0) +
          (if Up (tag x) i (τ x) then f (τ x).1 else 0))
      - ∑ x, ((if Dn (tag x) i (σ x) then f (σ x).1 else 0) +
          (if Dn (tag x) i (τ x) then f (τ x).1 else 0))
    = ∑ x ∈ univ.filter (fun x => tag x ≤ i), (f (σ x).1 + f (τ x).1)
      - 2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), f v.1 := by
  have hsplit : ∀ x : C.V, (if tag x ≤ i then f (σ x).1 + f (τ x).1 else 0)
      = (if tag x ≤ i then f (σ x).1 else 0) + (if tag x ≤ i then f (τ x).1 else 0) := by
    intro x; split <;> simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter,
    Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib]
  exact combine _ _ _ _ _ _ _ (half f tag σ i) (half f tag τ i)

/-- a single cycle leaves every proper nonempty set, and enters it -/
theorem Conn.cross {M V : Type*} [Fintype M] [Fintype V] {σ τ : M ≃ V} (h : Conn σ τ)
    (U : Set V) (h0 : U.Nonempty) (h1 : U ≠ Set.univ) :
    (∃ x, σ x ∈ U ∧ τ x ∉ U) ∧ (∃ x, σ x ∉ U ∧ τ x ∈ U) := by
  constructor
  · by_contra hc
    push_neg at hc
    rcases h U hc with hU | hU
    · exact absurd hU (Set.nonempty_iff_ne_empty.mp h0)
    · exact h1 hU
  · by_contra hc
    push_neg at hc
    rcases h Uᶜ (fun x hx => by simpa using hc x (by simpa using hx)) with hU | hU
    · exact h1 (Set.compl_empty_iff.mp hU)
    · exact absurd (Set.compl_univ_iff.mp hU) (Set.nonempty_iff_ne_empty.mp h0)

theorem Conn.symm {M V : Type*} [Fintype M] [Fintype V] {σ τ : M ≃ V} (h : Conn σ τ) :
    Conn τ σ := by
  intro U hU
  rcases h Uᶜ (fun x hx hx' => hx (hU x hx')) with hc | hc
  · exact Or.inr (Set.compl_empty_iff.mp hc)
  · exact Or.inl (Set.compl_univ_iff.mp hc)

end Cut

/-! ### Cutting a rainbow cycle open

The enumeration of a rainbow set is transported from `Fin D.card` to `ZMod D.card`, where the
index arithmetic is a ring (this Mathlib gives `Fin n` no ring structure).  Both cut lemmas are
then the same construction `mk`, run with a start `z0` and a direction `d = 1` or `d = -1`. -/

section Cycle
variable {Y : Type*} [AddCommGroup Y] {D : Finset Y}

private lemma cast_ne_zero {n a : ℕ} [NeZero n] (ha : 0 < a) (han : a < n) :
    ((a : ℕ) : ZMod n) ≠ 0 := by
  intro hc
  have h := congrArg ZMod.val hc
  rw [ZMod.val_cast_of_lt han, ZMod.val_zero] at h
  omega

/-- `j ↦ c + j * d` with `d = 1` or `d = -1` runs over `ZMod n` exactly once as `j` runs over
the range `[0, n)`. -/
private lemma shift {n : ℕ} [NeZero n] (c d : ZMod n) (hd : d = 1 ∨ d = -1) :
    (∀ i < n, ∀ j < n, c + (i : ZMod n) * d = c + (j : ZMod n) * d → i = j) ∧
      (∀ z, ∃ i < n, c + (i : ZMod n) * d = z) := by
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> ring
  constructor
  · intro i hi j hj h
    have h1 : (i : ZMod n) * d = (j : ZMod n) * d := add_left_cancel h
    have h2 : (i : ZMod n) = (j : ZMod n) := by
      have h3 := congrArg (fun x : ZMod n => x * d) h1
      simpa [mul_assoc, hdd] using h3
    have h4 := congrArg ZMod.val h2
    rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj] at h4
  · intro z
    refine ⟨(((z - c) * d)).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_rightInverse ((z - c) * d), mul_assoc, hdd, mul_one]
    ring

/-- a rainbow set, enumerated by `ZMod D.card`: the vertices in cyclic order, with all the
`D.card` adjacent sums distinct -/
private lemma unpack_Cut (hD : 3 ≤ D.card) (hr : Rainbow D) :
    ∃ g : ZMod D.card → Y, (∀ y, y ∈ D ↔ ∃ z, g z = y) ∧ Function.Injective g ∧
      Function.Injective (fun z => g z + g (z + 1)) := by
  have : NeZero D.card := ⟨by omega⟩
  obtain ⟨f, hf⟩ := hr
  have key : ∀ z : ZMod D.card, (ZMod.finEquiv D.card).symm (z + 1)
      = finRotate D.card ((ZMod.finEquiv D.card).symm z) := by
    intro z
    rw [finRotate_apply, map_add, map_one]
  refine ⟨fun z => (f ((ZMod.finEquiv D.card).symm z) : Y), ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      exact ⟨ZMod.finEquiv D.card (f.symm ⟨y, hy⟩), by simp⟩
    · rintro ⟨z, rfl⟩
      exact (f _).2
  · intro z z' h
    exact (ZMod.finEquiv D.card).symm.injective (f.injective (Subtype.coe_injective h))
  · intro z z' h
    simp only [key] at h
    exact (ZMod.finEquiv D.card).symm.injective (hf h)

/-- the path obtained by walking the cycle from `g z0` in the direction `d` -/
private lemma mk (hD : 3 ≤ D.card) (g : ZMod D.card → Y)
    (hmem : ∀ y, y ∈ D ↔ ∃ z, g z = y) (hgi : Function.Injective g)
    (hci : Function.Injective (fun z => g z + g (z + 1)))
    (z0 d : ZMod D.card) (hd : d = 1 ∨ d = -1) :
    ∃ p : ℕ → Y, p 0 = g z0 ∧ p (D.card - 1) = g (z0 - d) ∧ p D.card = g z0 ∧
      (∀ y, y ∈ D ↔ ∃ j < D.card, p j = y) ∧
      (∀ i < D.card, ∀ j < D.card, p i = p j → i = j) ∧
      (∀ s, (∃ z, g z + g (z + 1) = s) ↔ ∃ i < D.card, p i + p (i + 1) = s) ∧
      (∀ i < D.card, ∀ j < D.card, p i + p (i + 1) = p j + p (j + 1) → i = j) := by
  have : NeZero D.card := ⟨by omega⟩
  have hform : ∃ c : ZMod D.card, ∀ i : ℕ,
      g (z0 + (i : ZMod D.card) * d) + g (z0 + ((i + 1 : ℕ) : ZMod D.card) * d)
        = g (c + (i : ZMod D.card) * d) + g (c + (i : ZMod D.card) * d + 1) := by
    rcases hd with rfl | rfl
    · refine ⟨z0, fun i => ?_⟩
      have e1 : z0 + ((i + 1 : ℕ) : ZMod D.card) * (1 : ZMod D.card)
          = z0 + (i : ZMod D.card) * 1 + 1 := by push_cast; ring
      rw [e1]
    · refine ⟨z0 - 1, fun i => ?_⟩
      have e1 : z0 + ((i + 1 : ℕ) : ZMod D.card) * (-1 : ZMod D.card)
          = z0 - 1 + (i : ZMod D.card) * (-1) := by push_cast; ring
      have e2 : z0 + (i : ZMod D.card) * (-1 : ZMod D.card)
          = z0 - 1 + (i : ZMod D.card) * (-1) + 1 := by push_cast; ring
      rw [e1, e2, add_comm]
  obtain ⟨c, hcc⟩ := hform
  refine ⟨fun j => g (z0 + (j : ZMod D.card) * d), by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : ((D.card - 1 : ℕ) : ZMod D.card) = -1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self]
      ring
    simp only [e1]
    congr 1
    ring
  · simp only [ZMod.natCast_self, zero_mul, add_zero]
  · intro y
    rw [hmem y]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨i, hi, hiz⟩ := (shift z0 d hd).2 z
      exact ⟨i, hi, by simp only [hiz]⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨_, rfl⟩
  · intro i hi j hj h
    exact (shift z0 d hd).1 i hi j hj (hgi h)
  · intro s
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨i, hi, hiz⟩ := (shift c d hd).2 z
      exact ⟨i, hi, by simp only [hcc i, hiz]⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨c + (i : ZMod D.card) * d, (hcc i).symm⟩
  · intro i hi j hj h
    simp only [hcc] at h
    exact (shift c d hd).1 i hi j hj (hci h)

theorem cut_cycle (hD : 3 ≤ D.card) (hr : Rainbow D) {t : Y} (ht : t ∈ D) (a : Y) :
    ∃ p : ℕ → Y, p 0 = t ∧ (∀ y, y ∈ D ↔ ∃ j < D.card, p j = y) ∧
      (∀ i < D.card, ∀ j < D.card, p i = p j → i = j) ∧ p D.card = t ∧ p (D.card - 1) ≠ a ∧
      (∀ i < D.card, ∀ j < D.card, p i + p (i + 1) = p j + p (j + 1) → i = j) := by
  have : NeZero D.card := ⟨by omega⟩
  obtain ⟨g, hmem, hgi, hci⟩ := unpack_Cut hD hr
  obtain ⟨z0, hz0⟩ := (hmem t).mp ht
  have h2 : (2 : ZMod D.card) ≠ 0 := by
    simpa using cast_ne_zero (n := D.card) (a := 2) (by omega) (by omega)
  have hsep : g (z0 - 1) ≠ g (z0 + 1) := by
    intro hc
    have := hgi hc
    apply h2
    linear_combination -this
  by_cases hA : g (z0 - 1) = a
  · obtain ⟨p, h0, hlast, hcyc, hcov, hinj, _, hcol⟩ := mk hD g hmem hgi hci z0 (-1) (Or.inr rfl)
    have e1 : z0 - -1 = z0 + 1 := by ring
    rw [e1] at hlast
    refine ⟨p, by rw [h0, hz0], hcov, hinj, by rw [hcyc, hz0], ?_, hcol⟩
    rw [hlast]
    intro hc
    exact hsep (hA.trans hc.symm)
  · obtain ⟨p, h0, hlast, hcyc, hcov, hinj, _, hcol⟩ := mk hD g hmem hgi hci z0 1 (Or.inl rfl)
    refine ⟨p, by rw [h0, hz0], hcov, hinj, by rw [hcyc, hz0], ?_, hcol⟩
    rw [hlast]
    exact hA

theorem cut_cycle_nbr (hD : 3 ≤ D.card) (hr : Rainbow D) :
    ∃ Q : Finset Y, Q.card = D.card ∧ ∀ x ∈ D, ∀ a : Y, ∃ v ∈ D, v ≠ a ∧ v ≠ x ∧ ∃ p : ℕ → Y,
      p 0 = v ∧ p (D.card - 1) = x ∧ p D.card = v ∧ (∀ y, y ∈ D ↔ ∃ j < D.card, p j = y) ∧
      (∀ i < D.card, ∀ j < D.card, p i = p j → i = j) ∧
      (∀ s, s ∈ Q ↔ ∃ i < D.card, p i + p (i + 1) = s) ∧
      (∀ i < D.card, ∀ j < D.card, p i + p (i + 1) = p j + p (j + 1) → i = j) := by
  have : NeZero D.card := ⟨by omega⟩
  obtain ⟨g, hmem, hgi, hci⟩ := unpack_Cut hD hr
  have h1 : (1 : ZMod D.card) ≠ 0 := by
    simpa using cast_ne_zero (n := D.card) (a := 1) (by omega) (by omega)
  have h2 : (2 : ZMod D.card) ≠ 0 := by
    simpa using cast_ne_zero (n := D.card) (a := 2) (by omega) (by omega)
  refine ⟨Finset.image (fun z : ZMod D.card => g z + g (z + 1)) Finset.univ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hci, Finset.card_univ, ZMod.card]
  have hQ : ∀ s : Y, s ∈ Finset.image (fun z : ZMod D.card => g z + g (z + 1)) Finset.univ
      ↔ ∃ z, g z + g (z + 1) = s := by
    intro s
    simp [Finset.mem_image]
  intro x hx a
  obtain ⟨zx, hzx⟩ := (hmem x).mp hx
  have hsep : g (zx - 1) ≠ g (zx + 1) := by
    intro hc
    have := hgi hc
    apply h2
    linear_combination -this
  have hnx : ∀ e : ZMod D.card, e ≠ 0 → g (zx + e) ≠ g zx := by
    intro e he hc
    exact he (by linear_combination hgi hc)
  by_cases hA : g (zx + 1) = a
  · -- start at the other neighbour, walk in the direction `-1`
    obtain ⟨p, h0, hlast, hcyc, hcov, hinj, hset, hcol⟩ :=
      mk hD g hmem hgi hci (zx - 1) (-1) (Or.inr rfl)
    have e1 : zx - 1 - -1 = zx := by ring
    rw [e1] at hlast
    have hvx : g (zx - 1) ≠ x := by
      have := hnx (-1) (by simpa using h1)
      rwa [show zx + -1 = zx - 1 by ring, hzx] at this
    refine ⟨g (zx - 1), (hmem _).mpr ⟨_, rfl⟩, ?_, hvx, p, h0, by rw [hlast, hzx], hcyc, hcov,
      hinj, fun s => (hQ s).trans (hset s), hcol⟩
    intro hc
    exact hsep (hc.trans (hA.symm))
  · obtain ⟨p, h0, hlast, hcyc, hcov, hinj, hset, hcol⟩ :=
      mk hD g hmem hgi hci (zx + 1) 1 (Or.inl rfl)
    have e1 : zx + 1 - 1 = zx := by ring
    rw [e1] at hlast
    have hvx : g (zx + 1) ≠ x := by
      have := hnx 1 h1
      rwa [hzx] at this
    exact ⟨g (zx + 1), (hmem _).mpr ⟨_, rfl⟩, hA, hvx, p, h0, by rw [hlast, hzx], hcyc, hcov,
      hinj, fun s => (hQ s).trans (hset s), hcol⟩

end Cycle

end K363
end

section
/-! Shared lemmas for the cases: orientation, legs at a cut, the bottom cut, level paths. -/

namespace K363
open Finset
open scoped Classical

section Orient
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y} {P : Plan C}

/-- mode `x` runs from `v` inside its stage to `w`, inside or at the next entry -/
def Chain.Step (Ch : Chain P) (S : Finset C.V) (x v w : C.V) : Prop :=
  Ch.sv v = Ch.sv x ∧ ((Ch.sv w = Ch.sv x ∧ x ∉ S) ∨
    (w = Ch.en (Ch.sv x + 1) ∧ (x ∈ S ↔ Ch.mkd (Ch.sv x))))

theorem Chain.sv_next (Ch : Chain P) {i : ℕ} (hi : i < Ch.R) :
    Ch.sv (Ch.en (i + 1)) = (i + 1) % Ch.R := by
  have h2 := Ch.two_le
  rcases Nat.lt_or_ge (i + 1) Ch.R with h | h
  · rw [Ch.sv_en _ h, Nat.mod_eq_of_lt h]
  · have h3 : i + 1 = Ch.R := by omega
    rw [h3, Ch.en_R, Ch.sv_en _ (by omega), Nat.mod_self]

theorem Chain.sv_next_ne (Ch : Chain P) {i : ℕ} (hi : i < Ch.R) : Ch.sv (Ch.en (i + 1)) ≠ i := by
  have h2 := Ch.two_le
  rw [Ch.sv_next hi]
  rcases Nat.lt_or_ge (i + 1) Ch.R with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have h3 : i + 1 = Ch.R := by omega
    rw [h3, Nat.mod_self]; omega

/-- If every mode follows its stage in one of the two directions, and in one stage all
`σ`-legs stay inside, then the whole cycle is `Good` in the direction `σ → τ`. -/
theorem orient (Ch : Chain P) {σ τ : C.V ≃ C.V} {S : Finset C.V}
    (h : ∀ x, Ch.Step S x (σ x) (τ x) ∨ Ch.Step S x (τ x) (σ x)) {i₀ : ℕ} (h0 : i₀ < Ch.R)
    (h1 : ∀ x, Ch.sv x = i₀ → Ch.sv (σ x) = i₀) : Ch.Good σ τ S := by
  have h2 := Ch.two_le
  have step : ∀ i, i < Ch.R → (∀ x, Ch.sv x = i → Ch.sv (σ x) = i) →
      ∀ x, Ch.sv x = (i + 1) % Ch.R → Ch.sv (σ x) = (i + 1) % Ch.R := by
    intro i hi hx
    have hne : (i + 1) % Ch.R ≠ i := by rw [← Ch.sv_next hi]; exact Ch.sv_next_ne hi
    have back : ∀ v, Ch.sv v = (i + 1) % Ch.R → Ch.sv (σ.symm v) = (i + 1) % Ch.R := by
      intro v hv
      have hy : σ (σ.symm v) = v := σ.apply_symm_apply v
      rcases h (σ.symm v) with hh | hh
      · rw [← hh.1, hy, hv]
      · rcases hh.2 with hh | hh
        · rw [← hh.1, hy, hv]
        · exfalso
          have hl := Ch.sv_lt (σ.symm v)
          have e1 := hh.1
          rw [hy] at e1
          have e2 := Ch.sv_next hl
          rw [← e1, hv] at e2
          have e3 : i ≡ Ch.sv (σ.symm v) [MOD Ch.R] := Nat.ModEq.add_right_cancel' 1 e2
          have e4 := e3.eq_of_lt_of_lt hi hl
          have e5 := hx _ e4.symm
          rw [hy, hv] at e5
          exact hne e5
    have him : (univ.filter fun v => Ch.sv v = (i + 1) % Ch.R).image σ.symm =
        univ.filter fun v => Ch.sv v = (i + 1) % Ch.R := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_filter.2 ⟨mem_univ _, back w (Finset.mem_filter.1 hw).2⟩
      · rw [Finset.card_image_of_injective _ σ.symm.injective]
    intro x hx'
    have : x ∈ (univ.filter fun v => Ch.sv v = (i + 1) % Ch.R).image σ.symm := by
      rw [him]; exact Finset.mem_filter.2 ⟨mem_univ _, hx'⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 this
    rw [σ.apply_symm_apply]; exact (Finset.mem_filter.1 hw).2
  have all : ∀ n, ∀ x, Ch.sv x = (i₀ + n) % Ch.R → Ch.sv (σ x) = (i₀ + n) % Ch.R := by
    intro n
    induction n with
    | zero => rw [add_zero, Nat.mod_eq_of_lt h0]; exact h1
    | succ n ih =>
      have := step _ (Nat.mod_lt _ (by omega)) ih
      rwa [Nat.mod_add_mod] at this
  intro x
  have hl := Ch.sv_lt x
  have e : (i₀ + (Ch.sv x + Ch.R - i₀)) % Ch.R = Ch.sv x := by
    rw [show i₀ + (Ch.sv x + Ch.R - i₀) = Ch.sv x + Ch.R by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hl]
  have hs : Ch.sv (σ x) = Ch.sv x := by
    have := all (Ch.sv x + Ch.R - i₀) x e.symm
    rwa [e] at this
  rcases h x with hh | hh
  · exact hh
  · refine ⟨hs, ?_⟩
    rcases hh.2 with h3 | h3
    · exact Or.inl ⟨hh.1, h3.2⟩
    · exfalso
      rw [h3.1] at hs
      exact Ch.sv_next_ne hl hs
end Orient

section Legs
variable {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y}

/-- the vertex of the leg `(x, s)` -/
def ver (σ τ : C.V ≃ C.V) (l : C.V × Bool) : C.V := if l.2 = true then τ l.1 else σ l.1
/-- the other leg of the same mode -/
def fl (l : C.V × Bool) : C.V × Bool := (l.1, !l.2)

@[simp] theorem ver_true (σ τ : C.V ≃ C.V) (x : C.V) : ver σ τ (x, true) = τ x := rfl
@[simp] theorem ver_false (σ τ : C.V ≃ C.V) (x : C.V) : ver σ τ (x, false) = σ x := rfl
@[simp] theorem fl_fst (l : C.V × Bool) : (fl l).1 = l.1 := rfl
@[simp] theorem fl_fl (l : C.V × Bool) : fl (fl l) = l := by simp [fl]
theorem fl_ne (l : C.V × Bool) : fl l ≠ l := by
  rcases l with ⟨x, s⟩
  intro h
  have : (!s) = s := congrArg Prod.snd h
  cases s <;> simp at this
theorem leg_eq (l l' : C.V × Bool) (h : l.1 = l'.1) : l = l' ∨ l = fl l' := by
  rcases l with ⟨x, s⟩
  rcases l' with ⟨x', s'⟩
  have : x = x' := h
  subst this
  cases s <;> cases s' <;> simp [fl]

theorem ver_inj {σ τ : C.V ≃ C.V} {l l' : C.V × Bool} (h : ver σ τ l = ver σ τ l')
    (h2 : l.2 = l'.2) : l = l' := by
  rcases l with ⟨x, s⟩
  rcases l' with ⟨x', s'⟩
  have : s = s' := h2
  subst this
  cases s
  · exact Prod.ext (σ.injective h) rfl
  · exact Prod.ext (τ.injective h) rfl

variable [Fintype Y]
/-- legs rising over the cut `i` -/
noncomputable def UU (tag : C.V → ℕ) (σ τ : C.V ≃ C.V) (i : ℕ) : Finset (C.V × Bool) :=
  univ.filter fun l => tag l.1 ≤ i ∧ i < (ver σ τ l).2
/-- legs dropping over the cut `i` -/
noncomputable def DD (tag : C.V → ℕ) (σ τ : C.V ≃ C.V) (i : ℕ) : Finset (C.V × Bool) :=
  univ.filter fun l => ((ver σ τ l).2 : ℕ) ≤ i ∧ i < tag l.1

variable {tag : C.V → ℕ} {σ τ : C.V ≃ C.V} {i : ℕ}

theorem mem_UU {l : C.V × Bool} : l ∈ UU tag σ τ i ↔ tag l.1 ≤ i ∧ i < (ver σ τ l).2 := by
  simp [UU]
theorem mem_DD {l : C.V × Bool} : l ∈ DD tag σ τ i ↔ ((ver σ τ l).2 : ℕ) ≤ i ∧ i < tag l.1 := by
  simp [DD]

theorem sum_legs {G : Type*} [AddCommMonoid G] (F : C.V × Bool → G) (p : C.V × Bool → Prop) :
    ∑ l ∈ univ.filter p, F l =
      ∑ x : C.V, ((if p (x, false) then F (x, false) else 0) +
        (if p (x, true) then F (x, true) else 0)) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool, add_comm]

/-- equations (2), (3) of the paper on legs -/
theorem cut_eq {G : Type*} [AddCommGroup G] (f : Y → G) (tag : C.V → ℕ) (σ τ : C.V ≃ C.V) (i : ℕ) :
    ∑ l ∈ UU tag σ τ i, f (ver σ τ l).1 - ∑ l ∈ DD tag σ τ i, f (ver σ τ l).1
    = ∑ x ∈ univ.filter (fun x => tag x ≤ i), (f (σ x).1 + f (τ x).1)
      - 2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), f v.1 := by
  rw [← cut_sum f tag σ τ i]
  unfold UU DD
  congr 1
  · convert sum_legs (fun l => f (ver σ τ l).1) (fun l => tag l.1 ≤ i ∧ i < (ver σ τ l).2) <;> rfl
  · convert sum_legs (fun l => f (ver σ τ l).1) (fun l => ((ver σ τ l).2 : ℕ) ≤ i ∧ i < tag l.1) <;> rfl

theorem cut_card (tag : C.V → ℕ) (σ τ : C.V ≃ C.V) (i : ℕ) :
    (UU tag σ τ i).card + 2 * (univ.filter fun v : C.V => (v.2 : ℕ) ≤ i).card =
    (DD tag σ τ i).card + 2 * (univ.filter fun x : C.V => tag x ≤ i).card := by
  have h := cut_eq (fun _ : Y => (1 : ℤ)) tag σ τ i
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
  push_cast at h
  omega

/-- some leg crosses every cut that separates the vertices -/
theorem cross_leg (hc : Conn σ τ) (tag : C.V → ℕ) (h0 : ∃ v : C.V, (v.2 : ℕ) ≤ i)
    (h1 : ∃ v : C.V, i < (v.2 : ℕ)) : ∃ l, l ∈ UU tag σ τ i ∨ l ∈ DD tag σ τ i := by
  obtain ⟨v, hv⟩ := h0
  obtain ⟨w, hw⟩ := h1
  obtain ⟨⟨x, hx, hx'⟩, -⟩ := hc.cross {u : C.V | (u.2 : ℕ) ≤ i} ⟨v, hv⟩ (by
    intro h
    have : w ∈ {u : C.V | (u.2 : ℕ) ≤ i} := by rw [h]; exact Set.mem_univ _
    have h2 : (w.2 : ℕ) ≤ i := this
    omega)
  have hx1 : ((σ x).2 : ℕ) ≤ i := hx
  have hx2 : ¬ ((τ x).2 : ℕ) ≤ i := hx'
  rcases Nat.lt_or_ge i (tag x) with h | h
  · exact ⟨(x, false), Or.inr (mem_DD.2 ⟨hx1, h⟩)⟩
  · exact ⟨(x, true), Or.inl (mem_UU.2 ⟨h, by rw [ver_true]; omega⟩)⟩

/-- the bottom cut cannot be crossed by exactly two edges that meet at one vertex -/
theorem bottom_cut (hc : Conn σ τ) (tag : C.V → ℕ) {a₀ : C.V} {lu ld : C.V × Bool}
    (hU : UU tag σ τ 0 = {lu}) (hD : DD tag σ τ 0 = {ld}) (h1 : ver σ τ (fl lu) = a₀)
    (h2 : ver σ τ ld = a₀) (hz : ∃ v : C.V, (v.2 : ℕ) = 0 ∧ v ≠ a₀) : False := by
  have hlu : lu ∈ UU tag σ τ 0 := by rw [hU]; exact Finset.mem_singleton_self _
  have hld : ld ∈ DD tag σ τ 0 := by rw [hD]; exact Finset.mem_singleton_self _
  have hud : lu.1 ≠ ld.1 := by
    intro h
    have e1 := (mem_UU.1 hlu).1
    have e2 := (mem_DD.1 hld).2
    rw [h] at e1; omega
  have ha : ∀ l, ver σ τ l = a₀ → l.1 = lu.1 ∨ l.1 = ld.1 := by
    intro l hl
    by_cases e : l.2 = (fl lu).2
    · left
      have h9 := congrArg Prod.fst (ver_inj (l' := fl lu) (hl.trans h1.symm) e)
      exact h9
    · by_cases e' : l.2 = ld.2
      · exact Or.inr (congrArg Prod.fst (ver_inj (hl.trans h2.symm) e'))
      · exfalso
        have : (fl lu).2 = ld.2 := by
          cases h3 : l.2 <;> cases h4 : (fl lu).2 <;> cases h5 : ld.2 <;> simp_all
        have h9 := congrArg Prod.fst (ver_inj (l := fl lu) (h1.trans h2.symm) this)
        exact hud h9
  have hlvd : ∀ l, l.1 = lu.1 → ¬ ((ver σ τ l).2 : ℕ) = 0 ∨ ver σ τ l = a₀ := by
    intro l hl
    rcases leg_eq _ _ hl with rfl | rfl
    · left; have := (mem_UU.1 hlu).2; omega
    · right; exact h1
  have hlvd' : ∀ l, l.1 = ld.1 → ¬ ((ver σ τ l).2 : ℕ) = 0 ∨ ver σ τ l = a₀ := by
    intro l hl
    rcases leg_eq _ _ hl with rfl | rfl
    · right; exact h2
    · left
      intro h0
      have : fl ld ∈ DD tag σ τ 0 := mem_DD.2 ⟨by omega, by rw [fl_fst]; exact (mem_DD.1 hld).2⟩
      rw [hD, Finset.mem_singleton] at this
      exact fl_ne _ this
  rcases hc {v : C.V | (v.2 : ℕ) = 0 ∧ v ≠ a₀} (by
    rintro x ⟨hx0, hxa⟩
    have n1 : x ≠ lu.1 := by
      intro h
      rcases hlvd (x, false) h with h3 | h3
      · exact h3 hx0
      · exact hxa h3
    have n2 : x ≠ ld.1 := by
      intro h
      rcases hlvd' (x, false) h with h3 | h3
      · exact h3 hx0
      · exact hxa h3
    have ht : tag x = 0 := by
      by_contra ht
      have : (x, false) ∈ DD tag σ τ 0 := mem_DD.2 ⟨by rw [ver_false]; omega, by
        show 0 < tag x
        omega⟩
      rw [hD, Finset.mem_singleton] at this
      exact n2 (congrArg Prod.fst this)
    refine ⟨?_, ?_⟩
    · by_contra h3
      have : (x, true) ∈ UU tag σ τ 0 := mem_UU.2 ⟨by
        show tag x ≤ 0
        omega, by rw [ver_true]; omega⟩
      rw [hU, Finset.mem_singleton] at this
      exact n1 (congrArg Prod.fst this)
    · intro h3
      rcases ha (x, true) h3 with h4 | h4
      · exact n1 h4
      · exact n2 h4) with h | h
  · obtain ⟨v, hv⟩ := hz
    have : v ∈ (∅ : Set C.V) := by rw [← h]; exact hv
    exact this
  · have : a₀ ∈ {v : C.V | (v.2 : ℕ) = 0 ∧ v ≠ a₀} := by rw [h]; exact Set.mem_univ _
    exact this.2 rfl

omit [Fintype Y] in
/-- a leg of power `e` never rises, and is exact below the height of its fibre -/
theorem rho_lev (v : C.V) {e : ℕ} (h : C.ρ v.1 e v.2 ≠ 0) :
    (v.2 : ℕ) ≤ e ∧ (e < C.m v.1 → (v.2 : ℕ) = e) := by
  have h1 : e < C.m v.1 → (v.2 : ℕ) = e := by
    intro he
    rw [C.ρ_lt _ _ _ he] at h
    by_contra h2
    rw [if_neg h2] at h
    exact h rfl
  refine ⟨?_, h1⟩
  have := v.2.2
  rcases Nat.lt_or_ge e (C.m v.1) with h2 | h2
  · exact (h1 h2).le
  · omega

omit [Fintype Y] in
theorem ord_leg {P : Plan C} {x : C.V} (h : P.ordNZ x (σ x) (τ x)) (s : Bool) :
    (ver σ τ (x, s)).1 ≠ (ver σ τ (x, !s)).1 ∧
    (ver σ τ (x, s)).1 + (ver σ τ (x, !s)).1 = P.hue x ∧
    C.ρ (ver σ τ (x, s)).1 (P.pow x) (ver σ τ (x, s)).2 ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases s
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h1.symm, by rw [← h2]; exact add_comm _ _, h4⟩

omit [Fintype Y] in
/-- a marked mode has a weighted leg -/
theorem mrk_leg {P : Plan C} {x : C.V} (h : P.mrk x (σ x) (τ x) ≠ 0) :
    ∃ s : Bool, (ver σ τ (x, s)).1 + (ver σ τ (x, !s)).1 = P.hue x ∧
      P.ε (ver σ τ (x, s)).1 (ver σ τ (x, !s)).1 ∧
      C.ρ (ver σ τ (x, s)).1 (P.pow x + 1) (ver σ τ (x, s)).2 ≠ 0 ∧
      C.ρ (ver σ τ (x, !s)).1 (P.pow x) (ver σ τ (x, !s)).2 ≠ 0 := by
  unfold Plan.mrk at h
  by_cases h1 : (σ x).1 + (τ x).1 = P.hue x
  · rw [if_pos h1] at h
    by_cases h2 : P.ε (σ x).1 (τ x).1 ∧ C.ρ (σ x).1 (P.pow x + 1) (σ x).2 ≠ 0 ∧
        C.ρ (τ x).1 (P.pow x) (τ x).2 ≠ 0
    · exact ⟨false, h1, h2.1, h2.2.1, h2.2.2⟩
    · by_cases h3 : P.ε (τ x).1 (σ x).1 ∧ C.ρ (τ x).1 (P.pow x + 1) (τ x).2 ≠ 0 ∧
          C.ρ (σ x).1 (P.pow x) (σ x).2 ≠ 0
      · exact ⟨true, by rw [← h1]; exact add_comm _ _, h3.1, h3.2.1, h3.2.2⟩
      · exfalso
        apply h
        have e1 : (if P.ε (σ x).1 (τ x).1 then
            C.ρ (σ x).1 (P.pow x + 1) (σ x).2 * C.ρ (τ x).1 (P.pow x) (τ x).2 else 0) = 0 := by
          by_cases h4 : P.ε (σ x).1 (τ x).1
          · rw [if_pos h4]
            by_contra h5
            exact h2 ⟨h4, left_ne_zero_of_mul h5, right_ne_zero_of_mul h5⟩
          · rw [if_neg h4]
        have e2 : (if P.ε (τ x).1 (σ x).1 then
            C.ρ (σ x).1 (P.pow x) (σ x).2 * C.ρ (τ x).1 (P.pow x + 1) (τ x).2 else 0) = 0 := by
          by_cases h4 : P.ε (τ x).1 (σ x).1
          · rw [if_pos h4]
            by_contra h5
            exact h3 ⟨h4, right_ne_zero_of_mul h5, left_ne_zero_of_mul h5⟩
          · rw [if_neg h4]
        rw [e1, e2, add_zero]
  · exact absurd (if_neg h1) h

omit [Fintype Y] in
/-- the leaving marked entry of an exact mode -/
theorem mrk_exit {P : Plan C} {v w : C.V} (hh : v.1 + w.1 = P.hue v) (hp : P.pow v = v.2)
    (he : P.ε w.1 v.1) (hm : (v.2 : ℕ) < C.m w.1) (hw : (w.2 : ℕ) ≠ v.2)
    (h1 : C.ρ w.1 (v.2 + 1) w.2 ≠ 0) : P.mrk v v w ≠ 0 := by
  unfold Plan.mrk
  rw [if_pos hh, if_pos he, hp, C.ρ_lt w.1 _ _ hm, if_neg hw, mul_zero, C.ρ_lt v.1 _ _ v.2.2,
    if_pos rfl, one_mul, ite_self, zero_add]
  exact h1
end Legs

section Level
/-- a path through the labels `D` from `s`, leaving to `e`; `H` is the hue function -/
structure LevPath {Y : Type} [AddCommGroup Y] (D : Finset Y) (s e : Y) (n : ℕ) (q : ℕ → Y)
    (H : Y → Y) : Prop where
  pos : 0 < n
  q0 : q 0 = s
  qn : q n = e
  inj : ∀ i < n, ∀ j < n, q i = q j → i = j
  cov : ∀ y, y ∈ D ↔ ∃ j < n, q j = y
  hue : ∀ i < n, H (q i) = q i + q (i + 1)
  hinj : ∀ i < n, ∀ j < n, q i + q (i + 1) = q j + q (j + 1) → i = j

variable {Y : Type} [AddCommGroup Y] {D : Finset Y} {s e : Y} {n : ℕ} {q : ℕ → Y} {H : Y → Y}

theorem exists_hue (n : ℕ) (q : ℕ → Y) (hi : ∀ i < n, ∀ j < n, q i = q j → i = j) :
    ∃ H : Y → Y, ∀ i < n, H (q i) = q i + q (i + 1) := by
  refine ⟨fun y => if h : ∃ i, i < n ∧ q i = y then
    q h.choose + q (h.choose + 1) else 0, fun i hin => ?_⟩
  have h : ∃ j, j < n ∧ q j = q i := ⟨i, hin, rfl⟩
  have h2 : h.choose = i := hi _ h.choose_spec.1 _ hin h.choose_spec.2
  show (if h : ∃ j, j < n ∧ q j = q i then q h.choose + q (h.choose + 1) else 0) = _
  rw [dif_pos h, h2]

theorem LevPath.sum (L : LevPath D s e n q H) : ∑ y ∈ D, H y + s = 2 • ∑ y ∈ D, y + e := by
  have key : ∀ f : Y → Y, ∑ y ∈ D, f y = ∑ i ∈ range n, f (q i) := by
    intro f
    symm
    refine Finset.sum_bij (fun i _ => q i) ?_ ?_ ?_ ?_
    · intro i hi; exact (L.cov _).2 ⟨i, Finset.mem_range.1 hi, rfl⟩
    · intro i hi j hj h; exact L.inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj) h
    · intro y hy
      obtain ⟨j, hj, h⟩ := (L.cov y).1 hy
      exact ⟨j, Finset.mem_range.2 hj, h⟩
    · intro i _; rfl
  have h1 : ∑ i ∈ range n, H (q i) = ∑ i ∈ range n, q i + ∑ i ∈ range n, q (i + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => L.hue i (Finset.mem_range.1 hi)
  have h2 : ∑ i ∈ range n, q (i + 1) + q 0 = ∑ i ∈ range n, q i + q n := by
    rw [← Finset.sum_range_succ', Finset.sum_range_succ]
  rw [key H, key fun y => y, h1, add_assoc, ← L.q0, h2, L.qn, two_nsmul, add_assoc]

theorem levPath_large {p : ℕ → Y} (hn : 0 < n) (h0 : p 0 = s)
    (hc : ∀ y, y ∈ D ↔ ∃ j < n, p j = y)
    (hi : ∀ i < n, ∀ j < n, p i = p j → i = j) (he : p n = e)
    (hh : ∀ i < n, ∀ j < n, p i + p (i + 1) = p j + p (j + 1) → i = j) :
    ∃ H, LevPath D s e n p H := by
  obtain ⟨H, hH⟩ := exists_hue n p hi
  exact ⟨H, hn, h0, he, hi, hc, hH, hh⟩

theorem levPath_two {u v : Y} (huv : u ≠ v) (hD : ∀ y, y ∈ D ↔ y = u ∨ y = v) :
    ∃ q H, LevPath D u v 2 q H ∧ q 1 = v := by
  let q : ℕ → Y := fun i => if i = 0 then u else v
  have q0 : q 0 = u := rfl
  have q1 : q 1 = v := rfl
  have q2 : q 2 = v := rfl
  have hne : u + v ≠ v + v := fun h => huv (add_right_cancel h)
  obtain ⟨H, hH⟩ := levPath_large (D := D) (s := u) (e := v) (n := 2) (p := q) (by norm_num) q0
    (by
      intro y
      rw [hD]
      constructor
      · rintro (h | h)
        · exact ⟨0, by norm_num, by rw [q0, h]⟩
        · exact ⟨1, by norm_num, by rw [q1, h]⟩
      · rintro ⟨j, hj, h⟩
        interval_cases j
        · left; rw [← h, q0]
        · right; rw [← h, q1])
    (by
      intro i hi j hj h
      have e0 : i = 0 ∨ i = 1 := by omega
      have e1 : j = 0 ∨ j = 1 := by omega
      rcases e0 with rfl | rfl <;> rcases e1 with rfl | rfl
      · rfl
      · exact absurd h huv
      · exact absurd h.symm huv
      · rfl) q2
    (by
      intro i hi j hj h
      have e0 : i = 0 ∨ i = 1 := by omega
      have e1 : j = 0 ∨ j = 1 := by omega
      rcases e0 with rfl | rfl <;> rcases e1 with rfl | rfl
      · rfl
      · exact absurd h hne
      · exact absurd h.symm hne
      · rfl)
  exact ⟨q, H, hH, q1⟩

theorem levPath_one {u : Y} (hD : ∀ y, y ∈ D ↔ y = u) :
    ∃ H, LevPath D u u 1 (fun _ => u) H := by
  refine levPath_large (by norm_num) rfl ?_ ?_ rfl ?_
  · intro y; rw [hD]
    exact ⟨fun h => ⟨0, by norm_num, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  · intro i hi j hj _; omega
  · intro i hi j hj _; omega

variable {k : Type} [Field k] [Fintype Y] {C : Cfg k Y}

/-- sums over the vertices through level `i`, level by level -/
theorem level_sum {G : Type*} [AddCommMonoid G] (F : ℕ → Y → G) (i : ℕ) :
    ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), F v.2 v.1 =
      ∑ j ∈ range (i + 1), ∑ y ∈ C.D j, F j y := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i))
    (t := range (i + 1)) (g := fun v : C.V => (v.2 : ℕ))
    (fun v hv => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hv).2))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
  · intro v hv
    have h2 := (Finset.mem_filter.1 hv).2
    exact Finset.mem_filter.2 ⟨mem_univ _, by rw [← h2]; exact v.2.2⟩
  · rintro ⟨y, a⟩ hv ⟨y', a'⟩ hw h
    have h : y = y' := h
    subst h
    have h1 : (a : ℕ) = j := (Finset.mem_filter.1 hv).2
    have h2 : (a' : ℕ) = j := (Finset.mem_filter.1 hw).2
    have : a = a' := Fin.ext (h1.trans h2.symm)
    rw [this]
  · intro y hy
    have h1 : j < C.m y := (Finset.mem_filter.1 hy).2
    exact ⟨⟨y, ⟨j, h1⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_univ _,
      Nat.le_of_lt_succ hj⟩, rfl⟩, rfl⟩
  · intro v hv
    have h2 := (Finset.mem_filter.1 hv).2
    rw [h2]

/-- the hues through level `i` telescope -/
theorem hue_sum (t : ℕ → Y) (n : ℕ → ℕ) (q : ℕ → ℕ → Y) (H : ℕ → Y → Y) (i : ℕ)
    (hL : ∀ j ≤ i, LevPath (C.D j) (t j) (t (j + 1)) (n j) (q j) (H j)) :
    ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), H v.2 v.1 + t 0 =
      2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), v.1 + t (i + 1) := by
  rw [level_sum (C := C) H i, level_sum (C := C) (fun _ y => y) i]
  have : ∀ m ≤ i + 1, ∑ j ∈ range m, ∑ y ∈ C.D j, H j y + t 0 =
      2 • ∑ j ∈ range m, ∑ y ∈ C.D j, y + t m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := (hL m (by omega)).sum
      rw [Finset.sum_range_succ, Finset.sum_range_succ, smul_add]
      calc _ = (∑ j ∈ range m, ∑ y ∈ C.D j, H j y + t 0) + ∑ y ∈ C.D m, H m y := by abel
        _ = 2 • ∑ j ∈ range m, ∑ y ∈ C.D j, y + (∑ y ∈ C.D m, H m y + t m) := by rw [h1]; abel
        _ = _ := by rw [h2]; abel
  exact this (i + 1) le_rfl

/-- a vertex with given label and level (junk value `d` if there is none) -/
noncomputable def vx (d : C.V) (y : Y) (j : ℕ) : C.V := if h : j < C.m y then ⟨y, ⟨j, h⟩⟩ else d
omit [Fintype Y] in
theorem vx_fst (d : C.V) {y : Y} {j : ℕ} (h : j < C.m y) : (vx d y j).1 = y := by
  rw [vx, dif_pos h]
omit [Fintype Y] in
theorem vx_snd (d : C.V) {y : Y} {j : ℕ} (h : j < C.m y) : ((vx d y j).2 : ℕ) = j := by
  rw [vx, dif_pos h]
omit [AddCommGroup Y] [Fintype Y] in
theorem v_ext [AddCommGroup Y] {C : Cfg k Y} {v w : C.V} (h1 : v.1 = w.1)
    (h2 : (v.2 : ℕ) = w.2) : v = w := by
  rcases v with ⟨y, a⟩
  rcases w with ⟨y', a'⟩
  have h : y = y' := h1
  subst h
  have : a = a' := Fin.ext h2
  rw [this]

/-- `Local` for a stage that is a whole level with a level path; the last mode may have another
power, and its exit is described by `hex`, `hex'` -/
theorem local_level_gen {P : Plan C} (Ch : Chain P) {st j : ℕ} (hst : st < Ch.R)
    (L : LevPath (C.D j) s e n q H) (hsv : ∀ v : C.V, Ch.sv v = st ↔ (v.2 : ℕ) = j)
    (hen : (Ch.en st).1 = s) (hhue : ∀ v : C.V, (v.2 : ℕ) = j → P.hue v = H v.1)
    (hpow : ∀ v : C.V, (v.2 : ℕ) = j → v.1 ≠ q (n - 1) → P.pow v = j)
    (hex : ∀ v : C.V, (v.2 : ℕ) = j → v.1 = q (n - 1) → Ch.mkd st →
      P.mrk v v (Ch.en (st + 1)) ≠ 0)
    (hex' : ∀ v : C.V, (v.2 : ℕ) = j → v.1 = q (n - 1) → ¬ Ch.mkd st →
      P.ordNZ v v (Ch.en (st + 1)) ∧ ∀ x w : C.V, (x.2 : ℕ) = j → (w.2 : ℕ) = j → x ≠ v →
        ¬ P.ordNZ x w (Ch.en (st + 1))) :
    Ch.Local st := by
  have hpos := L.pos
  have hlev : ((Ch.en st).2 : ℕ) = j := (hsv _).1 (Ch.sv_en _ hst)
  have hm : ∀ i < n, j < C.m (q i) := fun i hi =>
    (Finset.mem_filter.1 ((L.cov _).2 ⟨i, hi, rfl⟩)).2
  have hlab : ∀ v : C.V, (v.2 : ℕ) = j → ∃ i < n, q i = v.1 := fun v hv =>
    (L.cov _).1 (Finset.mem_filter.2 ⟨mem_univ _, by rw [← hv]; exact v.2.2⟩)
  let p : ℕ → C.V := fun i => vx (Ch.en st) (q i) j
  have p1 : ∀ i < n, (p i).1 = q i := fun i hi => vx_fst _ (hm i hi)
  have p2 : ∀ i < n, ((p i).2 : ℕ) = j := fun i hi => vx_snd _ (hm i hi)
  have hexact : ∀ v : C.V, (v.2 : ℕ) = j → v.1 ≠ q (n - 1) → C.ρ v.1 (P.pow v) v.2 = 1 := by
    intro v hv hvn
    rw [hpow v hv hvn, C.ρ_lt _ _ _ (by rw [← hv]; exact v.2.2), if_pos hv]
  refine ⟨n - 1, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb h
    refine L.inj a (by omega) b (by omega) ?_
    rw [← p1 a (by omega), ← p1 b (by omega), h]
  · intro v
    rw [hsv]
    constructor
    · intro hv
      obtain ⟨i, hi, h⟩ := hlab v hv
      exact ⟨i, by omega, v_ext ((p1 i hi).trans h) ((p2 i hi).trans hv.symm)⟩
    · rintro ⟨a, ha, rfl⟩
      exact p2 a (by omega)
  · exact v_ext ((p1 0 hpos).trans (L.q0.trans hen.symm)) ((p2 0 hpos).trans hlev.symm)
  · intro a ha
    have hvn : (p a).1 ≠ q (n - 1) := by
      rw [p1 a (by omega)]
      intro h
      have := L.inj a (by omega) (n - 1) (by omega) h
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [p1 a (by omega), p1 (a + 1) (by omega)]
      intro h
      have := L.inj a (by omega) (a + 1) (by omega) h
      omega
    · rw [hhue _ (p2 a (by omega)), p1 a (by omega), p1 (a + 1) (by omega), L.hue a (by omega)]
    · rw [hexact _ (p2 a (by omega)) hvn]; exact one_ne_zero
    · rw [hpow _ (p2 a (by omega)) hvn, C.ρ_lt _ _ _ (by rw [p1 _ (by omega)]; exact hm _ (by omega)),
        if_pos (p2 _ (by omega))]
      exact one_ne_zero
  · intro h
    exact hex _ (p2 _ (by omega)) (p1 _ (by omega)) h
  · intro h
    obtain ⟨h1, h2⟩ := hex' _ (p2 (n - 1) (by omega)) (p1 _ (by omega)) h
    exact ⟨h1, fun x v hx hv => h2 x v ((hsv x).1 hx) ((hsv v).1 hv)⟩
  · intro v w hv hw h
    have hv := (hsv v).1 hv
    have hw := (hsv w).1 hw
    obtain ⟨i, hi, h1⟩ := hlab v hv
    obtain ⟨i', hi', h2⟩ := hlab w hw
    rw [hhue v hv, hhue w hw, ← h1, ← h2, L.hue i hi, L.hue i' hi'] at h
    have h3 := L.hinj i hi i' hi' h
    refine v_ext ?_ (hv.trans hw.symm)
    rw [← h1, ← h2, h3]
  · intro v w hv hw h
    exact v_ext h (((hsv v).1 hv).trans ((hsv w).1 hw).symm)
/-- `Local` for a marked stage that is a whole level with a level path -/
theorem local_level {P : Plan C} (Ch : Chain P) {st j : ℕ} (hst : st < Ch.R)
    (L : LevPath (C.D j) s e n q H) (hsv : ∀ v : C.V, Ch.sv v = st ↔ (v.2 : ℕ) = j)
    (hen : (Ch.en st).1 = s) (hhue : ∀ v : C.V, (v.2 : ℕ) = j → P.hue v = H v.1)
    (hpow : ∀ v : C.V, (v.2 : ℕ) = j → P.pow v = j) (hmk : Ch.mkd st)
    (hex : ∀ v : C.V, (v.2 : ℕ) = j → v.1 = q (n - 1) → P.mrk v v (Ch.en (st + 1)) ≠ 0) :
    Ch.Local st := by
  exact local_level_gen Ch hst L hsv hen hhue (fun v hv _ => hpow v hv)
    (fun v hv h _ => hex v hv h) (fun _ _ _ h => absurd hmk h)
end Level

section OrientLegs
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y} {P : Plan C}
/-- `orient` in terms of legs: the exit of every mode is its leg `s`, and in the stage `i₀` all legs
on the side opposite to `b₀` stay inside -/
theorem orient_legs (Ch : Chain P) {σ τ : C.V ≃ C.V} {S : Finset C.V}
    (h : ∀ x, ∃ s : Bool, Ch.Step S x (ver σ τ (x, !s)) (ver σ τ (x, s))) {i₀ : ℕ}
    (h0 : i₀ < Ch.R) (b₀ : Bool)
    (h1 : ∀ x, Ch.sv x = i₀ → Ch.sv (ver σ τ (x, !b₀)) = i₀) :
    Ch.Good σ τ S ∨ Ch.Good τ σ S := by
  have h' : ∀ x, Ch.Step S x (σ x) (τ x) ∨ Ch.Step S x (τ x) (σ x) := by
    intro x
    obtain ⟨s, hs⟩ := h x
    cases s
    · exact Or.inr hs
    · exact Or.inl hs
  cases b₀
  · exact Or.inr (orient Ch (fun x => (h' x).symm) h0 h1)
  · exact Or.inl (orient Ch h' h0 h1)
end OrientLegs
end K363
end

section
/-! More shared lemmas for the cases: rising legs of a plan, counting of marks, one-vertex stages. -/

namespace K363
open Finset
open scoped Classical

section LibB
variable {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y}

/-- exactness below the height of the fibre -/
theorem rho_ex {w : C.V} {y : Y} {M e : ℕ} (h1 : w.1 = y) (h2 : C.m y = M) (h3 : e < M)
    (h : C.ρ w.1 e w.2 ≠ 0) : (w.2 : ℕ) = e := by
  subst h1 h2; exact (rho_lev _ h).2 h3
theorem lev_lt {w : C.V} {y : Y} {M : ℕ} (h1 : w.1 = y) (h2 : C.m y = M) : (w.2 : ℕ) < M := by
  subst h1 h2; exact w.2.2
theorem rho_at' {w : C.V} {y : Y} {e l : ℕ} (h1 : w.1 = y) (h2 : (w.2 : ℕ) = l)
    (h : C.ρ y e l ≠ 0) : C.ρ w.1 e w.2 ≠ 0 := by
  subst h1 h2; exact h
theorem bflip' {s s' : Bool} (h : ¬ s = s') : s = !s' := by
  revert s s'; decide

variable {P : Plan C} {σ τ : C.V ≃ C.V} {S : Finset C.V}

theorem hue_leg (hm : ∀ x ∈ S, P.mrk x (σ x) (τ x) ≠ 0) (ho : ∀ x ∉ S, P.ordNZ x (σ x) (τ x))
    (x : C.V) (s : Bool) : (ver σ τ (x, s)).1 + (ver σ τ (x, !s)).1 = P.hue x := by
  have h : (σ x).1 + (τ x).1 = P.hue x := by
    by_cases hx : x ∈ S
    · obtain ⟨s, h, -⟩ := mrk_leg (hm x hx)
      cases s
      · exact h
      · rw [← h]; exact add_comm _ _
    · exact (ho x hx).2.1
  cases s
  · exact h
  · rw [← h]; exact add_comm _ _

variable [Fintype Y]

/-- a rising leg is the weighted leg of a marked mode tagged at the cut -/
theorem up_leg (hm : ∀ x ∈ S, P.mrk x (σ x) (τ x) ≠ 0) (ho : ∀ x ∉ S, P.ordNZ x (σ x) (τ x))
    {i : ℕ} {l : C.V × Bool} (hl : l ∈ UU P.pow σ τ i) :
    l.1 ∈ S ∧ P.pow l.1 = i ∧ ((ver σ τ l).2 : ℕ) = i + 1 ∧
      P.ε (ver σ τ l).1 (ver σ τ (fl l)).1 ∧
      C.ρ (ver σ τ (fl l)).1 (P.pow l.1) (ver σ τ (fl l)).2 ≠ 0 := by
  rcases l with ⟨x, s⟩
  obtain ⟨h1, h2⟩ := mem_UU.1 hl
  have h1 : P.pow x ≤ i := h1
  by_cases hx : x ∈ S
  · obtain ⟨s', -, h4, h5, h6⟩ := mrk_leg (hm x hx)
    by_cases hss : s = s'
    · subst hss
      have h7 := (rho_lev _ h5).1
      exact ⟨hx, by show P.pow x = i; omega, by omega, h4, h6⟩
    · exfalso
      have : s = !s' := bflip' hss
      rw [← this] at h6
      have h7 := (rho_lev _ h6).1
      omega
  · exfalso
    have := (rho_lev _ (ord_leg (ho x hx) s).2.2).1
    omega

theorem up_uniq (hm : ∀ x ∈ S, P.mrk x (σ x) (τ x) ≠ 0) (ho : ∀ x ∉ S, P.ordNZ x (σ x) (τ x))
    {i : ℕ} {l l' : C.V × Bool} (hl : l ∈ UU P.pow σ τ i) (hl' : l' ∈ UU P.pow σ τ i)
    (h : l.1 = l'.1) : l = l' := by
  rcases leg_eq l l' h with h | h
  · exact h
  · exfalso
    have h1 := up_leg hm ho hl'
    have h2 := (rho_lev _ h1.2.2.2.2).1
    have h3 := (mem_UU.1 hl).2
    rw [h] at h3
    omega

/-- counting the rising legs over the cuts below `N` by their modes -/
theorem sum_up (hm : ∀ x ∈ S, P.mrk x (σ x) (τ x) ≠ 0) (ho : ∀ x ∉ S, P.ordNZ x (σ x) (τ x))
    (N : ℕ) : ∑ i ∈ range N, (UU P.pow σ τ i).card =
      (S.filter fun x => P.pow x < N ∧ ∃ l ∈ UU P.pow σ τ (P.pow x), l.1 = x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := P.pow) (t := range N)
    (fun x hx => Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hx).2.1))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have e : ((S.filter fun x => P.pow x < N ∧ ∃ l ∈ UU P.pow σ τ (P.pow x), l.1 = x).filter
      fun x => P.pow x = i) = (UU P.pow σ τ i).image fun l => l.1 := by
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, -, l, hl, h1⟩, h2⟩
      rw [h2] at hl
      exact ⟨l, hl, h1⟩
    · rintro ⟨l, hl, rfl⟩
      have h1 := up_leg hm ho hl
      exact ⟨⟨h1.1, by rw [h1.2.1]; exact hi, l, by rw [h1.2.1]; exact hl, rfl⟩, h1.2.1⟩
  rw [e, Finset.card_image_of_injOn]
  intro l hl l' hl' h
  exact up_uniq hm ho hl hl' h

theorem all_one {f : ℕ → ℕ} {N : ℕ} (h1 : ∀ i < N, 1 ≤ f i) (h2 : ∑ i ∈ range N, f i ≤ N) :
    ∀ i < N, f i = 1 := by
  intro i hi
  by_contra h
  have h3 : ∑ i ∈ range N, 1 < ∑ i ∈ range N, f i :=
    Finset.sum_lt_sum (fun j hj => h1 j (Finset.mem_range.1 hj))
      ⟨i, Finset.mem_range.2 hi, by have := h1 i hi; omega⟩
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h3
  omega

theorem one_of_two {f : ℕ → ℕ} {N : ℕ} (hN : 2 ≤ N) (h1 : ∀ i < N, 1 ≤ f i)
    (h2 : ∑ i ∈ range N, f i ≤ N + 1) : f 0 = 1 ∨ f 1 = 1 := by
  by_contra h
  push Not at h
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h2
  have h3 : ∑ i ∈ range M, 1 ≤ ∑ i ∈ range M, f (i + 1 + 1) :=
    Finset.sum_le_sum fun j hj => h1 _ (by have := Finset.mem_range.1 hj; omega)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h3
  have h4 := h1 0 (by omega)
  have h5 := h1 1 (by omega)
  have h6 : f (0 + 1) = f 1 := rfl
  omega

/-- `Local` for a stage with a single vertex -/
theorem local_one (Ch : Chain P) {st : ℕ} {v : C.V} (hst : ∀ w, Ch.sv w = st ↔ w = v)
    (hen : Ch.en st = v) (h1 : Ch.mkd st → P.mrk v v (Ch.en (st + 1)) ≠ 0)
    (h2 : ¬ Ch.mkd st → P.ordNZ v v (Ch.en (st + 1))) : Ch.Local st := by
  refine ⟨0, fun _ => v, ?_, ?_, hen.symm, ?_, h1, ?_, ?_, ?_⟩
  · intro x hx y hy _; omega
  · intro w
    rw [hst]
    exact ⟨fun h => ⟨0, le_rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  · intro x hx; omega
  · intro h
    exact ⟨h2 h, fun x w hx _ hne => absurd ((hst x).1 hx) hne⟩
  · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm
  · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm
end LibB
end K363
end

section
/-! CERT: forced shape gives a nonzero coefficient. -/

namespace K363
open Finset
open scoped Classical


section GC
variable {M V : Type*} [Fintype M] [Fintype V]

/-- two-way closed sets -/
def Cl2 (σ τ : M ≃ V) (U : Set V) : Prop := ∀ x, σ x ∈ U ↔ τ x ∈ U

/-- the smallest two-way closed set containing `b` -/
def clo (σ τ : M ≃ V) (b : V) : Set V := {v | ∀ U, Cl2 σ τ U → b ∈ U → v ∈ U}

theorem clo_cl2 (σ τ : M ≃ V) (b : V) : Cl2 σ τ (clo σ τ b) := by
  intro x
  exact ⟨fun h U hU hb => (hU x).1 (h U hU hb), fun h U hU hb => (hU x).2 (h U hU hb)⟩

theorem mem_clo (σ τ : M ≃ V) (b : V) : b ∈ clo σ τ b := fun _ _ hb => hb

theorem one_way {σ τ : M ≃ V} {U : Set V} (h : ∀ x, σ x ∈ U → τ x ∈ U) : Cl2 σ τ U := by
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have hsub : (univ.filter fun y => σ y ∈ U) ⊆ (univ.filter fun y => τ y ∈ U) := by
    intro y; simp only [mem_filter, mem_univ, true_and]; exact h y
  have c1 : (univ.filter fun y => σ y ∈ U).card = (univ.filter fun v => v ∈ U).card :=
    Finset.card_nbij' (fun y => σ y) (fun v => σ.symm v) (fun y hy => by simpa using hy)
      (fun v hv => by simpa using hv) (fun y _ => by simp) (fun v _ => by simp)
  have c2 : (univ.filter fun y => τ y ∈ U).card = (univ.filter fun v => v ∈ U).card :=
    Finset.card_nbij' (fun y => τ y) (fun v => τ.symm v) (fun y hy => by simpa using hy)
      (fun v hv => by simpa using hv) (fun y _ => by simp) (fun v _ => by simp)
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [c1, c2])
  have : x ∈ (univ.filter fun y => τ y ∈ U) := by simp [hx]
  rw [← heq] at this
  simpa using this

theorem clo_conn_iff (σ τ : M ≃ V) (b : V) : Conn σ τ ↔ clo σ τ b = Set.univ := by
  constructor
  · intro h
    rcases h (clo σ τ b) (fun x hx => ((clo_cl2 σ τ b) x).1 hx) with h0 | h1
    · exact absurd (mem_clo σ τ b) (by rw [h0]; exact id)
    · exact h1
  · intro h U hU
    have c := one_way hU
    by_cases hb : b ∈ U
    · right
      apply Set.eq_univ_of_forall
      intro v
      have : v ∈ clo σ τ b := by rw [h]; trivial
      exact this U c hb
    · left
      have cc : Cl2 σ τ Uᶜ := fun x => not_congr (c x)
      apply Set.eq_empty_of_forall_notMem
      intro v hv
      have : v ∈ clo σ τ b := by rw [h]; trivial
      exact this Uᶜ cc hb hv

theorem cl2_symm {σ τ : M ≃ V} {U : Set V} (h : Cl2 σ τ U) : Cl2 τ σ U := fun x => (h x).symm

theorem conn_symm' {σ τ : M ≃ V} (h : Conn σ τ) : Conn τ σ := by
  intro U hU
  exact h U (fun x hx => ((one_way hU) x).2 hx)

theorem inj_mix {σ τ : M ≃ V} {Z : Set V} (hZ : Cl2 σ τ Z) :
    Function.Injective (fun x => if σ x ∈ Z then σ x else τ x) := by
  intro x y hxy
  simp only at hxy
  by_cases hx : σ x ∈ Z <;> by_cases hy : σ y ∈ Z <;> simp only [hx, hy, if_true, if_false] at hxy
  · exact σ.injective hxy
  · exact absurd ((hZ y).2 (hxy ▸ hx)) hy
  · exact absurd ((hZ x).2 (hxy ▸ hy)) hx
  · exact τ.injective hxy

/-- reverse the modes whose source is outside `Z` -/
noncomputable def revS (σ τ : M ≃ V) (Z : Set V) (hZ : Cl2 σ τ Z) : M ≃ V :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
    ⟨inj_mix hZ, Fintype.card_congr σ⟩)

noncomputable def revT (σ τ : M ≃ V) (Z : Set V) (hZ : Cl2 σ τ Z) : M ≃ V :=
  Equiv.ofBijective (fun x => if σ x ∈ Z then τ x else σ x) (by
    have e : (fun x => if σ x ∈ Z then τ x else σ x) = (fun x => if τ x ∈ Z then τ x else σ x) := by
      funext x; by_cases h : σ x ∈ Z
      · simp [h, (hZ x).1 h]
      · simp [h, show τ x ∉ Z from fun h' => h ((hZ x).2 h')]
    rw [e]
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨inj_mix (cl2_symm hZ), Fintype.card_congr τ⟩)

theorem revS_apply (σ τ : M ≃ V) (Z : Set V) (hZ : Cl2 σ τ Z) (x : M) :
    revS σ τ Z hZ x = if σ x ∈ Z then σ x else τ x := rfl

theorem revT_apply (σ τ : M ≃ V) (Z : Set V) (hZ : Cl2 σ τ Z) (x : M) :
    revT σ τ Z hZ x = if σ x ∈ Z then τ x else σ x := rfl

/-- the involution with base `β` -/
noncomputable def invo (β : (M ≃ V) × (M ≃ V) → V) (p : (M ≃ V) × (M ≃ V)) :
    (M ≃ V) × (M ≃ V) :=
  (revS p.1 p.2 _ (clo_cl2 p.1 p.2 (β p)), revT p.1 p.2 _ (clo_cl2 p.1 p.2 (β p)))

theorem invo_cl2 (β : (M ≃ V) × (M ≃ V) → V) (p : (M ≃ V) × (M ≃ V)) (U : Set V) :
    Cl2 (invo β p).1 (invo β p).2 U ↔ Cl2 p.1 p.2 U := by
  simp only [Cl2, invo, revS_apply, revT_apply]
  constructor
  · intro h x
    have := h x
    by_cases hx : p.1 x ∈ clo p.1 p.2 (β p) <;> simp only [hx, if_true, if_false] at this
    · exact this
    · exact this.symm
  · intro h x
    by_cases hx : p.1 x ∈ clo p.1 p.2 (β p) <;> simp only [hx, if_true, if_false]
    · exact h x
    · exact (h x).symm

theorem invo_clo (β : (M ≃ V) × (M ≃ V) → V) (p : (M ≃ V) × (M ≃ V)) (b : V) :
    clo (invo β p).1 (invo β p).2 b = clo p.1 p.2 b := by
  ext v
  simp only [clo, Set.mem_ofPred_eq]
  exact forall_congr' fun U => by rw [invo_cl2]

theorem invo_conn (β : (M ≃ V) × (M ≃ V) → V) (p : (M ≃ V) × (M ≃ V)) :
    Conn (invo β p).1 (invo β p).2 ↔ Conn p.1 p.2 := by
  rw [clo_conn_iff _ _ (β p), clo_conn_iff _ _ (β p), invo_clo]

theorem invo_invo (β : (M ≃ V) × (M ≃ V) → V) (p : (M ≃ V) × (M ≃ V))
    (hβ : β (invo β p) = β p) : invo β (invo β p) = p := by
  have hc : clo (invo β p).1 (invo β p).2 (β (invo β p)) = clo p.1 p.2 (β p) := by
    rw [hβ, invo_clo]
  have hZ := clo_cl2 p.1 p.2 (β p)
  refine Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun x => ?_)
  · show (if (invo β p).1 x ∈ clo (invo β p).1 (invo β p).2 (β (invo β p)) then _ else _) = _
    rw [hc]
    simp only [invo, revS_apply, revT_apply]
    by_cases hx : p.1 x ∈ clo p.1 p.2 (β p)
    · simp [hx]
    · have : p.2 x ∉ clo p.1 p.2 (β p) := fun h => hx ((hZ x).2 h)
      simp [hx, this]
  · show (if (invo β p).1 x ∈ clo (invo β p).1 (invo β p).2 (β (invo β p)) then _ else _) = _
    rw [hc]
    simp only [invo, revS_apply, revT_apply]
    by_cases hx : p.1 x ∈ clo p.1 p.2 (β p)
    · simp [hx]
    · have : p.2 x ∉ clo p.1 p.2 (β p) := fun h => hx ((hZ x).2 h)
      simp [hx, this]

/-- the cancellation lemma (GC) -/
theorem gc_cancel {R : Type*} [CommRing R] (h2 : ∀ r : R, r + r = 0)
    (N : M → V → V → R) (β : (M ≃ V) × (M ≃ V) → V) (s : Finset ((M ≃ V) × (M ≃ V)))
    (hs : ∀ p ∈ s, invo β p ∈ s) (hβ : ∀ p ∈ s, β (invo β p) = β p)
    (hsym : ∀ p ∈ s, ∀ x, p.1 x ∉ clo p.1 p.2 (β p) →
      N x (p.2 x) (p.1 x) = N x (p.1 x) (p.2 x) ∧ (p.1 x = p.2 x → N x (p.1 x) (p.2 x) = 0)) :
    ∑ p ∈ s.filter (fun p => ¬ Conn p.1 p.2), ∏ x, N x (p.1 x) (p.2 x) = 0 := by
  have hF : ∀ p ∈ s, ∏ x, N x ((invo β p).1 x) ((invo β p).2 x) = ∏ x, N x (p.1 x) (p.2 x) := by
    intro p hp
    apply Finset.prod_congr rfl
    intro x _
    simp only [invo, revS_apply, revT_apply]
    by_cases hx : p.1 x ∈ clo p.1 p.2 (β p)
    · simp [hx]
    · simp only [hx, if_false]; exact (hsym p hp x hx).1
  refine Finset.sum_involution (fun p _ => invo β p) ?_ ?_ ?_ ?_
  · intro p hp
    rw [hF p (mem_filter.mp hp).1]; exact h2 _
  · intro p hp hne heq
    have hp' := mem_filter.mp hp
    have hcl : clo p.1 p.2 (β p) ≠ Set.univ := fun h => hp'.2 ((clo_conn_iff _ _ (β p)).2 h)
    obtain ⟨v, hv⟩ : ∃ v, v ∉ clo p.1 p.2 (β p) := by
      by_contra hh; push Not at hh; exact hcl (Set.eq_univ_of_forall hh)
    set x := p.1.symm v
    have hxv : p.1 x = v := by simp [x]
    have h1 : (invo β p).1 x = p.1 x := by rw [heq]
    simp only [invo, revS_apply, hxv, hv, if_false] at h1
    apply hne
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    exact (hsym p hp'.1 x (by rw [hxv]; exact hv)).2 (by rw [hxv, ← h1])
  · intro p hp
    have hp' := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs p hp'.1, by rw [invo_conn]; exact hp'.2⟩
  · intro p hp
    exact invo_invo β p (hβ p (mem_filter.mp hp).1)

end GC

/-- coefficient extraction for a product of linear polynomials -/
theorem coeff_prod_lin {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (a b : ι → R) (t : ℕ) :
    (∏ x, (Polynomial.C (a x) + Polynomial.X * Polynomial.C (b x))).coeff t =
      ∑ S ∈ (univ : Finset ι).powerset.filter (fun S => S.card = t),
        (∏ x ∈ S, b x) * ∏ x ∈ univ \ S, a x := by
  have e : ∀ x, Polynomial.C (a x) + Polynomial.X * Polynomial.C (b x) =
      Polynomial.X * Polynomial.C (b x) + Polynomial.C (a x) := fun x => add_comm _ _
  simp only [e]
  rw [Finset.prod_add, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  have : (∏ x ∈ S, Polynomial.X * Polynomial.C (b x)) * ∏ x ∈ univ \ S, Polynomial.C (a x) =
      Polynomial.monomial S.card ((∏ x ∈ S, b x) * ∏ x ∈ univ \ S, a x) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
    ring
  rw [this, Polynomial.coeff_monomial]

section Gen
variable {M V R : Type*} [Fintype M] [Fintype V] [CommRing R]

/-- all pairs of bijections (classical instances fixed here once) -/
noncomputable def pairs (M V : Type*) [Fintype M] [Fintype V] : Finset ((M ≃ V) × (M ≃ V)) := univ

theorem mem_pairs (p : (M ≃ V) × (M ≃ V)) : p ∈ pairs M V := mem_univ p

theorem sall_eq (N : M → V → V → R) : Sall N = ∑ p ∈ pairs M V, ∏ x, N x (p.1 x) (p.2 x) := by
  unfold Sall pairs
  simp only [← Fintype.sum_prod_type']

theorem prod_split {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (a b : ι → R) :
    (∏ x ∈ S, b x) * ∏ x ∈ univ \ S, a x = ∏ x, if x ∈ S then b x else a x := by
  rw [Finset.prod_ite]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl); ext x; simp
  · apply Finset.prod_congr _ (fun _ _ => rfl); ext x; simp

end Gen



/-! ### block factorisation of `Sall` over a partition -/
section Block
variable {V ι R : Type*} [Fintype V] [Fintype ι] [DecidableEq ι] [CommRing R] (f : V → ι)

noncomputable def glue (G : ∀ i, Equiv.Perm {v // f v = i}) : Equiv.Perm V :=
  (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight G).trans (Equiv.sigmaFiberEquiv f))
theorem glue_apply (G : ∀ i, Equiv.Perm {v // f v = i}) (x : V) :
    glue f G x = (G (f x) ⟨x, rfl⟩).1 := rfl
theorem glue_f (G : ∀ i, Equiv.Perm {v // f v = i}) (x : V) : f (glue f G x) = f x :=
  (G (f x) ⟨x, rfl⟩).2
noncomputable def unglue (σ : Equiv.Perm V) (h : ∀ x, f (σ x) = f x) (i : ι) :
    Equiv.Perm {v // f v = i} :=
  σ.subtypePerm (fun x => by simp only [h])
theorem glue_unglue (σ : Equiv.Perm V) (h : ∀ x, f (σ x) = f x) : glue f (unglue f σ h) = σ :=
  Equiv.ext fun x => by rw [glue_apply]; rfl
theorem unglue_glue (G : ∀ i, Equiv.Perm {v // f v = i}) :
    unglue f (glue f G) (glue_f f G) = G := by
  funext i
  apply Equiv.ext
  rintro ⟨x, hx⟩
  subst hx
  apply Subtype.ext
  show glue f G x = _
  rw [glue_apply]

noncomputable def ung (σ : Equiv.Perm V) (i : ι) : Equiv.Perm {v // f v = i} :=
  if h : ∀ x, f (σ x) = f x then unglue f σ h i else 1

theorem glue_ung (σ : Equiv.Perm V) (h : ∀ x, f (σ x) = f x) : glue f (ung f σ) = σ := by
  have : ung f σ = unglue f σ h := by funext i; simp only [ung, dif_pos h]
  rw [this, glue_unglue]

theorem ung_glue (G : ∀ i, Equiv.Perm {v // f v = i}) : ung f (glue f G) = G := by
  funext i; simp only [ung, dif_pos (glue_f f G)]; exact congrFun (unglue_glue f G) i

theorem block (N : V → V → V → R) :
    ∑ q ∈ (pairs V V).filter
        (fun q => (∀ x, f (q.1 x) = f x) ∧ ∀ x, f (q.2 x) = f x),
      ∏ x, N x (q.1 x) (q.2 x) =
    ∏ i, Sall (fun (x v w : {v // f v = i}) => N x.1 v.1 w.1) := by
  unfold Sall pairs
  simp only [← Fintype.sum_prod_type']
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_nbij'
    (fun (F : ∀ i, Equiv.Perm {v // f v = i} × Equiv.Perm {v // f v = i}) =>
      ((glue f (fun j => (F j).1), glue f (fun j => (F j).2)) : Equiv.Perm V × Equiv.Perm V))
    (fun (q : Equiv.Perm V × Equiv.Perm V) (i : ι) =>
      ((ung f q.1 i, ung f q.2 i) : Equiv.Perm {v // f v = i} × Equiv.Perm {v // f v = i}))
    ?_ ?_ ?_ ?_ ?_
  · intro F _
    exact mem_filter.mpr ⟨mem_univ _, glue_f f _, glue_f f _⟩
  · intro q _; simp
  · intro F _
    funext i
    exact Prod.ext (congrFun (ung_glue f _) i) (congrFun (ung_glue f _) i)
  · intro q hq
    have hq' := (mem_filter.mp hq).2
    exact Prod.ext (glue_ung f _ hq'.1) (glue_ung f _ hq'.2)
  · intro F _
    rw [← Fintype.prod_fiberwise f (fun x => N x _ _)]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    rintro ⟨x, hx⟩ _
    subst hx
    simp only [glue_apply]

end Block

/-! ### symmetry of the entries -/
section Sym
variable {k Y : Type} [Field k] [CharP k 2] [AddCommGroup Y] {C : Cfg k Y}

theorem ord_symm (P : Plan C) (x v w : C.V) : P.ord x v w = P.ord x w v := by
  unfold Plan.ord
  by_cases h : v.1 ≠ w.1 ∧ v.1 + w.1 = P.hue x
  · have h' : w.1 ≠ v.1 ∧ w.1 + v.1 = P.hue x := ⟨h.1.symm, by rw [add_comm]; exact h.2⟩
    rw [if_pos h, if_pos h', Sym2.eq_swap, mul_comm (C.ρ v.1 _ _)]
  · have h' : ¬ (w.1 ≠ v.1 ∧ w.1 + v.1 = P.hue x) :=
      fun h' => h ⟨h'.1.symm, by rw [add_comm]; exact h'.2⟩
    rw [if_neg h, if_neg h']

theorem ord_diag (P : Plan C) (x v : C.V) : P.ord x v v = 0 := by
  unfold Plan.ord; rw [if_neg (fun h => h.1 rfl)]

theorem mrk_symm (P : Plan C) (x v w : C.V) : P.mrk x v w = P.mrk x w v := by
  unfold Plan.mrk; rw [add_comm w.1 v.1]; split_ifs <;> ring

theorem mrk_diag (P : Plan C) (x v : C.V) : P.mrk x v v = 0 := by
  unfold Plan.mrk
  split_ifs
  · rw [mul_comm (C.ρ v.1 (P.pow x) v.2)]; exact CharTwo.add_self_eq_zero _
  · simp
  · simp

theorem W_symm (P : Plan C) (x v w : C.V) : P.W x v w = P.W x w v := by
  unfold Plan.W; rw [ord_symm, mrk_symm]

theorem W_diag (P : Plan C) (x v : C.V) : P.W x v v = 0 := by
  unfold Plan.W; rw [ord_diag, mrk_diag]; simp

theorem ord_ne (P : Plan C) {x v w : C.V} (h : P.ord x v w ≠ 0) : P.ordNZ x v w := by
  unfold Plan.ord at h
  by_cases hc : v.1 ≠ w.1 ∧ v.1 + w.1 = P.hue x
  · rw [if_pos hc] at h
    have h2 : C.ρ v.1 (P.pow x) v.2 * C.ρ w.1 (P.pow x) w.2 ≠ 0 := by
      intro h0; apply h; rw [h0]; simp
    exact ⟨hc.1, hc.2, left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
  · rw [if_neg hc] at h; exact absurd rfl h

end Sym

/-! ### stages -/
section Stage
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y} {P : Plan C} (Ch : Chain P)

theorem sv_en_ne {i : ℕ} (hi : i < Ch.R) : Ch.sv (Ch.en (i + 1)) ≠ i := by
  have h2 := Ch.two_le
  by_cases h : i + 1 < Ch.R
  · rw [Ch.sv_en _ h]; omega
  · rw [show i + 1 = Ch.R by omega, Ch.en_R, Ch.sv_en 0 (by omega)]; omega

theorem sv_en_succ {i : ℕ} (hi : i < Ch.R) :
    Ch.sv (Ch.en (i + 1)) = if i + 1 < Ch.R then i + 1 else 0 := by
  have h2 := Ch.two_le
  split_ifs with h
  · exact Ch.sv_en _ h
  · rw [show i + 1 = Ch.R by omega, Ch.en_R, Ch.sv_en 0 (by omega)]

/-- the marked set determined by the oriented cycle -/
noncomputable def Chain.Sd (σ τ : C.V ≃ C.V) : Finset C.V :=
  univ.filter fun x => τ x = Ch.en (Ch.sv x + 1) ∧ Ch.mkd (Ch.sv x)

theorem mem_Sd {σ τ : C.V ≃ C.V} {x : C.V} :
    x ∈ Ch.Sd σ τ ↔ τ x = Ch.en (Ch.sv x + 1) ∧ Ch.mkd (Ch.sv x) := by
  simp [Chain.Sd]

theorem good_S {σ τ : C.V ≃ C.V} {S : Finset C.V} (h : Ch.Good σ τ S) : S = Ch.Sd σ τ := by
  ext x
  simp only [Chain.Sd, mem_filter, mem_univ, true_and]
  rcases (h x).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨fun hx => absurd hx h2, fun ⟨h3, _⟩ => ?_⟩
    have : Ch.sv (Ch.en (Ch.sv x + 1)) = Ch.sv x := by rw [← h3]; exact h1
    exact absurd this (sv_en_ne Ch (Ch.sv_lt x))
  · rw [h2]; exact ⟨fun hm => ⟨h1, hm⟩, fun ⟨_, hm⟩ => hm⟩

/-- good with an exit in every stage -/
def Chain.Good1 (σ τ : C.V ≃ C.V) : Prop :=
  Ch.Good σ τ (Ch.Sd σ τ) ∧ ∀ i < Ch.R, ∃ x, Ch.sv x = i ∧ τ x = Ch.en (i + 1)

theorem good1_card {σ τ : C.V ≃ C.V} (h : Ch.Good1 σ τ) : (Ch.Sd σ τ).card = P.t := by
  rw [← Ch.t_eq]
  apply Finset.card_bij (fun x _ => Ch.sv x)
  · intro x hx
    simp only [Chain.Sd, mem_filter, mem_univ, true_and] at hx
    exact mem_filter.mpr ⟨mem_range.mpr (Ch.sv_lt x), hx.2⟩
  · intro x hx y hy hxy
    simp only [Chain.Sd, mem_filter, mem_univ, true_and] at hx hy
    apply τ.injective
    rw [hx.1, hy.1, hxy]
  · intro i hi
    obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
    obtain ⟨x, hx1, hx2⟩ := h.2 i (mem_range.mp hi1)
    exact ⟨x, by simp only [Chain.Sd, mem_filter, mem_univ, true_and]; rw [hx1]; exact ⟨hx2, hi2⟩, hx1⟩

theorem conn_cross {M V : Type*} {σ τ : M ≃ V} (h : Conn σ τ) (U : Set V) {a b : V}
    (ha : a ∈ U) (hb : b ∉ U) : ∃ x, σ x ∈ U ∧ τ x ∉ U := by
  by_contra hh
  push Not at hh
  rcases h U hh with h0 | h1
  · rw [h0] at ha; exact ha
  · rw [h1] at hb; exact hb trivial

theorem conn_exit {σ τ : C.V ≃ C.V} {S : Finset C.V} (hc : Conn σ τ) (hg : Ch.Good σ τ S)
    {i : ℕ} (hi : i < Ch.R) : ∃ x, Ch.sv x = i ∧ τ x = Ch.en (i + 1) := by
  obtain ⟨x, hx1, hx2⟩ := conn_cross hc {v | Ch.sv v = i} (a := Ch.en i) (b := Ch.en (i + 1))
    (Ch.sv_en i hi) (sv_en_ne Ch hi)
  simp only [Set.mem_ofPred_eq] at hx1 hx2
  have hs : Ch.sv x = i := by rw [← (hg x).1, hx1]
  rcases (hg x).2 with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd (h1.trans hs) hx2
  · exact ⟨x, hs, by rw [h1, hs]⟩

theorem not_both {σ τ : C.V ≃ C.V} {S : Finset C.V} (hc : Conn σ τ) (hg : Ch.Good σ τ S) :
    ¬ Ch.Good τ σ S := by
  intro hg'
  have h2 := Ch.two_le
  obtain ⟨x, hx1, hx2⟩ := conn_exit Ch hc hg (i := 0) (by omega)
  have := (hg' x).1
  rw [hx2, hx1] at this
  exact sv_en_ne Ch (i := 0) (by omega) this

/-- modes away from the cycle through `en 0` are internal -/
theorem key_internal {σ τ : C.V ≃ C.V} {S : Finset C.V} (hg : Ch.Good σ τ S) (x : C.V)
    (hx : σ x ∉ clo σ τ (Ch.en 0)) : Ch.sv (τ x) = Ch.sv x := by
  set Z := clo σ τ (Ch.en 0)
  have hZ := clo_cl2 σ τ (Ch.en 0)
  have h2 := Ch.two_le
  set T := univ.filter fun y => σ y ∉ Z
  have hT : T = univ.filter fun y => τ y ∉ Z := by
    ext y; simp only [T, mem_filter, mem_univ, true_and]; exact not_congr (hZ y)
  have e1 : ∑ y ∈ T, Ch.sv (σ y) = ∑ v ∈ univ.filter (fun v => v ∉ Z), Ch.sv v :=
    Finset.sum_nbij' (fun y => σ y) (fun v => σ.symm v) (fun y hy => by simpa [T] using hy)
      (fun v hv => by simpa [T] using hv) (fun y _ => by simp) (fun v _ => by simp) (fun _ _ => rfl)
  have e2 : ∑ y ∈ T, Ch.sv (τ y) = ∑ v ∈ univ.filter (fun v => v ∉ Z), Ch.sv v := by
    rw [hT]
    exact Finset.sum_nbij' (fun y => τ y) (fun v => τ.symm v) (fun y hy => by simpa using hy)
      (fun v hv => by simpa using hv) (fun y _ => by simp) (fun v _ => by simp) (fun _ _ => rfl)
  have hle : ∀ y ∈ T, Ch.sv (σ y) ≤ Ch.sv (τ y) := by
    intro y hy
    have hy' : τ y ∉ Z := by rw [hT] at hy; simpa using hy
    rw [(hg y).1]
    rcases (hg y).2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · omega
    · rw [h1, sv_en_succ Ch (Ch.sv_lt y)]
      split_ifs with h
      · omega
      · exfalso; apply hy'
        rw [h1, show Ch.sv y + 1 = Ch.R by have := Ch.sv_lt y; omega, Ch.en_R]
        exact mem_clo σ τ _
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by rw [e1, e2])
  have := heq x (by simp [T, hx])
  rw [← this, (hg x).1]

end Stage



section Shift
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y} {P : Plan C}
  (Ch : Chain P)

/-- the global entry with the marked set determined by the target -/
noncomputable def Chain.Nt (x v w : C.V) : MvPolynomial (Sym2 Y) k :=
  if w = Ch.en (Ch.sv x + 1) ∧ Ch.mkd (Ch.sv x) then MvPolynomial.C (P.mrk x v w) else P.ord x v w

/-- stage map into `Fin R` -/
def Chain.fs (v : C.V) : Fin Ch.R := ⟨Ch.sv v, Ch.sv_lt v⟩

theorem fs_iff {v w : C.V} : Ch.fs v = Ch.fs w ↔ Ch.sv v = Ch.sv w := by
  simp [Chain.fs, Fin.ext_iff]

theorem en_succ_is_en {i : ℕ} (hi : i < Ch.R) :
    Ch.en (i + 1) = Ch.en (Ch.sv (Ch.en (i + 1))) := by
  rw [sv_en_succ Ch hi]
  split_ifs with h
  · rfl
  · rw [show i + 1 = Ch.R by omega, Ch.en_R]

noncomputable def Chain.rhoF (v : C.V) : C.V :=
  if v = Ch.en (Ch.sv v) then Ch.en (Ch.sv v + 1) else v

theorem rhoF_inj : Function.Injective Ch.rhoF := by
  intro v w h
  simp only [Chain.rhoF] at h
  have hv' := Ch.sv_lt v
  have hw' := Ch.sv_lt w
  have h2 := Ch.two_le
  by_cases hv : v = Ch.en (Ch.sv v) <;> by_cases hw : w = Ch.en (Ch.sv w)
  · rw [if_pos hv, if_pos hw] at h
    have := congrArg Ch.sv h
    rw [sv_en_succ Ch hv', sv_en_succ Ch hw'] at this
    have hs : Ch.sv v = Ch.sv w := by split_ifs at this <;> omega
    rw [hv, hw, hs]
  · rw [if_pos hv, if_neg hw] at h
    have := en_succ_is_en Ch hv'
    rw [h] at this
    exact absurd this hw
  · rw [if_neg hv, if_pos hw] at h
    have := en_succ_is_en Ch hw'
    rw [← h] at this
    exact absurd this hv
  · rw [if_neg hv, if_neg hw] at h
    exact h

/-- the shift `en i ↦ en (i+1)` -/
noncomputable def Chain.rho : C.V ≃ C.V :=
  Equiv.ofBijective Ch.rhoF ((Fintype.bijective_iff_injective_and_card _).2 ⟨rhoF_inj Ch, rfl⟩)

theorem rho_apply (v : C.V) : Ch.rho v = Ch.rhoF v := rfl

theorem rho_en {i : ℕ} (hi : i < Ch.R) : Ch.rho (Ch.en i) = Ch.en (i + 1) := by
  rw [rho_apply]; unfold Chain.rhoF; rw [Ch.sv_en i hi, if_pos rfl]

theorem rho_fix {v : C.V} (h : v ≠ Ch.en (Ch.sv v)) : Ch.rho v = v := by
  rw [rho_apply]; unfold Chain.rhoF; rw [if_neg h]

theorem good1_of_sp {σ τ : C.V ≃ C.V} (h1 : ∀ x, Ch.fs (σ x) = Ch.fs x)
    (h2 : ∀ x, Ch.fs (τ x) = Ch.fs x) : Ch.Good1 σ (τ.trans Ch.rho) := by
  have h1' : ∀ x, Ch.sv (σ x) = Ch.sv x := fun x => (fs_iff Ch).1 (h1 x)
  have h2' : ∀ x, Ch.sv (τ x) = Ch.sv x := fun x => (fs_iff Ch).1 (h2 x)
  refine ⟨fun x => ⟨h1' x, ?_⟩, fun i hi => ?_⟩
  · simp only [Equiv.trans_apply]
    by_cases he : τ x = Ch.en (Ch.sv (τ x))
    · right
      rw [he, rho_en Ch (Ch.sv_lt _), h2' x]
      refine ⟨rfl, ?_⟩
      rw [mem_Sd, Equiv.trans_apply, he, rho_en Ch (Ch.sv_lt _), h2' x]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    · left
      rw [rho_fix Ch he]
      refine ⟨h2' x, ?_⟩
      rw [mem_Sd, Equiv.trans_apply, rho_fix Ch he]
      intro hh
      have := congrArg Ch.sv hh.1
      rw [h2' x] at this
      exact sv_en_ne Ch (Ch.sv_lt x) this.symm
  · refine ⟨τ.symm (Ch.en i), ?_, ?_⟩
    · rw [← h2', Equiv.apply_symm_apply, Ch.sv_en i hi]
    · simp only [Equiv.trans_apply, Equiv.apply_symm_apply, rho_en Ch hi]

theorem sp_of_good1 {σ τ : C.V ≃ C.V} (h : Ch.Good1 σ τ) (x : C.V) :
    Ch.fs ((τ.trans Ch.rho.symm) x) = Ch.fs x := by
  rw [fs_iff]
  simp only [Equiv.trans_apply]
  have h2 := Ch.two_le
  rcases (h.1 x).2 with ⟨hi, _⟩ | ⟨hi, _⟩
  · by_cases he : τ x = Ch.en (Ch.sv (τ x))
    · exfalso
      -- the exit of the previous stage also hits `en (sv x)`
      set i := Ch.sv x
      have hiR := Ch.sv_lt x
      obtain ⟨y, hy1, hy2⟩ := h.2 (if i = 0 then Ch.R - 1 else i - 1) (by split_ifs <;> omega)
      have hyx : Ch.en ((if i = 0 then Ch.R - 1 else i - 1) + 1) = Ch.en i := by
        split_ifs with h0
        · rw [show Ch.R - 1 + 1 = Ch.R by omega, Ch.en_R, h0]
        · rw [show i - 1 + 1 = i by omega]
      have : y = x := by
        apply τ.injective; rw [hy2, hyx, he, hi]
      rw [this] at hy1
      split_ifs at hy1 <;> omega
    · rw [show Ch.rho.symm (τ x) = τ x from by
        rw [Equiv.symm_apply_eq, rho_fix Ch he]]
      exact hi
  · rw [hi, show Ch.en (Ch.sv x + 1) = Ch.rho (Ch.en (Ch.sv x)) from (rho_en Ch (Ch.sv_lt x)).symm,
      Equiv.symm_apply_apply, Ch.sv_en _ (Ch.sv_lt x)]

/-- the Good₁ sum factors over the stages -/
theorem sum_good1 :
    ∑ p ∈ (pairs C.V C.V).filter (fun p => Ch.Good1 p.1 p.2), ∏ x, Ch.Nt x (p.1 x) (p.2 x) =
    ∏ i, Sall (fun (x v w : {v // Ch.fs v = i}) => Ch.Nt x.1 v.1 (Ch.rho w.1)) := by
  rw [← block Ch.fs (fun x v w => Ch.Nt x v (Ch.rho w))]
  refine Finset.sum_nbij' (fun p => (p.1, p.2.trans Ch.rho.symm)) (fun q => (q.1, q.2.trans Ch.rho))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hg := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_pairs _, fun x => ?_, sp_of_good1 Ch hg⟩
    exact (fs_iff Ch).2 (hg.1 x).1
  · intro q hq
    have hq' := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_pairs _, good1_of_sp Ch hq'.1 hq'.2⟩
  · intro p _
    exact Prod.ext rfl (Equiv.ext fun x => by simp)
  · intro q _
    exact Prod.ext rfl (Equiv.ext fun x => by simp)
  · intro p _
    apply Finset.prod_congr rfl
    intro x _
    simp

end Shift



section Loc
variable {k Y : Type} [Field k] [CharP k 2] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y} {P : Plan C}
  (Ch : Chain P)

theorem sv_of_fs {i : Fin Ch.R} {v : C.V} (h : Ch.fs v = i) : Ch.sv v = i := by
  rw [← h]; rfl

theorem eval_ord (pt : Sym2 Y → k) (x v w : C.V) :
    MvPolynomial.eval pt (P.ord x v w) =
      if v.1 ≠ w.1 ∧ v.1 + w.1 = P.hue x then
        pt s(v.1, w.1) * (C.ρ v.1 (P.pow x) v.2 * C.ρ w.1 (P.pow x) w.2) else 0 := by
  unfold Plan.ord; split_ifs <;> simp

theorem eval_ord_ne {pt : Sym2 Y → k} {x v w : C.V} (h : MvPolynomial.eval pt (P.ord x v w) ≠ 0) :
    (v.1 ≠ w.1 ∧ v.1 + w.1 = P.hue x) ∧ pt s(v.1, w.1) ≠ 0 := by
  rw [eval_ord] at h
  split_ifs at h with hc
  · exact ⟨hc, left_ne_zero_of_mul h⟩
  · exact absurd rfl h

theorem eval_ord_pos {pt : Sym2 Y → k} {x v w : C.V} (h : P.ordNZ x v w) (hp : pt s(v.1, w.1) = 1) :
    MvPolynomial.eval pt (P.ord x v w) ≠ 0 := by
  rw [eval_ord, if_pos ⟨h.1, h.2.1⟩, hp, one_mul]
  exact mul_ne_zero h.2.2.1 h.2.2.2

theorem nt_int {i : Fin Ch.R} (x w : {v // Ch.fs v = i}) (hw : w.1 ≠ Ch.en i) (v : C.V) :
    Ch.Nt x.1 v (Ch.rho w.1) = P.ord x.1 v w.1 := by
  have hw' : Ch.sv w.1 = i := sv_of_fs Ch w.2
  have hx' : Ch.sv x.1 = i := sv_of_fs Ch x.2
  rw [rho_fix Ch (by rw [hw']; exact hw)]
  unfold Chain.Nt
  rw [if_neg]
  rintro ⟨h, _⟩
  have := congrArg Ch.sv h
  rw [hw', hx'] at this
  exact sv_en_ne Ch i.2 this.symm

theorem nt_exit {i : Fin Ch.R} (x : {v // Ch.fs v = i}) (v : C.V) :
    Ch.Nt x.1 v (Ch.rho (Ch.en i)) = if Ch.mkd i then MvPolynomial.C (P.mrk x.1 v (Ch.en (i + 1)))
      else P.ord x.1 v (Ch.en (i + 1)) := by
  have hx' : Ch.sv x.1 = i := sv_of_fs Ch x.2
  rw [rho_en Ch i.2]
  unfold Chain.Nt
  rw [hx']
  by_cases hm : Ch.mkd i
  · rw [if_pos ⟨rfl, hm⟩, if_pos hm]
  · rw [if_neg (fun h => hm h.2), if_neg hm]

theorem local_nz (i : Fin Ch.R) (hL : Ch.Local i) :
    Sall (fun (x v w : {v // Ch.fs v = i}) => Ch.Nt x.1 v.1 (Ch.rho w.1)) ≠ 0 := by
  obtain ⟨n, p, hpi, hcov, hp0, hpath, hmk, hunm, hhue, hlab⟩ := hL
  have hst : ∀ v : C.V, Ch.fs v = i ↔ Ch.sv v = i := fun v => by simp [Chain.fs, Fin.ext_iff]
  have pin : ∀ a ≤ n, Ch.fs (p a) = i := fun a ha => (hst _).2 ((hcov _).2 ⟨a, ha, rfl⟩)
  have psv : ∀ a ≤ n, Ch.sv (p a) = i := fun a ha => (hst _).1 (pin a ha)
  have cov : ∀ v : {v // Ch.fs v = i}, ∃ a ≤ n, p a = v.1 := fun v => (hcov v.1).1 ((hst _).1 v.2)
  have vsv : ∀ v : {v // Ch.fs v = i}, Ch.sv v.1 = i := fun v => (hst _).1 v.2
  let pe : ℕ → {v // Ch.fs v = i} := fun a =>
    if h : a ≤ n then ⟨p a, pin a h⟩ else ⟨p 0, pin 0 (Nat.zero_le _)⟩
  have pe_val : ∀ a ≤ n, (pe a).1 = p a := fun a ha => by simp [pe, ha]
  have pe_eq : ∀ (x : {v // Ch.fs v = i}) a, a ≤ n → x.1 = p a → x = pe a :=
    fun x a ha h => Subtype.ext (h.trans (pe_val a ha).symm)
  choose idx hidx using cov
  have idx_eq : ∀ x a, a ≤ n → x.1 = p a → idx x = a :=
    fun x a ha h => hpi _ (hidx x).1 _ ha ((hidx x).2.trans h)
  let succF : {v // Ch.fs v = i} → {v // Ch.fs v = i} := fun v =>
    if idx v < n then pe (idx v + 1) else pe 0
  have succ_inj : Function.Injective succF := by
    intro v w h
    simp only [succF] at h
    have hv := hidx v
    have hw := hidx w
    have key : idx v = idx w := by
      by_cases h1 : idx v < n <;> by_cases h2 : idx w < n <;> simp only [h1, h2, if_true, if_false] at h
      · have := congrArg Subtype.val h
        rw [pe_val _ (by omega), pe_val _ (by omega)] at this
        have := hpi _ (by omega) _ (by omega) this; omega
      · have := congrArg Subtype.val h
        rw [pe_val _ (by omega), pe_val _ (by omega)] at this
        have := hpi _ (by omega) _ (by omega) this; omega
      · have := congrArg Subtype.val h
        rw [pe_val _ (by omega), pe_val _ (by omega)] at this
        have := hpi _ (by omega) _ (by omega) this; omega
      · omega
    exact Subtype.ext (hv.2.symm.trans (key ▸ hw.2))
  let τ0 : {v // Ch.fs v = i} ≃ {v // Ch.fs v = i} :=
    Equiv.ofBijective succF ((Fintype.bijective_iff_injective_and_card _).2 ⟨succ_inj, rfl⟩)
  have τ0_lt : ∀ a < n, (τ0 (pe a)).1 = p (a + 1) := by
    intro a ha
    show (succF (pe a)).1 = _
    simp only [succF]
    rw [idx_eq (pe a) a ha.le (pe_val a ha.le), if_pos ha, pe_val _ ha]
  have τ0_n : τ0 (pe n) = pe 0 := by
    show succF (pe n) = _
    simp only [succF]
    rw [idx_eq (pe n) n le_rfl (pe_val n le_rfl), if_neg (lt_irrefl n)]
  -- the evaluation point
  let E : Sym2 Y → Prop := fun s => (∃ a < n, s = s((p a).1, (p (a + 1)).1)) ∨
    (¬ Ch.mkd i ∧ s = s((p n).1, (Ch.en (i + 1)).1))
  let pt : Sym2 Y → k := fun s => if E s then 1 else 0
  have ptE : ∀ s, pt s ≠ 0 → E s := fun s h => by
    by_contra hE; exact h (by simp [pt, hE])
  have Ept : ∀ s, E s → pt s = 1 := fun s h => by simp [pt, h]
  set N := (fun (x v w : {v // Ch.fs v = i}) => Ch.Nt x.1 v.1 (Ch.rho w.1)) with hN
  have e0v : (pe 0).1 = Ch.en i := by rw [pe_val 0 (Nat.zero_le _), hp0]
  have pne : ∀ a ≤ n, ∀ b ≤ n, a ≠ b → p a ≠ p b := fun a ha b hb hab h => hab (hpi a ha b hb h)
  -- uniqueness of the surviving pair
  have uniq : ∀ σ τ : {v // Ch.fs v = i} ≃ {v // Ch.fs v = i},
      (∀ x, MvPolynomial.eval pt (N x (σ x) (τ x)) ≠ 0) → σ = Equiv.refl _ ∧ τ = τ0 := by
    intro σ τ hq
    set xe := τ.symm (pe 0) with hxe_def
    have hxe : τ xe = pe 0 := by simp [xe]
    have c1 : ∀ x, x ≠ xe → (∃ a < n, x.1 = p a ∧ (((σ x).1 = p a ∧ (τ x).1 = p (a + 1)) ∨
        ((σ x).1 = p (a + 1) ∧ (τ x).1 = p a))) ∨ (¬ Ch.mkd i ∧ x.1 = p n) := by
      intro x hx
      have hτ : (τ x).1 ≠ Ch.en i := by
        intro h; apply hx; apply τ.injective; rw [hxe]; exact Subtype.ext (h.trans e0v.symm)
      have hne := hq x
      simp only [hN] at hne
      rw [nt_int Ch x (τ x) hτ] at hne
      obtain ⟨⟨_, hh⟩, hE⟩ := eval_ord_ne hne
      have hxs := vsv x
      rcases ptE _ hE with ⟨a, ha, hs⟩ | ⟨hm, hs⟩
      · left
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 := hlab _ _ (vsv (σ x)) (psv a ha.le) h1
          have e2 := hlab _ _ (vsv (τ x)) (psv (a + 1) ha) h2
          have hue : P.hue x.1 = P.hue (p a) := by
            rw [← hh, e1, e2]; exact (hpath a ha).2.1
          exact ⟨a, ha, hhue _ _ hxs (psv a ha.le) hue, Or.inl ⟨e1, e2⟩⟩
        · have e1 := hlab _ _ (vsv (σ x)) (psv (a + 1) ha) h1
          have e2 := hlab _ _ (vsv (τ x)) (psv a ha.le) h2
          have hue : P.hue x.1 = P.hue (p a) := by
            rw [← hh, e1, e2, add_comm]; exact (hpath a ha).2.1
          exact ⟨a, ha, hhue _ _ hxs (psv a ha.le) hue, Or.inr ⟨e1, e2⟩⟩
      · right
        refine ⟨hm, ?_⟩
        have hu := (hunm hm).1.2.1
        rw [Sym2.eq_iff] at hs
        have hue : P.hue x.1 = P.hue (p n) := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← hh, h1, h2]; exact hu
          · rw [← hh, h1, h2, add_comm]; exact hu
        exact hhue _ _ hxs (psv n le_rfl) hue
    have c2 : xe.1 = p n := by
      by_cases hm : Ch.mkd i
      · by_contra hne
        have hy : pe n ≠ xe := fun h => hne (by rw [← h, pe_val n le_rfl])
        rcases c1 (pe n) hy with ⟨a, ha, h1, _⟩ | ⟨hm', _⟩
        · rw [pe_val n le_rfl] at h1
          exact absurd (hpi n le_rfl a ha.le h1) (by omega)
        · exact hm' hm
      · have hne := hq xe
        simp only [hN] at hne
        rw [hxe, e0v, nt_exit Ch xe, if_neg hm] at hne
        have hnz := ord_ne P (fun h => hne (by rw [h, map_zero]))
        by_contra hne2
        exact (hunm hm).2 xe.1 (σ xe).1 (vsv xe) (vsv (σ xe)) hne2 hnz
    have c3 : ∀ x, x ≠ xe → ∃ a < n, x.1 = p a ∧ (((σ x).1 = p a ∧ (τ x).1 = p (a + 1)) ∨
        ((σ x).1 = p (a + 1) ∧ (τ x).1 = p a)) := by
      intro x hx
      rcases c1 x hx with h | ⟨_, h⟩
      · exact h
      · exact absurd (Subtype.ext (h.trans c2.symm)) hx
    have ne_xe : ∀ a < n, pe a ≠ xe := by
      intro a ha h
      have := congrArg Subtype.val h
      rw [pe_val a ha.le, c2] at this
      exact pne a ha.le n le_rfl (by omega) this
    have c4 : ∀ a, a < n → (τ (pe a)).1 = p (a + 1) ∧ (σ (pe a)).1 = p a := by
      intro a
      induction a with
      | zero =>
        intro ha
        obtain ⟨b, hb, h1, h2⟩ := c3 (pe 0) (ne_xe 0 ha)
        rw [pe_val 0 (Nat.zero_le _)] at h1
        have hb0 := hpi 0 (Nat.zero_le _) b hb.le h1
        subst hb0
        rcases h2 with ⟨h3, h4⟩ | ⟨_, h4⟩
        · exact ⟨h4, h3⟩
        · exfalso
          apply ne_xe 0 ha
          apply τ.injective
          rw [hxe]
          exact Subtype.ext (h4.trans (pe_val 0 (Nat.zero_le _)).symm)
      | succ a ih =>
        intro ha
        obtain ⟨b, hb, h1, h2⟩ := c3 (pe (a + 1)) (ne_xe (a + 1) ha)
        rw [pe_val (a + 1) ha.le] at h1
        have hb0 := hpi (a + 1) ha.le b hb.le h1
        subst hb0
        rcases h2 with ⟨h3, h4⟩ | ⟨_, h4⟩
        · exact ⟨h4, h3⟩
        · exfalso
          have ih' := (ih (by omega)).1
          have : τ (pe a) = τ (pe (a + 1)) := Subtype.ext (ih'.trans h4.symm)
          have := congrArg Subtype.val (τ.injective this)
          rw [pe_val a (by omega), pe_val (a + 1) ha.le] at this
          exact pne a (by omega) (a + 1) ha.le (by omega) this
    have c5 : (σ xe).1 = p n := by
      obtain ⟨b, hb, hbv⟩ := (⟨idx (σ xe), (hidx _).1, (hidx _).2⟩ : ∃ b ≤ n, p b = (σ xe).1)
      rcases Nat.lt_or_ge b n with hlt | hge
      · exfalso
        have : σ (pe b) = σ xe := Subtype.ext ((c4 b hlt).2.trans hbv)
        exact ne_xe b hlt (σ.injective this)
      · rw [← hbv, show b = n by omega]
    have xe_eq : xe = pe n := pe_eq xe n le_rfl c2
    refine ⟨Equiv.ext fun x => ?_, Equiv.ext fun x => ?_⟩
    · obtain ⟨a, ha, hav⟩ := (⟨idx x, (hidx x).1, (hidx x).2⟩ : ∃ a ≤ n, p a = x.1)
      rcases Nat.lt_or_ge a n with hlt | hge
      · rw [pe_eq x a ha hav.symm]
        exact Subtype.ext ((c4 a hlt).2.trans (pe_val a ha).symm)
      · have : x = xe := Subtype.ext (hav.symm.trans ((show a = n by omega) ▸ c2.symm))
        rw [this]
        exact Subtype.ext (c5.trans c2.symm)
    · obtain ⟨a, ha, hav⟩ := (⟨idx x, (hidx x).1, (hidx x).2⟩ : ∃ a ≤ n, p a = x.1)
      rcases Nat.lt_or_ge a n with hlt | hge
      · rw [pe_eq x a ha hav.symm]
        exact Subtype.ext ((c4 a hlt).1.trans (τ0_lt a hlt).symm)
      · have : x = pe n := pe_eq x n le_rfl (hav.symm.trans (by rw [show a = n by omega]))
        rw [this, τ0_n, ← xe_eq, hxe]
  -- the surviving term is nonzero
  have val : ∀ x, MvPolynomial.eval pt (N x x (τ0 x)) ≠ 0 := by
    intro x
    obtain ⟨a, ha, hav⟩ := (⟨idx x, (hidx x).1, (hidx x).2⟩ : ∃ a ≤ n, p a = x.1)
    simp only [hN]
    rcases Nat.lt_or_ge a n with hlt | hge
    · rw [pe_eq x a ha hav.symm]
      have hτ : (τ0 (pe a)).1 ≠ Ch.en i := by
        rw [τ0_lt a hlt, ← hp0]; exact pne (a + 1) hlt 0 (Nat.zero_le _) (by omega)
      rw [nt_int Ch (pe a) (τ0 (pe a)) hτ, τ0_lt a hlt, pe_val a ha]
      exact eval_ord_pos (hpath a hlt) (Ept _ (Or.inl ⟨a, hlt, rfl⟩))
    · have hx : x = pe n := pe_eq x n le_rfl (hav.symm.trans (by rw [show a = n by omega]))
      rw [hx, τ0_n, e0v, nt_exit Ch (pe n), pe_val n le_rfl]
      by_cases hm : Ch.mkd i
      · rw [if_pos hm, MvPolynomial.eval_C]; exact hmk hm
      · rw [if_neg hm]
        exact eval_ord_pos (hunm hm).1 (Ept _ (Or.inr ⟨hm, rfl⟩))
  intro h0
  have h1 := congrArg (MvPolynomial.eval pt) h0
  rw [sall_eq, map_zero, map_sum] at h1
  rw [Finset.sum_eq_single_of_mem ((Equiv.refl _, τ0) : _ × _) (mem_pairs _)] at h1
  · rw [map_prod] at h1
    exact (Finset.prod_ne_zero_iff.mpr (fun x _ => val x)) h1
  · intro q _ hq
    rw [map_prod]
    by_contra hne
    have hall := Finset.prod_ne_zero_iff.mp hne
    obtain ⟨hs, ht⟩ := uniq q.1 q.2 (fun x => hall x (mem_univ x))
    exact hq (Prod.ext hs ht)

end Loc



section Main
variable {k Y : Type} [Field k] [CharP k 2] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y}

theorem two_poly (r : Polynomial (MvPolynomial (Sym2 Y) k)) : r + r = 0 :=
  CharTwo.add_self_eq_zero r

theorem two_mv (r : MvPolynomial (Sym2 Y) k) : r + r = 0 := CharTwo.add_self_eq_zero r

theorem nt_in {P : Plan C} (Ch : Chain P) {x v w : C.V} (h : Ch.sv w = Ch.sv x) :
    Ch.Nt x v w = P.ord x v w := by
  unfold Chain.Nt
  rw [if_neg]
  rintro ⟨hw, _⟩
  have := congrArg Ch.sv hw
  rw [h] at this
  exact sv_en_ne Ch (Ch.sv_lt x) this.symm

theorem invo_good1 {P : Plan C} (Ch : Chain P) (p : (C.V ≃ C.V) × (C.V ≃ C.V))
    (h : Ch.Good1 p.1 p.2) :
    Ch.Good1 (invo (fun _ => Ch.en 0) p).1 (invo (fun _ => Ch.en 0) p).2 := by
  set Z := clo p.1 p.2 (Ch.en 0) with hZdef
  have e1 : ∀ x, (invo (fun _ => Ch.en 0) p).1 x = if p.1 x ∈ Z then p.1 x else p.2 x :=
    fun x => rfl
  have e2 : ∀ x, (invo (fun _ => Ch.en 0) p).2 x = if p.1 x ∈ Z then p.2 x else p.1 x :=
    fun x => rfl
  have hint : ∀ x, p.1 x ∉ Z → Ch.sv (p.2 x) = Ch.sv x := fun x hx => key_internal Ch h.1 x hx
  have hnot : ∀ x v, Ch.sv v = Ch.sv x → v ≠ Ch.en (Ch.sv x + 1) :=
    fun x v hv he => sv_en_ne Ch (Ch.sv_lt x) (by rw [← he]; exact hv)
  have hSd : Ch.Sd (invo (fun _ => Ch.en 0) p).1 (invo (fun _ => Ch.en 0) p).2 = Ch.Sd p.1 p.2 := by
    ext x
    rw [mem_Sd, mem_Sd, e2]
    by_cases hx : p.1 x ∈ Z
    · rw [if_pos hx]
    · rw [if_neg hx]
      have a1 := hnot x (p.1 x) ((h.1 x).1)
      have a2 := hnot x (p.2 x) (hint x hx)
      exact ⟨fun hh => absurd hh.1 a1, fun hh => absurd hh.1 a2⟩
  refine ⟨?_, ?_⟩
  · rw [hSd]
    intro x
    by_cases hx : p.1 x ∈ Z
    · rw [e1, e2, if_pos hx, if_pos hx]; exact h.1 x
    · rw [e1, e2, if_neg hx, if_neg hx]
      refine ⟨hint x hx, Or.inl ⟨(h.1 x).1, ?_⟩⟩
      rw [mem_Sd]
      intro hh
      exact hnot x (p.2 x) (hint x hx) hh.1
  · intro i hi
    obtain ⟨x, hx1, hx2⟩ := h.2 i hi
    refine ⟨x, hx1, ?_⟩
    have hxZ : p.1 x ∈ Z := by
      by_contra hn
      have := hint x hn
      rw [hx2, hx1] at this
      exact sv_en_ne Ch hi this
    rw [e2, if_pos hxZ, hx2]

theorem cert' {P : Plan C} (Ch : Chain P) (hF : Ch.Force)
    (hL : ∀ i < Ch.R, Ch.Local i) : P.HamNZ := by
  set x0 := Ch.en 0 with hx0
  set e := Fintype.equivFin C.V with he
  let N0 : C.V → C.V → Polynomial (MvPolynomial (Sym2 Y) k) :=
    fun v w => if (e v : ℕ) < e w then P.W x0 v w else 0
  have hN0 : ∀ v w, N0 v w + N0 w v = P.W x0 v w := by
    intro v w
    simp only [N0]
    by_cases h1 : (e v : ℕ) < e w
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : (e w : ℕ) < e v
      · rw [if_neg h1, if_pos h2, zero_add, W_symm]
      · have : v = w := e.injective (Fin.ext (by omega))
        subst this
        rw [if_neg h1, add_zero, W_diag]
  refine ⟨x0, N0, hN0, ?_⟩
  set N' := Function.update P.W x0 N0 with hN'def
  let A : C.V → C.V → C.V → MvPolynomial (Sym2 Y) k :=
    fun x v w => if x = x0 ∧ ¬ (e v : ℕ) < e w then 0 else P.ord x v w
  let B : C.V → C.V → C.V → MvPolynomial (Sym2 Y) k :=
    fun x v w => if x = x0 ∧ ¬ (e v : ℕ) < e w then 0 else MvPolynomial.C (P.mrk x v w)
  have hNAB : ∀ x v w, N' x v w = Polynomial.C (A x v w) + Polynomial.X * Polynomial.C (B x v w) := by
    intro x v w
    by_cases hx : x = x0
    · rw [hN'def, hx, Function.update_self]
      simp only [N0, A, B]
      by_cases h1 : (e v : ℕ) < e w
      · simp [h1, Plan.W]
      · simp [h1]
    · rw [hN'def, Function.update_of_ne hx]
      simp [A, B, hx, Plan.W]
  -- the weights
  let Ωp : (C.V ≃ C.V) × (C.V ≃ C.V) → Finset C.V → MvPolynomial (Sym2 Y) k := fun p S =>
    ∏ x, (if x ∈ S then B x (p.1 x) (p.2 x) else A x (p.1 x) (p.2 x))
  let Ω : (C.V ≃ C.V) × (C.V ≃ C.V) → Finset C.V → MvPolynomial (Sym2 Y) k := fun p S =>
    ∏ x, (if x ∈ S then MvPolynomial.C (P.mrk x (p.1 x) (p.2 x)) else P.ord x (p.1 x) (p.2 x))
  have hΩp : ∀ p S, Ωp p S = if (e (p.1 x0) : ℕ) < e (p.2 x0) then Ω p S else 0 := by
    intro p S
    by_cases hlt : (e (p.1 x0) : ℕ) < e (p.2 x0)
    · rw [if_pos hlt]
      apply Finset.prod_congr rfl
      intro x _
      have hc : ¬ (x = x0 ∧ ¬ (e (p.1 x) : ℕ) < e (p.2 x)) := by
        rintro ⟨rfl, h⟩; exact h hlt
      simp only [A, B, if_neg hc]
    · rw [if_neg hlt]
      apply Finset.prod_eq_zero (mem_univ x0)
      have hc : x0 = x0 ∧ ¬ (e (p.1 x0) : ℕ) < e (p.2 x0) := ⟨rfl, hlt⟩
      simp only [A, B, if_pos hc]
      split_ifs <;> rfl
  have hΩsw : ∀ p S, Ω (p.2, p.1) S = Ω p S := by
    intro p S
    apply Finset.prod_congr rfl
    intro x _
    simp only [mrk_symm P x (p.2 x), ord_symm P x (p.2 x)]
  have hΩdiag : ∀ p S, p.1 x0 = p.2 x0 → Ω p S = 0 := by
    intro p S h
    apply Finset.prod_eq_zero (mem_univ x0)
    rw [h]
    split_ifs
    · rw [mrk_diag, map_zero]
    · rw [ord_diag]
  have hpair : ∀ p S, Ωp p S + Ωp (p.2, p.1) S = Ω p S := by
    intro p S
    rw [hΩp, hΩp]
    simp only
    by_cases h1 : (e (p.1 x0) : ℕ) < e (p.2 x0)
    · rw [if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : (e (p.2 x0) : ℕ) < e (p.1 x0)
      · rw [if_neg h1, if_pos h2, zero_add, hΩsw]
      · have : p.1 x0 = p.2 x0 := e.injective (Fin.ext (by omega))
        rw [if_neg h1, if_neg h2, add_zero, hΩdiag p S this]
  have hforce : ∀ p S, Conn p.1 p.2 → S.card = P.t → Ωp p S ≠ 0 →
      Ch.Good p.1 p.2 S ∨ Ch.Good p.2 p.1 S := by
    intro p S hc hS hne
    have hall := Finset.prod_ne_zero_iff.mp hne
    apply hF p.1 p.2 S hc hS
    · intro x hx
      have h := hall x (mem_univ x)
      rw [if_pos hx] at h
      simp only [B] at h
      split_ifs at h with hh
      · exact absurd rfl h
      · intro h0; apply h; rw [h0, map_zero]
    · intro x hx
      have h := hall x (mem_univ x)
      rw [if_neg hx] at h
      simp only [A] at h
      split_ifs at h with hh
      · exact absurd rfl h
      · exact ord_ne P h
  have homega : ∀ p : (C.V ≃ C.V) × (C.V ≃ C.V), Ω p (Ch.Sd p.1 p.2) = ∏ x, Ch.Nt x (p.1 x) (p.2 x) := by
    intro p
    apply Finset.prod_congr rfl
    intro x _
    unfold Chain.Nt
    by_cases h : p.2 x = Ch.en (Ch.sv x + 1) ∧ Ch.mkd (Ch.sv x)
    · rw [if_pos ((mem_Sd Ch).2 h), if_pos h]
    · rw [if_neg (fun hh => h ((mem_Sd Ch).1 hh)), if_neg h]
  -- step 1: cancellation of disconnected pairs
  have g1 : Sall N' = ∑ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      ∏ x, N' x (p.1 x) (p.2 x) := by
    rw [sall_eq, ← Finset.sum_filter_add_sum_filter_not (pairs C.V C.V) (fun p => Conn p.1 p.2)]
    rw [gc_cancel two_poly N' (fun p => p.1 x0) (pairs C.V C.V) (fun p _ => mem_pairs _) ?_ ?_,
      add_zero]
    · intro p _
      show (if p.1 x0 ∈ clo p.1 p.2 (p.1 x0) then p.1 x0 else p.2 x0) = p.1 x0
      rw [if_pos (mem_clo _ _ _)]
    · intro p _ x hx
      have hx0' : x ≠ x0 := by rintro rfl; exact hx (mem_clo _ _ _)
      rw [hN'def, Function.update_of_ne hx0']
      exact ⟨W_symm P x _ _, fun h => by rw [h]; exact W_diag P x _⟩
  -- step 2: the coefficient
  have g2 : (Sall N').coeff P.t = ∑ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      ∑ S ∈ (univ : Finset C.V).powerset.filter (fun S => S.card = P.t), Ωp p S := by
    rw [g1, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro p _
    simp only [hNAB]
    rw [coeff_prod_lin]
    apply Finset.sum_congr rfl
    intro S _
    exact prod_split S _ _
  -- step 3: orientation
  have g3 : ∑ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      ∑ S ∈ (univ : Finset C.V).powerset.filter (fun S => S.card = P.t), Ωp p S =
      ∑ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      ∑ S ∈ (univ : Finset C.V).powerset.filter (fun S => S.card = P.t),
        ((if Ch.Good p.1 p.2 S then Ωp p S else 0) + (if Ch.Good p.2 p.1 S then Ωp p S else 0)) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hc := (mem_filter.mp hp).2
    apply Finset.sum_congr rfl
    intro S hS
    have hSc := (mem_filter.mp hS).2
    by_cases h0 : Ωp p S = 0
    · rw [h0]; simp
    · rcases hforce p S hc hSc h0 with hg | hg
      · rw [if_pos hg, if_neg (not_both Ch hc hg), add_zero]
      · rw [if_neg (fun hg' => not_both Ch hc hg' hg), if_pos hg, zero_add]
  have g4 : ∑ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      ∑ S ∈ (univ : Finset C.V).powerset.filter (fun S => S.card = P.t),
        (if Ch.Good p.2 p.1 S then Ωp p S else 0) =
      ∑ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      ∑ S ∈ (univ : Finset C.V).powerset.filter (fun S => S.card = P.t),
        (if Ch.Good p.1 p.2 S then Ωp (p.2, p.1) S else 0) := by
    refine Finset.sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_pairs _, conn_symm' (mem_filter.mp hp).2⟩
    · intro p hp
      exact mem_filter.mpr ⟨mem_pairs _, conn_symm' (mem_filter.mp hp).2⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  have g5 : ∀ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      ∑ S ∈ (univ : Finset C.V).powerset.filter (fun S => S.card = P.t),
        (if Ch.Good p.1 p.2 S then Ω p S else 0) =
      if Ch.Good1 p.1 p.2 then ∏ x, Ch.Nt x (p.1 x) (p.2 x) else 0 := by
    intro p hp
    have hc := (mem_filter.mp hp).2
    by_cases hg1 : Ch.Good1 p.1 p.2
    · rw [if_pos hg1, Finset.sum_eq_single_of_mem (Ch.Sd p.1 p.2)
        (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), good1_card Ch hg1⟩)]
      · rw [if_pos hg1.1]; exact homega p
      · intro S _ hS
        rw [if_neg]
        intro hg
        exact hS (good_S Ch hg)
    · rw [if_neg hg1]
      apply Finset.sum_eq_zero
      intro S _
      rw [if_neg]
      intro hg
      apply hg1
      have := good_S Ch hg
      subst this
      exact ⟨hg, fun i hi => conn_exit Ch hc hg hi⟩
  have hsym2 : ∀ p ∈ (pairs C.V C.V).filter (fun p => Ch.Good1 p.1 p.2), ∀ x,
      p.1 x ∉ clo p.1 p.2 ((fun _ => Ch.en 0) p) →
      Ch.Nt x (p.2 x) (p.1 x) = Ch.Nt x (p.1 x) (p.2 x) ∧
        (p.1 x = p.2 x → Ch.Nt x (p.1 x) (p.2 x) = 0) := by
    intro p hp x hx
    have hg := (mem_filter.mp hp).2
    have h1 : Ch.sv (p.2 x) = Ch.sv x := key_internal Ch hg.1 x hx
    have h2 : Ch.sv (p.1 x) = Ch.sv x := (hg.1 x).1
    rw [nt_in Ch h1, nt_in Ch h2]
    exact ⟨ord_symm P x _ _, fun h => by rw [h]; exact ord_diag P x _⟩
  have g6 : ∑ p ∈ (pairs C.V C.V).filter (fun p => Ch.Good1 p.1 p.2),
      ∏ x, Ch.Nt x (p.1 x) (p.2 x) =
      ∑ p ∈ (pairs C.V C.V).filter (fun p => Conn p.1 p.2),
      (if Ch.Good1 p.1 p.2 then ∏ x, Ch.Nt x (p.1 x) (p.2 x) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((pairs C.V C.V).filter (fun p => Ch.Good1 p.1 p.2))
      (fun p => Conn p.1 p.2)]
    rw [gc_cancel two_mv (fun x v w => Ch.Nt x v w) (fun _ => Ch.en 0) _
      (fun p hp => mem_filter.mpr ⟨mem_pairs _, invo_good1 Ch p (mem_filter.mp hp).2⟩)
      (fun _ _ => rfl) hsym2, add_zero]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> rfl
  have hne : ∏ i, Sall (fun (x v w : {v // Ch.fs v = i}) => Ch.Nt x.1 v.1 (Ch.rho w.1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => local_nz Ch i (hL i i.2))
  intro hz
  apply hne
  rw [← sum_good1 Ch, g6, ← Finset.sum_congr rfl g5]
  have := g2
  rw [hz, Polynomial.coeff_zero, g3] at this
  simp only [Finset.sum_add_distrib] at this
  rw [g4] at this
  refine Eq.trans ?_ this.symm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs
  · exact (hpair p S).symm
  · simp

end Main

/-- forced shape gives a nonzero coefficient -/
theorem cert {k Y' : Type} [Field k] [CharP k 2] [AddCommGroup Y'] [Fintype Y']
    {C : Cfg k Y'} (P : Plan C) (Ch : Chain P) (hF : Ch.Force)
    (hL : ∀ i < Ch.R, Ch.Local i) : P.HamNZ := cert' Ch hF hL

end K363
end

section
/-! CASE-Y2 (section 4.6): an odd number of two-point levels, `S_a ≠ 0`, coefficient `z^(r-1)`. -/

namespace K363
open Finset
open scoped Classical

section Y2
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y]

theorem rho_at {C : Cfg k Y} {w : C.V} {y : Y} {e l : ℕ} (h1 : w.1 = y) (h2 : (w.2 : ℕ) = l)
    (h : C.ρ y e l ≠ 0) : C.ρ w.1 e w.2 ≠ 0 := by
  subst h1 h2; exact h

theorem bflip {s s' : Bool} (h : ¬ s = s') : s = !s' := by
  revert s s'; decide

set_option maxHeartbeats 4000000 in
/-- the construction from level paths; `q + 1` is the height of `a`, `r` the height of `b` -/
theorem y2_core (ho2 : Odd2 Y) (C : Cfg k Y) {a b : Y} {q r : ℕ} (hab : a ≠ b)
    (hma : C.m a = q + 1) (hmb : C.m b = r) (hqr : q + 1 ≤ r) (hq : 0 < q)
    (hle : ∀ y, y ≠ a → y ≠ b → C.m y ≤ q) (hs : C.ρ a (q + 1) q ≠ 0)
    (t : ℕ → Y) (n : ℕ → ℕ) (qq : ℕ → ℕ → Y) (H : ℕ → Y → Y)
    (L : ∀ j < q, LevPath (C.D j) (t j) (t (j + 1)) (n j) (qq j) (H j))
    (t0 : t 0 = b) (t1 : t 1 = b) (tq : t q = b) (tab : ∀ j, t j = a ∨ t j = b)
    (hex : ∀ j < q, (t (j + 1) = b ∧ qq j (n j - 1) ≠ a) ∨
      (t (j + 1) = a ∧ qq j (n j - 1) = a)) :
    ∃ (P : Plan C) (Ch : Chain P), Ch.Force ∧ ∀ i < Ch.R, Ch.Local i := by
  -- labels and levels
  have lev1 : ∀ v : C.V, v.1 ≠ b → (v.2 : ℕ) ≤ q := by
    intro v h
    have h1 := v.2.2
    by_cases h2 : v.1 = a
    · have h3 : C.m v.1 = C.m a := congrArg C.m h2
      omega
    · have := hle _ h2 h; omega
  have levr : ∀ v : C.V, (v.2 : ℕ) < r := by
    intro v
    by_cases h : v.1 = b
    · have h1 := v.2.2
      have h3 : C.m v.1 = C.m b := congrArg C.m h
      omega
    · have := lev1 v h; omega
  have hmt : ∀ i j, j ≤ q → j < C.m (t i) := by
    intro i j hj
    rcases tab i with h | h
    · rw [h, hma]; omega
    · rw [h, hmb]; omega
  let aq : C.V := ⟨a, ⟨q, by omega⟩⟩
  let bq : C.V := ⟨b, ⟨q, by omega⟩⟩
  let b0 : C.V := ⟨b, ⟨0, by omega⟩⟩
  have aq2 : (aq.2 : ℕ) = q := rfl
  have bq2 : (bq.2 : ℕ) = q := rfl
  have b02 : (b0.2 : ℕ) = 0 := rfl
  have haqbq : aq ≠ bq := fun h => hab (congrArg (fun v : C.V => v.1) h)
  have levq : ∀ v : C.V, (v.2 : ℕ) = q → v = aq ∨ v = bq := by
    intro v h
    have h1 := v.2.2
    by_cases h2 : v.1 = a
    · exact Or.inl (v_ext h2 h)
    · by_cases h3 : v.1 = b
      · exact Or.inr (v_ext h3 h)
      · have := hle _ h2 h3; omega
  let P : Plan C :=
    { hue := fun v => if (v.2 : ℕ) < q then H v.2 v.1 else if (v.2 : ℕ) = q then a + b else b + b
      pow := fun v => if v = aq then q + 1 else v.2
      ε := fun y y' => (y = b ∧ y' ≠ a) ∨ (y = a ∧ y' = a)
      t := r - 1 }
  have hue1 : ∀ v : C.V, (v.2 : ℕ) < q → P.hue v = H v.2 v.1 := fun v h => if_pos h
  have hue2 : ∀ v : C.V, (v.2 : ℕ) = q → P.hue v = a + b := fun v h =>
    (if_neg (by omega)).trans (if_pos h)
  have hue3 : ∀ v : C.V, q < (v.2 : ℕ) → P.hue v = b + b := fun v h =>
    (if_neg (by omega)).trans (if_neg (by omega))
  have pow1 : ∀ v : C.V, v ≠ aq → P.pow v = v.2 := fun v h => if_neg h
  have powa : P.pow aq = q + 1 := if_pos rfl
  let sv : C.V → ℕ := fun v => if (v.2 : ℕ) < q ∨ v = bq then v.2 else v.2 + 1
  have sv1 : ∀ v : C.V, (v.2 : ℕ) < q → sv v = v.2 := fun v h => if_pos (Or.inl h)
  have svb : sv bq = q := if_pos (Or.inr rfl)
  have sva : sv aq = q + 1 := if_neg (by
    rintro (h | h)
    · omega
    · exact haqbq h)
  have sv3 : ∀ v : C.V, q < (v.2 : ℕ) → sv v = v.2 + 1 := fun v h => if_neg (by
    rintro (h1 | h1)
    · omega
    · rw [h1] at h; omega)
  have svcase : ∀ v : C.V, (v.2 : ℕ) < q ∨ v = bq ∨ v = aq ∨ q < (v.2 : ℕ) := by
    intro v
    rcases lt_trichotomy (v.2 : ℕ) q with h | h | h
    · exact Or.inl h
    · rcases levq v h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  let en : ℕ → C.V := fun i => if i ≤ q then vx b0 (t i) i else if i = q + 1 then aq else
    if i ≤ r then vx b0 b (i - 1) else b0
  have en1 : ∀ i, i ≤ q → (en i).1 = t i ∧ ((en i).2 : ℕ) = i := by
    intro i h
    have : en i = vx b0 (t i) i := if_pos h
    rw [this]
    exact ⟨vx_fst _ (hmt i i h), vx_snd _ (hmt i i h)⟩
  have en2 : en (q + 1) = aq := (if_neg (by omega)).trans (if_pos rfl)
  have en3 : ∀ i, q + 1 < i → i ≤ r → (en i).1 = b ∧ ((en i).2 : ℕ) = i - 1 := by
    intro i h h'
    have : en i = vx b0 b (i - 1) :=
      (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos h'))
    rw [this]
    exact ⟨vx_fst _ (by omega), vx_snd _ (by omega)⟩
  have en4 : en (r + 1) = b0 :=
    (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))
  have en0 : en 0 = b0 := v_ext ((en1 0 (by omega)).1.trans t0) (en1 0 (by omega)).2
  have enq : en q = bq := v_ext ((en1 q le_rfl).1.trans tq) (en1 q le_rfl).2
  let Ch : Chain P :=
    { R := r + 1, two_le := by omega, sv := sv, en := en, mkd := fun i => i ≠ q ∧ i ≠ q + 1
      sv_lt := fun v => by
        have := levr v
        rcases svcase v with h | h | h | h
        · rw [sv1 v h]; omega
        · rw [h, svb]; omega
        · rw [h, sva]; omega
        · rw [sv3 v h]; omega
      sv_en := fun i hi => by
        rcases lt_trichotomy i q with h | h | h
        · have := (en1 i h.le).2
          rw [sv1 _ (by omega), this]
        · rw [h, enq, svb]
        · by_cases h1 : i = q + 1
          · rw [h1, en2, sva]
          · have := (en3 i (by omega) (by omega)).2
            rw [sv3 _ (by omega), this]; omega
      en_R := en4.trans en0.symm
      t_eq := by
        have e : (range (r + 1)).filter (fun i => i ≠ q ∧ i ≠ q + 1) =
            ((range (r + 1)).erase q).erase (q + 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
          tauto
        have e2 : (((range (r + 1)).erase q).erase (q + 1)).card = r - 1 := by
          rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range]
          · omega
          · rw [Finset.mem_range]; omega
          · rw [Finset.mem_erase, Finset.mem_range]; omega
        refine Eq.trans (congrArg Finset.card (Eq.trans ?_ e)) e2
        ext i; simp only [Finset.mem_filter] }
  have hbex : ∀ e i, e < r → C.ρ b e i = if i = e then 1 else 0 := fun e i h =>
    C.ρ_lt b e i (by omega)
  have hbr : C.ρ b r 0 ≠ 0 := by
    have := C.ρ_bot b (by omega)
    rwa [hmb] at this
  refine ⟨P, Ch, ?_, ?_⟩
  · intro σ τ S hc hS hm ho
    have hS : S.card = r - 1 := hS
    let tag : C.V → ℕ := P.pow
    have tag1 : ∀ v, v ≠ aq → tag v = v.2 := pow1
    have taga : tag aq = q + 1 := powa
    -- marked modes
    have Sab : ∀ x ∈ S, P.hue x ≠ a + b := by
      intro x hx h
      obtain ⟨s, h1, h2, -⟩ := mrk_leg (hm x hx)
      rw [h] at h1
      rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, add_comm] at h1
        exact h4 (add_right_cancel h1)
      · rw [h3, h4] at h1
        exact hab (add_left_cancel h1)
    have Sbq : bq ∉ S := fun h => Sab _ h (hue2 _ rfl)
    have Saq : aq ∉ S := fun h => Sab _ h (hue2 _ rfl)
    have Sne : ∀ x ∈ S, x ≠ aq := by rintro x hx rfl; exact Saq hx
    have Sneb : ∀ x ∈ S, (x.2 : ℕ) ≠ q := by
      intro x hx h
      rcases levq x h with rfl | rfl
      · exact Saq hx
      · exact Sbq hx
    have Shi : ∀ x ∈ S, q < (x.2 : ℕ) → ∀ s, (ver σ τ (x, s)).1 = b := by
      intro x hx h
      have hh := hue3 x h
      obtain ⟨s, h1, h2, -⟩ := mrk_leg (hm x hx)
      rw [hh] at h1
      have h5 : (ver σ τ (x, s)).1 = b ∧ (ver σ τ (x, !s)).1 = b := by
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [h3] at h1
          exact ⟨h3, add_left_cancel h1⟩
        · exfalso
          rw [h3, h4] at h1
          apply hab
          have : (a - b) + (a - b) = 0 := by
            have : (a - b) + (a - b) = (a + a) - (b + b) := by abel
            rw [this, h1, sub_self]
          exact sub_eq_zero.1 (ho2 _ this)
      intro s'
      by_cases h6 : s' = s
      · rw [h6]; exact h5.1
      · have : s' = !s := bflip (by assumption)
        rw [this]; exact h5.2
    have ordl : ∀ x, x ∉ S → ∀ s, C.ρ (ver σ τ (x, s)).1 (tag x) (ver σ τ (x, s)).2 ≠ 0 :=
      fun x hx s => (ord_leg (ho x hx) s).2.2
    -- rising legs
    have upl : ∀ i, ∀ l ∈ UU tag σ τ i, l.1 ∈ S ∧ tag l.1 = i ∧ ((ver σ τ l).2 : ℕ) = i + 1 ∧
        ((ver σ τ l).1 = b ∨ ((ver σ τ l).1 = a ∧ (ver σ τ (fl l)).1 = a)) ∧
        C.ρ (ver σ τ (fl l)).1 (tag l.1) (ver σ τ (fl l)).2 ≠ 0 := by
      rintro i ⟨x, s⟩ hl
      obtain ⟨h1, h2⟩ := mem_UU.1 hl
      have h1 : tag x ≤ i := h1
      by_cases hx : x ∈ S
      · obtain ⟨s', -, h4, h5, h6⟩ := mrk_leg (hm x hx)
        by_cases hss : s = s'
        · subst hss
          have h7 := (rho_lev _ h5).1
          have h8 : P.pow x = tag x := rfl
          refine ⟨hx, by show tag x = i; omega, by omega, ?_, h6⟩
          rcases h4 with h4 | h4
          · exact Or.inl h4.1
          · exact Or.inr h4
        · exfalso
          have : s = !s' := bflip (by assumption)
          rw [← this] at h6
          have h7 := (rho_lev _ h6).1
          have h8 : P.pow x = tag x := rfl
          omega
      · exfalso
        have := (rho_lev _ (ordl x hx s)).1
        omega
    have upu : ∀ i, ∀ l ∈ UU tag σ τ i, ∀ l' ∈ UU tag σ τ i, l.1 = l'.1 → l = l' := by
      intro i l hl l' hl' h
      rcases leg_eq l l' h with h | h
      · exact h
      · exfalso
        have h1 := upl i l' hl'
        have h2 := (rho_lev _ h1.2.2.2.2).1
        have h3 := (mem_UU.1 hl).2
        rw [h] at h3
        omega
    have hue : ∀ x, (σ x).1 + (τ x).1 = P.hue x := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨s, h, -⟩ := mrk_leg (hm x hx)
        cases s
        · exact h
        · rw [← h]; exact add_comm _ _
      · exact (ho x hx).2.1
    have hue' : ∀ x s, (ver σ τ (x, s)).1 + (ver σ τ (x, !s)).1 = P.hue x := by
      intro x s
      cases s
      · exact hue x
      · rw [← hue x]; exact add_comm _ _
    -- tags versus levels
    have teq : ∀ i, i ≠ q → (univ.filter fun x : C.V => tag x ≤ i) =
        univ.filter fun v : C.V => (v.2 : ℕ) ≤ i := by
      intro i hi
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = aq
      · rw [hx, taga]; omega
      · rw [tag1 x hx]
    have hUD : ∀ i, i ≠ q → (UU tag σ τ i).card = (DD tag σ τ i).card := by
      intro i hi
      have := cut_card tag σ τ i
      rw [teq i hi] at this
      omega
    let bt : C.V := ⟨b, ⟨r - 1, by omega⟩⟩
    have bt2 : (bt.2 : ℕ) = r - 1 := rfl
    have hUne : ∀ i, i ≠ q → i < r - 1 → (UU tag σ τ i).Nonempty := by
      intro i hi hi'
      obtain ⟨l, hl⟩ := cross_leg (i := i) hc tag ⟨b0, Nat.zero_le _⟩ ⟨bt, hi'⟩
      rcases hl with h | h
      · exact ⟨l, h⟩
      · rw [← Finset.card_pos, hUD i hi]; exact Finset.card_pos.2 ⟨l, h⟩
    -- the exceptional cut
    have low : (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q) =
        insert aq (insert bq (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases h1 : (v.2 : ℕ) = q
        · rcases levq v h1 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (by omega))
      · rintro (h | h | h)
        · rw [h]
        · rw [h]
        · omega
    have lowt : (univ.filter fun x : C.V => tag x ≤ q) =
        insert bq (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h0 : v = aq
      · constructor
        · intro h
          rw [h0, taga] at h
          omega
        · rintro (h | h)
          · exact absurd (h0.symm.trans h) haqbq
          · rw [h0, aq2] at h; omega
      · rw [tag1 v h0]
        constructor
        · intro h
          by_cases h1 : (v.2 : ℕ) = q
          · rcases levq v h1 with h2 | h2
            · exact absurd h2 h0
            · exact Or.inl h2
          · exact Or.inr (by omega)
        · rintro (h | h)
          · rw [h]
          · omega
    have nb : bq ∉ (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bq2]; omega
    have na : aq ∉ insert bq (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, aq2]
      rintro (h | h)
      · exact haqbq h
      · omega
    have hUq : UU tag σ τ q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      obtain ⟨h1, h2, -⟩ := upl q l hl
      rw [tag1 _ (Sne _ h1)] at h2
      exact Sneb _ h1 h2
    have hDq : (DD tag σ τ q).card = 2 := by
      have := cut_card tag σ τ q
      rw [hUq, Finset.card_empty, lowt, low, Finset.card_insert_of_notMem na] at this
      omega
    have hsum : ∀ i, i < q → ∑ x ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i),
        ((σ x).1 + (τ x).1) =
        2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), v.1 + t (i + 1) - b := by
      intro i hi
      have h1 := hue_sum (C := C) t n qq H i (fun j hj => L j (by omega))
      rw [t0] at h1
      rw [← h1, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := (Finset.mem_filter.1 hx).2
      rw [hue x, hue1 x (by omega)]
    have hlabq : ∑ l ∈ DD tag σ τ q, (ver σ τ l).1 = a + b := by
      have h1 := cut_eq (fun y : Y => y) tag σ τ q
      rw [hUq, Finset.sum_empty, lowt, low, Finset.sum_insert na, Finset.sum_insert nb,
        Finset.sum_insert nb, hsum (q - 1) (by omega), Nat.sub_add_cancel hq, tq, hue bq,
        hue2 bq rfl, zero_sub, neg_eq_iff_eq_neg] at h1
      rw [h1]
      show -(a + b + _ - 2 • (a + (b + _))) = a + b
      rw [smul_add, smul_add, two_nsmul a, two_nsmul b]
      abel
    -- all marks are at different tags
    have hbtS : q + 1 < r → bt ∈ S := by
      intro hr
      by_contra hx
      have h1 := fun s => ord_leg (ho bt hx) s
      have hh : P.hue bt = b + b := hue3 bt (by rw [bt2]; omega)
      have hnb : ∀ s, (ver σ τ (bt, s)).1 ≠ b := by
        intro s h
        obtain ⟨h2, h3, -⟩ := h1 s
        rw [hh, h] at h3
        rw [h] at h2
        exact h2 (add_left_cancel h3).symm
      have hD : ∀ s, (bt, s) ∈ DD tag σ τ q := by
        intro s
        refine mem_DD.2 ⟨lev1 _ (hnb s), ?_⟩
        show q < tag bt
        rw [tag1 bt (fun h => hab (congrArg (fun v : C.V => v.1) h).symm), bt2]; omega
      have hne : ((bt, false) : C.V × Bool) ≠ (bt, true) := by simp
      have e : ({(bt, false), (bt, true)} : Finset (C.V × Bool)) = DD tag σ τ q := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro l hl
          rcases Finset.mem_insert.1 hl with h | h
          · rw [h]; exact hD _
          · rw [Finset.mem_singleton.1 h]; exact hD _
        · rw [hDq, Finset.card_pair hne]
      rw [← e, Finset.sum_pair hne] at hlabq
      have h3 := hue bt
      rw [hh] at h3
      have h4 : b + b = a + b := h3.symm.trans hlabq
      exact hab (add_right_cancel h4).symm
    have hM : ∀ i, i < r → i ≠ q → ∃ x ∈ S, tag x = i := by
      intro i hi hiq
      by_cases h : i < r - 1
      · obtain ⟨l, hl⟩ := hUne i hiq h
        have := upl i l hl
        exact ⟨l.1, this.1, this.2.1⟩
      · have h2 := hbtS (by omega)
        refine ⟨bt, h2, ?_⟩
        rw [tag1 _ (Sne _ h2), bt2]; omega
    have hN : ∀ x ∈ S, ∀ y ∈ S, tag x = tag y → x = y := by
      have h1 : (range r).erase q ⊆ S.image tag := by
        intro i hi
        obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hi
        obtain ⟨x, hx, h4⟩ := hM i (Finset.mem_range.1 h3) h2
        exact Finset.mem_image.2 ⟨x, hx, h4⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range] at h2
      have h3 : (S.image tag).card = S.card := le_antisymm Finset.card_image_le (by omega)
      intro x hx y hy h
      exact Finset.injOn_of_card_image_eq h3 hx hy h
    have hU1 : ∀ i, i ≠ q → i < r - 1 → ∃ lu, UU tag σ τ i = {lu} := by
      intro i hi hi'
      obtain ⟨l, hl⟩ := hUne i hi hi'
      refine ⟨l, Finset.eq_singleton_iff_unique_mem.2 ⟨hl, fun l' hl' => ?_⟩⟩
      have h1 := upl i l hl
      have h2 := upl i l' hl'
      exact upu i l' hl' l hl (hN _ h2.1 _ h1.1 (h2.2.1.trans h1.2.1.symm))
    have hlabel : ∀ i, i < q → ∀ lu ld, UU tag σ τ i = {lu} → DD tag σ τ i = {ld} →
        (ver σ τ lu).1 - (ver σ τ ld).1 = t (i + 1) - b := by
      intro i hi lu ld h1 h2
      have h3 := cut_eq (fun y : Y => y) tag σ τ i
      rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton, teq i (by omega), hsum i hi] at h3
      rw [h3]; abel
    -- the bottom cut
    obtain ⟨ld, hld, hvd⟩ : ∃ ld, DD tag σ τ 0 = {ld} ∧ ver σ τ ld = b0 := by
      obtain ⟨lu, hlu⟩ := hU1 0 (by omega) (by omega)
      have h1 := hUD 0 (by omega)
      rw [hlu, Finset.card_singleton] at h1
      obtain ⟨ld, hld⟩ := Finset.card_eq_one.1 h1.symm
      have mlu : lu ∈ UU tag σ τ 0 := by rw [hlu]; exact Finset.mem_singleton_self _
      have mld : ld ∈ DD tag σ τ 0 := by rw [hld]; exact Finset.mem_singleton_self _
      have h2 := hlabel 0 hq lu ld hlu hld
      rw [zero_add, t1, sub_self] at h2
      have h2 := sub_eq_zero.1 h2
      obtain ⟨-, h3, -, h4, h5⟩ := upl 0 lu mlu
      have h6 := (mem_DD.1 mld).1
      refine ⟨ld, hld, ?_⟩
      rcases h4 with h4 | ⟨h4, h4'⟩
      · exact v_ext (h2.symm.trans h4) (by rw [b02]; omega)
      · exfalso
        let a0 : C.V := ⟨a, ⟨0, by omega⟩⟩
        have a02 : (a0.2 : ℕ) = 0 := rfl
        have h7 := (rho_lev _ h5).1
        refine bottom_cut (a₀ := a0) hc tag hlu hld (v_ext h4' (by rw [a02]; omega))
          (v_ext (h2.symm.trans h4) (by rw [a02]; omega)) ⟨b0, rfl, ?_⟩
        intro h
        exact hab (congrArg (fun v : C.V => v.1) h).symm
    have mld : ld ∈ DD tag σ τ 0 := by rw [hld]; exact Finset.mem_singleton_self _
    have hd0 : 0 < tag ld.1 := (mem_DD.1 mld).2
    have hdb : (ver σ τ ld).1 = b := by rw [hvd]
    have hd2 : ((ver σ τ ld).2 : ℕ) = 0 := by rw [hvd]
    -- the closing mode
    have hclose : (ld.1 = aq ∧ r = q + 1) ∨
        (ld.1 = bt ∧ q + 1 < r ∧ ver σ τ (fl ld) = bt) := by
      by_cases hx : ld.1 ∈ S
      · right
        have e1 := tag1 _ (Sne _ hx)
        have e2 := Sneb _ hx
        have e3 := levr ld.1
        obtain ⟨s, -, -, h5, h6⟩ := mrk_leg (hm _ hx)
        have hp : P.pow ld.1 = tag ld.1 := rfl
        by_cases hss : ld.2 = s
        · subst hss
          have h7 := (rho_lev _ h5).2
          have h7 : P.pow ld.1 + 1 < C.m (ver σ τ ld).1 → ((ver σ τ ld).2 : ℕ) = P.pow ld.1 + 1 := h7
          have hmm : C.m (ver σ τ ld).1 = C.m b := congrArg C.m hdb
          have h8 : (ld.1.2 : ℕ) = r - 1 := by
            by_contra h9
            have := h7 (by omega)
            omega
          have h9 : ld.1 = bt := by
            refine v_ext ?_ h8
            by_contra h10
            have := lev1 _ h10
            omega
          refine ⟨h9, by omega, ?_⟩
          have h10 : (ver σ τ (fl ld)).1 = b := Shi _ hx (by omega) _
          refine v_ext h10 ?_
          have h11 := (rho_lev _ h6).2
          have h11 : P.pow ld.1 < C.m (ver σ τ (fl ld)).1 →
            ((ver σ τ (fl ld)).2 : ℕ) = P.pow ld.1 := h11
          have hmm' : C.m (ver σ τ (fl ld)).1 = C.m b := congrArg C.m h10
          rw [h11 (by omega), hp, e1, h8, bt2]
        · exfalso
          have : ld.2 = !s := bflip hss
          rw [← this] at h6
          have h7 := (rho_lev _ h6).2
          have h7 : P.pow ld.1 < C.m (ver σ τ ld).1 → ((ver σ τ ld).2 : ℕ) = P.pow ld.1 := h7
          have hmm : C.m (ver σ τ ld).1 = C.m b := congrArg C.m hdb
          have := h7 (by omega)
          omega
      · left
        have h7 := (rho_lev _ (ordl _ hx ld.2)).2
        have h7 : tag ld.1 < C.m (ver σ τ ld).1 → ((ver σ τ ld).2 : ℕ) = tag ld.1 := h7
        have hmm : C.m (ver σ τ ld).1 = C.m b := congrArg C.m hdb
        have h8 : ¬ tag ld.1 < r := fun h => by have := h7 (by omega); omega
        by_cases h9 : ld.1 = aq
        · refine ⟨h9, ?_⟩
          rw [h9, taga] at h8
          omega
        · rw [tag1 _ h9] at h8
          exact absurd (levr _) h8
    have hdt : r - 1 ≤ tag ld.1 := by
      rcases hclose with h | h
      · rw [h.1, taga]; omega
      · rw [h.1, tag1 bt (fun h => hab (congrArg (fun v : C.V => v.1) h).symm)]
    have hdq : q ≤ (ld.1.2 : ℕ) := by
      rcases hclose with h | h
      · rw [h.1]
      · rw [h.1, bt2]; omega
    have mldi : ∀ i, i < r - 1 → ld ∈ DD tag σ τ i := fun i hi =>
      mem_DD.2 ⟨by omega, by omega⟩
    have hD1 : ∀ i, i ≠ q → i < r - 1 → DD tag σ τ i = {ld} := by
      intro i hi hi'
      obtain ⟨lu, hlu⟩ := hU1 i hi hi'
      have h1 := hUD i hi
      rw [hlu, Finset.card_singleton] at h1
      obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h1.symm
      have := mldi i hi'
      rw [hl, Finset.mem_singleton] at this
      rw [hl, this]
    have hL : ∀ l, l ≠ ld → ((ver σ τ l).2 : ℕ) < tag l.1 →
        ((ver σ τ l).2 : ℕ) = q ∨ r - 1 ≤ ((ver σ τ l).2 : ℕ) := by
      intro l h1 h2
      by_contra h3
      push Not at h3
      have : l ∈ DD tag σ τ (ver σ τ l).2 := mem_DD.2 ⟨le_rfl, h2⟩
      rw [hD1 _ h3.1 h3.2, Finset.mem_singleton] at this
      exact h1 this
    -- the mode of b_q
    have hbqs : ∃ s : Bool, ver σ τ (bq, !s) = bq ∧ ver σ τ (bq, s) = aq := by
      have h1 : ∀ s, ver σ τ (bq, s) = aq ∨ ver σ τ (bq, s) = bq := by
        intro s
        apply levq
        have h2 := (rho_lev _ (ordl bq Sbq s)).1
        rw [tag1 bq haqbq.symm, bq2] at h2
        by_contra h3
        have h4 := hL (bq, s) (by
          intro h
          have h5 : ld.1 = bq := by rw [← h]
          rcases hclose with h6 | h6
          · exact haqbq (h6.1.symm.trans h5)
          · have : (bt.2 : ℕ) = q := by rw [← h6.1, h5]
            omega) (by
          show _ < tag bq
          rw [tag1 bq haqbq.symm, bq2]; omega)
        omega
      have h2 := (ord_leg (ho bq Sbq) false).1
      rcases h1 false with h3 | h3 <;> rcases h1 true with h4 | h4
      · exact absurd (by rw [h3]; exact (congrArg (fun v : C.V => v.1) h4).symm) h2
      · exact ⟨false, h4, h3⟩
      · exact ⟨true, h3, h4⟩
      · exact absurd (by rw [h3]; exact (congrArg (fun v : C.V => v.1) h4).symm) h2
    have hhiS : ∀ x : C.V, q < (x.2 : ℕ) → x ∈ S := by
      intro x hx
      obtain ⟨y, hy, h1⟩ := hM x.2 (levr x) (by omega)
      rw [tag1 _ (Sne _ hy)] at h1
      have : ∀ v : C.V, q < (v.2 : ℕ) → v.1 = b := by
        intro v hv
        by_contra h
        have := lev1 v h
        omega
      have : x = y := v_ext ((this x hx).trans (this y (by omega)).symm) h1.symm
      rw [this]; exact hy
    obtain ⟨s₀, hs1, hs2⟩ := hbqs
    refine orient_legs Ch (fun x => ?_) (i₀ := q) (by show q < r + 1; omega) s₀ ?_
    · rcases svcase x with h | h | h | h
      · -- regular stages
        have hxa : x ≠ aq := by rintro rfl; omega
        have hxt := tag1 x hxa
        have hxl : ∀ s, ((ver σ τ (x, s)).2 : ℕ) ≥ x.2 := by
          intro s
          by_contra h1
          have := hL (x, s) (by
            intro h2
            have : ld.1 = x := by rw [← h2]
            rw [this] at hdq; omega) (by
            show _ < tag x
            omega)
          omega
        by_cases hx : x ∈ S
        · obtain ⟨lu, hlu⟩ := hU1 x.2 (by omega) (by omega)
          have mlu : lu ∈ UU tag σ τ x.2 := by rw [hlu]; exact Finset.mem_singleton_self _
          obtain ⟨u1, u2, u3, -, u5⟩ := upl _ lu mlu
          have e : lu.1 = x := hN _ u1 _ hx (u2.trans hxt.symm)
          have h3 := hlabel x.2 h lu ld hlu (hD1 _ (by omega) (by omega))
          rw [hdb] at h3
          have h3 := sub_left_injective h3
          subst e
          refine ⟨lu.2, ?_, Or.inr ⟨?_, ?_⟩⟩
          · have h4 := (rho_lev _ u5).1
            have h5 := hxl (!lu.2)
            have h6 : ((ver σ τ (lu.1, !lu.2)).2 : ℕ) = lu.1.2 := by
              have h4 : ((ver σ τ (lu.1, !lu.2)).2 : ℕ) ≤ tag lu.1 := h4
              omega
            show sv _ = sv _
            rw [sv1 _ h, sv1 _ (by omega), h6]
          · show ver σ τ lu = en (sv lu.1 + 1)
            rw [sv1 _ h]
            have h7 := en1 (lu.1.2 + 1) (by omega)
            exact v_ext (h3.trans h7.1.symm) (u3.trans h7.2.symm)
          · show _ ↔ sv lu.1 ≠ q ∧ sv lu.1 ≠ q + 1
            rw [sv1 _ h]
            exact ⟨fun _ => by omega, fun _ => hx⟩
        · have h2 : ∀ s, ((ver σ τ (x, s)).2 : ℕ) = x.2 := by
            intro s
            have h3 := (rho_lev _ (ordl x hx s)).1
            have := hxl s
            omega
          have h3 : ∀ s, sv (ver σ τ (x, s)) = sv x := by
            intro s
            rw [sv1 x h, sv1 _ (by rw [h2]; exact h), h2]
          exact ⟨true, h3 _, Or.inl ⟨h3 _, hx⟩⟩
      · subst h
        refine ⟨s₀, ?_, Or.inr ⟨?_, ?_⟩⟩
        · rw [hs1]
        · show _ = en (sv bq + 1)
          rw [hs2, svb, en2]
        · refine ⟨fun h => absurd h Sbq, fun h => ?_⟩
          have h : sv bq ≠ q ∧ sv bq ≠ q + 1 := h
          exact absurd svb h.1
      · subst h
        have hmk : (aq ∈ S ↔ Ch.mkd (Ch.sv aq)) := by
          refine ⟨fun h => absurd h Saq, fun h => ?_⟩
          have h : sv aq ≠ q ∧ sv aq ≠ q + 1 := h
          exact absurd sva h.2
        have hin : ∀ s, (aq, s) ≠ ld → (ver σ τ (aq, s)).1 = a → ver σ τ (aq, s) = aq := by
          intro s h1 h2
          refine v_ext h2 ?_
          have h3 := lev1 _ (by rw [h2]; exact hab)
          have h4 := hL (aq, s) h1 (by
            show _ < tag aq
            rw [taga]; omega)
          rw [aq2]
          omega
        rcases hclose with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
        · refine ⟨ld.2, ?_, Or.inr ⟨?_, hmk⟩⟩
          · have h3 : (aq, !ld.2) = fl ld := by rw [← h1]; rfl
            have h4 : ver σ τ (aq, !ld.2) = aq := by
              refine hin _ (by rw [h3]; exact fl_ne _) ?_
              have h5 := hue' aq ld.2
              have h6 : ver σ τ (aq, ld.2) = b0 := by rw [← h1]; exact hvd
              rw [h6, hue2 aq rfl, add_comm] at h5
              exact add_right_cancel h5
            rw [h4]
          · show _ = en (sv aq + 1)
            rw [sva, show q + 1 + 1 = r + 1 by omega, en4, ← h1]
            exact hvd
        · -- the other descent at the cut q
          obtain ⟨l₁, hl1, hl1'⟩ : ∃ l₁ ∈ DD tag σ τ q, l₁ ≠ ld :=
            Finset.exists_mem_ne (by omega) ld
          have e : ({ld, l₁} : Finset (C.V × Bool)) = DD tag σ τ q := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro l hl
              rcases Finset.mem_insert.1 hl with h | h
              · rw [h]; exact mldi q (by omega)
              · rw [Finset.mem_singleton.1 h]; exact hl1
            · rw [hDq, Finset.card_pair hl1'.symm]
          rw [← e, Finset.sum_pair hl1'.symm, hdb, add_comm] at hlabq
          have h3 : (ver σ τ l₁).1 = a := add_right_cancel hlabq
          have h4 : l₁.1 = aq := by
            by_contra h5
            have h6 := (mem_DD.1 hl1).2
            rw [tag1 _ h5] at h6
            have h7 := Shi _ (hhiS _ h6) h6 l₁.2
            exact hab (h3.symm.trans h7)
          have h5 : (aq, l₁.2) = l₁ := by rw [← h4]
          have h6 : ver σ τ (aq, l₁.2) = aq := hin _ (by rw [h5]; exact hl1') (by rw [h5]; exact h3)
          refine ⟨!l₁.2, ?_, Or.inr ⟨?_, hmk⟩⟩
          · rw [Bool.not_not, h6]
          · show _ = en (sv aq + 1)
            rw [sva]
            have h7 := en3 (q + 1 + 1) (by omega) (by omega)
            have h8 : (ver σ τ (aq, !l₁.2)).1 = b := by
              have h9 := hue' aq l₁.2
              rw [h6, hue2 aq rfl] at h9
              exact add_left_cancel h9
            refine v_ext (h8.trans h7.1.symm) ?_
            have h9 := (rho_lev _ (ordl aq Saq (!l₁.2))).2 (by rw [h8, hmb, taga]; exact h2)
            rw [h9, h7.2, taga]; rfl
      · have hx := hhiS x h
        have hsx := sv3 x h
        have hxb : x.1 = b := by
          by_contra h1
          have := lev1 x h1
          omega
        have hmk : (x ∈ S ↔ Ch.mkd (Ch.sv x)) := by
          refine ⟨fun _ => ?_, fun _ => hx⟩
          show sv x ≠ q ∧ sv x ≠ q + 1
          omega
        have hxr := levr x
        by_cases h1 : (x.2 : ℕ) = r - 1
        · have e : x = bt := v_ext hxb h1
          rcases hclose with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
          · omega
          · have h5 := e.trans h2.symm
            refine ⟨ld.2, ?_, Or.inr ⟨?_, hmk⟩⟩
            · subst h5
              show sv (ver σ τ (fl ld)) = sv ld.1
              rw [h4, h2]
            · subst h5
              show ver σ τ ld = en (sv ld.1 + 1)
              rw [hsx, h1, show r - 1 + 1 + 1 = r + 1 by omega, en4, hvd]
        · obtain ⟨lu, hlu⟩ := hU1 x.2 (by omega) (by omega)
          have mlu : lu ∈ UU tag σ τ x.2 := by rw [hlu]; exact Finset.mem_singleton_self _
          obtain ⟨u1, u2, u3, -, u5⟩ := upl _ lu mlu
          have hxt := tag1 x (Sne x hx)
          have e : lu.1 = x := hN _ u1 _ hx (u2.trans hxt.symm)
          subst e
          refine ⟨lu.2, ?_, Or.inr ⟨?_, hmk⟩⟩
          · have h4 : (ver σ τ (fl lu)).1 = b := Shi _ hx h _
            have h5 := (rho_lev _ u5).2 (by rw [h4, hmb]; omega)
            have h6 : ver σ τ (fl lu) = lu.1 := v_ext (h4.trans hxb.symm) (h5.trans hxt)
            show sv (ver σ τ (fl lu)) = sv lu.1
            rw [h6]
          · show ver σ τ lu = en (sv lu.1 + 1)
            rw [hsx]
            have h7 := en3 (lu.1.2 + 1 + 1) (by omega) (by omega)
            exact v_ext ((Shi _ hx h lu.2).trans h7.1.symm) (by rw [u3, h7.2]; rfl)
    · intro x hx
      have hx : sv x = q := hx
      have : x = bq := by
        rcases svcase x with h | h | h | h
        · rw [sv1 x h] at hx; omega
        · exact h
        · rw [h, sva] at hx; omega
        · rw [sv3 x h] at hx; omega
      rw [this, hs1]
      exact svb
  · intro i hi
    have hi : i < r + 1 := hi
    rcases lt_trichotomy i q with h | h | h
    · have LL := L i h
      have hpos := LL.pos
      have hsvi : ∀ v : C.V, sv v = i ↔ (v.2 : ℕ) = i := by
        intro v
        rcases svcase v with h1 | h1 | h1 | h1
        · rw [sv1 v h1]
        · rw [h1, svb, bq2]
        · rw [h1, sva, aq2]; omega
        · rw [sv3 v h1]; omega
      have hna : ∀ v : C.V, (v.2 : ℕ) = i → v ≠ aq := by rintro v hv rfl; omega
      refine local_level Ch (s := t i) (e := t (i + 1)) (by exact hi) LL hsvi (en1 i h.le).1
        ?_ ?_ ⟨by omega, by omega⟩ ?_
      · intro v hv; rw [hue1 v (by omega), hv]
      · intro v hv; rw [pow1 v (hna v hv), hv]
      · intro v hv hv1
        have h7 := en1 (i + 1) (by omega)
        refine mrk_exit (w := en (i + 1)) ?_ (pow1 v (hna v hv)) ?_ ?_ ?_ ?_
        · rw [h7.1, hue1 v (by omega), hv, hv1, LL.hue _ (by omega), Nat.sub_add_cancel hpos, LL.qn]
        · rw [h7.1, hv1]; exact hex i h
        · rw [h7.1]; exact hmt _ _ (by omega)
        · rw [h7.2]; omega
        · refine rho_at h7.1 h7.2 ?_
          rw [hv, C.ρ_lt _ _ _ (hmt _ _ (by omega)), if_pos rfl]; exact one_ne_zero
    · -- stage {b_q}
      subst h
      have hst : ∀ v : C.V, sv v = i ↔ v = bq := by
        intro v
        refine ⟨fun hx => ?_, fun h => by rw [h, svb]⟩
        rcases svcase v with h | h | h | h
        · rw [sv1 v h] at hx; omega
        · exact h
        · rw [h, sva] at hx; omega
        · rw [sv3 v h] at hx; omega
      refine ⟨0, fun _ => bq, ?_, ?_, enq.symm, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy _; omega
      · intro v
        rw [show Ch.sv v = sv v from rfl, hst]
        exact ⟨fun h => ⟨0, le_rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
      · intro x hx; omega
      · intro h; exact absurd rfl h.1
      · intro _
        refine ⟨?_, fun x v hx _ hne => absurd ((hst x).1 hx) hne⟩
        rw [show Ch.en (i + 1) = aq from en2]
        refine ⟨hab.symm, ?_, ?_, ?_⟩
        · rw [hue2 bq rfl]; exact add_comm _ _
        · rw [pow1 bq haqbq.symm, C.ρ_lt _ _ _ bq.2.2, if_pos rfl]; exact one_ne_zero
        · rw [pow1 bq haqbq.symm, C.ρ_lt _ _ _ (by show i < C.m a; omega), if_pos rfl]
          exact one_ne_zero
      · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm
      · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm
    · by_cases h1 : i = q + 1
      · -- stage {a_q}
        have hst : ∀ v : C.V, sv v = i ↔ v = aq := by
          intro v
          refine ⟨fun hx => ?_, fun h => by rw [h, sva, h1]⟩
          rcases svcase v with h | h | h | h
          · rw [sv1 v h] at hx; omega
          · rw [h, svb] at hx; omega
          · exact h
          · rw [sv3 v h] at hx; omega
        refine ⟨0, fun _ => aq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx y hy _; omega
        · intro v
          rw [show Ch.sv v = sv v from rfl, hst]
          exact ⟨fun h => ⟨0, le_rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
        · rw [h1]; exact en2.symm
        · intro x hx; omega
        · intro h; exact absurd h1 h.2
        · intro _
          refine ⟨?_, fun x v hx _ hne => absurd ((hst x).1 hx) hne⟩
          have hw : (en (i + 1)).1 = b ∧ C.ρ b (q + 1) (en (i + 1)).2 ≠ 0 := by
            by_cases h2 : r = q + 1
            · rw [h1, show q + 1 + 1 = r + 1 by omega, en4, ← h2]
              exact ⟨rfl, hbr⟩
            · have h3 := en3 (i + 1) (by omega) (by omega)
              refine ⟨h3.1, ?_⟩
              rw [h3.2, hbex _ _ (by omega), if_pos (by omega)]
              exact one_ne_zero
          show P.ordNZ aq aq (en (i + 1))
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hw.1]; exact hab
          · rw [hw.1, hue2 aq rfl]
          · rw [powa]; exact hs
          · rw [powa]; exact rho_at hw.1 rfl hw.2
        · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm
        · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm
      · -- singleton levels
        have hen := en3 i (by omega) (by omega)
        have hst : ∀ v : C.V, sv v = i ↔ v = en i := by
          intro v
          refine ⟨fun hx => ?_, fun h => ?_⟩
          · rcases svcase v with h | h | h | h
            · rw [sv1 v h] at hx; omega
            · rw [h, svb] at hx; omega
            · rw [h, sva] at hx; omega
            · rw [sv3 v h] at hx
              refine v_ext (Eq.trans ?_ hen.1.symm) (by rw [hen.2]; omega)
              by_contra h2
              have := lev1 v h2
              omega
          · rw [h, sv3 _ (by omega), hen.2]; omega
        have hna : en i ≠ aq := by
          intro h2
          have h3 := hen.2
          rw [h2, aq2] at h3
          omega
        refine ⟨0, fun _ => en i, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx y hy _; omega
        · intro v
          rw [show Ch.sv v = sv v from rfl, hst]
          exact ⟨fun h => ⟨0, le_rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
        · intro x hx; omega
        · intro _
          show P.mrk (en i) (en i) (en (i + 1)) ≠ 0
          have hw : (en (i + 1)).1 = b ∧ ((en (i + 1)).2 : ℕ) ≠ i - 1 ∧
              C.ρ b (i - 1 + 1) (en (i + 1)).2 ≠ 0 := by
            by_cases h2 : i = r
            · rw [h2, en4]
              refine ⟨rfl, by omega, ?_⟩
              rw [Nat.sub_add_cancel (by omega)]
              exact hbr
            · have h3 := en3 (i + 1) (by omega) (by omega)
              refine ⟨h3.1, by omega, ?_⟩
              rw [h3.2, hbex _ _ (by omega), if_pos (by omega)]
              exact one_ne_zero
          refine mrk_exit ?_ (pow1 _ hna) ?_ ?_ ?_ ?_
          · rw [hw.1, hen.1, hue3 _ (by omega)]
          · rw [hw.1, hen.1]; exact Or.inl ⟨rfl, hab.symm⟩
          · rw [hw.1, hen.2]; omega
          · rw [hen.2]; exact hw.2.1
          · rw [hen.2]; exact rho_at hw.1 rfl hw.2.2
        · intro h2; exact absurd ⟨by omega, h1⟩ h2
        · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm
        · intro v w hv hw _; exact ((hst v).1 hv).trans ((hst w).1 hw).symm

variable {C : Cfg k Y} {a b : Y} {m₀ h r : ℕ}

theorem levPath_large' {D : Finset Y} (h3 : 3 ≤ D.card) (hr : Rainbow D) {b : Y}
    (hb : b ∈ D) (a : Y) : ∃ (q : ℕ → Y) (H : Y → Y), LevPath D b b D.card q H ∧
      q (D.card - 1) ≠ a := by
  obtain ⟨p, h0, hcov, hi, hn, ha, hh⟩ := cut_cycle h3 hr hb a
  obtain ⟨H, hH⟩ := levPath_large (by omega) h0 hcov hi hn hh
  exact ⟨p, H, hH, ha⟩

/-- the levels below the third fibre size are large -/
theorem Tall.three (hT : Tall C a b m₀ h r) {j : ℕ} (hj : j < m₀) : 3 ≤ (C.D j).card := by
  obtain ⟨y, h1, h2, h3⟩ := hT.ex
  have e : ({a, b, y} : Finset Y) ⊆ C.D j := by
    intro z hz
    refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
    have ha := hT.ma
    have hb := hT.mb
    have hr := hT.hr
    have hm := hT.mh
    rcases Finset.mem_insert.1 hz with rfl | hz
    · omega
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · omega
      · rw [Finset.mem_singleton.1 hz]; omega
  have h4 : ({a, b, y} : Finset Y).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, y, hT.ab, h1.symm, h2.symm, rfl⟩
  rw [← h4]; exact Finset.card_le_card e

/-- CASE-Y2: section 4.6 (`z^(r-1)`), both `r = h` and `r > h` -/
theorem caseY2 [CharP k 2] (ho : Odd2 Y) (hT : Tall C a b m₀ h r) (hl : Levels C)
    (hd : Odd (h - m₀)) (hs : C.ρ a h (h - 1) ≠ 0) :
    ∃ P : Plan C, P.HamNZ := by
  have h1 := hT.one
  have h2 := hT.mh
  have h3 := hT.hr
  have hab := hT.ab
  have hlt : m₀ < h := by
    rcases hd with ⟨u, hu⟩
    omega
  obtain ⟨q, rfl⟩ : ∃ q, h = q + 1 := ⟨h - 1, by omega⟩
  -- phases
  let t : ℕ → Y := fun j => if m₀ ≤ j ∧ Odd (j - m₀) then a else b
  have tb : ∀ j, ¬ (m₀ ≤ j ∧ Odd (j - m₀)) → t j = b := fun j h => if_neg h
  have ta : ∀ j, (m₀ ≤ j ∧ Odd (j - m₀)) → t j = a := fun j h => if_pos h
  have ex : ∀ j, ∃ (n : ℕ) (p : ℕ → Y) (H : Y → Y), j < q →
      LevPath (C.D j) (t j) (t (j + 1)) n p H ∧
      ((t (j + 1) = b ∧ p (n - 1) ≠ a) ∨ (t (j + 1) = a ∧ p (n - 1) = a)) := by
    intro j
    by_cases hj : j < q
    swap
    · exact ⟨0, fun _ => a, fun _ => a, fun h => absurd h hj⟩
    by_cases hm : j < m₀
    · have e1 : t j = b := tb j (fun h => by omega)
      have e2 : t (j + 1) = b := tb _ (fun h => by
        obtain ⟨u, hu⟩ := h.2
        omega)
      have hbD : b ∈ C.D j := Finset.mem_filter.2 ⟨mem_univ _, by rw [hT.mb]; omega⟩
      obtain ⟨p, H, hL, hne⟩ := levPath_large' (hT.three hm) (hl j (hT.three hm)) hbD a
      refine ⟨(C.D j).card, p, H, fun _ => ?_⟩
      rw [e1, e2]
      exact ⟨hL, Or.inl ⟨rfl, hne⟩⟩
    · have hD : ∀ y, y ∈ C.D j ↔ y = a ∨ y = b := by
        intro y
        constructor
        · intro hy
          have h4 : j < C.m y := (Finset.mem_filter.1 hy).2
          by_contra h5
          push Not at h5
          have := hT.le y h5.1 h5.2
          omega
        · rintro (rfl | rfl)
          · exact Finset.mem_filter.2 ⟨mem_univ _, by rw [hT.ma]; omega⟩
          · exact Finset.mem_filter.2 ⟨mem_univ _, by rw [hT.mb]; omega⟩
      rcases Nat.even_or_odd (j - m₀) with hp | hp
      · have e1 : t j = b := tb j (fun h => (Nat.not_odd_iff_even.2 hp) h.2)
        have e2 : t (j + 1) = a := ta _ ⟨by omega, by
          rw [show j + 1 - m₀ = (j - m₀) + 1 by omega]; exact hp.add_one⟩
        obtain ⟨p, H, hL, h5⟩ := levPath_two (D := C.D j) hab.symm
          (fun y => by rw [hD]; exact or_comm)
        refine ⟨2, p, H, fun _ => ?_⟩
        rw [e1, e2]
        exact ⟨hL, Or.inr ⟨rfl, h5⟩⟩
      · have e1 : t j = a := ta j ⟨by omega, hp⟩
        have e2 : t (j + 1) = b := tb _ (fun h => by
          rw [show j + 1 - m₀ = (j - m₀) + 1 by omega] at h
          exact (Nat.not_odd_iff_even.2 hp.add_one) h.2)
        obtain ⟨p, H, hL, h5⟩ := levPath_two (D := C.D j) hab hD
        refine ⟨2, p, H, fun _ => ?_⟩
        rw [e1, e2]
        refine ⟨hL, Or.inl ⟨rfl, ?_⟩⟩
        rw [show 2 - 1 = 1 from rfl, h5]; exact hab.symm
  choose n p H hH using ex
  obtain ⟨P, Ch, hF, hL⟩ := y2_core ho C hab hT.ma hT.mb h3 (by omega)
    (fun y h4 h5 => by have := hT.le y h4 h5; omega) hs t n p H (fun j hj => (hH j hj).1)
    (tb 0 (fun h => by omega))
    (tb 1 (fun h => by obtain ⟨u, hu⟩ := h.2; omega))
    (tb q (fun h => by
      obtain ⟨u, hu⟩ := h.2
      obtain ⟨v, hv⟩ := hd
      omega))
    (fun j => by
      by_cases h : m₀ ≤ j ∧ Odd (j - m₀)
      · exact Or.inl (ta j h)
      · exact Or.inr (tb j h))
    (fun j hj => (hH j hj).2)
  exact ⟨P, cert P Ch hF hL⟩
end Y2
end K363
end

section
/-! CASE-W (Lemma 6): a missing hue on the penultimate level gives a cycle, coefficient `z^(r-1)`. -/

namespace K363
open Finset
open scoped Classical

section W
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y]

set_option maxHeartbeats 4000000 in
/-- the construction from level paths; `q + 2` is the height of `a` and `b`, `q + 1` that of `v` -/
theorem w_core (C : Cfg k Y) {a b v : Y} {q : ℕ} (hab : a ≠ b) (hva : v ≠ a) (hvb : v ≠ b)
    (hma : C.m a = q + 2) (hmb : C.m b = q + 2) (hmv : C.m v = q + 1) (hq : 0 < q)
    (hle : ∀ y, y ≠ a → y ≠ b → C.m y ≤ q + 1)
    (t : ℕ → Y) (n : ℕ → ℕ) (qq : ℕ → ℕ → Y) (H : ℕ → Y → Y)
    (L : ∀ j ≤ q, LevPath (C.D j) (t j) (t (j + 1)) (n j) (qq j) (H j))
    (tv : ∀ j ≤ q, t j = v) (ta : t (q + 1) = a) :
    ∃ (P : Plan C) (Ch : Chain P), Ch.Force ∧ ∀ i < Ch.R, Ch.Local i := by
  have lev1 : ∀ w : C.V, w.1 ≠ a → w.1 ≠ b → (w.2 : ℕ) ≤ q := by
    intro w h h'
    have h1 := w.2.2
    have := hle _ h h'; omega
  have levr : ∀ w : C.V, (w.2 : ℕ) ≤ q + 1 := by
    intro w
    by_cases h : w.1 = a
    · have := lev_lt h hma; omega
    · by_cases h' : w.1 = b
      · have := lev_lt h' hmb; omega
      · have := lev1 w h h'; omega
  have hmt : ∀ j, j ≤ q + 1 → j < C.m (t j) := by
    intro j hj
    by_cases h : j ≤ q
    · rw [tv j h, hmv]; omega
    · rw [show j = q + 1 by omega, ta, hma]; omega
  let av : C.V := ⟨a, ⟨q + 1, by omega⟩⟩
  let bv : C.V := ⟨b, ⟨q + 1, by omega⟩⟩
  let v0 : C.V := ⟨v, ⟨0, by omega⟩⟩
  have av2 : (av.2 : ℕ) = q + 1 := rfl
  have bv2 : (bv.2 : ℕ) = q + 1 := rfl
  have v02 : (v0.2 : ℕ) = 0 := rfl
  have habv : av ≠ bv := fun h => hab (congrArg (fun w : C.V => w.1) h)
  have levq : ∀ w : C.V, (w.2 : ℕ) = q + 1 → w = av ∨ w = bv := by
    intro w h
    by_cases h2 : w.1 = a
    · exact Or.inl (v_ext h2 h)
    · by_cases h3 : w.1 = b
      · exact Or.inr (v_ext h3 h)
      · have := lev1 w h2 h3; omega
  let P : Plan C :=
    { hue := fun w => if (w.2 : ℕ) ≤ q then H w.2 w.1 else if w = av then a + b else b + v
      pow := fun w => w.2
      ε := fun y _ => y = v ∨ y = a
      t := q + 1 }
  have hue1 : ∀ w : C.V, (w.2 : ℕ) ≤ q → P.hue w = H w.2 w.1 := fun w h => if_pos h
  have huea : P.hue av = a + b := (if_neg (by omega)).trans (if_pos rfl)
  have hueb : P.hue bv = b + v := (if_neg (by omega)).trans (if_neg habv.symm)
  have powe : ∀ w : C.V, P.pow w = w.2 := fun w => rfl
  let sv : C.V → ℕ := fun w => if w = bv then q + 2 else w.2
  have svb : sv bv = q + 2 := if_pos rfl
  have sv1 : ∀ w, w ≠ bv → sv w = w.2 := fun w h => if_neg h
  have sva : sv av = q + 1 := sv1 av habv
  have svl : ∀ w : C.V, (w.2 : ℕ) ≤ q → sv w = w.2 := fun w h => sv1 w (by rintro rfl; omega)
  let en : ℕ → C.V := fun i => if i ≤ q + 1 then vx v0 (t i) i else if i = q + 2 then bv else v0
  have en1 : ∀ i, i ≤ q + 1 → (en i).1 = t i ∧ ((en i).2 : ℕ) = i := by
    intro i h
    have : en i = vx v0 (t i) i := if_pos h
    rw [this]
    exact ⟨vx_fst _ (hmt i h), vx_snd _ (hmt i h)⟩
  have ena : en (q + 1) = av := v_ext ((en1 _ le_rfl).1.trans ta) (en1 _ le_rfl).2
  have enb : en (q + 2) = bv := (if_neg (by omega)).trans (if_pos rfl)
  have en4 : en (q + 3) = v0 := (if_neg (by omega)).trans (if_neg (by omega))
  have en0 : en 0 = v0 := v_ext ((en1 0 (by omega)).1.trans (tv 0 (by omega))) (en1 0 (by omega)).2
  let Ch : Chain P :=
    { R := q + 3, two_le := by omega, sv := sv, en := en, mkd := fun i => i < q + 1
      sv_lt := fun w => by
        by_cases h : w = bv
        · rw [h, svb]; omega
        · rw [sv1 w h]; have := levr w; omega
      sv_en := fun i hi => by
        by_cases h : i = q + 2
        · rw [h, enb, svb]
        · by_cases h1 : i = q + 1
          · rw [h1, ena, sva]
          · have := (en1 i (by omega)).2
            rw [svl _ (by omega), this]
      en_R := en4.trans en0.symm
      t_eq := by
        refine Eq.trans (congrArg Finset.card (?_ : _ = range (q + 1))) (Finset.card_range _)
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega }
  refine ⟨P, Ch, ?_, ?_⟩
  · intro σ τ S hc hS hm ho
    have hS : S.card = q + 1 := hS
    have ordl : ∀ x, x ∉ S → ∀ s, C.ρ (ver σ τ (x, s)).1 (P.pow x) (ver σ τ (x, s)).2 ≠ 0 :=
      fun x hx s => (ord_leg (ho x hx) s).2.2
    have hue := hue_leg hm ho
    have hUD : ∀ i, (UU P.pow σ τ i).card = (DD P.pow σ τ i).card := by
      intro i
      have := cut_card P.pow σ τ i
      have e : (univ.filter fun w : C.V => (w.2 : ℕ) ≤ i) =
        univ.filter fun x => P.pow x ≤ i := rfl
      rw [e] at this
      omega
    have hU1 : ∀ i < q + 1, 1 ≤ (UU P.pow σ τ i).card := by
      intro i hi
      obtain ⟨l, hl⟩ := cross_leg (i := i) hc P.pow ⟨v0, Nat.zero_le _⟩ ⟨av, hi⟩
      rcases hl with h | h
      · exact Finset.card_pos.2 ⟨l, h⟩
      · rw [hUD i]; exact Finset.card_pos.2 ⟨l, h⟩
    have hsum := sum_up hm ho (q + 1)
    have hle1 : ∑ i ∈ range (q + 1), (UU P.pow σ τ i).card ≤ q + 1 := by
      rw [hsum, ← hS]; exact Finset.card_le_card (Finset.filter_subset _ _)
    have hU := all_one hU1 hle1
    -- every mark rises
    have hSall : ∀ x ∈ S, (x.2 : ℕ) < q + 1 ∧ ∃ l ∈ UU P.pow σ τ x.2, l.1 = x := by
      have h1 : ∑ i ∈ range (q + 1), (UU P.pow σ τ i).card = q + 1 := by
        rw [Finset.sum_congr rfl fun i hi => hU i (Finset.mem_range.1 hi)]
        simp
      rw [hsum] at h1
      have h2 := Finset.eq_of_subset_of_card_le (Finset.filter_subset
        (fun x => P.pow x < q + 1 ∧ ∃ l ∈ UU P.pow σ τ (P.pow x), l.1 = x) S) (by omega)
      intro x hx
      rw [← h2] at hx
      exact (Finset.mem_filter.1 hx).2
    have hlabel : ∀ i ≤ q, ∀ lu ld, UU P.pow σ τ i = {lu} → DD P.pow σ τ i = {ld} →
        (ver σ τ lu).1 - (ver σ τ ld).1 = t (i + 1) - v := by
      intro i hi lu ld h1 h2
      have h3 := cut_eq (fun y : Y => y) P.pow σ τ i
      have h4 := hue_sum (C := C) t n qq H i (fun j hj => L j (by omega))
      have e : (univ.filter fun x : C.V => P.pow x ≤ i) =
        univ.filter fun w : C.V => (w.2 : ℕ) ≤ i := rfl
      have h5 : ∑ x ∈ univ.filter (fun w : C.V => (w.2 : ℕ) ≤ i), ((σ x).1 + (τ x).1) =
          ∑ w ∈ univ.filter (fun w : C.V => (w.2 : ℕ) ≤ i), H w.2 w.1 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have := (Finset.mem_filter.1 hx).2
        rw [← hue1 x (by omega)]; exact hue x false
      rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton, e, h5] at h3
      rw [tv 0 (by omega)] at h4
      rw [h3, sub_eq_sub_iff_add_eq_add, h4, add_comm]
    -- the bottom cut
    obtain ⟨ld, mld, hvd, hdt⟩ : ∃ ld ∈ DD P.pow σ τ 0, ver σ τ ld = v0 ∧
        (ld.1.2 : ℕ) = q + 1 := by
      obtain ⟨lu, hlu⟩ := Finset.card_eq_one.1 (hU 0 (by omega))
      have h1 := hUD 0
      rw [hlu, Finset.card_singleton] at h1
      obtain ⟨ld, hld⟩ := Finset.card_eq_one.1 h1.symm
      have mlu : lu ∈ UU P.pow σ τ 0 := by rw [hlu]; exact Finset.mem_singleton_self _
      have mld : ld ∈ DD P.pow σ τ 0 := by rw [hld]; exact Finset.mem_singleton_self _
      have h2 := hlabel 0 (by omega) lu ld hlu hld
      rw [zero_add, tv 1 (by omega), sub_self] at h2
      have h2 := sub_eq_zero.1 h2
      obtain ⟨h6, h7⟩ := mem_DD.1 mld
      have h7 : 0 < (ld.1.2 : ℕ) := h7
      have hr := levr ld.1
      -- the leg has the exact or an unraised power
      have hρ : C.ρ (ver σ τ ld).1 ld.1.2 (ver σ τ ld).2 ≠ 0 := by
        by_cases hx : ld.1 ∈ S
        · obtain ⟨-, l, hl, h8⟩ := hSall _ hx
          rcases leg_eq ld l h8.symm with h9 | h9
          · exfalso
            have := (mem_UU.1 hl).2
            rw [← h9] at this
            omega
          · have h10 := (up_leg hm ho hl).2.2.2.2
            rw [← h9, h8] at h10
            exact h10
        · exact ordl _ hx ld.2
      have h8 : (ver σ τ ld).1 = v := by
        rcases (up_leg hm ho mlu).2.2.2.1 with h9 | h9
        · rw [← h2]; exact h9
        · exfalso
          have := rho_ex (h2.symm.trans h9) hma (by omega) hρ
          omega
      refine ⟨ld, mld, v_ext h8 (by omega), ?_⟩
      by_contra h9
      have := rho_ex h8 hmv (by omega) hρ
      omega
    have hdb : (ver σ τ ld).1 = v := by rw [hvd]
    have hd2 : ((ver σ τ ld).2 : ℕ) = 0 := by rw [hvd]
    have hD1 : ∀ i < q + 1, DD P.pow σ τ i = {ld} := by
      intro i hi
      have h1 := hUD i
      rw [hU i hi] at h1
      obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h1.symm
      have : ld ∈ DD P.pow σ τ i := mem_DD.2 ⟨by omega, by rw [powe]; omega⟩
      rw [hl, Finset.mem_singleton] at this
      rw [hl, this]
    have hL : ∀ l, l ≠ ld → (l.1.2 : ℕ) ≤ (ver σ τ l).2 := by
      intro l h1
      by_contra h3
      have h4 := levr l.1
      have : l ∈ DD P.pow σ τ (ver σ τ l).2 := mem_DD.2 ⟨le_rfl, by rw [powe]; omega⟩
      rw [hD1 _ (by omega), Finset.mem_singleton] at this
      exact h1 this
    have topS : ∀ x : C.V, (x.2 : ℕ) = q + 1 → x ∉ S := by
      intro x h hx
      have := (hSall x hx).1
      omega
    -- the closing mode
    have hclose : ld.1 = bv := by
      rcases levq _ hdt with h | h
      · exfalso
        have h1 := hue ld.1 ld.2
        have h2 : (ver σ τ (ld.1, ld.2)).1 = v := hdb
        rw [h2, h, huea] at h1
        have h3 := hL (fl ld) (fl_ne _)
        have h4 : (ver σ τ (fl ld)).1 = (ver σ τ (av, !ld.2)).1 := by rw [← h]; rfl
        rw [← h4] at h1
        have h5 := lev1 (ver σ τ (fl ld)) (by
          intro h6
          rw [h6, add_comm] at h1
          exact hvb (add_left_cancel h1)) (by
          intro h6
          rw [h6] at h1
          exact hva (add_right_cancel h1))
        have h6 : (ld.1.2 : ℕ) ≤ (ver σ τ (fl ld)).2 := h3
        omega
      · exact h
    have hbin : ver σ τ (fl ld) = bv := by
      have h1 := hue ld.1 ld.2
      have h2 : (ver σ τ (ld.1, ld.2)).1 = v := hdb
      rw [h2, hclose, hueb, add_comm] at h1
      have h3 : (ver σ τ (bv, !ld.2)).1 = b := add_right_cancel h1
      have h4 : (ver σ τ (fl ld)).1 = b := by rw [← h3, ← hclose]; rfl
      have h5 := hL (fl ld) (fl_ne _)
      have h6 : (ld.1.2 : ℕ) ≤ (ver σ τ (fl ld)).2 := h5
      have h7 := levr (ver σ τ (fl ld))
      exact v_ext h4 (by omega)
    have hbS := topS bv rfl
    have haS := topS av rfl
    refine orient_legs Ch (fun x => ?_) (i₀ := q + 2) (by show q + 2 < q + 3; omega) ld.2 ?_
    · by_cases hxl : (x.2 : ℕ) ≤ q
      · have hxd : ∀ s, (x, s) ≠ ld := by
          intro s h
          have : ld.1 = x := by rw [← h]
          rw [this] at hdt; omega
        have hge : ∀ s, (x.2 : ℕ) ≤ (ver σ τ (x, s)).2 := fun s => hL _ (hxd s)
        by_cases hx : x ∈ S
        · obtain ⟨-, lu, mlu, e⟩ := hSall x hx
          obtain ⟨u1, u2, u3, -, u5⟩ := up_leg hm ho mlu
          have h3 := hlabel x.2 hxl lu ld (by
            obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (hU x.2 (by omega))
            rw [hl, Finset.mem_singleton] at mlu
            rw [hl, mlu]) (hD1 _ (by omega))
          rw [hdb] at h3
          have h3 := sub_left_injective h3
          subst e
          refine ⟨lu.2, ?_, Or.inr ⟨?_, ?_⟩⟩
          · have h4 : ((ver σ τ (lu.1, !lu.2)).2 : ℕ) ≤ P.pow lu.1 := (rho_lev _ u5).1
            have h5 := hge (!lu.2)
            rw [powe] at h4
            show sv _ = sv _
            rw [svl _ hxl, svl _ (by omega)]
            omega
          · show ver σ τ lu = en (sv lu.1 + 1)
            rw [svl _ hxl]
            have h7 := en1 (lu.1.2 + 1) (by omega)
            exact v_ext (h3.trans h7.1.symm) (u3.trans h7.2.symm)
          · show _ ↔ sv lu.1 < q + 1
            rw [svl _ hxl]
            exact ⟨fun _ => by omega, fun _ => hx⟩
        · have h2 : ∀ s, ((ver σ τ (x, s)).2 : ℕ) = x.2 := by
            intro s
            have h3 := (rho_lev _ (ordl x hx s)).1
            rw [powe] at h3
            have := hge s
            omega
          have h3 : ∀ s, sv (ver σ τ (x, s)) = sv x := by
            intro s
            rw [svl x hxl, svl _ (by rw [h2]; exact hxl), h2]
          exact ⟨true, h3 _, Or.inl ⟨h3 _, hx⟩⟩
      · rcases levq x (by have := levr x; omega) with h | h
        · subst h
          have h1 : ∀ s, ver σ τ (av, s) = av ∨ ver σ τ (av, s) = bv := by
            intro s
            apply levq
            have h2 := hL (av, s) (by
              intro h
              have : ld.1 = av := by rw [← h]
              exact habv (this.symm.trans hclose))
            have h3 := levr (ver σ τ (av, s))
            have h4 : (av.2 : ℕ) ≤ (ver σ τ (av, s)).2 := h2
            omega
          have h2 := (ord_leg (ho av haS) false).1
          obtain ⟨s, h3, h4⟩ : ∃ s : Bool, ver σ τ (av, !s) = av ∧ ver σ τ (av, s) = bv := by
            rcases h1 false with h3 | h3 <;> rcases h1 true with h4 | h4
            · exact absurd (by rw [h3]; exact (congrArg (fun v : C.V => v.1) h4).symm) h2
            · exact ⟨true, h3, h4⟩
            · exact ⟨false, h4, h3⟩
            · exact absurd (by rw [h3]; exact (congrArg (fun v : C.V => v.1) h4).symm) h2
          refine ⟨s, by rw [h3], Or.inr ⟨?_, fun h => absurd h haS, fun h => ?_⟩⟩
          · show _ = en (sv av + 1)
            rw [h4, sva]; exact enb.symm
          · have h : sv av < q + 1 := h
            omega
        · subst h
          have e : ∀ s, ((bv, s) : C.V × Bool) = (ld.1, s) := fun s => by rw [hclose]
          refine ⟨ld.2, ?_, Or.inr ⟨?_, fun h => absurd h hbS, fun h => ?_⟩⟩
          · rw [e]
            show sv (ver σ τ (fl ld)) = sv bv
            rw [hbin]
          · rw [e]
            show ver σ τ ld = en (sv bv + 1)
            rw [hvd, svb]; exact en4.symm
          · have h : sv bv < q + 1 := h
            omega
    · intro x hx
      have hx : sv x = q + 2 := hx
      have : x = ld.1 := by
        rw [hclose]
        by_contra h
        rw [sv1 x h] at hx
        have := levr x
        omega
      rw [this]
      show sv (ver σ τ (fl ld)) = q + 2
      rw [hbin, svb]
  · intro i hi
    have hi : i < q + 3 := hi
    by_cases h : i ≤ q
    · have LL := L i h
      have hpos := LL.pos
      have hsvi : ∀ w : C.V, sv w = i ↔ (w.2 : ℕ) = i := by
        intro w
        by_cases h1 : w = bv
        · rw [h1, svb, bv2]; omega
        · rw [sv1 w h1]
      refine local_level Ch (s := t i) (e := t (i + 1)) (by exact hi) LL hsvi (en1 i (by omega)).1
        ?_ (fun w hw => hw) (by show i < q + 1; omega) ?_
      · intro w hw; rw [hue1 w (by omega), hw]
      · intro w hw hw1
        have h7 := en1 (i + 1) (by omega)
        refine mrk_exit (w := en (i + 1)) ?_ rfl ?_ ?_ ?_ ?_
        · rw [h7.1, hue1 w (by omega), hw, hw1, LL.hue _ (by omega), Nat.sub_add_cancel hpos, LL.qn]
        · rw [h7.1]
          by_cases h8 : i + 1 ≤ q
          · exact Or.inl (tv _ h8)
          · right; rw [show i + 1 = q + 1 by omega]; exact ta
        · have := hmt (i + 1) (by omega)
          rw [h7.1]
          by_cases h8 : i + 1 ≤ q
          · rw [tv _ h8, hmv]; omega
          · rw [show i + 1 = q + 1 by omega, ta, hma]; omega
        · rw [h7.2]; omega
        · refine rho_at h7.1 h7.2 ?_
          rw [hw, C.ρ_lt _ _ _ (hmt _ (by omega)), if_pos rfl]; exact one_ne_zero
    · by_cases h1 : i = q + 1
      · subst h1
        refine local_one Ch (v := av) ?_ ena (fun h => absurd (show q + 1 < q + 1 from h)
          (lt_irrefl _)) (fun _ => ?_)
        · intro w
          show sv w = q + 1 ↔ _
          refine ⟨fun h2 => ?_, fun h2 => by rw [h2, sva]⟩
          by_cases h3 : w = bv
          · rw [h3, svb] at h2; omega
          · rw [sv1 w h3] at h2
            rcases levq w h2 with h4 | h4
            · exact h4
            · exact absurd h4 h3
        · show P.ordNZ av av (en (q + 2))
          rw [enb]
          refine ⟨hab, huea.symm, ?_, ?_⟩
          · show C.ρ a (q + 1) (q + 1) ≠ 0
            rw [C.ρ_lt _ _ _ (by omega), if_pos rfl]; exact one_ne_zero
          · show C.ρ b (q + 1) (q + 1) ≠ 0
            rw [C.ρ_lt _ _ _ (by omega), if_pos rfl]; exact one_ne_zero
      · have h1 : i = q + 2 := by omega
        subst h1
        refine local_one Ch (v := bv) ?_ enb (fun h => absurd (show q + 2 < q + 1 from h)
          (by omega)) (fun _ => ?_)
        · intro w
          show sv w = q + 2 ↔ _
          refine ⟨fun h2 => ?_, fun h2 => by rw [h2, svb]⟩
          by_contra h3
          rw [sv1 w h3] at h2
          have := levr w
          omega
        · show P.ordNZ bv bv (en (q + 3))
          rw [en4]
          refine ⟨hvb.symm, hueb.symm, ?_, ?_⟩
          · show C.ρ b (q + 1) (q + 1) ≠ 0
            rw [C.ρ_lt _ _ _ (by omega), if_pos rfl]; exact one_ne_zero
          · show C.ρ v (q + 1) 0 ≠ 0
            have := C.ρ_bot v (by omega)
            rwa [hmv] at this

variable {C : Cfg k Y} {a b : Y} {m₀ h r : ℕ}

/-- CASE-W: Lemma 6 (`z^(p-1)`): every rainbow palette on `E = D (p-2)` contains `a + E` -/
theorem caseW [CharP k 2] (ho : Odd2 Y) (hT : Tall C a b (r - 1) r r) (hr : 3 ≤ r) (hl : Levels C)
    (hfa : ∀ i, 0 < i → C.ρ a r i = 0) (hfb : ∀ i, 0 < i → C.ρ b r i = 0)
    (hP : ∀ P : Plan C, ¬ P.HamNZ) {x v : Y} {p : ℕ → Y}
    (hva : v ≠ a) (hvb : v ≠ b)
    (p0 : p 0 = v) (p1 : p ((C.D (r - 2)).card - 1) = x) (p2 : p (C.D (r - 2)).card = v)
    (hcov : ∀ y, y ∈ C.D (r - 2) ↔ ∃ j < (C.D (r - 2)).card, p j = y)
    (hinj : ∀ i < (C.D (r - 2)).card, ∀ j < (C.D (r - 2)).card, p i = p j → i = j)
    (hcol : ∀ i < (C.D (r - 2)).card, ∀ j < (C.D (r - 2)).card,
      p i + p (i + 1) = p j + p (j + 1) → i = j) :
    ∃ i < (C.D (r - 2)).card, p i + p (i + 1) = a + x := by
  by_contra hno
  push Not at hno
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  have hab := hT.ab
  rw [show q + 2 - 2 = q by omega] at p1 p2 hcov hinj hcol hno
  have hle := hT.le
  rw [show q + 2 - 1 = q + 1 by omega] at hle
  have hn3 : 3 ≤ (C.D q).card := hT.three (by omega)
  have hvD : v ∈ C.D q := (hcov v).2 ⟨0, by omega, p0⟩
  have hmv : C.m v = q + 1 := by
    have h1 : q < C.m v := (Finset.mem_filter.1 hvD).2
    have := hle v hva hvb
    omega
  let N := (C.D q).card
  have hN : N = (C.D q).card := rfl
  let p' : ℕ → Y := fun i => if i = N then a else p i
  have pl : ∀ i, i ≠ N → p' i = p i := fun i h => if_neg h
  have pn : p' N = a := if_pos rfl
  have hlast : p' (N - 1) + p' (N - 1 + 1) = a + x := by
    rw [Nat.sub_add_cancel (by omega), pn, pl _ (by omega), hN, p1, add_comm]
  obtain ⟨Hq, hHq⟩ := levPath_large (D := C.D q) (s := v) (e := a) (n := N) (p := p') (by omega)
    ((pl 0 (by omega)).trans p0)
    (by
      intro y
      rw [hcov]
      constructor
      · rintro ⟨j, hj, h⟩; exact ⟨j, hj, (pl j (by omega)).trans h⟩
      · rintro ⟨j, hj, h⟩; exact ⟨j, hj, (pl j (by omega)).symm.trans h⟩)
    (by
      intro i hi j hj h
      rw [pl i (by omega), pl j (by omega)] at h
      exact hinj i hi j hj h) pn
    (by
      intro i hi j hj h
      by_cases h1 : i = N - 1
      · by_cases h2 : j = N - 1
        · omega
        · exfalso
          rw [h1, hlast, pl j (by omega), pl (j + 1) (by omega)] at h
          exact hno j hj h.symm
      · by_cases h2 : j = N - 1
        · exfalso
          rw [h2, hlast, pl i (by omega), pl (i + 1) (by omega)] at h
          exact hno i hi h
        · rw [pl i (by omega), pl j (by omega), pl (i + 1) (by omega), pl (j + 1) (by omega)] at h
          exact hcol i hi j hj h)
  let t : ℕ → Y := fun j => if j ≤ q then v else a
  have tv : ∀ j ≤ q, t j = v := fun j hj => if_pos hj
  have ta : t (q + 1) = a := if_neg (by omega)
  have ex : ∀ j, ∃ (n : ℕ) (p : ℕ → Y) (H : Y → Y), j ≤ q →
      LevPath (C.D j) (t j) (t (j + 1)) n p H := by
    intro j
    by_cases hj : j < q
    · have h3 : 3 ≤ (C.D j).card := hT.three (by omega)
      obtain ⟨p, H, hL, -⟩ := levPath_large' h3 (hl j h3)
        (Finset.mem_filter.2 ⟨mem_univ _, by rw [hmv]; omega⟩ : v ∈ C.D j) a
      refine ⟨(C.D j).card, p, H, fun _ => ?_⟩
      rw [tv j (by omega), tv (j + 1) (by omega)]
      exact hL
    · by_cases hj' : j = q
      · refine ⟨N, p', Hq, fun _ => ?_⟩
        rw [hj', tv q le_rfl, ta]
        exact hHq
      · exact ⟨0, fun _ => a, fun _ => a, fun h => by omega⟩
  choose n pp H hH using ex
  obtain ⟨P, Ch, hF, hL⟩ := w_core C hab hva hvb hT.ma hT.mb hmv (by omega) hle t n pp H hH tv ta
  exact hP P (cert P Ch hF hL)
end W
end K363
end

section
/-! CASE-X (mo-363834): sections 4.3 and 4.5 of the paper, `z^r`.
Stages = levels; phases alternate on the two-point levels; every stage exit is marked
(`t = r`), the top exit goes to `b_0`.  Force: cut counting (`cut_sum` with `f = 1` and
`f = id`), `Conn.cross`; Local: `cut_cycle` on the large levels. -/

namespace K363
open Finset
open scoped Classical

namespace CX
variable {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y}

theorem vext {v w : C.V} (h1 : v.1 = w.1) (h2 : (v.2 : ℕ) = w.2) : v = w := by
  obtain ⟨y, i⟩ := v
  obtain ⟨z, l⟩ := w
  simp only at h1
  subst h1
  have : i = l := Fin.ext h2
  subst this
  rfl

theorem rho_le {y : Y} {e i : ℕ} (hi : i < C.m y) (h : C.ρ y e i ≠ 0) :
    i ≤ e ∧ (i = e ∨ C.m y ≤ e) := by
  by_cases he : e < C.m y
  · rw [C.ρ_lt y e i he] at h
    by_cases h' : i = e
    · exact ⟨h'.le, Or.inl h'⟩
    · simp [h'] at h
  · push_neg at he
    exact ⟨by omega, Or.inr he⟩

/-- the two legs of mode `x`: `true` is `σ x`, `false` is `τ x` -/
def leg (σ τ : C.V ≃ C.V) (l : C.V × Bool) : C.V := if l.2 then σ l.1 else τ l.1

@[simp] theorem leg_t (σ τ : C.V ≃ C.V) (x : C.V) : leg σ τ (x, true) = σ x := rfl
@[simp] theorem leg_f (σ τ : C.V ≃ C.V) (x : C.V) : leg σ τ (x, false) = τ x := rfl

/-- the marked entry is weighted at the leg `s` of `x` -/
def Wt (P : Plan C) (σ τ : C.V ≃ C.V) (x : C.V) (s : Bool) : Prop :=
  P.ε (leg σ τ (x, s)).1 (leg σ τ (x, !s)).1 ∧
  C.ρ (leg σ τ (x, s)).1 (P.pow x + 1) (leg σ τ (x, s)).2 ≠ 0 ∧
  C.ρ (leg σ τ (x, !s)).1 (P.pow x) (leg σ τ (x, !s)).2 ≠ 0

theorem mrk_wt (P : Plan C) (σ τ : C.V ≃ C.V) (x : C.V) (hx : P.mrk x (σ x) (τ x) ≠ 0) :
    (σ x).1 + (τ x).1 = P.hue x ∧ (Wt P σ τ x true ∨ Wt P σ τ x false) := by
  unfold Plan.mrk at hx
  by_cases hh : (σ x).1 + (τ x).1 = P.hue x
  · refine ⟨hh, ?_⟩
    rw [if_pos hh] at hx
    by_cases e1 : P.ε (σ x).1 (τ x).1 ∧ C.ρ (σ x).1 (P.pow x + 1) (σ x).2 ≠ 0 ∧
        C.ρ (τ x).1 (P.pow x) (τ x).2 ≠ 0
    · left
      exact e1
    · right
      by_cases e2 : P.ε (τ x).1 (σ x).1
      · rw [if_pos e2] at hx
        have hz : (if P.ε (σ x).1 (τ x).1 then C.ρ (σ x).1 (P.pow x + 1) (σ x).2 *
            C.ρ (τ x).1 (P.pow x) (τ x).2 else 0) = 0 := by
          split_ifs with h3
          · by_contra h4
            exact e1 ⟨h3, left_ne_zero_of_mul h4, right_ne_zero_of_mul h4⟩
          · rfl
        rw [hz, zero_add] at hx
        exact ⟨e2, right_ne_zero_of_mul hx, left_ne_zero_of_mul hx⟩
      · rw [if_neg e2, add_zero] at hx
        split_ifs at hx with h3
        · exact absurd ⟨h3, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩ e1
        · exact absurd rfl hx
  · rw [if_neg hh] at hx
    exact absurd rfl hx

section Legs
variable {P : Plan C} {σ τ : C.V ≃ C.V} {S : Finset C.V} {ws : C.V → Bool}

/-- the leg `l` is the weighted leg of a marked mode -/
def IsW (S : Finset C.V) (ws : C.V → Bool) (l : C.V × Bool) : Prop := l.1 ∈ S ∧ l.2 = ws l.1

theorem legW (hpow : ∀ x, P.pow x = x.2) (hws : ∀ x ∈ S, Wt P σ τ x (ws x)) {l : C.V × Bool}
    (hl : IsW S ws l) :
    ((leg σ τ l).2 : ℕ) ≤ l.1.2 + 1 ∧
      (((leg σ τ l).2 : ℕ) = l.1.2 + 1 ∨ C.m (leg σ τ l).1 ≤ l.1.2 + 1) := by
  obtain ⟨x, s⟩ := l
  obtain ⟨h1, h2⟩ := hl
  simp only at h1 h2
  subst h2
  have := (hws x h1).2.1
  rw [hpow] at this
  exact rho_le (leg σ τ (x, ws x)).2.isLt this

theorem legO (hpow : ∀ x, P.pow x = x.2) (hws : ∀ x ∈ S, Wt P σ τ x (ws x))
    (hord : ∀ x ∉ S, P.ordNZ x (σ x) (τ x)) {l : C.V × Bool} (hl : ¬ IsW S ws l) :
    ((leg σ τ l).2 : ℕ) ≤ l.1.2 ∧
      (((leg σ τ l).2 : ℕ) = l.1.2 ∨ C.m (leg σ τ l).1 ≤ l.1.2) := by
  obtain ⟨x, s⟩ := l
  have key : C.ρ (leg σ τ (x, s)).1 (P.pow x) (leg σ τ (x, s)).2 ≠ 0 := by
    by_cases hx : x ∈ S
    · have hs : s = !ws x := by
        have : s ≠ ws x := fun h => hl ⟨hx, h⟩
        cases s <;> cases hw : ws x <;> simp_all
      subst hs
      exact (hws x hx).2.2
    · have := hord x hx
      cases s
      · exact this.2.2.2
      · exact this.2.2.1
  rw [hpow] at key
  exact rho_le (leg σ τ (x, s)).2.isLt key

theorem up_leg (hpow : ∀ x, P.pow x = x.2) (hws : ∀ x ∈ S, Wt P σ τ x (ws x))
    (hord : ∀ x ∉ S, P.ordNZ x (σ x) (τ x)) {l : C.V × Bool} {i : ℕ}
    (hu : Up (l.1.2 : ℕ) i (leg σ τ l)) :
    IsW S ws l ∧ ((leg σ τ l).2 : ℕ) = l.1.2 + 1 ∧ (l.1.2 : ℕ) = i := by
  obtain ⟨h1, h2⟩ := hu
  by_cases hw : IsW S ws l
  · have := (legW hpow hws hw).1
    exact ⟨hw, by omega, by omega⟩
  · have := (legO hpow hws hord hw).1
    omega

theorem dn_leg (hpow : ∀ x, P.pow x = x.2) (hws : ∀ x ∈ S, Wt P σ τ x (ws x))
    (hord : ∀ x ∉ S, P.ordNZ x (σ x) (τ x)) {l : C.V × Bool} {i : ℕ}
    (hd : Dn (l.1.2 : ℕ) i (leg σ τ l)) :
    (IsW S ws l ∧ C.m (leg σ τ l).1 ≤ l.1.2 + 1) ∨
      (¬ IsW S ws l ∧ C.m (leg σ τ l).1 ≤ l.1.2) := by
  obtain ⟨h1, h2⟩ := hd
  by_cases hw : IsW S ws l
  · have := legW hpow hws hw
    left
    refine ⟨hw, ?_⟩
    rcases this.2 with h | h
    · omega
    · exact h
  · have := legO hpow hws hord hw
    right
    refine ⟨hw, ?_⟩
    rcases this.2 with h | h
    · omega
    · exact h

/-- legs rising / dropping over the cut `i` -/
noncomputable def UpL [Fintype Y] (σ τ : C.V ≃ C.V) (i : ℕ) : Finset (C.V × Bool) :=
  univ.filter fun l => Up (l.1.2 : ℕ) i (leg σ τ l)
noncomputable def DnL [Fintype Y] (σ τ : C.V ≃ C.V) (i : ℕ) : Finset (C.V × Bool) :=
  univ.filter fun l => Dn (l.1.2 : ℕ) i (leg σ τ l)

theorem legsum [Fintype Y] {G : Type*} [AddCommGroup G] (g : C.V × Bool → G) :
    ∑ x, (g (x, true) + g (x, false)) = ∑ l, g l := by
  rw [Fintype.sum_prod_type]
  simp

theorem cutL [Fintype Y] {G : Type*} [AddCommGroup G] (f : Y → G) (σ τ : C.V ≃ C.V) (i : ℕ) :
    ∑ l ∈ UpL σ τ i, f (leg σ τ l).1 - ∑ l ∈ DnL σ τ i, f (leg σ τ l).1
    = ∑ x ∈ univ.filter (fun x : C.V => (x.2 : ℕ) ≤ i), (f (σ x).1 + f (τ x).1)
      - 2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), f v.1 := by
  rw [← cut_sum f (fun x => (x.2 : ℕ)) σ τ i, UpL, DnL, Finset.sum_filter, Finset.sum_filter,
    ← legsum, ← legsum]
  rfl

theorem cut_card [Fintype Y] (σ τ : C.V ≃ C.V) (i : ℕ) : (UpL σ τ i).card = (DnL σ τ i).card := by
  have := cutL (fun _ => (1 : ℤ)) σ τ i
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  push_cast at this
  have h2 : ((DnL σ τ i).card : ℤ) = (UpL σ τ i).card := by linarith
  exact_mod_cast h2.symm

end Legs
end CX
end K363

namespace K363
open Finset
open scoped Classical

namespace CX
variable {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y}

/-- phase of level `j`: `a` on the odd two-point levels, else `b` -/
def ph (a b : Y) (m₀ h j : ℕ) : Y := if m₀ ≤ j ∧ j < h ∧ (j - m₀) % 2 = 1 then a else b

/-- allowed marks: weighted at `b` (not towards `a`), or within `a` -/
def eps (a b : Y) (m₀ h : ℕ) (y y' : Y) : Prop := (y = b ∧ y' ≠ a) ∨ (m₀ < h ∧ y = a ∧ y' = a)

/-- level `j` is the path `q 0, …, q n` of labels (`q n` is the next phase) -/
structure Lv (C : Cfg k Y) (a b : Y) (m₀ h j n : ℕ) (q : ℕ → Y) : Prop where
  pos : 1 ≤ n
  q0 : q 0 = ph a b m₀ h j
  qn : q n = ph a b m₀ h (j + 1)
  cov : ∀ y, j < C.m y ↔ ∃ l < n, q l = y
  inj : ∀ l < n, ∀ l' < n, q l = q l' → l = l'
  col : ∀ l < n, ∀ l' < n, q l + q (l + 1) = q l' + q (l' + 1) → l = l'
  ex : eps a b m₀ h (ph a b m₀ h (j + 1)) (q (n - 1))

noncomputable def pos (n : ℕ → ℕ) (q : ℕ → ℕ → Y) (v : C.V) : ℕ :=
  if hx : ∃ l, l < n v.2 ∧ q v.2 l = v.1 then Nat.find hx else 0

noncomputable def plan (C : Cfg k Y) (a b : Y) (m₀ h r : ℕ) (n : ℕ → ℕ) (q : ℕ → ℕ → Y) :
    Plan C where
  hue v := v.1 + q v.2 (pos n q v + 1)
  pow v := v.2
  ε := eps a b m₀ h
  t := r

noncomputable def vtx (C : Cfg k Y) (y : Y) (j : ℕ) (d : C.V) : C.V :=
  if hj : j < C.m y then ⟨y, ⟨j, hj⟩⟩ else d

theorem vtx_fst {y : Y} {j : ℕ} {d : C.V} (hj : j < C.m y) : (vtx C y j d).1 = y := by
  unfold vtx
  rw [dif_pos hj]

theorem vtx_snd {y : Y} {j : ℕ} {d : C.V} (hj : j < C.m y) : ((vtx C y j d).2 : ℕ) = j := by
  unfold vtx
  rw [dif_pos hj]

theorem pos_eq {n : ℕ → ℕ} {q : ℕ → ℕ → Y} {v : C.V} {l : ℕ}
    (hinj : ∀ l < n v.2, ∀ l' < n v.2, q v.2 l = q v.2 l' → l = l') (hl : l < n v.2)
    (hq : q v.2 l = v.1) : pos n q v = l := by
  have hx : ∃ l, l < n v.2 ∧ q v.2 l = v.1 := ⟨l, hl, hq⟩
  unfold pos
  rw [dif_pos hx]
  have := Nat.find_spec hx
  exact hinj _ this.1 _ hl (this.2.trans hq.symm)

theorem rho_self {y : Y} {e : ℕ} (he : e < C.m y) : C.ρ y e e ≠ 0 := by
  rw [C.ρ_lt y e e he]
  simp

theorem rho_off {y : Y} {e i : ℕ} (he : e < C.m y) (hi : i ≠ e) : C.ρ y e i = 0 := by
  rw [C.ρ_lt y e i he]
  simp [hi]

theorem mrk_ne (P : Plan C) (x v w : C.V) (h1 : v.1 + w.1 = P.hue x)
    (h2 : C.ρ w.1 (P.pow x) w.2 = 0) (h3 : P.ε w.1 v.1) (h4 : C.ρ v.1 (P.pow x) v.2 ≠ 0)
    (h5 : C.ρ w.1 (P.pow x + 1) w.2 ≠ 0) : P.mrk x v w ≠ 0 := by
  unfold Plan.mrk
  rw [if_pos h1, if_pos h3, h2]
  simp [h4, h5]

section Lev
variable {a b : Y} {m₀ h r : ℕ} {n : ℕ → ℕ} {q : ℕ → ℕ → Y}

theorem hue_at (hL : ∀ j < r, Lv C a b m₀ h j (n j) (q j)) {j l : ℕ} (hj : j < r)
    (hl : l < n j) (hm : j < C.m (q j l)) :
    (plan C a b m₀ h r n q).hue ⟨q j l, ⟨j, hm⟩⟩ = q j l + q j (l + 1) := by
  show q j l + q j (pos n q (⟨q j l, ⟨j, hm⟩⟩ : C.V) + 1) = _
  rw [pos_eq (v := (⟨q j l, ⟨j, hm⟩⟩ : C.V)) (hL j hj).inj hl rfl]

theorem lev_sum [Fintype Y] (hL : ∀ j < r, Lv C a b m₀ h j (n j) (q j)) {j : ℕ} (hj : j < r) :
    ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) = j),
      ((plan C a b m₀ h r n q).hue v - v.1 - v.1) = ph a b m₀ h (j + 1) - ph a b m₀ h j := by
  have L := hL j hj
  have hm : ∀ l < n j, j < C.m (q j l) := fun l hl => (L.cov _).2 ⟨l, hl, rfl⟩
  rw [← L.q0, ← L.qn, ← Finset.sum_range_sub]
  symm
  refine Finset.sum_bij (fun l hl => (⟨q j l, ⟨j, hm l (Finset.mem_range.1 hl)⟩⟩ : C.V))
    ?_ ?_ ?_ ?_
  · intro l hl
    simp
  · intro l1 h1 l2 h2 he
    have := congrArg Sigma.fst he
    exact L.inj l1 (Finset.mem_range.1 h1) l2 (Finset.mem_range.1 h2) this
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hv' : j < C.m v.1 := by rw [← hv]; exact v.2.isLt
    obtain ⟨l, hl, hql⟩ := (L.cov v.1).1 hv'
    refine ⟨l, Finset.mem_range.2 hl, vext hql (by simp [hv])⟩
  · intro l hl
    rw [hue_at hL hj (Finset.mem_range.1 hl)]
    abel

theorem cum_sum [Fintype Y] (hL : ∀ j < r, Lv C a b m₀ h j (n j) (q j)) {i : ℕ} (hi : i < r) :
    ∑ x ∈ univ.filter (fun x : C.V => (x.2 : ℕ) ≤ i), (plan C a b m₀ h r n q).hue x
      - 2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), v.1
    = ph a b m₀ h (i + 1) - ph a b m₀ h 0 := by
  have e1 : ∑ x ∈ univ.filter (fun x : C.V => (x.2 : ℕ) ≤ i), (plan C a b m₀ h r n q).hue x
      - 2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), v.1
      = ∑ x ∈ univ.filter (fun x : C.V => (x.2 : ℕ) ≤ i),
          ((plan C a b m₀ h r n q).hue x - x.1 - x.1) := by
    rw [two_nsmul, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    abel
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := range (i + 1)) (g := fun x : C.V => (x.2 : ℕ))
    (by intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact Finset.mem_range.2 (by omega)), ← Finset.sum_range_sub]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
  rw [← lev_sum hL (by omega : j < r)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem loc (hL : ∀ j < r, Lv C a b m₀ h j (n j) (q j)) (hr : 3 ≤ r) (hbr : C.m b = r)
    (hphr : ph a b m₀ h r = b) (hphl : ∀ i < r, i < C.m (ph a b m₀ h i)) (d2 : Fin (C.m b))
    (hd2 : (d2 : ℕ) = 0)
    (Ch : Chain (plan C a b m₀ h r n q)) (hsv : ∀ v, Ch.sv v = v.2)
    (hen : ∀ i, Ch.en i = vtx C (ph a b m₀ h i) i ⟨b, d2⟩) (hmkd : ∀ i, Ch.mkd i)
    {i : ℕ} (hi : i < r) : Ch.Local i := by
  have L := hL i hi
  have hm : ∀ l < n i, i < C.m (q i l) := fun l hl => (L.cov _).2 ⟨l, hl, rfl⟩
  have hn1 := L.pos
  let p : ℕ → C.V := fun l => vtx C (q i l) i ⟨b, d2⟩
  have p1 : ∀ l < n i, (p l).1 = q i l := fun l hl => vtx_fst (hm l hl)
  have p2 : ∀ l < n i, ((p l).2 : ℕ) = i := fun l hl => vtx_snd (hm l hl)
  have pe : ∀ l (hl : l < n i), p l = ⟨q i l, ⟨i, hm l hl⟩⟩ := fun l hl =>
    vext (p1 l hl) (p2 l hl)
  have phue : ∀ l < n i, (plan C a b m₀ h r n q).hue (p l) = q i l + q i (l + 1) := by
    intro l hl
    rw [pe l hl, hue_at hL hi hl]
  have ppow : ∀ l < n i, (plan C a b m₀ h r n q).pow (p l) = i := fun l hl => p2 l hl
  refine ⟨n i - 1, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l1 h1 l2 h2 he
    have := congrArg Sigma.fst he
    rw [p1 l1 (by omega), p1 l2 (by omega)] at this
    exact L.inj l1 (by omega) l2 (by omega) this
  · intro v
    rw [hsv]
    constructor
    · intro hv
      have hv' : i < C.m v.1 := by rw [← hv]; exact v.2.isLt
      obtain ⟨l, hl, hql⟩ := (L.cov v.1).1 hv'
      exact ⟨l, by omega, vext ((p1 l hl).trans hql) ((p2 l hl).trans hv.symm)⟩
    · rintro ⟨l, hl, rfl⟩
      exact p2 l (by omega)
  · rw [hen]
    show vtx C (q i 0) i ⟨b, d2⟩ = _
    rw [L.q0]
  · intro l hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [p1 l (by omega), p1 (l + 1) (by omega)]
      intro he
      have := L.inj l (by omega) (l + 1) (by omega) he
      omega
    · rw [p1 l (by omega), p1 (l + 1) (by omega), phue l (by omega)]
    · rw [pe l (by omega)]
      exact rho_self (hm l (by omega))
    · rw [pe l (by omega), pe (l + 1) (by omega)]
      exact rho_self (hm (l + 1) (by omega))
  · intro _
    have hl : n i - 1 < n i := by omega
    have hz : q i (n i - 1 + 1) = ph a b m₀ h (i + 1) := by
      rw [Nat.sub_add_cancel hn1, L.qn]
    have hhu := hue_at hL hi hl (hm _ hl)
    rw [hz] at hhu
    have ex := L.ex
    rw [pe _ hl]
    by_cases hi1 : i + 1 < r
    · have hE : Ch.en (i + 1) = ⟨ph a b m₀ h (i + 1), ⟨i + 1, hphl _ hi1⟩⟩ := by
        rw [hen]
        exact vext (vtx_fst (hphl _ hi1)) (vtx_snd (hphl _ hi1))
      rw [hE]
      have r1 : C.ρ (ph a b m₀ h (i + 1)) i (i + 1) = 0 :=
        rho_off (by have := hphl _ hi1; omega) (by omega)
      exact mrk_ne _ _ _ _ hhu.symm r1 ex (rho_self (hm _ hl)) (rho_self (hphl _ hi1))
    · have hir : i + 1 = r := by omega
      have hE : Ch.en (i + 1) = ⟨b, d2⟩ := by
        rw [hen, hir, hphr]
        unfold vtx
        rw [dif_neg (by omega)]
      rw [hir, hphr] at ex hhu
      rw [hE]
      refine mrk_ne _ _ _ _ hhu.symm ?_ ex (rho_self (hm _ hl)) ?_
      · show C.ρ b i d2 = 0
        rw [hd2]
        exact rho_off (by omega) (by omega)
      · show C.ρ b (i + 1) d2 ≠ 0
        rw [hd2, hir, ← hbr]
        exact C.ρ_bot b (by omega)
  · intro h0
    exact absurd (hmkd i) h0
  · intro v w hv hw he
    rw [hsv] at hv hw
    have hv' : i < C.m v.1 := by rw [← hv]; exact v.2.isLt
    have hw' : i < C.m w.1 := by rw [← hw]; exact w.2.isLt
    obtain ⟨l, hl, hql⟩ := (L.cov v.1).1 hv'
    obtain ⟨l', hl', hql'⟩ := (L.cov w.1).1 hw'
    have ev : v = p l := (vext ((p1 l hl).trans hql) ((p2 l hl).trans hv.symm)).symm
    have ew : w = p l' := (vext ((p1 l' hl').trans hql') ((p2 l' hl').trans hw.symm)).symm
    rw [ev, ew, phue l hl, phue l' hl'] at he
    rw [ev, ew, L.col l hl l' hl' he]
  · intro v w hv hw he
    rw [hsv] at hv hw
    exact vext he (hv.trans hw.symm)

end Lev
end CX
end K363

namespace K363
open Finset
open scoped Classical

namespace CX
variable {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y}

theorem ph_le {a b : Y} {m₀ h j : ℕ} (hj : j ≤ m₀) : ph a b m₀ h j = b := by
  unfold ph
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have : j - m₀ = 0 := by omega
  omega

theorem ph_ge {a b : Y} {m₀ h j : ℕ} (hj : h ≤ j) : ph a b m₀ h j = b := by
  unfold ph
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  omega

theorem ph_m2 {a b : Y} {m₀ h : ℕ} : ph a b m₀ h (m₀ + 2) = b := by
  unfold ph
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  have : m₀ + 2 - m₀ = 2 := by omega
  omega

theorem ph_lt [Fintype Y] {a b : Y} {m₀ h r j : ℕ} (hT : Tall C a b m₀ h r) (hj : j < r) :
    j < C.m (ph a b m₀ h j) := by
  unfold ph
  split_ifs with hc
  · rw [hT.ma]
    exact hc.2.1
  · rw [hT.mb]
    exact hj

theorem ph_two {a b : Y} {m₀ h j : ℕ} (hd : Even (h - m₀)) (h1 : m₀ ≤ j) (h2 : j < h) :
    (ph a b m₀ h j = a ∧ ph a b m₀ h (j + 1) = b) ∨
      (ph a b m₀ h j = b ∧ ph a b m₀ h (j + 1) = a) := by
  obtain ⟨c, hc⟩ := hd
  unfold ph
  by_cases e : (j - m₀) % 2 = 1
  · left
    refine ⟨if_pos ⟨h1, h2, e⟩, if_neg ?_⟩
    rintro ⟨_, h4, h5⟩
    omega
  · right
    refine ⟨if_neg ?_, if_pos ⟨by omega, ?_, by omega⟩⟩
    · rintro ⟨_, _, h5⟩
      exact e h5
    · by_contra h6
      omega

theorem mem_UpL [Fintype Y] {σ τ : C.V ≃ C.V} {i : ℕ} {l : C.V × Bool} :
    l ∈ UpL σ τ i ↔ Up (l.1.2 : ℕ) i (leg σ τ l) := by
  simp [UpL]

theorem mem_DnL [Fintype Y] {σ τ : C.V ≃ C.V} {i : ℕ} {l : C.V × Bool} :
    l ∈ DnL σ τ i ↔ Dn (l.1.2 : ℕ) i (leg σ τ l) := by
  simp [DnL]

theorem leg_sum (σ τ : C.V ≃ C.V) (x : C.V) (s : Bool) :
    (leg σ τ (x, s)).1 + (leg σ τ (x, !s)).1 = (σ x).1 + (τ x).1 := by
  cases s
  · simp [add_comm]
  · simp

theorem sum_one_le (f : ℕ → ℕ) (N : ℕ) (h1 : ∀ i < N, 1 ≤ f i) :
    ∑ i ∈ range N, f i = ∑ i ∈ range N, (f i - 1) + N := by
  have : ∀ i ∈ range N, f i = (f i - 1) + 1 := fun i hi => by
    have := h1 i (Finset.mem_range.1 hi)
    omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  simp

end CX
end K363

namespace K363
open Finset
open scoped Classical

namespace CX
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y}
variable {a b : Y} {m₀ h r : ℕ} {n : ℕ → ℕ} {q : ℕ → ℕ → Y}

theorem force (ho : Odd2 Y) (hT : Tall C a b m₀ h r) (hr : 3 ≤ r) (hd : Even (h - m₀))
    (hn : ¬ (r = 3 ∧ h = 3 ∧ m₀ = 1))
    (hL : ∀ j < r, Lv C a b m₀ h j (n j) (q j))
    (hB : 0 < h - m₀ → ∀ v : C.V, (v.2 : ℕ) = m₀ + 1 →
      (plan C a b m₀ h r n q).hue v = v.1 + b)
    (d2 : Fin (C.m b)) (hd2 : (d2 : ℕ) = 0)
    (Ch : Chain (plan C a b m₀ h r n q)) (hsv : ∀ v, Ch.sv v = v.2)
    (hen : ∀ i, Ch.en i = vtx C (ph a b m₀ h i) i ⟨b, d2⟩) (hmkd : ∀ i, Ch.mkd i) :
    Ch.Force := by
  intro σ τ S hc hS hmS hord
  have hS' : S.card = r := hS
  have hpow : ∀ x, (plan C a b m₀ h r n q).pow x = x.2 := fun _ => rfl
  have hwt : ∀ x ∈ S, ∃ s, Wt (plan C a b m₀ h r n q) σ τ x s := by
    intro x hx
    rcases (mrk_wt _ σ τ x (hmS x hx)).2 with h1 | h1
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
  choose! ws hws using hwt
  have hhue : ∀ x, (σ x).1 + (τ x).1 = (plan C a b m₀ h r n q).hue x := by
    intro x
    by_cases hx : x ∈ S
    · exact (mrk_wt _ σ τ x (hmS x hx)).1
    · exact (hord x hx).2.1
  have hab := hT.ab
  have hbr := hT.mb
  have hmax : ∀ y, C.m y ≤ r := by
    intro y
    by_cases hya : y = a
    · rw [hya, hT.ma]
      exact hT.hr
    · by_cases hyb : y = b
      · rw [hyb, hbr]
      · have := hT.le y hya hyb
        have := hT.mh
        have := hT.hr
        omega
  have hlt : ∀ v : C.V, (v.2 : ℕ) < r := fun v => lt_of_lt_of_le v.2.isLt (hmax _)
  have hlab : ∀ i < r, ∑ l ∈ UpL σ τ i, (leg σ τ l).1 - ∑ l ∈ DnL σ τ i, (leg σ τ l).1
      = ph a b m₀ h (i + 1) - b := by
    intro i hi
    have := cutL (fun y : Y => y) σ τ i
    simp only at this
    rw [this, Finset.sum_congr rfl (fun x _ => hhue x), cum_sum hL hi, ph_le (Nat.zero_le _)]
  have hcross : ∀ i, i + 1 < r → (∃ x, ((σ x).2 : ℕ) ≤ i ∧ i < (τ x).2) ∧
      (∃ x, i < ((σ x).2 : ℕ) ∧ ((τ x).2 : ℕ) ≤ i) := by
    intro i hi
    have hne : ({v : C.V | (v.2 : ℕ) ≤ i} : Set C.V).Nonempty :=
      ⟨⟨b, ⟨0, by rw [hbr]; omega⟩⟩, by simp⟩
    have hnu : ({v : C.V | (v.2 : ℕ) ≤ i} : Set C.V) ≠ Set.univ := by
      intro hu
      have : (⟨b, ⟨r - 1, by rw [hbr]; omega⟩⟩ : C.V) ∈ ({v : C.V | (v.2 : ℕ) ≤ i} : Set C.V) :=
        hu ▸ Set.mem_univ _
      simp only [Set.mem_setOf_eq] at this
      omega
    obtain ⟨⟨x, h1, h2⟩, ⟨x', h3, h4⟩⟩ := Conn.cross hc _ hne hnu
    simp only [Set.mem_setOf_eq, not_le] at h1 h2 h3 h4
    exact ⟨⟨x, h1, h2⟩, ⟨x', h3, h4⟩⟩
  have hup1 : ∀ i, i + 1 < r → 1 ≤ (UpL σ τ i).card := by
    intro i hi
    obtain ⟨x, h1, h2⟩ := (hcross i hi).1
    by_cases hx : (x.2 : ℕ) ≤ i
    · exact Finset.card_pos.2 ⟨(x, false), mem_UpL.2 (by rw [leg_f]; exact ⟨hx, h2⟩)⟩
    · rw [cut_card]
      exact Finset.card_pos.2 ⟨(x, true), mem_DnL.2 (by rw [leg_t]; exact ⟨h1, not_le.1 hx⟩)⟩
  set T := univ.filter (fun l : C.V × Bool => IsW S ws l ∧ ((leg σ τ l).2 : ℕ) = l.1.2 + 1)
    with hTdef
  have hmT : ∀ l, l ∈ T ↔ IsW S ws l ∧ ((leg σ τ l).2 : ℕ) = l.1.2 + 1 := by
    intro l
    simp [hTdef]
  have hTup : ∀ i, T.filter (fun l => (l.1.2 : ℕ) = i) = UpL σ τ i := by
    intro i
    ext l
    rw [Finset.mem_filter, hmT, mem_UpL]
    constructor
    · rintro ⟨⟨_, hl⟩, hi⟩
      exact ⟨hi.le, by omega⟩
    · intro hu
      obtain ⟨hw, hl, hi⟩ := up_leg hpow hws hord hu
      exact ⟨⟨hw, hl⟩, hi⟩
  have hTsum : T.card = ∑ i ∈ range (r - 1), (UpL σ τ i).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun l : C.V × Bool => (l.1.2 : ℕ))
      (t := range (r - 1))]
    · exact Finset.sum_congr rfl (fun i _ => congrArg Finset.card (hTup i))
    · intro l hl
      have := (hmT l).1 hl
      have := hlt (leg σ τ l)
      show (l.1.2 : ℕ) ∈ range (r - 1)
      exact Finset.mem_range.2 (by omega)
  have hTimg : T.card = (T.image Prod.fst).card := by
    refine (Finset.card_image_of_injOn ?_).symm
    intro l1 h1 l2 h2 he
    have h1' := ((hmT l1).1 (Finset.mem_coe.1 h1)).1
    have h2' := ((hmT l2).1 (Finset.mem_coe.1 h2)).1
    exact Prod.ext he (by rw [h1'.2, h2'.2, he])
  have hTS : T.image Prod.fst ⊆ S := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
    exact ((hmT l).1 hl).1.1
  have hsum : ∑ i ∈ range (r - 1), ((UpL σ τ i).card - 1) + (r - 1) = T.card := by
    rw [hTsum, sum_one_le _ _ (fun i hi => hup1 i (by omega))]
  have hTle : T.card ≤ r := by
    rw [hTimg, ← hS']
    exact Finset.card_le_card hTS
  have hupe : ∀ i, ∀ l ∈ UpL σ τ i, eps a b m₀ h (leg σ τ l).1 (leg σ τ (l.1, !l.2)).1 ∧
      (leg σ τ l).1 + (leg σ τ (l.1, !l.2)).1 = (plan C a b m₀ h r n q).hue l.1 := by
    intro i l hl
    obtain ⟨hw, -, -⟩ := up_leg hpow hws hord (mem_UpL.1 hl)
    obtain ⟨x, s⟩ := l
    obtain ⟨hx, hs⟩ := hw
    simp only at hx hs
    subst hs
    exact ⟨(hws x hx).1, by rw [leg_sum]; exact hhue x⟩
  have hsingle : ∀ i < r, ∀ lu ld, UpL σ τ i = {lu} → DnL σ τ i = {ld} →
      (leg σ τ lu).1 - (leg σ τ ld).1 = ph a b m₀ h (i + 1) - b := by
    intro i hi lu ld hu hd'
    have := hlab i hi
    rw [hu, hd'] at this
    simpa using this
  by_cases hall : ∀ x ∈ S, ((leg σ τ (x, ws x)).2 : ℕ) = x.2 + 1
  · exfalso
    have hdn : ∀ i, ∀ l ∈ DnL σ τ i, C.m (leg σ τ l).1 < r := by
      intro i l hl
      have hdl := mem_DnL.1 hl
      rcases dn_leg hpow hws hord hdl with ⟨hw, _⟩ | ⟨_, hm⟩
      · have h3 := hall l.1 hw.1
        have h4 : l = (l.1, ws l.1) := Prod.ext rfl hw.2
        rw [← h4] at h3
        obtain ⟨h5, h6⟩ := hdl
        omega
      · have := hlt l.1
        omega
    have hkey : ∀ i, i + 1 < r → (UpL σ τ i).card ≤ 1 → ph a b m₀ h (i + 1) = b →
        (∀ l ∈ UpL σ τ i, C.m (leg σ τ l).1 = r) → False := by
      intro i hi hc1 hpb hup
      have e1 := le_antisymm hc1 (hup1 i hi)
      obtain ⟨lu, hlu⟩ := Finset.card_eq_one.1 e1
      obtain ⟨ld, hld⟩ := Finset.card_eq_one.1 ((cut_card σ τ i).symm.trans e1)
      have := hsingle i (by omega) lu ld hlu hld
      rw [hpb, sub_self, sub_eq_zero] at this
      have h1 := hup lu (by rw [hlu]; exact Finset.mem_singleton_self _)
      have h2 := hdn i ld (by rw [hld]; exact Finset.mem_singleton_self _)
      rw [← this] at h2
      omega
    have hs1 : ∑ i ∈ range (r - 1), ((UpL σ τ i).card - 1) ≤ 1 := by omega
    by_cases hA : h - m₀ = 0 ∨ (h = r ∧ 2 ≤ m₀)
    · have h01 : ((UpL σ τ 0).card - 1) + ((UpL σ τ 1).card - 1) ≤ 1 := by
        have := Finset.sum_le_sum_of_subset (f := fun i => (UpL σ τ i).card - 1)
          (show ({0, 1} : Finset ℕ) ⊆ range (r - 1) from by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            exact Finset.mem_range.2 (by omega))
        rw [Finset.sum_pair (by norm_num)] at this
        omega
      have hupA : ∀ i, ∀ l ∈ UpL σ τ i, C.m (leg σ τ l).1 = r := by
        intro i l hl
        rcases (hupe i l hl).1 with ⟨hb, _⟩ | ⟨hmh, ha, _⟩
        · rw [hb, hbr]
        · rcases hA with hA | hA
          · omega
          · rw [ha, hT.ma, hA.1]
      have hp1 : ph a b m₀ h (0 + 1) = b := ph_le (by have := hT.one; omega)
      have hp2 : ph a b m₀ h (1 + 1) = b := by
        rcases hA with hA | hA
        · unfold ph
          rw [if_neg]
          omega
        · exact ph_le (by omega)
      by_cases hc0 : (UpL σ τ 0).card ≤ 1
      · exact hkey 0 (by omega) hc0 hp1 (hupA 0)
      · exact hkey 1 (by omega) (by omega) hp2 (hupA 1)
    · have hd0 : 2 ≤ h - m₀ := by
        obtain ⟨c, hc⟩ := hd
        omega
      have hi : m₀ + 1 + 1 < r := by
        have := hT.hr
        have := hT.mh
        by_cases hhr : h = r
        · have : m₀ ≤ 1 := by omega
          have := hT.one
          have : r ≠ 3 := fun h3 => hn ⟨h3, by omega, by omega⟩
          omega
        · omega
      have hub : ∀ l ∈ UpL σ τ (m₀ + 1), l.1.1 = b ∧ (leg σ τ l).1 = b := by
        intro l hl
        obtain ⟨_, _, htag⟩ := up_leg hpow hws hord (mem_UpL.1 hl)
        obtain ⟨he, hs⟩ := hupe _ l hl
        rw [hB (by omega) l.1 htag] at hs
        have hlab2 : l.1.1 = a ∨ l.1.1 = b := by
          by_contra hc'
          push Not at hc'
          have := hT.le l.1.1 hc'.1 hc'.2
          have := l.1.2.isLt
          omega
        rcases hlab2 with hla | hlb
        · exfalso
          rw [hla] at hs
          rcases he with ⟨hb', hne⟩ | ⟨_, ha', ha''⟩
          · rw [hb', add_comm a b] at hs
            exact hne (add_left_cancel hs)
          · rw [ha', ha''] at hs
            exact hab (add_left_cancel hs)
        · refine ⟨hlb, ?_⟩
          rw [hlb] at hs
          rcases he with ⟨hb', _⟩ | ⟨_, ha', ha''⟩
          · exact hb'
          · exfalso
            rw [ha', ha''] at hs
            have h0 : (a - b) + (a - b) = 0 := by
              rw [show (a - b) + (a - b) = (a + a) - (b + b) by abel, hs, sub_self]
            exact hab (sub_eq_zero.1 (ho _ h0))
      have hc1 : (UpL σ τ (m₀ + 1)).card ≤ 1 := by
        refine Finset.card_le_one.2 ?_
        intro l1 h1 l2 h2
        have e1 := hub l1 h1
        have e2 := hub l2 h2
        have t1 := (up_leg hpow hws hord (mem_UpL.1 h1))
        have t2 := (up_leg hpow hws hord (mem_UpL.1 h2))
        have hx : l1.1 = l2.1 := vext (e1.1.trans e2.1.symm) (t1.2.2.trans t2.2.2.symm)
        exact Prod.ext hx (by rw [t1.1.2, t2.1.2, hx])
      exact hkey (m₀ + 1) hi hc1 ph_m2 (fun l hl => by rw [(hub l hl).2, hbr])
  · push Not at hall
    obtain ⟨xs, hxs, hxs'⟩ := hall
    have hTle' : T.card ≤ r - 1 := by
      have hsub : T.image Prod.fst ⊆ S.erase xs := by
        intro x hx
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
        have hl' := (hmT l).1 hl
        refine Finset.mem_erase.2 ⟨fun he => ?_, hl'.1.1⟩
        have : l = (xs, ws xs) := Prod.ext he (by rw [hl'.1.2, he])
        rw [this] at hl'
        exact hxs' hl'.2
      rw [hTimg]
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxs, hS'] at this
      exact this
    have hall1 : ∀ i < r - 1, (UpL σ τ i).card = 1 := by
      intro i hi
      have h0 : ∑ i ∈ range (r - 1), ((UpL σ τ i).card - 1) = 0 := by omega
      have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_range.2 hi)
      have := hup1 i (by omega)
      omega
    have hdn1 : ∀ i < r - 1, (DnL σ τ i).card = 1 := fun i hi =>
      (cut_card σ τ i).symm.trans (hall1 i hi)
    obtain ⟨lu, hlu⟩ := Finset.card_eq_one.1 (hall1 0 (by omega))
    obtain ⟨ld, hld⟩ := Finset.card_eq_one.1 (hdn1 0 (by omega))
    have heq : (leg σ τ lu).1 = (leg σ τ ld).1 := by
      have := hsingle 0 (by omega) lu ld hlu hld
      rw [ph_le (by have := hT.one; omega), sub_self, sub_eq_zero] at this
      exact this
    have hlu0 : lu ∈ UpL σ τ 0 := by rw [hlu]; exact Finset.mem_singleton_self _
    have hld0 : ld ∈ DnL σ τ 0 := by rw [hld]; exact Finset.mem_singleton_self _
    obtain ⟨hwu, hlu1, hlut⟩ := up_leg hpow hws hord (mem_UpL.1 hlu0)
    obtain ⟨hld1, hld2⟩ := mem_DnL.1 hld0
    have hld1' : ((leg σ τ ld).2 : ℕ) = 0 := by omega
    obtain ⟨hepsu, _⟩ := hupe 0 lu hlu0
    rcases hepsu with ⟨hub, _⟩ | ⟨_, hua, hua'⟩
    · -- the only descent at cut 0 is at `b`: it is the closing mark
      have hldb : (leg σ τ ld).1 = b := by rw [← heq, hub]
      have hwd : IsW S ws ld ∧ (ld.1.2 : ℕ) = r - 1 := by
        rcases dn_leg hpow hws hord (mem_DnL.1 hld0) with ⟨hw, hm⟩ | ⟨_, hm⟩
        · rw [hldb, hbr] at hm
          have := hlt ld.1
          exact ⟨hw, by omega⟩
        · rw [hldb, hbr] at hm
          have := hlt ld.1
          omega
      have hDn : ∀ i < r - 1, DnL σ τ i = {ld} := by
        intro i hi
        obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (hdn1 i hi)
        have : ld ∈ DnL σ τ i := mem_DnL.2 ⟨by omega, by omega⟩
        rw [hl] at this ⊢
        rw [Finset.mem_singleton.1 this]
      have hge : ∀ l, l ≠ ld → (l.1.2 : ℕ) ≤ (leg σ τ l).2 := by
        intro l hl
        by_contra hc'
        push Not at hc'
        have hlr := hlt l.1
        have : l ∈ DnL σ τ ((leg σ τ l).2) := mem_DnL.2 ⟨le_refl _, hc'⟩
        rw [hDn _ (by omega)] at this
        exact hl (Finset.mem_singleton.1 this)
      have hOeq : ∀ l, l ≠ ld → ¬ IsW S ws l → ((leg σ τ l).2 : ℕ) = l.1.2 := fun l h1 h2 =>
        le_antisymm (legO hpow hws hord h2).1 (hge l h1)
      have hnw : ∀ x, ¬ IsW S ws (x, !ws x) := by
        rintro x ⟨_, h2⟩
        simp only at h2
        cases hw : ws x <;> simp [hw] at h2
      have hcardT : T.card = r - 1 := by
        have h0 : ∑ i ∈ range (r - 1), ((UpL σ τ i).card - 1) = 0 :=
          Finset.sum_eq_zero (fun i hi => by simp [hall1 i (Finset.mem_range.1 hi)])
        omega
      have hTd : ∀ x ∈ S, x ≠ ld.1 → (x, ws x) ∈ T := by
        have hsub : T.image Prod.fst ⊆ S.erase ld.1 := by
          intro x hx
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
          have hl' := (hmT l).1 hl
          refine Finset.mem_erase.2 ⟨fun he => ?_, hl'.1.1⟩
          have : l = ld := Prod.ext he (by rw [hl'.1.2, hwd.1.2, he])
          rw [this] at hl'
          omega
        have hEq : T.image Prod.fst = S.erase ld.1 :=
          Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_erase_of_mem hwd.1.1, hS', ← hTimg, hcardT])
        intro x hx hne
        have : x ∈ T.image Prod.fst := hEq ▸ Finset.mem_erase.2 ⟨hne, hx⟩
        obtain ⟨l, hl, hlx⟩ := Finset.mem_image.1 this
        have hl2 : l = (x, ws x) := Prod.ext hlx (by rw [((hmT l).1 hl).1.2, hlx])
        rw [← hl2]
        exact hl
      have hUx : ∀ x ∈ S, x ≠ ld.1 → UpL σ τ x.2 = {(x, ws x)} ∧ (x.2 : ℕ) < r - 1 := by
        intro x hx hne
        have hxT := (hmT _).1 (hTd x hx hne)
        have hxr : (x.2 : ℕ) < r - 1 := by
          have := hlt (leg σ τ (x, ws x))
          simp only at hxT
          omega
        obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (hall1 _ hxr)
        have : (x, ws x) ∈ UpL σ τ x.2 := mem_UpL.2 ⟨le_refl _, by simp only at hxT ⊢; omega⟩
        rw [hl] at this ⊢
        rw [Finset.mem_singleton.1 this]
        exact ⟨rfl, hxr⟩
      have hlevS : ∀ x ∈ S, x ≠ ld.1 → ((leg σ τ (x, ws x)).2 : ℕ) = x.2 + 1 ∧
          ((leg σ τ (x, !ws x)).2 : ℕ) = x.2 := by
        intro x hx hne
        exact ⟨((hmT _).1 (hTd x hx hne)).2,
          hOeq _ (fun he => hne (congrArg Prod.fst he)) (hnw x)⟩
      have hlevN : ∀ x ∉ S, ∀ s, ((leg σ τ (x, s)).2 : ℕ) = x.2 := by
        intro x hx s
        refine hOeq _ (fun he => hx ?_) (fun hw => hx hw.1)
        rw [show x = ld.1 from congrArg Prod.fst he]
        exact hwd.1.1
      have hdo : ((leg σ τ (ld.1, !ld.2)).2 : ℕ) = r - 1 := by
        rw [← hwd.2]
        refine hOeq _ (fun he => ?_) ?_
        · have := congrArg Prod.snd he
          simp only at this
          cases hc2 : ld.2 <;> simp [hc2] at this
        · rw [hwd.1.2]
          exact hnw _
      have hor : ∀ x ∈ S, ws x = ld.2 := by
        intro x hx
        by_cases hne : x = ld.1
        · rw [hne]
          exact hwd.1.2.symm
        · obtain ⟨hU, hxr⟩ := hUx x hx hne
          obtain ⟨hx1, hx2⟩ := hlevS x hx hne
          have hcr : ∀ z, (((σ z).2 : ℕ) ≤ x.2 ↔ ¬ (((τ z).2 : ℕ) ≤ x.2)) →
              z = x ∨ z = ld.1 := by
            intro z hz
            by_contra hzz
            push Not at hzz
            by_cases hzS : z ∈ S
            · obtain ⟨hz1, hz2⟩ := hlevS z hzS hzz.2
              have hzi : (z.2 : ℕ) = x.2 := by
                have hst : (((σ z).2 : ℕ) = z.2 + 1 ∧ ((τ z).2 : ℕ) = z.2) ∨
                    (((σ z).2 : ℕ) = z.2 ∧ ((τ z).2 : ℕ) = z.2 + 1) := by
                  cases hwz : ws z
                  · right
                    rw [hwz] at hz1 hz2
                    exact ⟨hz2, hz1⟩
                  · left
                    rw [hwz] at hz1 hz2
                    exact ⟨hz1, hz2⟩
                by_cases hq : ((σ z).2 : ℕ) ≤ x.2
                · have := hz.1 hq
                  omega
                · have : ((τ z).2 : ℕ) ≤ x.2 := by
                    by_contra hq'
                    exact hq (hz.2 hq')
                  omega
              have : (z, ws z) ∈ UpL σ τ x.2 := mem_UpL.2 ⟨hzi.le, by omega⟩
              rw [hU] at this
              exact hzz.1 (congrArg Prod.fst (Finset.mem_singleton.1 this))
            · have e1 := hlevN z hzS true
              have e2 := hlevN z hzS false
              simp only [leg_t, leg_f] at e1 e2
              rw [e1, e2] at hz
              omega
          by_contra hwne
          have hwo : ws x = !ld.2 := by
            cases hw1 : ws x <;> cases hw2 : ld.2 <;> simp [hw1, hw2] at hwne ⊢
          have hlh : ∀ z, z = x ∨ z = ld.1 →
              ((leg σ τ (z, ld.2)).2 : ℕ) ≤ x.2 ∧ x.2 < ((leg σ τ (z, !ld.2)).2 : ℕ) := by
            rintro z (hz | hz) <;> rw [hz]
            · have e1 : (x, ld.2) = (x, !ws x) := by rw [hwo, Bool.not_not]
              have e2 : (x, !ld.2) = (x, ws x) := by rw [hwo]
              rw [e1, e2, hx1, hx2]
              omega
            · show ((leg σ τ ld).2 : ℕ) ≤ x.2 ∧ _
              rw [hld1', hdo]
              omega
          obtain ⟨⟨z1, h11, h12⟩, ⟨z2, h21, h22⟩⟩ := hcross x.2 (by omega)
          cases hs : ld.2
          · have := (hlh z1 (hcr z1 (by omega))).1
            rw [hs, leg_f] at this
            omega
          · have := (hlh z2 (hcr z2 (by omega))).1
            rw [hs, leg_t] at this
            omega
      have hgoodS : ∀ x, ((leg σ τ (x, !ld.2)).2 : ℕ) = x.2 ∧
          ((((leg σ τ (x, ld.2)).2 : ℕ) = x.2 ∧ x ∉ S) ∨
            (leg σ τ (x, ld.2) = Ch.en (x.2 + 1) ∧ x ∈ S)) := by
        intro x
        by_cases hx : x ∈ S
        · have hwx := hor x hx
          by_cases hne : x = ld.1
          · subst hne
            refine ⟨hdo.trans hwd.2.symm, Or.inr ⟨?_, hx⟩⟩
            rw [hen, hwd.2, Nat.sub_add_cancel (by omega), ph_ge hT.hr]
            unfold vtx
            rw [dif_neg (by omega)]
            exact vext hldb (by rw [hld1', hd2])
          · obtain ⟨hU, hxr⟩ := hUx x hx hne
            obtain ⟨hx1, hx2⟩ := hlevS x hx hne
            rw [hwx] at hx1 hx2 hU
            refine ⟨hx2, Or.inr ⟨?_, hx⟩⟩
            have hl := hsingle x.2 (by omega) _ _ hU (hDn _ hxr)
            rw [hldb, sub_left_inj] at hl
            rw [hen]
            have hm := ph_lt (j := x.2 + 1) hT (by omega)
            exact vext (hl.trans (vtx_fst hm).symm) (hx1.trans (vtx_snd hm).symm)
        · exact ⟨hlevN x hx _, Or.inl ⟨hlevN x hx _, hx⟩⟩
      cases hs : ld.2
      · left
        intro x
        obtain ⟨h1, h2⟩ := hgoodS x
        rw [hs] at h1 h2
        simp only [Bool.not_false, leg_t, leg_f] at h1 h2
        refine ⟨by rw [hsv, hsv]; exact h1, ?_⟩
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨by rw [hsv, hsv]; exact h3, h4⟩
        · exact Or.inr ⟨by rw [hsv]; exact h3, iff_of_true h4 (hmkd _)⟩
      · right
        intro x
        obtain ⟨h1, h2⟩ := hgoodS x
        rw [hs] at h1 h2
        simp only [Bool.not_true, leg_t, leg_f] at h1 h2
        refine ⟨by rw [hsv, hsv]; exact h1, ?_⟩
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl ⟨by rw [hsv, hsv]; exact h3, h4⟩
        · exact Or.inr ⟨by rw [hsv]; exact h3, iff_of_true h4 (hmkd _)⟩
    · -- an ascent at `a` over cut 0: level 0 minus `a_0` is closed
      exfalso
      have hnw' : ¬ IsW S ws (lu.1, !lu.2) := by
        rintro ⟨_, h2⟩
        simp only at h2
        rw [← hwu.2] at h2
        cases hc2 : lu.2 <;> rw [hc2] at h2 <;> exact absurd h2 (by decide)
      have hother : ((leg σ τ (lu.1, !lu.2)).2 : ℕ) = 0 := by
        have := (legO hpow hws hord hnw').1
        simp only at this
        omega
      have hA0a : (leg σ τ ld).1 = a := heq.symm.trans hua
      have hA0 : leg σ τ (lu.1, !lu.2) = leg σ τ ld :=
        vext (hua'.trans hA0a.symm) (hother.trans hld1'.symm)
      have hcl : ∀ x, σ x ∈ ({v : C.V | (v.2 : ℕ) = 0 ∧ v ≠ leg σ τ ld} : Set C.V) →
          τ x ∈ ({v : C.V | (v.2 : ℕ) = 0 ∧ v ≠ leg σ τ ld} : Set C.V) := by
        intro x hx
        by_contra hx'
        obtain ⟨hx0, hxA⟩ := hx
        by_cases ht : (x.2 : ℕ) = 0
        · by_cases hτ0 : ((τ x).2 : ℕ) = 0
          · have hτA : τ x = leg σ τ ld := by
              by_contra hne
              exact hx' ⟨hτ0, hne⟩
            cases hsu : lu.2
            · have e1 : σ lu.1 = leg σ τ ld := by
                have := hA0
                rw [hsu] at this
                exact this
              cases hsd : ld.2
              · have e2 : τ ld.1 = leg σ τ ld := by
                  show leg σ τ (ld.1, false) = leg σ τ (ld.1, ld.2)
                  rw [hsd]
                have : x = ld.1 := τ.injective (hτA.trans e2.symm)
                rw [this] at ht
                omega
              · have e2 : σ ld.1 = leg σ τ ld := by
                  show leg σ τ (ld.1, true) = leg σ τ (ld.1, ld.2)
                  rw [hsd]
                have : lu.1 = ld.1 := σ.injective (e1.trans e2.symm)
                rw [this] at hlut
                omega
            · have e1 : τ lu.1 = leg σ τ ld := by
                have := hA0
                rw [hsu] at this
                exact this
              have : x = lu.1 := τ.injective (hτA.trans e1.symm)
              have e3 : leg σ τ lu = σ lu.1 := by
                show leg σ τ (lu.1, lu.2) = _
                rw [hsu]
                rfl
              rw [this, ← e3] at hx0
              omega
          · have : (x, false) ∈ UpL σ τ 0 :=
              mem_UpL.2 ⟨by simp only; omega, by show 0 < ((τ x).2 : ℕ); omega⟩
            rw [hlu] at this
            have hxl := Finset.mem_singleton.1 this
            apply hxA
            rw [← hA0, ← hxl]
            rfl
        · have : (x, true) ∈ DnL σ τ 0 :=
            mem_DnL.2 ⟨by show ((σ x).2 : ℕ) ≤ 0; omega, by simp only; omega⟩
          rw [hld] at this
          have hxl := Finset.mem_singleton.1 this
          apply hxA
          rw [← hxl]
          rfl
      rcases hc _ hcl with h0 | h0
      · have hm : (⟨b, ⟨0, by rw [hbr]; omega⟩⟩ : C.V) ∈
            ({v : C.V | (v.2 : ℕ) = 0 ∧ v ≠ leg σ τ ld} : Set C.V) := by
          refine ⟨rfl, fun he => hab ?_⟩
          have := congrArg Sigma.fst he
          simp only at this
          rw [← hA0a, ← this]
        rw [h0] at hm
        simp at hm
      · have hm : leg σ τ ld ∈ ({v : C.V | (v.2 : ℕ) = 0 ∧ v ≠ leg σ τ ld} : Set C.V) :=
          h0 ▸ Set.mem_univ _
        exact hm.2 rfl

end CX
end K363

namespace K363
open Finset
open scoped Classical

namespace CX
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y}
variable {a b : Y} {m₀ h r : ℕ}

/-- the level paths: a cut rainbow cycle, a two-point switch, a single `b` -/
noncomputable def qq (a b : Y) (m₀ h : ℕ) (qL : ℕ → ℕ → Y) (j : ℕ) : ℕ → Y :=
  if j < m₀ then qL j
  else if j < h then (fun l => if l = 0 then ph a b m₀ h j else ph a b m₀ h (j + 1))
  else (fun _ => b)

noncomputable def nn (C : Cfg k Y) (m₀ h : ℕ) (j : ℕ) : ℕ :=
  if j < m₀ then (C.D j).card else if j < h then 2 else 1

theorem memD {j : ℕ} {y : Y} : y ∈ C.D j ↔ j < C.m y := by
  simp [Cfg.D]

theorem lv_large (hT : Tall C a b m₀ h r) {qL : ℕ → ℕ → Y} {j : ℕ} (hj : j < m₀)
    (hq : qL j 0 = b ∧ (∀ y, y ∈ C.D j ↔ ∃ l < (C.D j).card, qL j l = y) ∧
      (∀ i < (C.D j).card, ∀ l < (C.D j).card, qL j i = qL j l → i = l) ∧
      qL j (C.D j).card = b ∧ qL j ((C.D j).card - 1) ≠ a ∧
      (∀ i < (C.D j).card, ∀ l < (C.D j).card,
        qL j i + qL j (i + 1) = qL j l + qL j (l + 1) → i = l))
    (h3 : 3 ≤ (C.D j).card) :
    Lv C a b m₀ h j (nn C m₀ h j) (qq a b m₀ h qL j) := by
  unfold nn qq
  rw [if_pos hj, if_pos hj]
  obtain ⟨h0, hcov, hinj, hn, hna, hcol⟩ := hq
  exact { pos := by omega
          q0 := h0.trans (ph_le (by omega)).symm
          qn := hn.trans (ph_le (by omega)).symm
          cov := fun y => by rw [← hcov, memD]
          inj := hinj
          col := hcol
          ex := by rw [ph_le (by omega)]; exact Or.inl ⟨rfl, hna⟩ }

theorem lv_two (hT : Tall C a b m₀ h r) (hd : Even (h - m₀)) {qL : ℕ → ℕ → Y} {j : ℕ}
    (h1 : m₀ ≤ j) (h2 : j < h) :
    Lv C a b m₀ h j (nn C m₀ h j) (qq a b m₀ h qL j) := by
  unfold nn qq
  have e1 : ¬ j < m₀ := by omega
  simp only [e1, h2, ↓reduceIte]
  have hab := hT.ab
  have hyab : ∀ y, j < C.m y ↔ y = a ∨ y = b := by
    intro y
    constructor
    · intro hy
      by_contra hc
      push Not at hc
      have := hT.le y hc.1 hc.2
      omega
    · rintro (rfl | rfl)
      · rw [hT.ma]
        exact h2
      · rw [hT.mb]
        have := hT.hr
        omega
  have hph := ph_two (a := a) (b := b) hd h1 h2
  have hne : ph a b m₀ h j ≠ ph a b m₀ h (j + 1) := by
    rcases hph with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      exact hab
    · rw [e1, e2]
      exact hab.symm
  have hl2 : ∀ l < 2, l = 0 ∨ l = 1 := fun l hl => by omega
  exact { pos := by omega
          q0 := by simp
          qn := by simp
          cov := by
            intro y
            rw [hyab]
            constructor
            · intro hy
              rcases hph with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · rcases hy with rfl | rfl
                · exact ⟨0, by omega, by simp [e1]⟩
                · exact ⟨1, by omega, by simp [e2]⟩
              · rcases hy with rfl | rfl
                · exact ⟨1, by omega, by simp [e2]⟩
                · exact ⟨0, by omega, by simp [e1]⟩
            · rintro ⟨l, hl, rfl⟩
              rcases hph with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · rcases hl2 l hl with rfl | rfl
                · simp [e1]
                · simp [e2]
              · rcases hl2 l hl with rfl | rfl
                · simp [e1]
                · simp [e2]
          inj := by
            intro l hl l' hl' he
            rcases hl2 l hl with rfl | rfl <;> rcases hl2 l' hl' with rfl | rfl
            · rfl
            · simp at he
              exact absurd he hne
            · simp at he
              exact absurd he.symm hne
            · rfl
          col := by
            intro l hl l' hl' he
            rcases hl2 l hl with rfl | rfl <;> rcases hl2 l' hl' with rfl | rfl
            · rfl
            · simp at he
              exact absurd he hne
            · simp at he
              exact absurd he.symm hne
            · rfl
          ex := by
            simp only [show (2 - 1 = 0) = False by simp, if_false]
            rcases hph with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · rw [e2]
              exact Or.inl ⟨rfl, hab.symm⟩
            · rw [e2]
              exact Or.inr ⟨by omega, rfl, rfl⟩ }

theorem lv_one (hT : Tall C a b m₀ h r) {qL : ℕ → ℕ → Y} {j : ℕ} (h1 : h ≤ j) (h2 : j < r) :
    Lv C a b m₀ h j (nn C m₀ h j) (qq a b m₀ h qL j) := by
  have hm := hT.mh
  unfold nn qq
  have e1 : ¬ j < m₀ := by omega
  have e2 : ¬ j < h := by omega
  simp only [e1, e2, ↓reduceIte]
  have hab := hT.ab
  exact { pos := le_refl _
          q0 := (ph_ge h1).symm
          qn := (ph_ge (by omega)).symm
          cov := by
            intro y
            constructor
            · intro hy
              refine ⟨0, by omega, ?_⟩
              by_contra hc
              by_cases hya : y = a
              · rw [hya, hT.ma] at hy
                omega
              · have := hT.le y hya (Ne.symm hc)
                omega
            · rintro ⟨l, hl, rfl⟩
              rw [hT.mb]
              exact h2
          inj := fun l hl l' hl' _ => by omega
          col := fun l hl l' hl' _ => by omega
          ex := by
            rw [ph_ge (by omega)]
            exact Or.inl ⟨rfl, hab.symm⟩ }

theorem caseXm [CharP k 2] (ho : Odd2 Y) (hT : Tall C a b m₀ h r) (hl : Levels C)
    (hd : Even (h - m₀)) (hr : 3 ≤ r) (hn : ¬ (r = 3 ∧ h = 3 ∧ m₀ = 1)) :
    ∃ P : Plan C, P.HamNZ := by
  have hab := hT.ab
  have hmh := hT.mh
  have hhr := hT.hr
  have hbr := hT.mb
  obtain ⟨y3, hy3a, hy3b, hy3⟩ := hT.ex
  have h3 : ∀ j < m₀, 3 ≤ (C.D j).card := by
    intro j hj
    refine Finset.two_lt_card.2 ⟨a, memD.2 (by rw [hT.ma]; omega), b,
      memD.2 (by rw [hbr]; omega), y3, memD.2 (by rw [hy3]; exact hj), hab, Ne.symm hy3a,
      Ne.symm hy3b⟩
  have hcc : ∀ j, ∃ p : ℕ → Y, j < m₀ →
      (p 0 = b ∧ (∀ y, y ∈ C.D j ↔ ∃ l < (C.D j).card, p l = y) ∧
      (∀ i < (C.D j).card, ∀ l < (C.D j).card, p i = p l → i = l) ∧
      p (C.D j).card = b ∧ p ((C.D j).card - 1) ≠ a ∧
      (∀ i < (C.D j).card, ∀ l < (C.D j).card, p i + p (i + 1) = p l + p (l + 1) → i = l)) := by
    intro j
    by_cases hj : j < m₀
    · obtain ⟨p, hp⟩ := cut_cycle (h3 j hj) (hl j (h3 j hj)) (memD.2 (by rw [hbr]; omega)) a
      exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => b, fun h' => absurd h' hj⟩
  choose qL hqL using hcc
  have hL : ∀ j < r, Lv C a b m₀ h j (nn C m₀ h j) (qq a b m₀ h qL j) := by
    intro j hj
    by_cases j1 : j < m₀
    · exact lv_large hT j1 (hqL j j1) (h3 j j1)
    · by_cases j2 : j < h
      · exact lv_two hT hd (by omega) j2
      · exact lv_one hT (by omega) hj
  have hB : 0 < h - m₀ → ∀ v : C.V, (v.2 : ℕ) = m₀ + 1 →
      (plan C a b m₀ h r (nn C m₀ h) (qq a b m₀ h qL)).hue v = v.1 + b := by
    intro hd0 v hv
    have hd2 : 2 ≤ h - m₀ := by
      obtain ⟨c, hc⟩ := hd
      omega
    show v.1 + qq a b m₀ h qL (v.2 : ℕ) (pos _ _ v + 1) = v.1 + b
    rw [hv]
    unfold qq
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    exact congrArg _ ph_m2
  have hb0 : 0 < C.m b := by omega
  let d2 : Fin (C.m b) := ⟨0, hb0⟩
  let P := plan C a b m₀ h r (nn C m₀ h) (qq a b m₀ h qL)
  have hlt : ∀ v : C.V, (v.2 : ℕ) < r := by
    intro v
    have := v.2.isLt
    have hmv : C.m v.1 ≤ r := by
      by_cases hya : v.1 = a
      · rw [hya, hT.ma]
        exact hhr
      · by_cases hyb : v.1 = b
        · rw [hyb, hbr]
        · have := hT.le v.1 hya hyb
          omega
    omega
  let Ch : Chain P :=
    { R := r
      two_le := by omega
      sv := fun v => v.2
      en := fun i => vtx C (ph a b m₀ h i) i ⟨b, d2⟩
      mkd := fun _ => True
      sv_lt := hlt
      sv_en := fun i hi => vtx_snd (ph_lt hT hi)
      en_R := by
        show vtx C (ph a b m₀ h r) r ⟨b, d2⟩ = vtx C (ph a b m₀ h 0) 0 ⟨b, d2⟩
        rw [ph_ge hhr, ph_le (Nat.zero_le _)]
        unfold vtx
        rw [dif_neg (by omega), dif_pos hb0]
      t_eq := by
        show _ = r
        convert Finset.card_range r using 2
        ext x
        simp }
  refine ⟨P, cert P Ch ?_ ?_⟩
  · exact force ho hT hr hd hn hL hB d2 rfl Ch (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)
  · intro i hi
    exact loc hL hr hbr (ph_ge hhr) (fun j hj => ph_lt hT hj) d2 rfl Ch (fun _ => rfl)
      (fun _ => rfl) (fun _ => trivial) hi

end CX
end K363

namespace K363
open Finset
open scoped Classical

section Cases
variable {k Y : Type} [Field k] [CharP k 2] [AddCommGroup Y] [Fintype Y]
  {C : Cfg k Y} {a b : Y} {m₀ h r : ℕ}

/-- CASE-X: sections 4.3 and 4.5 (`z^r`) -/
theorem caseX (ho : Odd2 Y) (hT : Tall C a b m₀ h r) (hl : Levels C) (h2 : 2 ≤ h)
    (hd : Even (h - m₀)) (hr : 3 ≤ r) (hn : ¬ (r = 3 ∧ h = 3 ∧ m₀ = 1)) :
    ∃ P : Plan C, P.HamNZ := CX.caseXm ho hT hl hd hr hn
end Cases
end K363
end

section
/-! CASE-Y1 (section 4.2): two levels, at least three double fibres, coefficient of `z`. -/

namespace K363
open Finset
open scoped Classical

section Y1
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y]

/-- the construction, from level paths on the two levels -/
theorem y1_core (C : Cfg k Y) {b : Y} (hmb : C.m b = 2) (hle : ∀ y, C.m y ≤ 2)
    {n₀ n₁ : ℕ} {q₀ q₁ : ℕ → Y} {H₀ H₁ : Y → Y}
    (L₀ : LevPath (C.D 0) b b n₀ q₀ H₀) (L₁ : LevPath (C.D 1) b b n₁ q₁ H₁)
    (hs : C.ρ (q₁ (n₁ - 1)) 2 1 ≠ 0) (hcb : q₁ (n₁ - 1) ≠ b) :
    ∃ (P : Plan C) (Ch : Chain P), Ch.Force ∧ ∀ i < Ch.R, Ch.Local i := by
  have hn₀ := L₀.pos
  have hn₁ := L₁.pos
  have hmc : 1 < C.m (q₁ (n₁ - 1)) :=
    (Finset.mem_filter.1 ((L₁.cov _).2 ⟨n₁ - 1, by omega, rfl⟩)).2
  let c : Y := q₁ (n₁ - 1)
  let cv : C.V := ⟨c, ⟨1, hmc⟩⟩
  let b0 : C.V := ⟨b, ⟨0, by omega⟩⟩
  let b1 : C.V := ⟨b, ⟨1, by omega⟩⟩
  let HH : ℕ → Y → Y := fun j => if j = 0 then H₀ else H₁
  have HH0 : HH 0 = H₀ := rfl
  have HH1 : HH 1 = H₁ := rfl
  have hlev : ∀ v : C.V, (v.2 : ℕ) = 0 ∨ (v.2 : ℕ) = 1 := by
    intro v
    have h1 := v.2.2
    have h2 := hle v.1
    omega
  let P : Plan C := { hue := fun v => HH v.2 v.1, pow := fun v => if v = cv then 2 else v.2,
                      ε := fun y _ => y = b, t := 1 }
  have hpow : ∀ v, v ≠ cv → P.pow v = v.2 := fun v h => if_neg h
  have hpc : P.pow cv = 2 := if_pos rfl
  have hcv : ∀ v : C.V, (v.2 : ℕ) = 0 → v ≠ cv := by
    rintro v h rfl
    have : (cv.2 : ℕ) = 1 := rfl
    omega
  let en : ℕ → C.V := fun i => if i = 1 then b1 else b0
  have en0 : en 0 = b0 := rfl
  have en1 : en 1 = b1 := rfl
  have en2 : en 2 = b0 := rfl
  let Ch : Chain P :=
    { R := 2, two_le := le_rfl, sv := fun v => v.2, en := en, mkd := fun i => i = 0
      sv_lt := fun v => by rcases hlev v with h | h <;> omega
      sv_en := fun i hi => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      en_R := rfl
      t_eq := by
        refine Eq.trans (congrArg Finset.card (?_ : _ = {0})) (Finset.card_singleton 0)
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega }
  have hbb : ∀ e i, e < 2 → C.ρ b e i = if i = e then 1 else 0 := fun e i h =>
    C.ρ_lt b e i (by omega)
  refine ⟨P, Ch, ?_, ?_⟩
  · intro σ τ S hc hS hm ho
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 (show S.card = 1 from hS)
    let tag : C.V → ℕ := fun v => v.2
    -- legs of ordinary modes
    have ordl : ∀ x, x ∉ S → ∀ s, C.ρ (ver σ τ (x, s)).1 (P.pow x) (ver σ τ (x, s)).2 ≠ 0 :=
      fun x hx s => (ord_leg (ho x hx) s).2.2
    have upl : ∀ l ∈ UU tag σ τ 0, l.1 ∈ S ∧ (ver σ τ l).1 = b ∧ ((ver σ τ (fl l)).2 : ℕ) = 0 := by
      rintro ⟨x, s⟩ hl
      obtain ⟨h1, h2⟩ := mem_UU.1 hl
      have h1 : (x.2 : ℕ) = 0 := Nat.le_zero.1 h1
      have hp : P.pow x = 0 := by rw [hpow x (hcv x h1), h1]
      by_cases hx : x ∈ S
      · obtain ⟨s', -, h4, h5, h6⟩ := mrk_leg (hm x hx)
        rw [hp] at h6
        have h7 := (rho_lev _ h6).1
        by_cases hss : s = s'
        · subst hss
          exact ⟨hx, h4, Nat.le_zero.1 h7⟩
        · exfalso
          have : s = !s' := by cases s <;> cases s' <;> simp_all
          rw [← this] at h7
          omega
      · exfalso
        have := ordl x hx s
        rw [hp] at this
        have := (rho_lev _ this).1
        omega
    have hUD : (UU tag σ τ 0).card = (DD tag σ τ 0).card := by
      have := cut_card tag σ τ 0
      have e : (univ.filter fun v : C.V => (v.2 : ℕ) ≤ 0) = univ.filter fun x => tag x ≤ 0 := rfl
      rw [e] at this
      omega
    have hU1 : (UU tag σ τ 0).card ≤ 1 := by
      refine Finset.card_le_one.2 fun l hl l' hl' => ?_
      have e1 := (upl l hl).1
      have e2 := (upl l' hl').1
      rw [hx₀, Finset.mem_singleton] at e1 e2
      rcases leg_eq l l' (e1.trans e2.symm) with h | h
      · exact h
      · exfalso
        have h3 := (upl l' hl').2.2
        rw [← h] at h3
        have := (mem_UU.1 hl).2
        omega
    obtain ⟨l, hl⟩ := cross_leg (i := 0) hc tag ⟨b0, le_rfl⟩ ⟨b1, Nat.one_pos⟩
    have hU0 : 0 < (UU tag σ τ 0).card := by
      rcases hl with h | h
      · exact Finset.card_pos.2 ⟨l, h⟩
      · rw [hUD]; exact Finset.card_pos.2 ⟨l, h⟩
    obtain ⟨lu, hlu⟩ := Finset.card_eq_one.1 (by omega : (UU tag σ τ 0).card = 1)
    obtain ⟨ld, hld⟩ := Finset.card_eq_one.1 (by omega : (DD tag σ τ 0).card = 1)
    have mlu : lu ∈ UU tag σ τ 0 := by rw [hlu]; exact Finset.mem_singleton_self _
    have mld : ld ∈ DD tag σ τ 0 := by rw [hld]; exact Finset.mem_singleton_self _
    obtain ⟨u1, u2, u3⟩ := upl lu mlu
    -- hue of an actual pair
    have hue : ∀ x, (σ x).1 + (τ x).1 = P.hue x := by
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨s, h, -⟩ := mrk_leg (hm x hx)
        cases s
        · exact h
        · rw [← h]; exact add_comm _ _
      · exact (ho x hx).2.1
    have hdb : (ver σ τ ld).1 = b := by
      have h1 := cut_eq (fun y : Y => y) tag σ τ 0
      rw [hlu, hld, Finset.sum_singleton, Finset.sum_singleton, u2] at h1
      have h2 := hue_sum (C := C) (fun _ => b) (fun _ => n₀) (fun _ => q₀) HH 0 (by
        intro j hj
        obtain rfl : j = 0 := by omega
        exact L₀)
      have h3 : ∑ x ∈ univ.filter (fun x => tag x ≤ 0), ((σ x).1 + (τ x).1) =
          ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ 0), HH v.2 v.1 :=
        Finset.sum_congr rfl fun x _ => hue x
      rw [h3] at h1
      have h4 := add_right_cancel h2
      rw [h4, sub_self] at h1
      exact (sub_eq_zero.1 h1).symm
    obtain ⟨d1, d2⟩ := mem_DD.1 mld
    have hdS : ld.1 ∉ S := by
      rw [hx₀, Finset.mem_singleton]
      rw [hx₀, Finset.mem_singleton] at u1
      rw [← u1]
      intro h
      have h1 := (mem_UU.1 mlu).1
      rw [h] at d2
      omega
    have hdc : ld.1 = cv := by
      by_contra h
      have h1 := ordl ld.1 hdS ld.2
      rw [hpow _ h] at h1
      have h2 := (rho_lev _ h1).2 (by
        show _ < C.m (ver σ τ ld).1
        rw [hdb, hmb]; exact lt_of_lt_of_le ld.1.2.2 (hle _))
      have h3 : ((ver σ τ ld).2 : ℕ) = ld.1.2 := h2
      have h4 : 0 < (ld.1.2 : ℕ) := d2
      omega
    have hvd : ver σ τ ld = b0 := v_ext hdb (by
      show _ = 0
      omega)
    have hvu : ver σ τ lu = b1 := v_ext u2 (by
      have := (mem_UU.1 mlu).2
      rcases hlev (ver σ τ lu) with h | h
      · omega
      · exact h)
    have nd : ∀ l : C.V × Bool, (l.1.2 : ℕ) = 1 → l ≠ ld → ((ver σ τ l).2 : ℕ) = 1 := by
      intro l h1 h2
      rcases hlev (ver σ τ l) with h | h
      · exfalso
        have : l ∈ DD tag σ τ 0 := mem_DD.2 ⟨by omega, by
          show 0 < (l.1.2 : ℕ)
          omega⟩
        rw [hld, Finset.mem_singleton] at this
        exact h2 this
      · exact h
    refine orient_legs Ch (fun x => ?_) (i₀ := 1) (by show 1 < 2; norm_num) ld.2 (fun x hx => ?_)
    · rcases hlev x with h | h
      · by_cases hx : x ∈ S
        · have e : x = lu.1 := by
            rw [hx₀, Finset.mem_singleton] at hx u1
            rw [hx, u1]
          refine ⟨lu.2, ?_, Or.inr ⟨?_, ?_⟩⟩
          · subst e
            exact u3.trans h.symm
          · subst e
            show ver σ τ lu = en ((lu.1.2 : ℕ) + 1)
            rw [hvu, h]; rfl
          · exact ⟨fun _ => h, fun _ => hx⟩
        · have hp : P.pow x = 0 := by rw [hpow x (hcv x h), h]
          have := ordl x hx
          rw [hp] at this
          refine ⟨true, ?_, Or.inl ⟨?_, hx⟩⟩
          · exact (Nat.le_zero.1 (rho_lev _ (this _)).1).trans h.symm
          · exact (Nat.le_zero.1 (rho_lev _ (this _)).1).trans h.symm
      · have hxS : x ∉ S := by
          intro hx
          have e : x = lu.1 := by
            rw [hx₀, Finset.mem_singleton] at hx u1
            rw [hx, u1]
          have h1 : (lu.1.2 : ℕ) ≤ 0 := (mem_UU.1 mlu).1
          rw [← e] at h1
          omega
        by_cases hx : x = cv
        · have e : x = ld.1 := hx.trans hdc.symm
          refine ⟨ld.2, ?_, Or.inr ⟨?_, ?_⟩⟩
          · subst e
            exact (nd (fl ld) h (fl_ne _)).trans h.symm
          · subst e
            show ver σ τ ld = en ((ld.1.2 : ℕ) + 1)
            rw [hvd, h]; rfl
          · refine ⟨fun h' => absurd h' hxS, fun h' => ?_⟩
            have h' : (x.2 : ℕ) = 0 := h'
            omega
        · have : ∀ s, ((ver σ τ (x, s)).2 : ℕ) = 1 := by
            intro s
            refine nd (x, s) h ?_
            rintro rfl
            exact hx hdc
          exact ⟨true, (this _).trans h.symm, Or.inl ⟨(this _).trans h.symm, hxS⟩⟩
    · refine nd (x, !ld.2) hx ?_
      intro h
      have : (!ld.2) = ld.2 := congrArg Prod.snd h
      cases h3 : ld.2 <;> rw [h3] at this <;> simp at this
  · intro i hi
    have : i = 0 ∨ i = 1 := by
      have : i < 2 := hi
      omega
    rcases this with rfl | rfl
    · refine local_level Ch hi L₀ (fun v => Iff.rfl) rfl ?_ ?_ rfl ?_
      · intro v hv
        show HH v.2 v.1 = _
        rw [hv]; rfl
      · intro v hv; rw [hpow v (hcv v hv), hv]
      · intro v hv hv1
        have hq : v.1 + b = P.hue v := by
          show _ = HH v.2 v.1
          rw [hv, HH0, hv1, L₀.hue _ (by omega), Nat.sub_add_cancel hn₀, L₀.qn]
        have h1 : C.ρ b1.1 (v.2 + 1) b1.2 ≠ 0 := by
          show C.ρ b (v.2 + 1) 1 ≠ 0
          rw [hv, hbb _ _ (by norm_num)]; simp
        exact mrk_exit (w := b1) hq (hpow v (hcv v hv)) rfl
          (by show _ < C.m b; omega) (by show 1 ≠ _; omega) h1
    · refine local_level_gen Ch hi L₁ (fun v => Iff.rfl) rfl ?_ ?_ ?_ ?_
      · intro v hv
        show HH v.2 v.1 = _
        rw [hv]; rfl
      · intro v hv h
        rw [hpow v ?_, hv]
        rintro rfl
        exact h rfl
      · intro v hv _ h
        have h : (1 : ℕ) = 0 := h
        omega
      · intro v hv hv1 _
        have e : v = cv := v_ext hv1 hv
        subst e
        refine ⟨⟨hcb, ?_, ?_, ?_⟩, ?_⟩
        · show c + b = H₁ c
          show q₁ (n₁ - 1) + b = H₁ (q₁ (n₁ - 1))
          rw [L₁.hue _ (by omega), Nat.sub_add_cancel hn₁, L₁.qn]
        · rw [hpc]; exact hs
        · rw [hpc]
          show C.ρ b 2 0 ≠ 0
          have := C.ρ_bot b (by omega)
          rwa [hmb] at this
        · rintro x w hx hw hne ⟨-, -, -, h⟩
          rw [hpow x hne, hx] at h
          have h : C.ρ b 1 0 ≠ 0 := h
          rw [hbb _ _ (by norm_num)] at h
          simp at h

end Y1
end K363
end

section
/-! CASE-Y1 (section 4.2) from the core construction. -/

namespace K363
open Finset
open scoped Classical

/-- CASE-Y1: section 4.2 (`z^1`) -/
theorem caseY1 {k Y : Type} [Field k] [CharP k 2] [AddCommGroup Y] [Fintype Y]
    {C : Cfg k Y} {a b : Y} (ho : Odd2 Y) (hT : Tall C a b 2 2 2) (hl : Levels C)
    (hs : ∀ y, C.m y = 2 → C.ρ y 2 1 ≠ 0) :
    ∃ P : Plan C, P.HamNZ := by
  have hle : ∀ y, C.m y ≤ 2 := by
    intro y
    by_cases h1 : y = a
    · rw [h1, hT.ma]
    · by_cases h2 : y = b
      · rw [h2, hT.mb]
      · exact hT.le y h1 h2
  have hb : ∀ j, j < 2 → b ∈ C.D j := fun j hj =>
    Finset.mem_filter.2 ⟨mem_univ _, by rw [hT.mb]; exact hj⟩
  obtain ⟨q₀, H₀, L₀, -⟩ := levPath_large' (hT.three (by norm_num)) (hl 0 (hT.three (by norm_num)))
    (hb 0 (by norm_num)) b
  obtain ⟨q₁, H₁, L₁, h1⟩ := levPath_large' (hT.three (by norm_num)) (hl 1 (hT.three (by norm_num)))
    (hb 1 (by norm_num)) b
  have h2 : q₁ ((C.D 1).card - 1) ∈ C.D 1 :=
    (L₁.cov _).2 ⟨_, by have := L₁.pos; omega, rfl⟩
  have h3 : 1 < C.m (q₁ ((C.D 1).card - 1)) := (Finset.mem_filter.1 h2).2
  obtain ⟨P, Ch, hF, hL⟩ := y1_core C hT.mb hle L₀ L₁
    (hs _ (by have := hle (q₁ ((C.D 1).card - 1)); omega)) h1
  exact ⟨P, cert P Ch hF hL⟩
end K363
end

section
/-! CASE-Z (section 4.8): two full fibres, an odd two-point interval of length at least three,
coefficient `z^(r+2)`. -/

namespace K363
open Finset
open scoped Classical

section Z
variable {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y]

set_option maxHeartbeats 8000000 in
/-- the proof of the forced shape, with the plan and the stages given by their properties -/
theorem z_aux (ho2 : Odd2 Y) (C : Cfg k Y) {a b : Y} {q : ℕ} (hab : a ≠ b)
    (hma : C.m a = q + 2) (hmb : C.m b = q + 2) (hq : 2 ≤ q)
    (hle : ∀ y, y ≠ a → y ≠ b → C.m y ≤ q)
    (hfa : ∀ i, 0 < i → C.ρ a (q + 2) i = 0) (hfb : ∀ i, 0 < i → C.ρ b (q + 2) i = 0)
    (t : ℕ → Y) (n : ℕ → ℕ) (qq : ℕ → ℕ → Y) (H : ℕ → Y → Y)
    (L : ∀ j < q, LevPath (C.D j) (t j) (t (j + 1)) (n j) (qq j) (H j))
    (t0 : t 0 = a) (t1 : t 1 = a) (t2 : t 2 = a) (tq : t q = b) (tab : ∀ j, t j = a ∨ t j = b)
    (P : Plan C) (Ch : Chain P) {a0 aj bj at' bt : C.V}
    (a01 : a0.1 = a) (aj1 : aj.1 = a) (bj1 : bj.1 = b) (at1 : at'.1 = a) (bt1 : bt.1 = b)
    (a02 : (a0.2 : ℕ) = 0) (aj2 : (aj.2 : ℕ) = q) (bj2 : (bj.2 : ℕ) = q)
    (at2 : (at'.2 : ℕ) = q + 1) (bt2 : (bt.2 : ℕ) = q + 1)
    (hue1 : ∀ w : C.V, (w.2 : ℕ) < q → P.hue w = H w.2 w.1)
    (hbjh : P.hue bj = b + b) (hbth : P.hue bt = a + b) (hajh : P.hue aj = a + a)
    (hath : P.hue at' = a + a) (pow1 : ∀ w : C.V, w ≠ bt → P.pow w = w.2) (powb : ∀ w, w = bt → P.pow w = q)
    (hε : ∀ y y', P.ε y y' ↔ y = a ∨ y = b) (hPt : P.t = q + 4) (hR : Ch.R = q + 4)
    (hmk : ∀ i, Ch.mkd i) (svl : ∀ w : C.V, (w.2 : ℕ) < q → Ch.sv w = w.2)
    (svbj : ∀ w, w = bj → Ch.sv w = q) (svbt : ∀ w, w = bt → Ch.sv w = q + 1) (svaj : ∀ w, w = aj → Ch.sv w = q + 2)
    (svat : ∀ w, w = at' → Ch.sv w = q + 3)
    (en1 : ∀ i, i ≤ q → (Ch.en i).1 = t i ∧ ((Ch.en i).2 : ℕ) = i)
    (enbt : Ch.en (q + 1) = bt) (enaj : Ch.en (q + 2) = aj) (enat : Ch.en (q + 3) = at')
    (en4 : Ch.en (q + 4) = a0) : Ch.Force ∧ ∀ i < Ch.R, Ch.Local i := by
  have lev1 : ∀ w : C.V, w.1 ≠ a → w.1 ≠ b → (w.2 : ℕ) < q := by
    intro w h h'
    have h1 := w.2.2
    have := hle _ h h'; omega
  have levr : ∀ w : C.V, (w.2 : ℕ) ≤ q + 1 := by
    intro w
    by_cases h : w.1 = a
    · have := lev_lt h hma; omega
    · by_cases h' : w.1 = b
      · have := lev_lt h' hmb; omega
      · have := lev1 w h h'; omega
  have hmt : ∀ i j, j ≤ q + 1 → j < C.m (t i) := by
    intro i j hj
    rcases tab i with h | h
    · rw [h, hma]; omega
    · rw [h, hmb]; omega
  have dbl : ∀ y z : Y, y + y = z + z → y = z := by
    intro y z h
    have : (y - z) + (y - z) = 0 := by
      have : (y - z) + (y - z) = (y + y) - (z + z) := by abel
      rw [this, h, sub_self]
    exact sub_eq_zero.1 (ho2 _ this)
  have ea0 : ∀ w : C.V, w.1 = a → (w.2 : ℕ) = 0 → w = a0 := fun w h h' =>
    v_ext (h.trans a01.symm) (h'.trans a02.symm)
  have eaj : ∀ w : C.V, w.1 = a → (w.2 : ℕ) = q → w = aj := fun w h h' =>
    v_ext (h.trans aj1.symm) (h'.trans aj2.symm)
  have ebj : ∀ w : C.V, w.1 = b → (w.2 : ℕ) = q → w = bj := fun w h h' =>
    v_ext (h.trans bj1.symm) (h'.trans bj2.symm)
  have eat : ∀ w : C.V, w.1 = a → (w.2 : ℕ) = q + 1 → w = at' := fun w h h' =>
    v_ext (h.trans at1.symm) (h'.trans at2.symm)
  have ebt : ∀ w : C.V, w.1 = b → (w.2 : ℕ) = q + 1 → w = bt := fun w h h' =>
    v_ext (h.trans bt1.symm) (h'.trans bt2.symm)
  have vne : ∀ v w : C.V, (v.2 : ℕ) ≠ w.2 → v ≠ w := by rintro v w h rfl; exact h rfl
  have vne' : ∀ v w : C.V, v.1 ≠ w.1 → v ≠ w := by rintro v w h rfl; exact h rfl
  have n1 : aj ≠ bj := vne' _ _ (by first | (rw [aj1, bj1]; exact hab) | (rw [at1, bt1]; exact hab) | (rw [aj1, bt1]; exact hab))
  have n2 : at' ≠ bt := vne' _ _ (by first | (rw [aj1, bj1]; exact hab) | (rw [at1, bt1]; exact hab) | (rw [aj1, bt1]; exact hab))
  have n3 : aj ≠ bt := vne' _ _ (by first | (rw [aj1, bj1]; exact hab) | (rw [at1, bt1]; exact hab) | (rw [aj1, bt1]; exact hab))
  have n4 : bj ≠ bt := vne _ _ (by omega)
  have n5 : aj ≠ at' := vne _ _ (by omega)
  have n6 : bj ≠ at' := vne _ _ (by omega)
  have lab2 : ∀ w : C.V, q ≤ (w.2 : ℕ) → w.1 = a ∨ w.1 = b := by
    intro w h
    by_contra h1
    push Not at h1
    have := lev1 w h1.1 h1.2
    omega
  have levq : ∀ w : C.V, (w.2 : ℕ) < q ∨ w = bj ∨ w = bt ∨ w = aj ∨ w = at' := by
    intro w
    by_cases h : (w.2 : ℕ) < q
    · exact Or.inl h
    · right
      have h1 := levr w
      by_cases h2 : (w.2 : ℕ) = q
      · rcases lab2 w (by omega) with h3 | h3
        · exact Or.inr (Or.inr (Or.inl (eaj w h3 h2)))
        · exact Or.inl (ebj w h3 h2)
      · rcases lab2 w (by omega) with h3 | h3
        · exact Or.inr (Or.inr (Or.inr (eat w h3 (by omega))))
        · exact Or.inr (Or.inl (ebt w h3 (by omega)))
  have powa : ∀ w, w = at' → P.pow w = q + 1 := by
    intro w h0
    rw [h0]
    exact (pow1 at' n2).trans at2
  have powaj : ∀ w, w = aj → P.pow w = q := by
    intro w h0
    rw [h0]
    exact (pow1 aj n3).trans aj2
  have powbj : ∀ w, w = bj → P.pow w = q := by
    intro w h0
    rw [h0]
    exact (pow1 bj n4).trans bj2
  have powl : ∀ w : C.V, (w.2 : ℕ) < q → P.pow w = w.2 := fun w h =>
    pow1 w (vne _ _ (by omega))
  have powt : ∀ w, w ≠ at' → P.pow w ≤ q := by
    intro w h
    rcases levq w with h1 | h1 | h1 | h1 | h1
    · rw [powl w h1]; omega
    · rw [h1, (powbj _ rfl)]
    · rw [h1, (powb _ rfl)]
    · rw [h1, (powaj _ rfl)]
    · exact absurd h1 h
  have enq : Ch.en q = bj := ebj _ ((en1 _ le_rfl).1.trans tq) (en1 _ le_rfl).2
  refine ⟨?_, ?_⟩
  · intro σ τ S hc hS hm ho
    have hS : S.card = q + 4 := hS.trans hPt
    have hue := hue_leg hm ho
    -- tags versus levels
    have teq : ∀ i, i < q → (univ.filter fun x : C.V => P.pow x ≤ i) =
        univ.filter fun v : C.V => (v.2 : ℕ) ≤ i := by
      intro i hi
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hx : x = bt
      · rw [hx, (powb _ rfl), bt2]; omega
      · rw [pow1 x hx]
    have hUD : ∀ i, i < q → (UU P.pow σ τ i).card = (DD P.pow σ τ i).card := by
      intro i hi
      have := cut_card P.pow σ τ i
      rw [teq i hi] at this
      omega
    have low : (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q) =
        insert aj (insert bj (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases levq v with h1 | h1 | h1 | h1 | h1
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inr (Or.inl h1)
        · rw [h1, bt2] at h; omega
        · exact Or.inl h1
        · rw [h1, at2] at h; omega
      · rintro (h | h | h)
        · rw [h]; omega
        · rw [h]; omega
        · omega
    have lowt : (univ.filter fun x : C.V => P.pow x ≤ q) =
        insert bt (insert aj (insert bj (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1))) := by
      rw [← low]
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hx : v = bt
      · rw [hx, (powb _ rfl)]; simp
      · rw [pow1 v hx]; simp [hx]
    have nb : bj ∉ (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bj2]; omega
    have na : aj ∉ insert bj (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, aj2]
      rintro (h | h)
      · exact n1 h
      · omega
    have nt : bt ∉ insert aj (insert bj (univ.filter fun v : C.V => (v.2 : ℕ) ≤ q - 1)) := by
      rw [← low]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bt2]; omega
    have hUq : (UU P.pow σ τ q).card = (DD P.pow σ τ q).card + 2 := by
      have := cut_card P.pow σ τ q
      rw [lowt, low, Finset.card_insert_of_notMem nt] at this
      omega
    have hsum : ∀ i, i < q → ∑ x ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i),
        ((σ x).1 + (τ x).1) =
        2 • ∑ v ∈ univ.filter (fun v : C.V => (v.2 : ℕ) ≤ i), v.1 + t (i + 1) - a := by
      intro i hi
      have h1 := hue_sum (C := C) t n qq H i (fun j hj => L j (by omega))
      rw [t0] at h1
      rw [← h1, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := (Finset.mem_filter.1 hx).2
      rw [← hue1 x (by omega)]; exact hue x false
    have hlabel : ∀ i, i < q → ∀ lu ld, UU P.pow σ τ i = {lu} → DD P.pow σ τ i = {ld} →
        (ver σ τ lu).1 - (ver σ τ ld).1 = t (i + 1) - a := by
      intro i hi lu ld h1 h2
      have h3 := cut_eq (fun y : Y => y) P.pow σ τ i
      rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton, teq i hi, hsum i hi] at h3
      rw [h3]; abel
    have hlabq : ∑ l ∈ UU P.pow σ τ q, (ver σ τ l).1 - ∑ l ∈ DD P.pow σ τ q, (ver σ τ l).1
        = b + b := by
      have h1 := cut_eq (fun y : Y => y) P.pow σ τ q
      have e1 : (σ bt).1 + (τ bt).1 = a + b := (hue bt false).trans hbth
      have e2 : (σ aj).1 + (τ aj).1 = a + a := (hue aj false).trans hajh
      have e3 : (σ bj).1 + (τ bj).1 = b + b := (hue bj false).trans hbjh
      rw [lowt, low, Finset.sum_insert nt, Finset.sum_insert na, Finset.sum_insert nb,
        Finset.sum_insert na, Finset.sum_insert nb, hsum (q - 1) (by omega),
        Nat.sub_add_cancel (by omega), tq, e1, e2, e3] at h1
      rw [h1]
      rw [aj1, bj1]
      rw [smul_add, smul_add, two_nsmul a, two_nsmul b]
      abel
    have hU1 : ∀ i < q, 1 ≤ (UU P.pow σ τ i).card := by
      intro i hi
      obtain ⟨l, hl⟩ := cross_leg (i := i) hc P.pow ⟨a0, by omega⟩ ⟨at', by omega⟩
      rcases hl with h | h
      · exact Finset.card_pos.2 ⟨l, h⟩
      · rw [hUD i hi]; exact Finset.card_pos.2 ⟨l, h⟩
    have tagq : ∀ x : C.V, P.pow x = q → x = bj ∨ x = aj ∨ x = bt := by
      intro x h
      rcases levq x with h1 | h1 | h1 | h1 | h1
      · rw [powl x h1] at h; omega
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)
      · rw [h1, (powa _ rfl)] at h; omega
    have himg : (UU P.pow σ τ q).image (fun l => l.1) ⊆ {bj, aj, bt} := by
      intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact tagq _ (up_leg hm ho hl).2.1
    have hinjU : ((UU P.pow σ τ q).image (fun l => l.1)).card = (UU P.pow σ τ q).card :=
      Finset.card_image_of_injOn fun l hl l' hl' h => up_uniq hm ho hl hl' h
    have h3c : ({bj, aj, bt} : Finset C.V).card = 3 :=
      Finset.card_eq_three.2 ⟨bj, aj, bt, n1.symm, n4, n3, rfl⟩
    have hU3 : (UU P.pow σ τ q).card ≤ 3 := by
      rw [← hinjU, ← h3c]; exact Finset.card_le_card himg
    have hsu := sum_up hm ho (q + 1)
    rw [Finset.sum_range_succ] at hsu
    have edge : ∀ {w : C.V} {e : ℕ}, w.1 = a ∨ w.1 = b → e < q + 2 → C.ρ w.1 e w.2 ≠ 0 →
        (w.2 : ℕ) = e := by
      intro w e h h1 h2
      rcases h with h | h
      · exact rho_ex h hma h1 h2
      · exact rho_ex h hmb h1 h2
    -- the top mode is marked
    have hTS : at' ∈ S := by
      by_contra hT
      have h1 : ∃ l, l.1 = at' ∧ (ver σ τ l).1 ≠ a ∧ (ver σ τ l).1 ≠ b := by
        have ha : ∀ s, (ver σ τ (at', s)).1 ≠ a := by
          intro s h
          obtain ⟨h2, h3, -⟩ := ord_leg (ho at' hT) s
          rw [hath, h] at h3
          exact h2 (h.trans (add_left_cancel h3).symm)
        by_cases hb : (ver σ τ (at', false)).1 = b
        · refine ⟨(at', true), rfl, ha _, fun h => ?_⟩
          exact (ord_leg (ho at' hT) false).1 (hb.trans h.symm)
        · exact ⟨(at', false), rfl, ha _, hb⟩
      obtain ⟨l, h1, h2, h3⟩ := h1
      have h4 := lev1 _ h2 h3
      have h5 : l ∈ DD P.pow σ τ q := mem_DD.2 ⟨h4.le, by rw [h1, (powa _ rfl)]; omega⟩
      have h6 := Finset.card_pos.2 ⟨l, h5⟩
      have h7 : (S.filter fun x => P.pow x < q + 1 ∧
          ∃ l ∈ UU P.pow σ τ (P.pow x), l.1 = x).card ≤ q + 4 := by
        rw [← hS]; exact Finset.card_le_card (Finset.filter_subset _ _)
      have h8 : ∑ i ∈ range q, (UU P.pow σ τ i).card ≤ q + 1 := by omega
      -- a cut with a single ascent and phase `a`
      have key : ∀ i, i < 2 → (UU P.pow σ τ i).card = 1 → False := by
        intro i hi h9
        have h10 := hUD i (by omega)
        rw [h9] at h10
        obtain ⟨lu, hlu⟩ := Finset.card_eq_one.1 h9
        obtain ⟨ld, hld⟩ := Finset.card_eq_one.1 h10.symm
        have mlu : lu ∈ UU P.pow σ τ i := by rw [hlu]; exact Finset.mem_singleton_self _
        have mld : ld ∈ DD P.pow σ τ i := by rw [hld]; exact Finset.mem_singleton_self _
        have h11 := hlabel i (by omega) lu ld hlu hld
        have h12 : t (i + 1) = a := by
          have : i = 0 ∨ i = 1 := by omega
          rcases this with h | h
          · rw [h]; exact t1
          · rw [h]; exact t2
        rw [h12, sub_self] at h11
        have h11 := sub_eq_zero.1 h11
        have h13 : (ver σ τ ld).1 = a ∨ (ver σ τ ld).1 = b := by
          rw [← h11]; exact (hε _ _).1 (up_leg hm ho mlu).2.2.2.1
        obtain ⟨h14, h15⟩ := mem_DD.1 mld
        by_cases hx : ld.1 ∈ S
        · have h16 := powt ld.1 (by rintro h; rw [h] at hx; exact hT hx)
          obtain ⟨s, -, -, h17, h18⟩ := mrk_leg (hm _ hx)
          by_cases hss : ld.2 = s
          · subst hss
            have : ((ver σ τ ld).2 : ℕ) = P.pow ld.1 + 1 := edge h13 (by omega) h17
            omega
          · rw [← bflip' hss] at h18
            have : ((ver σ τ ld).2 : ℕ) = P.pow ld.1 := edge h13 (by omega) h18
            omega
        · have h16 : P.pow ld.1 ≤ q + 1 := by
            by_cases h : ld.1 = at'
            · rw [h, (powa _ rfl)]
            · have := powt _ h; omega
          have : ((ver σ τ ld).2 : ℕ) = P.pow ld.1 :=
            edge h13 (by omega) (ord_leg (ho _ hx) ld.2).2.2
          omega
      rcases one_of_two (f := fun i => (UU P.pow σ τ i).card) hq hU1 h8 with h | h
      · exact key 0 (by norm_num) h
      · exact key 1 (by norm_num) h
    -- its weighted leg closes the cycle
    obtain ⟨s₀, hs1, hs2⟩ : ∃ s₀ : Bool, ver σ τ (at', s₀) = a0 ∧ ver σ τ (at', !s₀) = at' := by
      obtain ⟨s, h1, h2, h3, h4⟩ := mrk_leg (hm _ hTS)
      rw [hath] at h1
      rw [(powa _ rfl)] at h3 h4
      have hz : ∀ y, (∀ i, 0 < i → C.ρ y (q + 2) i = 0) → (ver σ τ (at', s)).1 = y →
          ((ver σ τ (at', s)).2 : ℕ) = 0 := by
        intro y hy h
        by_contra h5
        have h6 := hy _ (Nat.pos_of_ne_zero h5)
        rw [← h] at h6
        exact h3 h6
      rcases (hε _ _).1 h2 with h2 | h2
      · refine ⟨s, ea0 _ h2 (hz a hfa h2), ?_⟩
        rw [h2] at h1
        have h5 := add_left_cancel h1
        exact eat _ h5 (rho_ex h5 hma (by omega) h4)
      · exfalso
        have h5 := hz b hfb h2
        rw [h2] at h1
        have h6 := lev1 (ver σ τ (at', !s)) (by
          intro h
          rw [h] at h1
          exact hab (add_right_cancel h1).symm) (by
          intro h
          rw [h] at h1
          exact hab (dbl _ _ h1).symm)
        have h7 : (at', s) ∈ DD P.pow σ τ q := mem_DD.2 ⟨by omega, by
          show q < P.pow at'
          rw [(powa _ rfl)]; omega⟩
        have h8 : (at', !s) ∈ DD P.pow σ τ q := mem_DD.2 ⟨by omega, by
          show q < P.pow at'
          rw [(powa _ rfl)]; omega⟩
        have h9 : ((at', s) : C.V × Bool) ≠ (at', !s) := by
          intro h
          have : s = !s := congrArg Prod.snd h
          cases s <;> simp at this
        have h10 := Finset.one_lt_card.2 ⟨_, h7, _, h8, h9⟩
        omega
    let ld : C.V × Bool := (at', s₀)
    have mldi : ∀ i, i ≤ q → ld ∈ DD P.pow σ τ i := fun i hi => mem_DD.2 ⟨by
      show ((ver σ τ (at', s₀)).2 : ℕ) ≤ i
      rw [hs1, a02]; omega, by
      show i < P.pow at'
      rw [(powa _ rfl)]; omega⟩
    have hDq1 := Finset.card_pos.2 ⟨ld, mldi q le_rfl⟩
    have hUq3 : (UU P.pow σ τ q).card = 3 := by omega
    have hall : ∀ i < q, (UU P.pow σ τ i).card = 1 := by
      have h7 : (S.filter fun x => P.pow x < q + 1 ∧
          ∃ l ∈ UU P.pow σ τ (P.pow x), l.1 = x).card ≤ q + 3 := by
        have : (S.erase at').card = q + 3 := by rw [Finset.card_erase_of_mem hTS, hS]; rfl
        rw [← this]
        refine Finset.card_le_card fun x hx => ?_
        obtain ⟨h8, h9, -⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_erase.2 ⟨?_, h8⟩
        rintro rfl
        rw [(powa _ rfl)] at h9
        omega
      exact all_one hU1 (by omega)
    -- every other mark rises
    have hrise : ∀ x ∈ S, x ≠ at' → ∃ l ∈ UU P.pow σ τ (P.pow x), l.1 = x := by
      have h7 : (S.filter fun x => P.pow x < q + 1 ∧
          ∃ l ∈ UU P.pow σ τ (P.pow x), l.1 = x) = S.erase at' := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          obtain ⟨h8, h9, -⟩ := Finset.mem_filter.1 hx
          refine Finset.mem_erase.2 ⟨?_, h8⟩
          rintro rfl
          rw [(powa _ rfl)] at h9
          omega
        · rw [← hsu, hUq3, Finset.sum_congr rfl fun i hi => hall i (Finset.mem_range.1 hi),
            Finset.card_erase_of_mem hTS, hS]
          simp
      intro x hx hxt
      have : x ∈ S.erase at' := Finset.mem_erase.2 ⟨hxt, hx⟩
      rw [← h7] at this
      exact (Finset.mem_filter.1 this).2.2
    have hD1 : ∀ i ≤ q, DD P.pow σ τ i = {ld} := by
      intro i hi
      have h1 : (DD P.pow σ τ i).card = 1 := by
        by_cases h : i < q
        · rw [← hUD i h, hall i h]
        · rw [show i = q by omega]; omega
      obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h1
      have := mldi i hi
      rw [hl, Finset.mem_singleton] at this
      rw [hl, this]
    have hL : ∀ l, l ≠ ld → P.pow l.1 ≤ (ver σ τ l).2 := by
      intro l h1
      by_contra h3
      have h4 : P.pow l.1 ≤ q + 1 := by
        by_cases h : l.1 = at'
        · rw [h, (powa _ rfl)]
        · have := powt _ h; omega
      have : l ∈ DD P.pow σ τ (ver σ τ l).2 := mem_DD.2 ⟨le_rfl, by omega⟩
      rw [hD1 _ (by omega), Finset.mem_singleton] at this
      exact h1 this
    have hneT : ∀ x : C.V, x ≠ at' → ∀ s, (x, s) ≠ ld := by
      intro x hx s h
      exact hx (congrArg Prod.fst h)
    -- the three modes at the last cut
    have himg3 : (UU P.pow σ τ q).image (fun l => l.1) = {bj, aj, bt} :=
      Finset.eq_of_subset_of_card_le himg (by rw [hinjU, h3c, hUq3])
    have get : ∀ x ∈ ({bj, aj, bt} : Finset C.V), ∃ s, (x, s) ∈ UU P.pow σ τ q := by
      intro x hx
      rw [← himg3] at hx
      obtain ⟨⟨y, s⟩, hl, h⟩ := Finset.mem_image.1 hx
      have h : y = x := h
      exact ⟨s, by rw [← h]; exact hl⟩
    -- description of a rising leg at the last cut
    have desc : ∀ x s, x ≠ at' → (x, s) ∈ UU P.pow σ τ q → ((ver σ τ (x, s)).2 : ℕ) = q + 1 ∧
        ((ver σ τ (x, s)).1 = a ∨ (ver σ τ (x, s)).1 = b) ∧
        ((ver σ τ (x, !s)).2 : ℕ) = q ∧
        ((ver σ τ (x, !s)).1 = a ∨ (ver σ τ (x, !s)).1 = b) ∧ x ∈ S := by
      intro x s hx hl
      obtain ⟨h1, h2, h3, h4, h5⟩ := up_leg hm ho hl
      have h2 : P.pow x = q := h2
      have h6 : ((ver σ τ (x, !s)).2 : ℕ) ≤ P.pow x := (rho_lev _ h5).1
      have h7 := hL (x, !s) (hneT x hx _)
      have h7 : P.pow x ≤ (ver σ τ (x, !s)).2 := h7
      exact ⟨h3, (hε _ _).1 h4, by omega, lab2 _ (by omega), h1⟩
    obtain ⟨sb, hsb⟩ := get bj (by simp)
    obtain ⟨sa, hsa⟩ := get aj (by simp)
    obtain ⟨sc, hsc⟩ := get bt (by simp)
    obtain ⟨b1, b2, b3, b4, b5⟩ := desc bj sb n6 hsb
    obtain ⟨a1, a2, a3, a4, a5⟩ := desc aj sa n5 hsa
    obtain ⟨c1, c2, c3, c4, c5⟩ := desc bt sc n2.symm hsc
    have ub : (ver σ τ (bj, sb)).1 = b ∧ (ver σ τ (bj, !sb)).1 = b := by
      have h1 := hue bj sb
      rw [hbjh] at h1
      rcases b2 with h2 | h2 <;> rcases b4 with h3 | h3
      · rw [h2, h3] at h1; exact absurd (dbl _ _ h1) hab
      · rw [h2, h3] at h1; exact absurd (add_right_cancel h1) hab
      · rw [h2, h3] at h1; exact absurd (add_left_cancel h1) hab
      · exact ⟨h2, h3⟩
    have ua : (ver σ τ (aj, sa)).1 = a ∧ (ver σ τ (aj, !sa)).1 = a := by
      have h1 := hue aj sa
      rw [hajh] at h1
      rcases a2 with h2 | h2 <;> rcases a4 with h3 | h3
      · exact ⟨h2, h3⟩
      · rw [h2, h3] at h1; exact absurd (add_left_cancel h1).symm hab
      · rw [h2, h3] at h1; exact absurd (add_right_cancel h1).symm hab
      · rw [h2, h3] at h1; exact absurd (dbl _ _ h1).symm hab
    have uc : (ver σ τ (bt, sc)).1 = b ∧ (ver σ τ (bt, !sc)).1 = a := by
      have m1 : ((bj, sb) : C.V × Bool) ≠ (aj, sa) := fun h => n1.symm (congrArg Prod.fst h)
      have m2 : ((bj, sb) : C.V × Bool) ≠ (bt, sc) := fun h => n4 (congrArg Prod.fst h)
      have m3 : ((aj, sa) : C.V × Bool) ≠ (bt, sc) := fun h => n3 (congrArg Prod.fst h)
      have e : ({(bj, sb), (aj, sa), (bt, sc)} : Finset (C.V × Bool)) = UU P.pow σ τ q := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with h | h | h
          · rw [h]; exact hsb
          · rw [h]; exact hsa
          · rw [h]; exact hsc
        · rw [hUq3, Finset.card_eq_three.2 ⟨_, _, _, m1, m2, m3, rfl⟩]
      have h1 := hlabq
      have h2 : (ver σ τ ld).1 = a := by
        show (ver σ τ (at', s₀)).1 = a
        rw [hs1, a01]
      rw [← e, hD1 q le_rfl, Finset.sum_singleton, h2, Finset.sum_insert (by simp [m1, m2]),
        Finset.sum_pair m3, ub.1, ua.1, sub_eq_iff_eq_add] at h1
      have h3 : (ver σ τ (bt, sc)).1 = b := by
        have h4 : (b + a) + (ver σ τ (bt, sc)).1 = (b + a) + b := by
          rw [add_assoc, h1]; abel
        exact add_left_cancel h4
      refine ⟨h3, ?_⟩
      have h4 := hue bt sc
      rw [hbth, h3, add_comm] at h4
      exact add_right_cancel h4
    refine orient_legs Ch (fun x => ?_) (i₀ := q + 3) (by rw [hR]; omega) s₀ ?_
    · rcases levq x with hxl | h | h | h | h
      · have hxt : x ≠ at' := vne _ _ (by omega)
        have hge : ∀ s, (x.2 : ℕ) ≤ (ver σ τ (x, s)).2 := by
          intro s
          have h1 : P.pow x ≤ (ver σ τ (x, s)).2 := hL (x, s) (hneT x hxt s)
          rwa [powl x hxl] at h1
        by_cases hx : x ∈ S
        · obtain ⟨lu, mlu, e⟩ := hrise x hx hxt
          rw [powl x hxl] at mlu
          obtain ⟨u1, u2, u3, -, u5⟩ := up_leg hm ho mlu
          have h3 := hlabel x.2 hxl lu ld (by
            obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (hall x.2 hxl)
            rw [hl, Finset.mem_singleton] at mlu
            rw [hl, mlu]) (hD1 _ hxl.le)
          have h2 : (ver σ τ ld).1 = a := by
            show (ver σ τ (at', s₀)).1 = a
            rw [hs1, a01]
          rw [h2] at h3
          have h3 := sub_left_injective h3
          subst e
          refine ⟨lu.2, ?_, Or.inr ⟨?_, fun _ => hmk _, fun _ => hx⟩⟩
          · have h4 : ((ver σ τ (lu.1, !lu.2)).2 : ℕ) ≤ P.pow lu.1 := (rho_lev _ u5).1
            have h5 := hge (!lu.2)
            rw [powl _ hxl] at h4
            show Ch.sv _ = Ch.sv _
            rw [svl _ hxl, svl _ (by omega)]
            omega
          · show ver σ τ lu = Ch.en (Ch.sv lu.1 + 1)
            rw [svl _ hxl]
            have h7 := en1 (lu.1.2 + 1) (by omega)
            exact v_ext (h3.trans h7.1.symm) (u3.trans h7.2.symm)
        · have h2 : ∀ s, ((ver σ τ (x, s)).2 : ℕ) = x.2 := by
            intro s
            have h3 := (rho_lev _ (ord_leg (ho x hx) s).2.2).1
            rw [powl x hxl] at h3
            have := hge s
            omega
          have h3 : ∀ s, Ch.sv (ver σ τ (x, s)) = Ch.sv x := by
            intro s
            rw [svl x hxl, svl _ (by rw [h2]; exact hxl), h2]
          exact ⟨true, h3 _, Or.inl ⟨h3 _, hx⟩⟩
      · have h := h.symm
        subst h
        have e1 : ver σ τ (bj, !sb) = bj := ebj _ ub.2 b3
        have e2 : ver σ τ (bj, sb) = bt := ebt _ ub.1 b1
        refine ⟨sb, by rw [e1], Or.inr ⟨?_, fun _ => hmk _, fun _ => b5⟩⟩
        show _ = Ch.en (Ch.sv bj + 1)
        rw [e2, (svbj _ rfl), enbt]
      · have h := h.symm
        subst h
        have e1 : ver σ τ (bt, sc) = bt := ebt _ uc.1 c1
        have e2 : ver σ τ (bt, !sc) = aj := eaj _ uc.2 c3
        refine ⟨!sc, by rw [Bool.not_not, e1], Or.inr ⟨?_, fun _ => hmk _, fun _ => c5⟩⟩
        show _ = Ch.en (Ch.sv bt + 1)
        rw [e2, (svbt _ rfl)]; exact enaj.symm
      · have h := h.symm
        subst h
        have e1 : ver σ τ (aj, !sa) = aj := eaj _ ua.2 a3
        have e2 : ver σ τ (aj, sa) = at' := eat _ ua.1 a1
        refine ⟨sa, by rw [e1], Or.inr ⟨?_, fun _ => hmk _, fun _ => a5⟩⟩
        show _ = Ch.en (Ch.sv aj + 1)
        rw [e2, (svaj _ rfl)]; exact enat.symm
      · have h := h.symm
        subst h
        refine ⟨s₀, by rw [hs2], Or.inr ⟨?_, fun _ => hmk _, fun _ => hTS⟩⟩
        show _ = Ch.en (Ch.sv at' + 1)
        rw [hs1, (svat _ rfl)]; exact en4.symm
    · intro x hx
      have hx : Ch.sv x = q + 3 := hx
      have : x = at' := by
        rcases levq x with h | h | h | h | h
        · rw [svl x h] at hx; clear * - hx h; omega
        · rw [h, (svbj _ rfl)] at hx; clear * - hx h; omega
        · rw [h, (svbt _ rfl)] at hx; clear * - hx h; omega
        · rw [h, (svaj _ rfl)] at hx; clear * - hx; omega
        · exact h
      rw [this, hs2]
      exact (svat _ rfl)
  · intro i hi
    have hi' := hi
    rw [hR] at hi
    have hbb : ∀ e i, e < q + 2 → C.ρ b e i = if i = e then 1 else 0 := fun e i h =>
      C.ρ_lt b e i (by omega)
    have haa : ∀ e i, e < q + 2 → C.ρ a e i = if i = e then 1 else 0 := fun e i h =>
      C.ρ_lt a e i (by omega)
    by_cases h : i < q
    · have LL := L i h
      have hpos := LL.pos
      have hsvi : ∀ w : C.V, Ch.sv w = i ↔ (w.2 : ℕ) = i := by
        intro w
        rcases levq w with h1 | h1 | h1 | h1 | h1
        · rw [svl w h1]
        · rw [h1, (svbj _ rfl), bj2]
        · rw [h1, (svbt _ rfl), bt2]
        · rw [h1, (svaj _ rfl), aj2]; omega
        · rw [h1, (svat _ rfl), at2]; omega
      refine local_level Ch (s := t i) (e := t (i + 1)) hi' LL hsvi (en1 i (by omega)).1
        ?_ (fun w hw => (powl w (by omega)).trans hw) (hmk _) ?_
      · intro w hw; rw [hue1 w (by omega), hw]
      · intro w hw hw1
        have h7 := en1 (i + 1) (by omega)
        refine mrk_exit (w := Ch.en (i + 1)) ?_ (powl w (by omega)) ?_ ?_ ?_ ?_
        · rw [h7.1, hue1 w (by omega), hw, hw1, LL.hue _ (by omega), Nat.sub_add_cancel hpos, LL.qn]
        · rw [h7.1]; exact (hε _ _).2 (tab _)
        · rw [h7.1]; exact hmt _ _ (by omega)
        · rw [h7.2]; omega
        · refine rho_at h7.1 h7.2 ?_
          rw [hw, C.ρ_lt _ _ _ (hmt _ _ (by omega)), if_pos rfl]; exact one_ne_zero
    · have svinv : ∀ w : C.V, q ≤ Ch.sv w → w = Ch.en (Ch.sv w) := by
        intro w hw
        rcases levq w with h1 | h1 | h1 | h1 | h1
        · rw [svl w h1] at hw; omega
        · rw [h1, (svbj _ rfl), enq]
        · rw [h1, (svbt _ rfl), enbt]
        · rw [h1, (svaj _ rfl)]; exact enaj.symm
        · rw [h1, (svat _ rfl)]; exact enat.symm
      have hst : ∀ w : C.V, Ch.sv w = i ↔ w = Ch.en i := by
        intro w
        refine ⟨fun h2 => ?_, fun h2 => ?_⟩
        · have h2 : Ch.sv w = i := h2
          have := svinv w (by omega)
          rwa [h2] at this
        · rw [h2]; exact Ch.sv_en i hi'
      have h1 : i = q ∨ i = q + 1 ∨ i = q + 2 ∨ i = q + 3 := by omega
      refine local_one Ch hst rfl (fun _ => ?_) (fun h2 => absurd (hmk _) h2)
      rcases h1 with h1 | h1 | h1 | h1
      · rw [h1, enq, enbt]
        refine mrk_exit (by rw [bj1, bt1, hbjh]) ((powbj _ rfl).trans bj2.symm)
          ((hε _ _).2 (Or.inr bt1)) (by rw [bt1, hmb]; omega) (by omega) (rho_at bt1 bt2 ?_)
        rw [bj2, hbb _ _ (by omega), if_pos rfl]; exact one_ne_zero
      · rw [h1, show q + 1 + 1 = q + 2 from rfl, enbt, enaj]
        unfold Plan.mrk
        have b1 : C.ρ bt.1 (q + 1) bt.2 ≠ 0 := rho_at bt1 bt2 (by
          rw [hbb _ _ (by omega), if_pos rfl]; exact one_ne_zero)
        have b2 : C.ρ aj.1 q aj.2 ≠ 0 := rho_at aj1 aj2 (by
          rw [haa _ _ (by omega), if_pos rfl]; exact one_ne_zero)
        have b3 : C.ρ bt.1 q bt.2 = 0 := by
          by_contra h3
          have := rho_ex bt1 hmb (by omega) h3
          omega
        rw [if_pos (by rw [bt1, aj1, hbth, add_comm]), (powb _ rfl), if_pos ((hε _ _).2 (Or.inr bt1)),
          if_pos ((hε _ _).2 (Or.inl aj1)), b3, zero_mul, add_zero]
        exact mul_ne_zero b1 b2
      · rw [h1, show q + 2 + 1 = q + 3 from rfl, enaj, enat]
        refine mrk_exit (by rw [aj1, at1, hajh]) ((powaj _ rfl).trans aj2.symm)
          ((hε _ _).2 (Or.inl at1)) (by rw [at1, hma]; omega) (by omega) (rho_at at1 at2 ?_)
        rw [aj2, haa _ _ (by omega), if_pos rfl]; exact one_ne_zero
      · rw [h1, show q + 3 + 1 = q + 4 from rfl, enat, en4]
        refine mrk_exit (by rw [at1, a01, hath]) ((powa _ rfl).trans at2.symm)
          ((hε _ _).2 (Or.inl a01)) (by rw [a01, hma]; omega) (by omega) (rho_at a01 a02 ?_)
        have := C.ρ_bot a (by omega)
        rwa [hma, show q + 2 = (at'.2 : ℕ) + 1 by omega] at this

set_option maxHeartbeats 8000000 in
/-- the construction from level paths on the levels below `q`; `q + 2` is the height of `a`, `b` -/
theorem z_core (ho2 : Odd2 Y) (C : Cfg k Y) {a b : Y} {q : ℕ} (hab : a ≠ b)
    (hma : C.m a = q + 2) (hmb : C.m b = q + 2) (hq : 2 ≤ q)
    (hle : ∀ y, y ≠ a → y ≠ b → C.m y ≤ q)
    (hfa : ∀ i, 0 < i → C.ρ a (q + 2) i = 0) (hfb : ∀ i, 0 < i → C.ρ b (q + 2) i = 0)
    (t : ℕ → Y) (n : ℕ → ℕ) (qq : ℕ → ℕ → Y) (H : ℕ → Y → Y)
    (L : ∀ j < q, LevPath (C.D j) (t j) (t (j + 1)) (n j) (qq j) (H j))
    (t0 : t 0 = a) (t1 : t 1 = a) (t2 : t 2 = a) (tq : t q = b) (tab : ∀ j, t j = a ∨ t j = b) :
    ∃ (P : Plan C) (Ch : Chain P), Ch.Force ∧ ∀ i < Ch.R, Ch.Local i := by
  have lev1 : ∀ w : C.V, w.1 ≠ a → w.1 ≠ b → (w.2 : ℕ) < q := by
    intro w h h'
    have h1 := w.2.2
    have := hle _ h h'; omega
  have levr : ∀ w : C.V, (w.2 : ℕ) ≤ q + 1 := by
    intro w
    by_cases h : w.1 = a
    · have := lev_lt h hma; omega
    · by_cases h' : w.1 = b
      · have := lev_lt h' hmb; omega
      · have := lev1 w h h'; omega
  have hmt : ∀ i j, j ≤ q + 1 → j < C.m (t i) := by
    intro i j hj
    rcases tab i with h | h
    · rw [h, hma]; omega
    · rw [h, hmb]; omega
  have dbl : ∀ y z : Y, y + y = z + z → y = z := by
    intro y z h
    have : (y - z) + (y - z) = 0 := by
      have : (y - z) + (y - z) = (y + y) - (z + z) := by abel
      rw [this, h, sub_self]
    exact sub_eq_zero.1 (ho2 _ this)
  let a0 : C.V := ⟨a, ⟨0, by omega⟩⟩
  let aj : C.V := ⟨a, ⟨q, by omega⟩⟩
  let bj : C.V := ⟨b, ⟨q, by omega⟩⟩
  let at' : C.V := ⟨a, ⟨q + 1, by omega⟩⟩
  let bt : C.V := ⟨b, ⟨q + 1, by omega⟩⟩
  have a02 : (a0.2 : ℕ) = 0 := rfl
  have aj2 : (aj.2 : ℕ) = q := rfl
  have bj2 : (bj.2 : ℕ) = q := rfl
  have at2 : (at'.2 : ℕ) = q + 1 := rfl
  have bt2 : (bt.2 : ℕ) = q + 1 := rfl
  have vne : ∀ v w : C.V, (v.2 : ℕ) ≠ w.2 → v ≠ w := by rintro v w h rfl; exact h rfl
  have vne' : ∀ v w : C.V, v.1 ≠ w.1 → v ≠ w := by rintro v w h rfl; exact h rfl
  have n1 : aj ≠ bj := vne' _ _ hab
  have n2 : at' ≠ bt := vne' _ _ hab
  have n3 : aj ≠ bt := vne' _ _ hab
  have n4 : bj ≠ bt := vne _ _ (by omega)
  have n5 : aj ≠ at' := vne _ _ (by omega)
  have n6 : bj ≠ at' := vne _ _ (by omega)
  have lab2 : ∀ w : C.V, q ≤ (w.2 : ℕ) → w.1 = a ∨ w.1 = b := by
    intro w h
    by_contra h1
    push Not at h1
    have := lev1 w h1.1 h1.2
    omega
  have levq : ∀ w : C.V, (w.2 : ℕ) < q ∨ w = bj ∨ w = bt ∨ w = aj ∨ w = at' := by
    intro w
    by_cases h : (w.2 : ℕ) < q
    · exact Or.inl h
    · right
      have h1 := levr w
      by_cases h2 : (w.2 : ℕ) = q
      · rcases lab2 w (by omega) with h3 | h3
        · exact Or.inr (Or.inr (Or.inl (v_ext h3 h2)))
        · exact Or.inl (v_ext h3 h2)
      · rcases lab2 w (by omega) with h3 | h3
        · exact Or.inr (Or.inr (Or.inr (v_ext h3 (by rw [at2]; omega))))
        · exact Or.inr (Or.inl (v_ext h3 (by rw [bt2]; omega)))
  obtain ⟨pw, pw1, pwb⟩ : ∃ pw : C.V → ℕ, (∀ w, w ≠ bt → pw w = w.2) ∧ pw bt = q :=
    ⟨fun w => if w = bt then q else w.2, fun w h => if_neg h, if_pos rfl⟩
  obtain ⟨hu, hu1, hu2, hu3, hu4, hu5⟩ : ∃ hu : C.V → Y,
      (∀ w : C.V, (w.2 : ℕ) < q → hu w = H w.2 w.1) ∧ hu bj = b + b ∧ hu bt = a + b ∧
      hu aj = a + a ∧ hu at' = a + a := by
    refine ⟨fun w => if (w.2 : ℕ) < q then H w.2 w.1 else if w = bj then b + b else
        if w = bt then a + b else a + a, fun w h => if_pos h, ?_, ?_, ?_, ?_⟩
    · beta_reduce
      rw [if_neg (by omega), if_pos rfl]
    · beta_reduce
      rw [if_neg (by omega), if_neg n4.symm, if_pos rfl]
    · beta_reduce
      rw [if_neg (by omega), if_neg n1, if_neg n3]
    · beta_reduce
      rw [if_neg (by omega), if_neg n6.symm, if_neg n2]
  let P : Plan C := { hue := hu, pow := pw, ε := fun y _ => y = a ∨ y = b, t := q + 4 }
  have hue1 : ∀ w : C.V, (w.2 : ℕ) < q → P.hue w = H w.2 w.1 := hu1
  have hbjh : P.hue bj = b + b := hu2
  have hbth : P.hue bt = a + b := hu3
  have hajh : P.hue aj = a + a := hu4
  have hath : P.hue at' = a + a := hu5
  have pow1 : ∀ w : C.V, w ≠ bt → P.pow w = w.2 := pw1
  obtain ⟨sv, svl, svbj, svbt, svaj, svat⟩ : ∃ sv : C.V → ℕ,
      (∀ w : C.V, (w.2 : ℕ) < q → sv w = w.2) ∧ (∀ w, w = bj → sv w = q) ∧ (∀ w, w = bt → sv w = q + 1) ∧
      (∀ w, w = aj → sv w = q + 2) ∧ (∀ w, w = at' → sv w = q + 3) := by
    refine ⟨fun w => if (w.2 : ℕ) < q then w.2 else if w = bj then q else
      if w = bt then q + 1 else if w = aj then q + 2 else q + 3, fun w h => if_pos h, ?_, ?_, ?_, ?_⟩
    · intro w h0
      rw [h0]
      beta_reduce
      rw [if_neg (by omega), if_pos rfl]
    · intro w h0
      rw [h0]
      beta_reduce
      rw [if_neg (by omega), if_neg n4.symm, if_pos rfl]
    · intro w h0
      rw [h0]
      beta_reduce
      rw [if_neg (by omega), if_neg n1, if_neg n3, if_pos rfl]
    · intro w h0
      rw [h0]
      beta_reduce
      rw [if_neg (by omega), if_neg n6.symm, if_neg n2, if_neg n5.symm]
  obtain ⟨en, enl, enbt, enaj, enat, en4⟩ : ∃ en : ℕ → C.V,
      (∀ i ≤ q, en i = vx a0 (t i) i) ∧ en (q + 1) = bt ∧ en (q + 2) = aj ∧ en (q + 3) = at' ∧
      en (q + 4) = a0 := by
    refine ⟨fun i => if i ≤ q then vx a0 (t i) i else if i = q + 1 then bt else
      if i = q + 2 then aj else if i = q + 3 then at' else a0, fun i h => if_pos h, ?_, ?_, ?_, ?_⟩
    · beta_reduce
      rw [if_neg (by omega), if_pos rfl]
    · beta_reduce
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    · beta_reduce
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    · beta_reduce
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have en1 : ∀ i, i ≤ q → (en i).1 = t i ∧ ((en i).2 : ℕ) = i := by
    intro i h
    rw [enl i h]
    exact ⟨vx_fst _ (hmt i i (by omega)), vx_snd _ (hmt i i (by omega))⟩
  have enq : en q = bj := v_ext ((en1 _ le_rfl).1.trans tq) (en1 _ le_rfl).2
  have en0 : en 0 = a0 := v_ext ((en1 0 (by omega)).1.trans t0) (en1 0 (by omega)).2
  have svlt : ∀ w, sv w < q + 4 := fun w => by
    rcases levq w with h | h | h | h | h
    · rw [svl w h]; omega
    · rw [h, svbj _ rfl]; omega
    · rw [h, svbt _ rfl]; omega
    · rw [h, svaj _ rfl]; omega
    · rw [h, svat _ rfl]; omega
  have sven : ∀ i, i < q + 4 → sv (en i) = i := fun i hi => by
    by_cases h : i < q
    · have := (en1 i h.le).2
      rw [svl _ (by omega), this]
    · have h1 : i = q ∨ i = q + 1 ∨ i = q + 2 ∨ i = q + 3 := by omega
      rcases h1 with h1 | h1 | h1 | h1
      · rw [h1, enq, svbj _ rfl]
      · rw [h1, enbt, svbt _ rfl]
      · rw [h1, enaj, svaj _ rfl]
      · rw [h1, enat, svat _ rfl]
  have hcount : ((range (q + 4)).filter fun _ => True).card = q + 4 := by
    rw [Finset.filter_true_of_mem fun _ _ => trivial, Finset.card_range]
  let Ch : Chain P :=
    { R := q + 4, two_le := by omega, sv := sv, en := en, mkd := fun _ => True
      sv_lt := svlt, sv_en := sven, en_R := en4.trans en0.symm
      t_eq := by convert hcount }
  obtain ⟨h1, h2⟩ := z_aux ho2 C hab hma hmb hq hle hfa hfb t n qq H L t0 t1 t2 tq tab P Ch
    (a0 := a0) (aj := aj) (bj := bj) (at' := at') (bt := bt) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hue1 hbjh hbth hajh hath pow1 (fun w h => (congrArg P.pow h).trans pwb) (fun _ _ => Iff.rfl) rfl rfl (fun _ => trivial)
    svl svbj svbt svaj svat en1 enbt enaj enat en4
  exact ⟨P, Ch, h1, h2⟩

variable {C : Cfg k Y} {a b : Y} {m₀ h r : ℕ}

/-- CASE-Z: section 4.8 (`z^(r+2)`), both fibres full: `χ^r` is constant on them -/
theorem caseZ [CharP k 2] (ho : Odd2 Y) (hT : Tall C a b m₀ r r) (hl : Levels C)
    (hro : Odd r) (hd : Odd (r - m₀)) (hd3 : 3 ≤ r - m₀)
    (hfa : ∀ i, 0 < i → C.ρ a r i = 0) (hfb : ∀ i, 0 < i → C.ρ b r i = 0) :
    ∃ P : Plan C, P.HamNZ := by
  have h1 := hT.one
  have hab := hT.ab
  have hm2 : 2 ≤ m₀ := by
    obtain ⟨u, hu⟩ := hro
    obtain ⟨w, hw⟩ := hd
    omega
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  let t : ℕ → Y := fun j => if m₀ ≤ j ∧ Odd (j - m₀) then b else a
  have ta : ∀ j, ¬ (m₀ ≤ j ∧ Odd (j - m₀)) → t j = a := fun j h => if_neg h
  have tb : ∀ j, (m₀ ≤ j ∧ Odd (j - m₀)) → t j = b := fun j h => if_pos h
  have ex : ∀ j, ∃ (n : ℕ) (p : ℕ → Y) (H : Y → Y), j < q →
      LevPath (C.D j) (t j) (t (j + 1)) n p H := by
    intro j
    by_cases hj : j < q
    swap
    · exact ⟨0, fun _ => a, fun _ => a, fun h => absurd h hj⟩
    by_cases hm : j < m₀
    · have e1 : t j = a := ta j (fun h => by omega)
      have e2 : t (j + 1) = a := ta _ (fun h => by
        obtain ⟨u, hu⟩ := h.2
        omega)
      have haD : a ∈ C.D j := Finset.mem_filter.2 ⟨mem_univ _, by rw [hT.ma]; omega⟩
      obtain ⟨p, H, hL, -⟩ := levPath_large' (hT.three hm) (hl j (hT.three hm)) haD a
      refine ⟨(C.D j).card, p, H, fun _ => ?_⟩
      rw [e1, e2]
      exact hL
    · have hD : ∀ y, y ∈ C.D j ↔ y = a ∨ y = b := by
        intro y
        constructor
        · intro hy
          have h4 : j < C.m y := (Finset.mem_filter.1 hy).2
          by_contra h5
          push Not at h5
          have := hT.le y h5.1 h5.2
          omega
        · rintro (rfl | rfl)
          · exact Finset.mem_filter.2 ⟨mem_univ _, by rw [hT.ma]; omega⟩
          · exact Finset.mem_filter.2 ⟨mem_univ _, by rw [hT.mb]; omega⟩
      rcases Nat.even_or_odd (j - m₀) with hp | hp
      · have e1 : t j = a := ta j (fun h => (Nat.not_odd_iff_even.2 hp) h.2)
        have e2 : t (j + 1) = b := tb _ ⟨by omega, by
          rw [show j + 1 - m₀ = (j - m₀) + 1 by omega]; exact hp.add_one⟩
        obtain ⟨p, H, hL, -⟩ := levPath_two (D := C.D j) hab hD
        refine ⟨2, p, H, fun _ => ?_⟩
        rw [e1, e2]
        exact hL
      · have e1 : t j = b := tb j ⟨by omega, hp⟩
        have e2 : t (j + 1) = a := ta _ (fun h => by
          rw [show j + 1 - m₀ = (j - m₀) + 1 by omega] at h
          exact (Nat.not_odd_iff_even.2 hp.add_one) h.2)
        obtain ⟨p, H, hL, -⟩ := levPath_two (D := C.D j) hab.symm
          (fun y => by rw [hD]; exact or_comm)
        refine ⟨2, p, H, fun _ => ?_⟩
        rw [e1, e2]
        exact hL
  choose n p H hH using ex
  obtain ⟨P, Ch, hF, hL⟩ := z_core ho C hab hT.ma hT.mb (by omega)
    (fun y h4 h5 => by have := hT.le y h4 h5; omega) hfa hfb t n p H hH
    (ta 0 (fun h => by omega))
    (ta 1 (fun h => by omega))
    (ta 2 (fun h => by obtain ⟨u, hu⟩ := h.2; omega))
    (tb q (by
      refine ⟨by omega, ?_⟩
      obtain ⟨u, hu⟩ := hd
      exact ⟨u - 1, by omega⟩))
    (fun j => by
      by_cases h : m₀ ≤ j ∧ Odd (j - m₀)
      · exact Or.inr (tb j h)
      · exact Or.inl (ta j h))
  exact ⟨P, cert P Ch hF hL⟩
end Z
end K363
end

section
/-! ENG part A: invariance of `Sall` under a change of basis (characteristic 2). -/

namespace K363
open Finset
open scoped Classical

section
variable {M V A R : Type*} [Fintype M] [Fintype V] [Fintype A] [CommRing R] [CharP R 2]

/-- the permanent (= determinant) of `B` over bijections `V ≃ A` -/
noncomputable def Dsum (B : V → A → R) : R := ∑ σ : V ≃ A, ∏ v, B v (σ v)

omit [Fintype V] in
theorem dsum_comp_eq_zero (B : V → A → R) (f : M → V) (hf : ¬ Function.Injective f) :
    ∑ σ : M ≃ A, ∏ x, B (f x) (σ x) = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨p, q, hpq, hne⟩ := hf
  refine Finset.sum_involution (fun σ _ => (Equiv.swap p q).trans σ) ?_ ?_ ?_ ?_
  · intro σ _
    have : ∏ x, B (f x) (((Equiv.swap p q).trans σ) x) = ∏ x, B (f x) (σ x) := by
      rw [← Equiv.prod_comp (Equiv.swap p q)]
      refine Finset.prod_congr rfl fun x _ => ?_
      have h1 : f (Equiv.swap p q x) = f x := by
        rcases eq_or_ne x p with rfl | h
        · simp [hpq]
        rcases eq_or_ne x q with rfl | h'
        · simp [hpq]
        · rw [Equiv.swap_apply_of_ne_of_ne h h']
      simp [h1]
    rw [this, CharTwo.add_self_eq_zero]
  · intro σ _ _ h
    have := congrArg (fun e : M ≃ A => e p) h
    simp only [Equiv.trans_apply, Equiv.swap_apply_left] at this
    exact hne (σ.injective this).symm
  · intro σ _; exact Finset.mem_univ _
  · intro σ _
    ext x; simp

theorem dsum_comp_equiv (B : V → A → R) (f : M ≃ V) :
    ∑ σ : M ≃ A, ∏ x, B (f x) (σ x) = Dsum B := by
  unfold Dsum
  refine Fintype.sum_equiv (Equiv.equivCongr f (Equiv.refl A)) _ _ fun σ => ?_
  rw [← Equiv.prod_comp f]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [Equiv.equivCongr]

theorem sum_fun_eq (B : V → A → R) (hc : Fintype.card M = Fintype.card V) (G : (M → V) → R) :
    ∑ f : M → V, G f * ∑ σ : M ≃ A, ∏ x, B (f x) (σ x) = ∑ f : M ≃ V, G f * Dsum B := by
  have h1 : ∑ f : M → V, G f * ∑ σ : M ≃ A, ∏ x, B (f x) (σ x)
      = ∑ f ∈ univ.filter (fun f : M → V => Function.Bijective f),
          G f * ∑ σ : M ≃ A, ∏ x, B (f x) (σ x) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    rw [dsum_comp_eq_zero B f, mul_zero]
    intro hi
    exact hf (by simpa using (Fintype.bijective_iff_injective_and_card f).2 ⟨hi, hc⟩)
  rw [h1]
  symm
  refine Finset.sum_bij (fun (f : M ≃ V) _ => (f : M → V)) ?_ ?_ ?_ ?_
  · intro f _; simpa using f.bijective
  · intro f _ g _ h; exact DFunLike.coe_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (by simpa using hf), Finset.mem_univ _, rfl⟩
  · intro f _; rw [dsum_comp_equiv]

/-- change of basis -/
theorem Sall_basis (B : V → A → R) (N : M → V → V → R) (hc : Fintype.card M = Fintype.card V) :
    Sall (fun x a b => ∑ v, ∑ w, B v a * N x v w * B w b) = Dsum B ^ 2 * Sall N := by
  have key : ∀ σ τ : M ≃ A, ∏ x, ∑ v, ∑ w, B v (σ x) * N x v w * B w (τ x)
      = ∑ f : M → V, ∑ g : M → V, (∏ x, N x (f x) (g x)) * (∏ x, B (f x) (σ x))
          * (∏ x, B (g x) (τ x)) := by
    intro σ τ
    rw [Finset.prod_univ_sum]
    rw [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by ring
  unfold Sall
  simp only [key]
  have e1 : ∑ σ : M ≃ A, ∑ τ : M ≃ A, ∑ f : M → V, ∑ g : M → V,
        (∏ x, N x (f x) (g x)) * (∏ x, B (f x) (σ x)) * (∏ x, B (g x) (τ x))
      = ∑ f : M → V, (∑ g : M → V, (∏ x, N x (f x) (g x)) * ∑ τ : M ≃ A, ∏ x, B (g x) (τ x))
          * ∑ σ : M ≃ A, ∏ x, B (f x) (σ x) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ σ : M ≃ A, ∑ f : M → V, ∑ τ : M ≃ A, ∑ g : M → V,
        (∏ x, N x (f x) (g x)) * (∏ x, B (f x) (σ x)) * (∏ x, B (g x) (τ x)) :=
          Finset.sum_congr rfl fun σ _ => Finset.sum_comm
      _ = ∑ f : M → V, ∑ σ : M ≃ A, ∑ τ : M ≃ A, ∑ g : M → V,
        (∏ x, N x (f x) (g x)) * (∏ x, B (f x) (σ x)) * (∏ x, B (g x) (τ x)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun τ _ => by ring
  rw [e1, sum_fun_eq B hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_fun_eq B hc, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by ring

/-- a vanishing `Dsum` gives a dependency between the rows -/
theorem dsum_zero {k : Type*} [Field k] [CharP k 2] (B : V → A → k) (e : V ≃ A) (h : Dsum B = 0) :
    ∃ c : V → k, c ≠ 0 ∧ ∀ a, ∑ v, B v a * c v = 0 := by
  let N : Matrix V V k := fun v w => B v (e w)
  have h1 : Dsum B = N.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply', Dsum]
    refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) e.symm) _ _ fun σ => ?_
    have hs : ∀ s : ℤˣ, ((s : ℤ) : k) = 1 := by
      intro s
      rcases Int.units_eq_one_or s with h | h
      · simp [h]
      · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        exact CharTwo.neg_eq 1
    rw [hs, one_mul]
    refine Finset.prod_congr rfl fun v _ => ?_
    change B v (σ v) = B v (e (e.symm (σ v)))
    rw [Equiv.apply_symm_apply]
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 (h1.symm.trans h)
  refine ⟨c, hc, fun a => ?_⟩
  have h2 := congrFun hc0 (e.symm a)
  simp only [Matrix.vecMul, dotProduct, N, Equiv.apply_symm_apply, Pi.zero_apply] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _
end
end K363
end

section
/-! ENG part B: cancellation of the disconnected pairs, orientation, colours. -/

namespace K363
open Finset
open scoped Classical

section
variable {M V : Type*} [Fintype M] [Fintype V]

def Cl (σ τ : M ≃ V) (U : Set V) : Prop := ∀ x, σ x ∈ U → τ x ∈ U

theorem Cl.iff {σ τ : M ≃ V} {U : Set V} (h : Cl σ τ U) (x : M) : σ x ∈ U ↔ τ x ∈ U := by
  have hs : univ.filter (fun x => σ x ∈ U) ⊆ univ.filter (fun x => τ x ∈ U) := by
    intro x hx; simp at hx ⊢; exact h x hx
  have c : ∀ ρ : M ≃ V, (univ.filter (fun x => ρ x ∈ U)).card
      = (univ.filter (fun v => v ∈ U)).card := by
    intro ρ
    refine Finset.card_bij (fun x _ => ρ x) ?_ ?_ ?_
    · intro x hx; simpa using hx
    · intro x _ y _ h; exact ρ.injective h
    · intro v hv; exact ⟨ρ.symm v, by simpa using hv, by simp⟩
  have := Finset.eq_of_subset_of_card_le hs (by rw [c, c])
  have := Finset.ext_iff.1 this x
  simpa using this

theorem Cl.compl {σ τ : M ≃ V} {U : Set V} (h : Cl σ τ U) : Cl σ τ Uᶜ :=
  fun x hx hx' => hx ((h.iff x).2 hx')

theorem Cl.symm {σ τ : M ≃ V} {U : Set V} (h : Cl σ τ U) : Cl τ σ U := fun x hx => (h.iff x).2 hx

/-- smallest closed set containing `v` -/
def orb (v : V) (σ τ : M ≃ V) : Set V := {w | ∀ U, Cl σ τ U → v ∈ U → w ∈ U}

omit [Fintype M] [Fintype V] in
theorem orb_cl (v : V) (σ τ : M ≃ V) : Cl σ τ (orb v σ τ) :=
  fun x hx U hU hv => hU x (hx U hU hv)
omit [Fintype M] [Fintype V] in
theorem mem_orb (v : V) (σ τ : M ≃ V) : v ∈ orb v σ τ := fun _ _ h => h

theorem conn_iff (v : V) (σ τ : M ≃ V) : Conn σ τ ↔ orb v σ τ = Set.univ := by
  constructor
  · intro h
    rcases h _ (orb_cl v σ τ) with h | h
    · exact absurd (mem_orb v σ τ) (by rw [h]; exact Set.notMem_empty v)
    · exact h
  · intro h U hU
    by_cases hv : v ∈ U
    · right
      refine Set.eq_univ_of_forall fun w => ?_
      have : w ∈ orb v σ τ := by rw [h]; trivial
      exact this U hU hv
    · left
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have : w ∈ orb v σ τ := by rw [h]; trivial
      exact this _ (Cl.compl hU) hv hw

theorem Conn.symm' {σ τ : M ≃ V} (h : Conn σ τ) : Conn τ σ :=
  fun U hU => h U (Cl.symm (σ := τ) (τ := σ) hU)

/-- keep the edges inside `U`, reverse the others -/
noncomputable def flipFun (U : Set V) (σ τ : M ≃ V) (x : M) : V := if σ x ∈ U then σ x else τ x

theorem flipFun_bij {U : Set V} {σ τ : M ≃ V} (h : Cl σ τ U) :
    Function.Bijective (flipFun U σ τ) := by
  have hc : Fintype.card M = Fintype.card V := Fintype.card_congr σ
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, hc⟩
  unfold flipFun at hxy
  by_cases hx : σ x ∈ U <;> by_cases hy : σ y ∈ U
  · rw [if_pos hx, if_pos hy] at hxy; exact σ.injective hxy
  · rw [if_pos hx, if_neg hy] at hxy
    exact absurd ((h.iff y).2 (hxy ▸ hx)) hy
  · rw [if_neg hx, if_pos hy] at hxy
    exact absurd ((h.iff x).2 (hxy ▸ hy)) hx
  · rw [if_neg hx, if_neg hy] at hxy; exact τ.injective hxy

noncomputable def flipE (v : V) (p : (M ≃ V) × (M ≃ V)) : (M ≃ V) × (M ≃ V) :=
  (Equiv.ofBijective _ (flipFun_bij (orb_cl v p.1 p.2)),
   Equiv.ofBijective (fun x => if p.1 x ∈ orb v p.1 p.2 then p.2 x else p.1 x) (by
    have h := flipFun_bij (Cl.symm (orb_cl v p.1 p.2))
    have e : (fun x => if p.1 x ∈ orb v p.1 p.2 then p.2 x else p.1 x)
        = flipFun (orb v p.1 p.2) p.2 p.1 := by
      funext x
      unfold flipFun
      by_cases hx : p.1 x ∈ orb v p.1 p.2
      · rw [if_pos hx, if_pos (((orb_cl v p.1 p.2).iff x).1 hx)]
      · rw [if_neg hx, if_neg (fun h' => hx (((orb_cl v p.1 p.2).iff x).2 h'))]
    rw [e]; exact h))

theorem flipE_fst (v : V) (p : (M ≃ V) × (M ≃ V)) (x : M) :
    (flipE v p).1 x = if p.1 x ∈ orb v p.1 p.2 then p.1 x else p.2 x := rfl
theorem flipE_snd (v : V) (p : (M ≃ V) × (M ≃ V)) (x : M) :
    (flipE v p).2 x = if p.1 x ∈ orb v p.1 p.2 then p.2 x else p.1 x := rfl

theorem flipE_mem (v : V) (p : (M ≃ V) × (M ≃ V)) (x : M) :
    (flipE v p).1 x ∈ orb v p.1 p.2 ↔ p.1 x ∈ orb v p.1 p.2 := by
  rw [flipE_fst]
  by_cases hx : p.1 x ∈ orb v p.1 p.2
  · rw [if_pos hx]
  · rw [if_neg hx, ← (orb_cl v p.1 p.2).iff x]

theorem flipE_orb (v : V) (p : (M ≃ V) × (M ≃ V)) :
    orb v (flipE v p).1 (flipE v p).2 = orb v p.1 p.2 := by
  have c1 : Cl (flipE v p).1 (flipE v p).2 (orb v p.1 p.2) := by
    intro x hx
    have hx' := (flipE_mem v p x).1 hx
    rw [flipE_snd, if_pos hx']; exact orb_cl v p.1 p.2 x hx'
  apply Set.Subset.antisymm
  · intro w hw; exact hw _ c1 (mem_orb v _ _)
  · intro w hw
    have hsub : orb v (flipE v p).1 (flipE v p).2 ⊆ orb v p.1 p.2 :=
      fun w hw => hw _ c1 (mem_orb v _ _)
    refine hw _ (fun x hx => ?_) (mem_orb v _ _)
    have hx' := hsub hx
    have := orb_cl v (flipE v p).1 (flipE v p).2 x (by rw [flipE_fst, if_pos hx']; exact hx)
    rwa [flipE_snd, if_pos hx'] at this

theorem flipE_invol (v : V) (p : (M ≃ V) × (M ≃ V)) : flipE v (flipE v p) = p := by
  refine Prod.ext ?_ ?_
  · ext x
    rw [flipE_fst, flipE_orb]
    by_cases hx : p.1 x ∈ orb v p.1 p.2
    · rw [if_pos ((flipE_mem v p x).2 hx), flipE_fst, if_pos hx]
    · rw [if_neg (fun h => hx ((flipE_mem v p x).1 h)), flipE_snd, if_neg hx]
  · ext x
    rw [flipE_snd, flipE_orb]
    by_cases hx : p.1 x ∈ orb v p.1 p.2
    · rw [if_pos ((flipE_mem v p x).2 hx), flipE_snd, if_pos hx]
    · rw [if_neg (fun h => hx ((flipE_mem v p x).1 h)), flipE_fst, if_neg hx]

variable {R : Type*} [CommRing R] [CharP R 2]

/-- general cancellation: the disconnected pairs in an invariant family `F` cancel; the weight is
symmetric and loop free away from the component of the base vertex `b p` -/
theorem gc_sum (N : M → V → V → R) (b : (M ≃ V) × (M ≃ V) → V)
    (F : (M ≃ V) × (M ≃ V) → Prop)
    (hb : ∀ p, b (flipE (b p) p) = b p) (hF : ∀ p, F p → F (flipE (b p) p))
    (hs : ∀ p, F p → ∀ x, p.1 x ∉ orb (b p) p.1 p.2 → N x (p.1 x) (p.2 x) = N x (p.2 x) (p.1 x))
    (h0 : ∀ p, F p → ∀ x, p.1 x ∉ orb (b p) p.1 p.2 → N x (p.1 x) (p.1 x) = 0) :
    ∑ p ∈ univ.filter (fun p : (M ≃ V) × (M ≃ V) => F p), ∏ x, N x (p.1 x) (p.2 x) =
    ∑ p ∈ univ.filter (fun p : (M ≃ V) × (M ≃ V) => F p ∧ Conn p.1 p.2),
      ∏ x, N x (p.1 x) (p.2 x) := by
  rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun p : (M ≃ V) × (M ≃ V) => F p)
    (fun p => Conn p.1 p.2), Finset.filter_filter, Finset.filter_filter]
  refine (add_eq_left).2 ?_
  refine Finset.sum_involution (fun p _ => flipE (b p) p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have : ∏ x, N x ((flipE (b p) p).1 x) ((flipE (b p) p).2 x) = ∏ x, N x (p.1 x) (p.2 x) := by
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [flipE_fst, flipE_snd]
      by_cases hx : p.1 x ∈ orb (b p) p.1 p.2
      · rw [if_pos hx, if_pos hx]
      · rw [if_neg hx, if_neg hx, hs p hp.1 x hx]
    rw [this, CharTwo.add_self_eq_zero]
  · intro p hp hne h
    simp only [mem_filter, mem_univ, true_and] at hp
    apply hp.2
    rw [conn_iff (b p)]
    by_contra hU
    obtain ⟨w, hw⟩ := (Set.ne_univ_iff_exists_notMem _).1 hU
    have hx : p.1 (p.1.symm w) ∉ orb (b p) p.1 p.2 := by simpa using hw
    have h1 := congrArg (fun q : (M ≃ V) × (M ≃ V) => q.1 (p.1.symm w)) h
    simp only [flipE_fst, if_neg hx] at h1
    refine hne (Finset.prod_eq_zero (Finset.mem_univ (p.1.symm w)) ?_)
    rw [h1]; exact h0 p hp.1 _ hx
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨hF p hp.1, fun hc => hp.2 ?_⟩
    rw [conn_iff (b p)] at hc ⊢
    rwa [flipE_orb] at hc
  · intro p hp
    change flipE (b (flipE (b p) p)) (flipE (b p) p) = p
    rw [hb, flipE_invol]

/-- `Sall` with half a root mode is the sum over connected pairs, one orientation each -/
theorem Sall_root (W : M → V → V → R) (hs : ∀ x v w, W x v w = W x w v) (h0 : ∀ x v, W x v v = 0)
    (x₀ : M) (N₀ : V → V → R) (hN : ∀ v w, N₀ v w + N₀ w v = W x₀ v w)
    (pos : (M ≃ V) × (M ≃ V) → Prop)
    (hpos : ∀ p : (M ≃ V) × (M ≃ V), Conn p.1 p.2 → (pos p ↔ ¬ pos (p.2, p.1))) :
    Sall (Function.update W x₀ N₀) =
      ∑ p ∈ univ.filter (fun p : (M ≃ V) × (M ≃ V) => Conn p.1 p.2 ∧ pos p),
        ∏ x, W x (p.1 x) (p.2 x) := by
  have h1 : Sall (Function.update W x₀ N₀) =
      ∑ p ∈ univ.filter (fun p : (M ≃ V) × (M ≃ V) => Conn p.1 p.2),
        ∏ x, Function.update W x₀ N₀ x (p.1 x) (p.2 x) := by
    have := gc_sum (Function.update W x₀ N₀) (fun p => p.1 x₀) (fun _ => True) ?_ ?_ ?_ ?_
    · simp only [true_and, Finset.filter_true] at this
      rw [← this, Sall, ← Finset.univ_product_univ, Finset.sum_product]
    · intro p
      change (flipE (p.1 x₀) p).1 x₀ = p.1 x₀
      rw [flipE_fst, if_pos (mem_orb _ _ _)]
    · intro p _; trivial
    · intro p _ x hx
      have : x ≠ x₀ := by rintro rfl; exact hx (mem_orb _ _ _)
      rw [Function.update_of_ne this]; exact hs _ _ _
    · intro p _ x hx
      have : x ≠ x₀ := by rintro rfl; exact hx (mem_orb _ _ _)
      rw [Function.update_of_ne this]; exact h0 _ _
  rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun p => pos p), Finset.filter_filter,
    Finset.filter_filter]
  have h2 : ∑ p ∈ univ.filter (fun p : (M ≃ V) × (M ≃ V) => Conn p.1 p.2 ∧ ¬ pos p),
        ∏ x, Function.update W x₀ N₀ x (p.1 x) (p.2 x)
      = ∑ p ∈ univ.filter (fun p : (M ≃ V) × (M ≃ V) => Conn p.1 p.2 ∧ pos p),
        ∏ x, Function.update W x₀ N₀ x (p.2 x) (p.1 x) := by
    refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨hp.1.symm', ?_⟩
      have := hpos p hp.1
      tauto
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      exact ⟨hp.1.symm', (hpos p hp.1).1 hp.2⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀), ← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀),
    ← Finset.mul_prod_erase univ (fun x => W x (p.1 x) (p.2 x)) (Finset.mem_univ x₀)]
  have e1 : ∏ x ∈ univ.erase x₀, Function.update W x₀ N₀ x (p.1 x) (p.2 x)
      = ∏ x ∈ univ.erase x₀, W x (p.1 x) (p.2 x) :=
    Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  have e2 : ∏ x ∈ univ.erase x₀, Function.update W x₀ N₀ x (p.2 x) (p.1 x)
      = ∏ x ∈ univ.erase x₀, W x (p.1 x) (p.2 x) :=
    Finset.prod_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]; exact hs _ _ _
  rw [e1, e2, ← add_mul, Function.update_self, hN]

/-- next vertex along the oriented structure -/
def nextP (σ τ : M ≃ V) : Equiv.Perm V := σ.symm.trans τ

omit [Fintype M] in
theorem nextP_ne {σ τ : M ≃ V} (h : Conn σ τ) (h3 : 3 ≤ Fintype.card V) (v : V) :
    nextP σ τ v ≠ (nextP σ τ).symm v := by
  intro he
  have hcl : ∀ x, σ x ∈ ({v, nextP σ τ v} : Set V) → τ x ∈ ({v, nextP σ τ v} : Set V) := by
    intro x hx
    rcases hx with hx | hx
    · right
      change τ x = nextP σ τ v
      simp [nextP, ← hx]
    · left
      have hx : σ x = nextP σ τ v := hx
      have : nextP σ τ (σ x) = v := by rw [hx, he]; simp
      simpa [nextP] using this
  rcases h _ hcl with h | h
  · exact absurd (Set.mem_insert v _) (by rw [h]; exact Set.notMem_empty v)
  · have : (univ : Finset V) ⊆ {v, nextP σ τ v} := by
      intro w _
      have : w ∈ ({v, nextP σ τ v} : Set V) := by rw [h]; trivial
      simpa using this
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega

/-- if the weights are `ω(edge) * a_x(colour)`, a nonzero `Sall` gives a connected pair with
injective colours -/
theorem exists_rainbow_pair {K : Type*} (W : M → V → V → R) (hs : ∀ x v w, W x v w = W x w v)
    (h0 : ∀ x v, W x v v = 0) (col : V → V → K)
    (ω : V → V → R) (a : M → K → R) (hW : ∀ x v w, W x v w = ω v w * a x (col v w))
    (h3 : 3 ≤ Fintype.card V)
    (x₀ : M) (N₀ : V → V → R) (hN : ∀ v w, N₀ v w + N₀ w v = W x₀ v w)
    (hne : Sall (Function.update W x₀ N₀) ≠ 0) :
    ∃ σ τ : M ≃ V, Conn σ τ ∧ Function.Injective fun x => col (σ x) (τ x) := by
  by_contra hcon
  push Not at hcon
  apply hne
  obtain ⟨e⟩ : Nonempty (V ≃ Fin (Fintype.card V)) := ⟨Fintype.equivFin V⟩
  let v₀ : V := e.symm ⟨0, by omega⟩
  let pos : (M ≃ V) × (M ≃ V) → Prop := fun p => e (nextP p.1 p.2 v₀) < e ((nextP p.1 p.2).symm v₀)
  rw [Sall_root W hs h0 x₀ N₀ hN pos ?_]
  swap
  · intro p hp
    have h := nextP_ne hp h3 v₀
    have h' : e (nextP p.1 p.2 v₀) ≠ e ((nextP p.1 p.2).symm v₀) := fun h' => h (e.injective h')
    change e (nextP p.1 p.2 v₀) < e ((nextP p.1 p.2).symm v₀) ↔
      ¬ (e ((nextP p.1 p.2).symm v₀) < e (nextP p.1 p.2 v₀))
    constructor
    · intro h; exact not_lt.2 h.le
    · intro h; exact lt_of_le_of_ne (not_lt.1 h) h'
  have hc : ∀ c : M → K, ¬ Function.Injective c → ∃ s : M × M, c s.1 = c s.2 ∧ s.1 ≠ s.2 := by
    intro c hc
    simp only [Function.Injective, not_forall] at hc
    obtain ⟨p, q, h1, h2⟩ := hc
    exact ⟨(p, q), h1, h2⟩
  let sw : (M → K) → Equiv.Perm M := fun c =>
    if h : ∃ s : M × M, c s.1 = c s.2 ∧ s.1 ≠ s.2 then Equiv.swap h.choose.1 h.choose.2 else 1
  have sw_c : ∀ (c : M → K) (x : M), c (sw c x) = c x := by
    intro c x
    by_cases h : ∃ s : M × M, c s.1 = c s.2 ∧ s.1 ≠ s.2
    · simp only [sw, dif_pos h]
      obtain ⟨h1, _⟩ := h.choose_spec
      rcases eq_or_ne x h.choose.1 with e1 | e1
      · rw [e1, Equiv.swap_apply_left, h1]
      rcases eq_or_ne x h.choose.2 with e2 | e2
      · rw [e2, Equiv.swap_apply_right, h1]
      · rw [Equiv.swap_apply_of_ne_of_ne e1 e2]
    · have h1 : sw c = 1 := dif_neg h
      rw [h1]; rfl
  have sw_ne : ∀ c : M → K, ¬ Function.Injective c → ∃ x, sw c x ≠ x := by
    intro c hc'
    have h := hc c hc'
    refine ⟨h.choose.1, ?_⟩
    simp only [sw, dif_pos h, Equiv.swap_apply_left]
    exact h.choose_spec.2.symm
  have sw_sw : ∀ (c : M → K) (x : M), sw c (sw c x) = x := by
    intro c x
    by_cases h : ∃ s : M × M, c s.1 = c s.2 ∧ s.1 ≠ s.2
    · simp only [sw, dif_pos h, Equiv.swap_apply_self]
    · have h1 : sw c = 1 := dif_neg h
      rw [h1]; rfl
  let cc : (M ≃ V) × (M ≃ V) → M → K := fun p x => col (p.1 x) (p.2 x)
  let g : (M ≃ V) × (M ≃ V) → (M ≃ V) × (M ≃ V) := fun p =>
    ((sw (cc p)).trans p.1, (sw (cc p)).trans p.2)
  have g_cc : ∀ p, cc (g p) = cc p := by
    intro p; funext x; exact sw_c (cc p) x
  have g_next : ∀ p, nextP (g p).1 (g p).2 = nextP p.1 p.2 := by
    intro p; ext v
    simp [g, nextP]
  refine Finset.sum_involution (fun p _ => g p) ?_ ?_ ?_ ?_
  · intro p _
    have : ∏ x, W x ((g p).1 x) ((g p).2 x) = ∏ x, W x (p.1 x) (p.2 x) := by
      simp only [hW, Finset.prod_mul_distrib]
      congr 1
      · exact Equiv.prod_comp (sw (cc p)) (fun x => ω (p.1 x) (p.2 x))
      · refine Finset.prod_congr rfl fun x _ => ?_
        exact congrArg (a x) (congrFun (g_cc p) x)
    rw [this, CharTwo.add_self_eq_zero]
  · intro p hp _ h
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨x, hx⟩ := sw_ne (cc p) (hcon p.1 p.2 hp.1)
    have := congrArg (fun q : (M ≃ V) × (M ≃ V) => q.1 x) h
    exact hx (p.1.injective this)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨fun U hU => hp.1 U fun x hx => ?_, ?_⟩
    · have := hU (sw (cc p) x) (by
        change p.1 (sw (cc p) (sw (cc p) x)) ∈ U; rw [sw_sw]; exact hx)
      change p.2 (sw (cc p) (sw (cc p) x)) ∈ U at this
      rwa [sw_sw] at this
    · change e (nextP (g p).1 (g p).2 v₀) < e ((nextP (g p).1 (g p).2).symm v₀)
      rw [g_next]; exact hp.2
  · intro p _
    refine Prod.ext ?_ ?_
    · ext x
      change p.1 (sw (cc p) (sw (cc (g p)) x)) = p.1 x
      rw [g_cc, sw_sw]
    · ext x
      change p.2 (sw (cc p) (sw (cc (g p)) x)) = p.2 x
      rw [g_cc, sw_sw]
end
end K363
end

section
/-! ENG part D: from a connected pair with injective colours to a cyclic ordering. -/

namespace K363
open Finset
open scoped Classical

theorem rainbow_of_pair {M H : Type*} [Fintype M] [AddCommGroup H] (A : Finset H) (hA : 3 ≤ A.card)
    (σ τ : M ≃ A) (hc : Conn σ τ)
    (hi : Function.Injective fun x => ((σ x : H) + (τ x : H))) : Rainbow A := by
  let π : Equiv.Perm A := nextP σ τ
  have hne : Nonempty A := by
    have : 0 < A.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.1 this
    exact ⟨⟨a, ha⟩⟩
  obtain ⟨a₀⟩ := hne
  have hπ : ∀ x, π (σ x) = τ x := by intro x; simp [π, nextP]
  have hcy : π.IsCycleOn (Set.univ : Set A) := by
    have h1 : ∀ b, π.SameCycle a₀ b := by
      have := hc {b | π.SameCycle a₀ b} (fun x hx => by
        change π.SameCycle a₀ (τ x)
        rw [← hπ]; exact Equiv.Perm.sameCycle_apply_right.2 hx)
      rcases this with h | h
      · exact absurd (Equiv.Perm.SameCycle.refl π a₀) (by
          intro h'
          have : a₀ ∈ {b | π.SameCycle a₀ b} := h'
          rw [h] at this; exact this)
      · intro b
        have : b ∈ {b | π.SameCycle a₀ b} := by rw [h]; trivial
        exact this
    exact ⟨Set.bijOn_univ.2 π.bijective, fun x _ y _ => (h1 x).symm.trans (h1 y)⟩
  have hcy' : π.IsCycleOn ((univ : Finset A) : Set A) := by simpa using hcy
  have hcard : (univ : Finset A).card = A.card := by simp
  let f : Fin A.card → A := fun i => (π ^ (i : ℕ)) a₀
  have fi : Function.Injective f := by
    intro i j hij
    have := (hcy'.pow_apply_eq_pow_apply (Finset.mem_univ a₀)).1 hij
    rw [hcard] at this
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this i.2 j.2)
  have fb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨fi, by simp⟩
  have hrot : ∀ i, f (finRotate _ i) = π (f i) := by
    intro i
    have h2 : f (finRotate _ i) = (π ^ ((i : ℕ) + 1)) a₀ := by
      change (π ^ ((finRotate _ i : Fin _) : ℕ)) a₀ = _
      refine (hcy'.pow_apply_eq_pow_apply (Finset.mem_univ a₀)).2 ?_
      rw [hcard]
      obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by omega⟩
      have : ∀ (N : ℕ) (hN : N = n + 1) (i : Fin N), ((finRotate N i : Fin N) : ℕ) ≡ i + 1 [MOD N] := by
        intro N hN i
        subst hN
        rw [finRotate_succ_apply, Fin.val_add_one]
        split_ifs with h
        · rw [h]; simp [Nat.ModEq]
        · exact Nat.ModEq.refl _
      exact this _ hn i
    rw [h2, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨Equiv.ofBijective f fb, fun i j hij => ?_⟩
  simp only [Equiv.ofBijective_apply, hrot] at hij
  have key : ∀ i, (f i : H) + (π (f i) : H) = (σ (σ.symm (f i)) : H) + (τ (σ.symm (f i)) : H) := by
    intro i; rw [← hπ]; simp
  rw [key, key] at hij
  exact fi (σ.symm.injective (hi hij))
end K363
end

section
/-! ENG part C: the engine for an actual set. -/

namespace K363
open Finset
open scoped Classical

section
variable {H k : Type} [AddCommGroup H] [Fintype H] [Field k]
  (A : Finset H) (K : AddSubgroup H) (χ : AddChar H k)

noncomputable def fib (y : H ⧸ K) : Finset H := A.filter fun x => (QuotientAddGroup.mk x : H ⧸ K) = y

noncomputable def fpol (y : H ⧸ K) : Polynomial k :=
  ∏ u ∈ fib A K y, (Polynomial.X - Polynomial.C (χ u))

omit [Fintype H] [AddCommGroup H] in
theorem natDegree_lt_aux {p : Polynomial k} {n : ℕ} (h0 : 0 < n) (h : p.degree < n) :
    p.natDegree < n := by
  by_cases hp : p = 0
  · rw [hp, Polynomial.natDegree_zero]; exact h0
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).2 h

theorem chi_ne (u : H) : χ u ≠ 0 := by
  intro h
  have : χ (u + -u) = 1 := by rw [add_neg_cancel]; exact AddChar.map_zero_eq_one χ
  rw [AddChar.map_add_eq_mul, h, zero_mul] at this
  exact zero_ne_one this

theorem fpol_monic (y : H ⧸ K) : (fpol A K χ y).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem fpol_natDegree (y : H ⧸ K) : (fpol A K χ y).natDegree = (fib A K y).card := by
  unfold fpol
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp

theorem fpol_degree (y : H ⧸ K) : (fpol A K χ y).degree = (fib A K y).card := by
  rw [Polynomial.degree_eq_natDegree (fpol_monic A K χ y).ne_zero, fpol_natDegree]

theorem fpol_eval {y : H ⧸ K} {u : H} (hu : u ∈ fib A K y) : (fpol A K χ y).eval (χ u) = 0 := by
  unfold fpol
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero hu (by simp)

theorem mod_degree (y : H ⧸ K) (e : ℕ) :
    (Polynomial.X ^ e %ₘ fpol A K χ y).degree < (fib A K y).card := by
  rw [← fpol_degree A K χ y]; exact Polynomial.degree_modByMonic_lt _ (fpol_monic A K χ y)

theorem mod_eval {y : H ⧸ K} {u : H} (hu : u ∈ fib A K y) (e : ℕ) :
    (Polynomial.X ^ e %ₘ fpol A K χ y).eval (χ u) = χ u ^ e := by
  have := congrArg (Polynomial.eval (χ u))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ e) (fpol A K χ y))
  simpa [fpol_eval A K χ hu] using this

theorem mod_top (y : H ⧸ K) (h0 : 0 < (fib A K y).card) :
    Polynomial.X ^ (fib A K y).card %ₘ fpol A K χ y
      = Polynomial.X ^ (fib A K y).card - fpol A K χ y := by
  refine (Polynomial.div_modByMonic_unique 1 _ (fpol_monic A K χ y) ⟨by ring, ?_⟩).2
  have h1 : (Polynomial.X ^ (fib A K y).card : Polynomial k).degree = (fpol A K χ y).degree := by
    rw [fpol_degree, Polynomial.degree_X_pow]
  have := Polynomial.degree_sub_lt h1 (by simp) (by
    rw [(fpol_monic A K χ y).leadingCoeff]; simp)
  rwa [h1] at this

/-- the fibre data of `A` over `H/K` -/
noncomputable def cfgOf : Cfg k (H ⧸ K) where
  m y := (fib A K y).card
  ρ y e i := (Polynomial.X ^ e %ₘ fpol A K χ y).coeff i
  ρ_lt y e i he := by
    rw [(Polynomial.modByMonic_eq_self_iff (fpol_monic A K χ y)).2 (by
      rw [fpol_degree, Polynomial.degree_X_pow]; exact_mod_cast he), Polynomial.coeff_X_pow]
  ρ_out y e i hi := by
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le (mod_degree A K χ y e) (by exact_mod_cast hi)
  ρ_bot y hy := by
    rw [mod_top A K χ y hy, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hy.ne, zero_sub,
      neg_ne_zero, Polynomial.coeff_zero_eq_eval_zero, fpol, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun u _ => ?_
    simpa using chi_ne χ u

theorem cfg_sum {y : H ⧸ K} (hy : 0 < (fib A K y).card) :
    (cfgOf A K χ).ρ y ((cfgOf A K χ).m y) ((cfgOf A K χ).m y - 1) = ∑ x ∈ fib A K y, χ x := by
  change (Polynomial.X ^ (fib A K y).card %ₘ fpol A K χ y).coeff ((fib A K y).card - 1) = _
  rw [mod_top A K χ y hy, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), zero_sub,
    fpol, Polynomial.prod_X_sub_C_coeff_card_pred _ _ hy, neg_neg]

variable (hχ : ∀ x ∈ K, χ x = 1 → x = 0)
include hχ

theorem chi_inj (y : H ⧸ K) : Set.InjOn χ (fib A K y : Set H) := by
  intro u hu v hv h
  have hu' : (QuotientAddGroup.mk u : H ⧸ K) = y := (Finset.mem_filter.1 hu).2
  have hv' : (QuotientAddGroup.mk v : H ⧸ K) = y := (Finset.mem_filter.1 hv).2
  have hK : -v + u ∈ K := QuotientAddGroup.eq.1 (hv'.trans hu'.symm)
  have := hχ _ hK (by
    have h1 : χ (v + (-v + u)) = χ v * χ (-v + u) := AddChar.map_add_eq_mul _ _ _
    rw [add_neg_cancel_left, h] at h1
    exact (mul_left_cancel₀ (chi_ne χ v) (by rw [mul_one]; exact h1)).symm)
  exact (neg_add_eq_zero.1 this).symm

theorem pol_zero (y : H ⧸ K) (f : Polynomial k) (hd : f.degree < (fib A K y).card)
    (h : ∀ u ∈ fib A K y, f.eval (χ u) = 0) : f = 0 :=
  Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := fib A K y) (v := fun u => χ u)
    (chi_inj A K χ hχ y) hd h

theorem cfg_full {y : H ⧸ K} (hy : (fib A K y).card = Nat.card K) (i : ℕ) (hi : 0 < i) :
    (cfgOf A K χ).ρ y (Nat.card K) i = 0 := by
  change (Polynomial.X ^ (Nat.card K) %ₘ fpol A K χ y).coeff i = 0
  have h0 : 0 < (fib A K y).card := by rw [hy]; exact Nat.card_pos
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.1 h0
  have hz : Polynomial.X ^ (Nat.card K) %ₘ fpol A K χ y - Polynomial.C (χ u₀ ^ Nat.card K) = 0 := by
    refine pol_zero A K χ hχ y _ ?_ ?_
    · refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (mod_degree A K χ y _) ?_)
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast h0)
    · intro u hu
      rw [Polynomial.eval_sub, mod_eval A K χ hu, Polynomial.eval_C, sub_eq_zero]
      have hu' : (QuotientAddGroup.mk u : H ⧸ K) = y := (Finset.mem_filter.1 hu).2
      have hv' : (QuotientAddGroup.mk u₀ : H ⧸ K) = y := (Finset.mem_filter.1 hu₀).2
      have hK : -u₀ + u ∈ K := QuotientAddGroup.eq.1 (hv'.trans hu'.symm)
      have h1 : χ u = χ u₀ * χ (-u₀ + u) := by
        rw [← AddChar.map_add_eq_mul, add_neg_cancel_left]
      have h2 : χ (-u₀ + u) ^ Nat.card K = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        have h3 : ((Nat.card K • (⟨-u₀ + u, hK⟩ : K) : K) : H) = 0 := by
          rw [card_nsmul_eq_zero']; rfl
        rw [AddSubgroup.coe_nsmul] at h3
        rw [show Nat.card K • (-u₀ + u) = 0 from h3]
        exact AddChar.map_zero_eq_one χ
      rw [h1, mul_pow, h2, mul_one]
  rw [sub_eq_zero.1 hz, Polynomial.coeff_C, if_neg hi.ne']

omit hχ in
/-- the number of basis vertices -/
theorem card_V : Fintype.card (cfgOf A K χ).V = A.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.card_eq_sum_card_fiberwise (s := A) (t := univ)
    (f := fun x => (QuotientAddGroup.mk x : H ⧸ K)) (fun _ _ => Finset.mem_coe.2 (mem_univ _))).symm

omit hχ in
theorem mem_fibA (a : A) : (a : H) ∈ fib A K (QuotientAddGroup.mk (a : H)) :=
  Finset.mem_filter.2 ⟨a.2, rfl⟩

/-- the change of basis over `k` -/
noncomputable def Bk (v : (cfgOf A K χ).V) (a : A) : k :=
  if (QuotientAddGroup.mk (a : H) : H ⧸ K) = v.1 then χ (a : H) ^ (v.2 : ℕ) else 0

omit hχ in
theorem sum_B {R : Type*} [CommRing R] (ι : k →+* R) (a : A) (F : (cfgOf A K χ).V → R) :
    ∑ v, ι (Bk A K χ v a) * F v = ∑ i : Fin ((cfgOf A K χ).m (QuotientAddGroup.mk (a : H))),
      ι (χ (a : H) ^ (i : ℕ)) * F ⟨QuotientAddGroup.mk (a : H), i⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (QuotientAddGroup.mk (a : H) : H ⧸ K)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Bk]
  · intro y _ hy
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Bk, hy.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

omit hχ in
theorem sum_rho (a : A) (e : ℕ) :
    ∑ i : Fin ((cfgOf A K χ).m (QuotientAddGroup.mk (a : H))),
      χ (a : H) ^ (i : ℕ) * (cfgOf A K χ).ρ (QuotientAddGroup.mk (a : H)) e i = χ (a : H) ^ e := by
  rw [← mod_eval A K χ (mem_fibA A K a) e]
  have h0 : 0 < (fib A K (QuotientAddGroup.mk (a : H))).card := Finset.card_pos.2 ⟨_, mem_fibA A K a⟩
  rw [Polynomial.eval_eq_sum_range' (n := (fib A K (QuotientAddGroup.mk (a : H))).card)
    (natDegree_lt_aux h0 (mod_degree A K χ _ e)),
    ← Fin.sum_univ_eq_sum_range (fun i => (Polynomial.X ^ e %ₘ fpol A K χ
      (QuotientAddGroup.mk (a : H))).coeff i * χ (a : H) ^ i)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem Dsum_ne [CharP k 2] : Dsum (Bk A K χ) ≠ 0 := by
  obtain ⟨e⟩ : Nonempty ((cfgOf A K χ).V ≃ A) := by
    refine Fintype.card_eq.1 ?_
    rw [card_V, Fintype.card_coe]
  intro hdet
  obtain ⟨c, hc, hc0⟩ := dsum_zero (Bk A K χ) e hdet
  apply hc
  funext v
  obtain ⟨y, i⟩ := v
  let f : Polynomial k := ∑ j : Fin ((cfgOf A K χ).m y),
    Polynomial.C (c ⟨y, j⟩) * Polynomial.X ^ (j : ℕ)
  have hf : f = 0 := by
    refine pol_zero A K χ hχ y f ?_ ?_
    · exact Polynomial.degree_sum_fin_lt (fun j => c ⟨y, j⟩)
    · intro u hu
      have huA : u ∈ A := (Finset.mem_filter.1 hu).1
      have huy : (QuotientAddGroup.mk u : H ⧸ K) = y := (Finset.mem_filter.1 hu).2
      have h3 := sum_B A K χ (RingHom.id k) ⟨u, huA⟩ c
      simp only [RingHom.id_apply] at h3
      rw [hc0] at h3
      subst huy
      rw [Polynomial.eval_finsetSum, h3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have := congrArg (fun g => Polynomial.coeff g (i : ℕ)) hf
  simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i] at this
  · simpa using this
  · intro j _ hj
    rw [if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end

end K363
end

section
/-! ENG: the engine. -/

namespace K363
open Finset
open scoped Classical

theorem sum_bilin {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] (a r : I → R) (b s : J → R)
    (c : R) : ∑ i, ∑ j, a i * (c * (r i * s j)) * b j = c * ((∑ i, a i * r i) * ∑ j, b j * s j) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring


theorem sum_entry {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] (a r r1 : I → R)
    (b s s1 : J → R) (g z e1 e2 : R) :
    ∑ i, ∑ j, a i * (g * (r i * s j) + z * (e1 * (r1 i * s j) + e2 * (r i * s1 j))) * b j
      = g * ((∑ i, a i * r i) * ∑ j, b j * s j) +
        z * (e1 * ((∑ i, a i * r1 i) * ∑ j, b j * s j) + e2 * ((∑ i, a i * r i) * ∑ j, b j * s1 j)) := by
  rw [mul_add, ← mul_assoc z, ← mul_assoc z, ← sum_bilin, ← sum_bilin, ← sum_bilin,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- constants -/
noncomputable def cst (Y k : Type) [Field k] : k →+* Polynomial (MvPolynomial (Sym2 Y) k) :=
  Polynomial.C.comp MvPolynomial.C

theorem W_eq {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y} (P : Plan C) (x v w : C.V)
    (h : v.1 + w.1 = P.hue x) :
    P.W x v w = (if v.1 ≠ w.1 then Polynomial.C (MvPolynomial.X s(v.1, w.1)) else 0) *
        (cst Y k (C.ρ v.1 (P.pow x) v.2) * cst Y k (C.ρ w.1 (P.pow x) w.2)) +
      Polynomial.X * (cst Y k (if P.ε v.1 w.1 then 1 else 0) *
          (cst Y k (C.ρ v.1 (P.pow x + 1) v.2) * cst Y k (C.ρ w.1 (P.pow x) w.2)) +
        cst Y k (if P.ε w.1 v.1 then 1 else 0) *
          (cst Y k (C.ρ v.1 (P.pow x) v.2) * cst Y k (C.ρ w.1 (P.pow x + 1) w.2))) := by
  have hv : ∀ c : k, Polynomial.C (MvPolynomial.C c) = cst Y k c := fun _ => rfl
  have h1 : Polynomial.C (P.ord x v w) = (if v.1 ≠ w.1 then
      Polynomial.C (MvPolynomial.X s(v.1, w.1)) else 0) *
        (cst Y k (C.ρ v.1 (P.pow x) v.2) * cst Y k (C.ρ w.1 (P.pow x) w.2)) := by
    unfold Plan.ord
    by_cases h1 : v.1 = w.1
    · rw [if_neg (fun h' => h'.1 h1), if_neg (fun h' => h' h1), map_zero, zero_mul]
    · rw [if_pos ⟨h1, h⟩, if_pos h1, map_mul, hv, map_mul]
  unfold Plan.W
  rw [h1, hv]
  congr 2
  unfold Plan.mrk
  rw [if_pos h, map_add]
  congr 1
  · split_ifs
    · rw [map_mul, map_one, one_mul]
    · rw [map_zero, zero_mul]
  · split_ifs
    · rw [map_mul, map_one, one_mul]
    · rw [map_zero, zero_mul]

theorem W_eq_zero {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y} (P : Plan C) (x v w : C.V)
    (h : v.1 + w.1 ≠ P.hue x) : P.W x v w = 0 := by
  unfold Plan.W Plan.ord Plan.mrk
  rw [if_neg (fun h' => h h'.2), if_neg h, map_zero, map_zero, map_zero, mul_zero, add_zero]

/-- the weight of an actual edge with labels `y, y'` and character values `α, β` -/
noncomputable def wt {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y} (P : Plan C)
    (y y' : Y) (α β : k) : Polynomial (MvPolynomial (Sym2 Y) k) :=
  (if y ≠ y' then Polynomial.C (MvPolynomial.X s(y, y')) else 0) +
    Polynomial.X * (cst Y k (if P.ε y y' then α else 0) + cst Y k (if P.ε y' y then β else 0))

theorem wt_symm {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y} (P : Plan C)
    (y y' : Y) (α β : k) : wt P y y' α β = wt P y' y β α := by
  unfold wt
  congr 1
  · by_cases h : y = y'
    · rw [if_neg (not_not.2 h), if_neg (not_not.2 h.symm)]
    · rw [if_pos h, if_pos (Ne.symm h), Sym2.eq_swap]
  · rw [add_comm (cst Y k _)]

theorem wt_self {k Y : Type} [Field k] [CharP k 2] [AddCommGroup Y] {C : Cfg k Y} (P : Plan C)
    (y : Y) (α : k) : wt P y y α α = 0 := by
  unfold wt
  rw [if_neg (not_not.2 rfl), ← map_add, CharTwo.add_self_eq_zero, map_zero, mul_zero, add_zero]

/-- the transformed entry -/
theorem entry_main {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y} (P : Plan C) (x : C.V)
    (y y' : Y) (α β : k) (hα : ∀ e, ∑ i : Fin (C.m y), α ^ (i : ℕ) * C.ρ y e i = α ^ e)
    (hβ : ∀ e, ∑ i : Fin (C.m y'), β ^ (i : ℕ) * C.ρ y' e i = β ^ e) (h : y + y' = P.hue x) :
    ∑ i : Fin (C.m y), ∑ j : Fin (C.m y'),
      cst Y k (α ^ (i : ℕ)) * P.W x ⟨y, i⟩ ⟨y', j⟩ * cst Y k (β ^ (j : ℕ)) =
    wt P y y' α β * cst Y k (α ^ P.pow x * β ^ P.pow x) := by
  unfold wt
  have hsa : ∀ e, ∑ i : Fin (C.m y), cst Y k (α ^ (i : ℕ)) * cst Y k (C.ρ y e i)
      = cst Y k (α ^ e) := by
    intro e
    rw [← hα e, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  have hsb : ∀ e, ∑ i : Fin (C.m y'), cst Y k (β ^ (i : ℕ)) * cst Y k (C.ρ y' e i)
      = cst Y k (β ^ e) := by
    intro e
    rw [← hβ e, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm
  have key := sum_entry (fun i : Fin (C.m y) => cst Y k (α ^ (i : ℕ)))
        (fun i => cst Y k (C.ρ y (P.pow x) i)) (fun i => cst Y k (C.ρ y (P.pow x + 1) i))
        (fun j : Fin (C.m y') => cst Y k (β ^ (j : ℕ)))
        (fun j => cst Y k (C.ρ y' (P.pow x) j)) (fun j => cst Y k (C.ρ y' (P.pow x + 1) j))
        (if y ≠ y' then Polynomial.C (MvPolynomial.X s(y, y')) else 0) Polynomial.X
        (cst Y k (if P.ε y y' then 1 else 0)) (cst Y k (if P.ε y' y then 1 else 0))
  rw [hsa, hsb, hsa, hsb] at key
  have i1 : ∀ (p : Prop) (c : k), cst Y k (if p then c else 0)
      = cst Y k (if p then 1 else 0) * cst Y k c := by
    intro p c; rw [← map_mul]; split_ifs <;> simp
  rw [i1 _ α, i1 _ β, map_mul]
  rw [pow_succ, pow_succ, map_mul, map_mul] at key
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
    (key.trans (by ring))
  rw [W_eq P x ⟨y, i⟩ ⟨y', j⟩ h]

/-- ENG -/
theorem engine {H k : Type} [AddCommGroup H] [Fintype H] [Field k] [CharP k 2]
    (A : Finset H) (hA : 3 ≤ A.card) (K : AddSubgroup H) (χ : AddChar H k)
    (hχ : ∀ x ∈ K, χ x = 1 → x = 0) :
    ∃ C : Cfg k (H ⧸ K),
      (∀ y, C.m y = (A.filter fun x => (QuotientAddGroup.mk x : H ⧸ K) = y).card) ∧
      (∀ y, 0 < C.m y → C.ρ y (C.m y) (C.m y - 1) =
        ∑ x ∈ A.filter (fun x => (QuotientAddGroup.mk x : H ⧸ K) = y), χ x) ∧
      (∀ y, C.m y = Nat.card K → ∀ i, 0 < i → C.ρ y (Nat.card K) i = 0) ∧
      ∀ P : Plan C, P.HamNZ → Rainbow A := by
  refine ⟨cfgOf A K χ, fun _ => rfl, fun y hy => cfg_sum A K χ hy,
    fun y hy i hi => cfg_full A K χ hχ hy i hi, ?_⟩
  rintro P ⟨x₀, N₀, hN, hne⟩
  let ι : k →+* Polynomial (MvPolynomial (Sym2 (H ⧸ K)) k) := cst (H ⧸ K) k
  have hι : Function.Injective ι :=
    Polynomial.C_injective.comp (MvPolynomial.C_injective _ _)
  let q : A → H ⧸ K := fun a => QuotientAddGroup.mk (a : H)
  let B : (cfgOf A K χ).V → A → Polynomial (MvPolynomial (Sym2 (H ⧸ K)) k) :=
    fun v a => ι (Bk A K χ v a)
  let ω : A → A → Polynomial (MvPolynomial (Sym2 (H ⧸ K)) k) := fun a b =>
    wt P (q a) (q b) (χ (a : H)) (χ (b : H))
  let cf : (cfgOf A K χ).V → H → Polynomial (MvPolynomial (Sym2 (H ⧸ K)) k) := fun x c =>
    if (QuotientAddGroup.mk c : H ⧸ K) = P.hue x then ι (χ c ^ P.pow x) else 0
  let T : ((cfgOf A K χ).V → (cfgOf A K χ).V → Polynomial (MvPolynomial (Sym2 (H ⧸ K)) k)) →
      A → A → Polynomial (MvPolynomial (Sym2 (H ⧸ K)) k) :=
    fun N a b => ∑ v, ∑ w, B v a * N v w * B w b
  have hW : ∀ x a b, T (P.W x) a b = ω a b * cf x ((a : H) + (b : H)) := by
    intro x a b
    have e1 : T (P.W x) a b = ∑ i : Fin ((cfgOf A K χ).m (q a)), ∑ j : Fin ((cfgOf A K χ).m (q b)),
        ι (χ (a : H) ^ (i : ℕ)) * P.W x ⟨q a, i⟩ ⟨q b, j⟩ * ι (χ (b : H) ^ (j : ℕ)) := by
      have h1 : T (P.W x) a b = ∑ v, ι (Bk A K χ v a) * ∑ w, ι (Bk A K χ w b) * P.W x v w := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      rw [h1, sum_B]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_B, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hq : (QuotientAddGroup.mk ((a : H) + (b : H)) : H ⧸ K) = q a + q b := rfl
    rw [e1]
    by_cases hh : q a + q b = P.hue x
    · refine (entry_main P x (q a) (q b) (χ (a : H)) (χ (b : H)) (sum_rho A K χ a)
        (sum_rho A K χ b) hh).trans ?_
      have hcf : cf x ((a : H) + (b : H)) = ι (χ (a : H) ^ P.pow x * χ (b : H) ^ P.pow x) := by
        simp only [cf]
        rw [hq, if_pos hh, AddChar.map_add_eq_mul, mul_pow]
      rw [hcf]
    · have hcf : cf x ((a : H) + (b : H)) = 0 := by simp only [cf, hq, hh, if_false]
      rw [hcf, mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have : P.W x ⟨q a, i⟩ ⟨q b, j⟩ = 0 :=
        W_eq_zero P x _ _ hh
      rw [this, mul_zero, zero_mul]
  haveI : CharP (Polynomial (MvPolynomial (Sym2 (H ⧸ K)) k)) 2 := charP_of_injective_ringHom hι 2
  have hω : ∀ a b, ω a b = ω b a := fun a b => wt_symm P _ _ _ _
  have hωd : ∀ a, ω a a = 0 := fun a => wt_self P _ _
  have hcard : 3 ≤ Fintype.card A := by rw [Fintype.card_coe]; exact hA
  have hD : Dsum B ≠ 0 := by
    have : Dsum B = ι (Dsum (Bk A K χ)) := by
      simp only [Dsum, map_sum, map_prod, B]
    rw [this]
    exact (map_ne_zero_iff ι hι).2 (Dsum_ne A K χ hχ)
  have hS := Sall_basis B (Function.update P.W x₀ N₀) rfl
  have hfun : (fun (x : (cfgOf A K χ).V) (a b : A) =>
      ∑ v, ∑ w, B v a * Function.update P.W x₀ N₀ x v w * B w b)
      = Function.update (fun x => T (P.W x)) x₀ (T N₀) := by
    funext x
    by_cases hx : x = x₀
    · subst hx; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hx, Function.update_of_ne hx]
  rw [hfun] at hS
  obtain ⟨σ, τ, hc, hi⟩ := exists_rainbow_pair (fun x => T (P.W x))
    (fun x a b => by rw [hW, hW, hω, add_comm (a : H)])
    (fun x a => by rw [hW, hωd, zero_mul])
    (fun a b : A => (a : H) + (b : H)) ω cf hW hcard x₀ (T N₀) (fun a b => by
      rw [show T (P.W x₀) a b = ∑ v, ∑ w, B v a * P.W x₀ v w * B w b from rfl]
      have : T N₀ b a = ∑ v, ∑ w, B v a * N₀ w v * B w b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
      rw [this, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hN]; ring)
    (by
      have h9 := mul_ne_zero (pow_ne_zero 2 hD) hne
      intro h0
      apply h9
      rw [← h0]
      convert hS.symm)
  exact rainbow_of_pair A hA σ τ hc hi
end K363
end

section
/-! The cyclic case (Lemma 4), combinatorial part: a single label. -/

namespace K363
open Finset
open scoped Classical

/-- if exactly one pair contributes, `Sall` does not vanish -/
theorem Sall_unique {M V R : Type*} [Fintype M] [Fintype V] [CommRing R] [IsDomain R]
    (N : M → V → V → R) (s₀ t₀ : M ≃ V) (h0 : ∀ x, N x (s₀ x) (t₀ x) ≠ 0)
    (key : ∀ σ τ : M ≃ V, (∀ x, N x (σ x) (τ x) ≠ 0) → σ = s₀ ∧ τ = t₀) : Sall N ≠ 0 := by
  unfold Sall
  rw [Finset.sum_eq_single s₀, Finset.sum_eq_single t₀]
  · exact Finset.prod_ne_zero_iff.2 fun x _ => h0 x
  · intro τ _ hτ
    by_contra hc
    exact hτ (key s₀ τ fun x => Finset.prod_ne_zero_iff.1 hc x (mem_univ x)).2
  · intro h; exact absurd (mem_univ _) h
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_contra hc
    exact hσ (key σ τ fun x => Finset.prod_ne_zero_iff.1 hc x (mem_univ x)).1
  · intro h; exact absurd (mem_univ _) h

theorem ham_single {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] (C : Cfg k Y) (y₀ : Y)
    (hm : ∀ y, y ≠ y₀ → C.m y = 0) (h2 : 2 ≤ C.m y₀) : ∃ P : Plan C, P.HamNZ := by
  let n := C.m y₀
  have hn : n = C.m y₀ := rfl
  have hlab : ∀ v : C.V, v.1 = y₀ := by
    rintro ⟨y, i⟩
    by_contra h
    have h1 := i.2
    have h0 := hm y h
    omega
  have hlt : ∀ v : C.V, (v.2 : ℕ) < n := by
    rintro ⟨y, i⟩
    have : y = y₀ := hlab ⟨y, i⟩
    subst this
    exact i.2
  have hinj : ∀ v w : C.V, (v.2 : ℕ) = w.2 → v = w := by
    rintro ⟨y, i⟩ ⟨y', j⟩ h
    have e1 : y = y₀ := hlab ⟨y, i⟩
    have e2 : y' = y₀ := hlab ⟨y', j⟩
    subst e1
    subst e2
    have : i = j := Fin.ext h
    rw [this]
  let u : ∀ i, i < n → C.V := fun i hi => ⟨y₀, ⟨i, hi⟩⟩
  have hu : ∀ i hi, ((u i hi).2 : ℕ) = i := fun _ _ => rfl
  let P : Plan C := { hue := fun _ => y₀ + y₀, pow := fun v => v.2, ε := fun _ _ => True, t := n }
  let last : C.V := u (n - 1) (by omega)
  have hlast : (last.2 : ℕ) = n - 1 := rfl
  let N₀ : C.V → C.V → Polynomial (MvPolynomial (Sym2 Y) k) := fun v w =>
    Polynomial.X * Polynomial.C (MvPolynomial.C (C.ρ y₀ n v.2 * C.ρ y₀ (n - 1) w.2))
  have hmrk : ∀ x v w : C.V, P.mrk x v w =
      C.ρ y₀ (x.2 + 1) v.2 * C.ρ y₀ x.2 w.2 + C.ρ y₀ x.2 v.2 * C.ρ y₀ (x.2 + 1) w.2 := by
    intro x v w
    simp only [Plan.mrk, P, hlab, if_true]
  have hord : ∀ x v w : C.V, P.ord x v w = 0 := by
    intro x v w
    simp only [Plan.ord, hlab, ne_eq, not_true_eq_false, false_and, if_false]
  have hW : ∀ x v w : C.V, P.W x v w = Polynomial.X * Polynomial.C (MvPolynomial.C (P.mrk x v w)) := by
    intro x v w
    rw [Plan.W, hord, map_zero, zero_add]
  have hex : ∀ e i, e < n → C.ρ y₀ e i = if i = e then 1 else 0 := fun e i h => C.ρ_lt y₀ e i h
  have hX : ∀ c : k, c ≠ 0 → (Polynomial.X * Polynomial.C (MvPolynomial.C c) :
      Polynomial (MvPolynomial (Sym2 Y) k)) ≠ 0 := by
    intro c hc
    refine mul_ne_zero Polynomial.X_ne_zero ?_
    rw [Ne, Polynomial.C_eq_zero, MvPolynomial.C_eq_zero]
    exact hc
  have hX' : ∀ c : k, (Polynomial.X * Polynomial.C (MvPolynomial.C c) :
      Polynomial (MvPolynomial (Sym2 Y) k)) ≠ 0 → c ≠ 0 := by
    rintro c h rfl
    simp at h
  refine ⟨P, last, N₀, ?_, ?_⟩
  · intro v w
    rw [hW, hmrk, hlast, show n - 1 + 1 = n by omega, ← mul_add, ← map_add, ← map_add]
    congr 3
    ring
  -- the shift
  let sf : C.V → C.V := fun v => if h : (v.2 : ℕ) + 1 < n then u (v.2 + 1) h else u 0 (by omega)
  have sf1 : ∀ v, (v.2 : ℕ) + 1 < n → ((sf v).2 : ℕ) = v.2 + 1 := by
    intro v h
    have h1 : sf v = u (v.2 + 1) h := dif_pos h
    rw [h1]
  have sf2 : ∀ v, ¬ (v.2 : ℕ) + 1 < n → ((sf v).2 : ℕ) = 0 := by
    intro v h
    have h1 : sf v = u 0 (by omega) := dif_neg h
    rw [h1]
  have sfi : Function.Injective sf := by
    intro v w h
    have h' : ((sf v).2 : ℕ) = (sf w).2 := by rw [h]
    apply hinj
    have hv := hlt v
    have hw := hlt w
    by_cases h1 : (v.2 : ℕ) + 1 < n <;> by_cases h2 : (w.2 : ℕ) + 1 < n
    · rw [sf1 v h1, sf1 w h2] at h'; omega
    · rw [sf1 v h1, sf2 w h2] at h'; omega
    · rw [sf2 v h1, sf1 w h2] at h'; omega
    · omega
  let s₀ : C.V ≃ C.V := Equiv.ofBijective sf (Finite.injective_iff_bijective.1 sfi)
  have hs0 : ∀ v, s₀ v = sf v := fun _ => rfl
  have key : ∀ σ τ : C.V ≃ C.V, (∀ x, Function.update P.W last N₀ x (σ x) (τ x) ≠ 0) →
      σ = s₀ ∧ τ = Equiv.refl _ := by
    intro σ τ h
    have hin : ∀ x : C.V, (x.2 : ℕ) + 1 < n →
        ((σ x).2 : ℕ) = x.2 + 1 ∧ ((τ x).2 : ℕ) = x.2 ∨
        ((σ x).2 : ℕ) = x.2 ∧ ((τ x).2 : ℕ) = x.2 + 1 := by
      intro x hx
      have h1 := h x
      have hne : x ≠ last := by rintro rfl; rw [hlast] at hx; omega
      rw [Function.update_of_ne hne, hW] at h1
      have h1 := hX' _ h1
      rw [hmrk, hex _ _ hx, hex _ _ hx, hex _ _ (by omega : (x.2 : ℕ) < n),
        hex _ _ (by omega : (x.2 : ℕ) < n)] at h1
      by_contra hc
      apply h1
      split_ifs <;> simp <;> omega
    have hla : ((τ last).2 : ℕ) = n - 1 := by
      have h1 := h last
      rw [Function.update_self] at h1
      have h1 := hX' _ h1
      rw [hex (n - 1) _ (by omega)] at h1
      by_contra hc
      rw [if_neg hc, mul_zero] at h1
      exact h1 rfl
    have ht : ∀ d, ∀ x : C.V, (x.2 : ℕ) + d = n - 1 → ((τ x).2 : ℕ) = x.2 := by
      intro d
      induction d with
      | zero =>
        intro x hx
        have : x = last := hinj _ _ (by rw [hlast]; omega)
        rw [this, hla, hlast]
      | succ d ih =>
        intro x hx
        rcases hin x (by omega) with h1 | h1
        · exact h1.2
        · exfalso
          have hy : (x.2 : ℕ) + 1 < n := by omega
          have h2 := ih (u (x.2 + 1) hy) (by rw [hu _ hy]; omega)
          rw [hu _ hy] at h2
          have h3 := τ.injective (hinj _ _ (h1.2.trans h2.symm))
          have h4 : (x.2 : ℕ) = x.2 + 1 := congrArg (fun v : C.V => (v.2 : ℕ)) h3
          omega
    have ht' : ∀ x : C.V, ((τ x).2 : ℕ) = x.2 := by
      intro x
      have := hlt x
      exact ht (n - 1 - x.2) x (by omega)
    have hs : ∀ x : C.V, (x.2 : ℕ) + 1 < n → ((σ x).2 : ℕ) = x.2 + 1 := by
      intro x hx
      rcases hin x hx with h1 | h1
      · exact h1.1
      · have := ht' x; omega
    refine ⟨?_, ?_⟩
    · ext1 x
      apply hinj
      rw [hs0]
      by_cases hx : (x.2 : ℕ) + 1 < n
      · rw [hs x hx, sf1 x hx]
      · rw [sf2 x hx]
        by_contra hc
        have h1 := hlt (σ x)
        have hy : ((σ x).2 : ℕ) - 1 < n := by omega
        have h2 := hs (u ((σ x).2 - 1) hy) (by rw [hu _ hy]; omega)
        rw [hu _ hy] at h2
        have h3 := σ.injective (hinj _ _ (h2.trans (by omega : ((σ x).2 : ℕ) - 1 + 1 = (σ x).2)))
        have h4 : ((σ x).2 : ℕ) - 1 = x.2 := congrArg (fun v : C.V => (v.2 : ℕ)) h3
        omega
    · ext1 x
      exact hinj _ _ (ht' x)
  refine Sall_unique _ s₀ (Equiv.refl _) (fun x => ?_) key
  rw [Equiv.refl_apply, hs0]
  by_cases hx : x = last
  · subst hx
    rw [Function.update_self]
    apply hX
    rw [sf2 last (by rw [hlast]; omega), hlast, hex (n - 1) _ (by omega), if_pos rfl, mul_one]
    exact C.ρ_bot y₀ (by omega)
  · rw [Function.update_of_ne hx, hW]
    apply hX
    have hx1 : (x.2 : ℕ) + 1 < n := by
      have := hlt x
      have h1 : (x.2 : ℕ) ≠ n - 1 := fun h => hx (hinj _ _ (by rw [hlast]; exact h))
      omega
    rw [hmrk, sf1 x hx1, hex _ _ hx1, hex _ _ hx1, hex _ _ (by omega : (x.2 : ℕ) < n),
      hex _ _ (by omega : (x.2 : ℕ) < n)]
    simp
end K363
end

section
/-! A faithful character on a cyclic subgroup, and the cyclic case (Lemma 4). -/

namespace K363
open Finset
open scoped Classical

theorem odd_card_of_odd2 {H : Type} [AddCommGroup H] [Fintype H] (ho : Odd2 H) :
    Odd (Fintype.card H) := by
  by_contra h
  have h2 : 2 ∣ Fintype.card H := (Nat.not_odd_iff_even.1 h).two_dvd
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 h2
  have h0 : x + x = 0 := by
    have := addOrderOf_nsmul_eq_zero x
    rwa [hx, two_nsmul] at this
  have := ho x h0
  rw [this, addOrderOf_zero] at hx
  omega

/-- a character faithful on the cyclic subgroup `K` -/
theorem exists_char {H : Type} [AddCommGroup H] [Fintype H] (ho : Odd2 H) (K : AddSubgroup H)
    [IsAddCyclic K] :
    ∃ (k : Type) (_ : Field k) (_ : CharP k 2) (χ : AddChar H k), ∀ x ∈ K, χ x = 1 → x = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k := AlgebraicClosure (ZMod 2)
  haveI : CharP k 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) k).injective 2
  have hodd := odd_card_of_odd2 ho
  have hne : ∀ n, n ∣ Fintype.card H → ((n : ℕ) : k) ≠ 0 := by
    intro n hn h0
    have h2 : 2 ∣ n := (CharP.cast_eq_zero_iff k 2 n).1 h0
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 (h2.trans hn))
  let G := Multiplicative H
  let L : Subgroup G := AddSubgroup.toSubgroup K
  haveI : NeZero ((Monoid.exponent G : ℕ) : k) := ⟨hne _ (by
    have h1 : Monoid.exponent G ∣ Nat.card G := Group.exponent_dvd_nat_card
    have h2 : Nat.card G = Fintype.card H := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_multiplicative H
    rwa [h2] at h1)⟩
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := K)
  let N := addOrderOf g
  have hN : N ∣ Fintype.card H := by
    have h1 : N ∣ Nat.card K := addOrderOf_dvd_natCard g
    have h2 : Nat.card K ∣ Nat.card H := AddSubgroup.card_addSubgroup_dvd_card K
    rw [Nat.card_eq_fintype_card (α := H)] at h2
    exact h1.trans h2
  haveI : NeZero ((N : ℕ) : k) := ⟨hne N hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  have hN0 : N ≠ 0 := by
    rintro h
    exact hne N hN (by rw [h]; simp)
  let ζ' : kˣ := (hζ.isUnit hN0).unit
  have hζ' : (ζ' : k) = ζ := rfl
  let g' : L := ⟨Multiplicative.ofAdd (g : H), g.2⟩
  have hz : ∀ n : ℤ, ((g' ^ n : L) : G) = Multiplicative.ofAdd ((n • g : K) : H) := by
    intro n
    rw [Subgroup.coe_zpow, AddSubgroup.coe_zsmul, ofAdd_zsmul]
  have hg' : ∀ x : L, x ∈ Subgroup.zpowers g' := by
    intro x
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨Multiplicative.toAdd (x : G), x.2⟩)
    refine Subgroup.mem_zpowers_iff.2 ⟨n, Subtype.ext ?_⟩
    rw [hz, hn]; rfl
  have hord : orderOf ζ' = N := by
    rw [← orderOf_units, hζ', ← hζ.eq_orderOf]
  have hogN : orderOf g' = N := by
    apply Nat.dvd_antisymm
    · refine orderOf_dvd_of_pow_eq_one (Subtype.ext ?_)
      have := hz (N : ℤ)
      rw [zpow_natCast] at this
      rw [this, natCast_zsmul, addOrderOf_nsmul_eq_zero]; rfl
    · refine addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext ?_)
      have := hz (orderOf g' : ℤ)
      rw [zpow_natCast, pow_orderOf_eq_one, natCast_zsmul] at this
      exact (Multiplicative.ofAdd.injective this).symm
  let ψ : L →* kˣ := monoidHomOfForallMemZpowers hg' (by rw [hord, hogN])
  have hψ : ψ g' = ζ' := monoidHomOfForallMemZpowers_apply_gen hg' _
  obtain ⟨Φ, hΦ⟩ := MonoidHom.domRestrict_surjective (G := G) (M := k) L ψ
  let χ : AddChar H k :=
    { toFun := fun x => ((Φ (Multiplicative.ofAdd x) : kˣ) : k)
      map_zero_eq_one' := by rw [ofAdd_zero, map_one, Units.val_one]
      map_add_eq_mul' := fun a b => by rw [ofAdd_add, map_mul, Units.val_mul] }
  refine ⟨k, inferInstance, inferInstance, χ, fun x hx h1 => ?_⟩
  have h2 : Φ (Multiplicative.ofAdd x) = 1 := Units.ext h1
  have h3 : ψ ⟨Multiplicative.ofAdd x, hx⟩ = 1 := by
    rw [← hΦ]; exact h2
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg' ⟨Multiplicative.ofAdd x, hx⟩)
  rw [← hn, map_zpow, hψ] at h3
  have h4 : (N : ℤ) ∣ n := by rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.2 h3
  have h5 : g' ^ n = 1 := by
    apply orderOf_dvd_iff_zpow_eq_one.1; rw [hogN]; exact h4
  rw [h5] at hn
  exact (Multiplicative.ofAdd.injective (congrArg Subtype.val hn)).symm

/-- Lemma 4 -/
theorem cyclic_case {H : Type} [AddCommGroup H] [Fintype H] (ho : Odd2 H) (A : Finset H)
    (hA : 3 ≤ A.card) (K : AddSubgroup H)
    [IsAddCyclic K] (hK : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ K) : Rainbow A := by
  obtain ⟨k, _, _, χ, hχ⟩ := exists_char ho K
  obtain ⟨C, hm, -, -, hC⟩ := engine A hA K χ hχ
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
  have hlab : ∀ x ∈ A, (QuotientAddGroup.mk x : H ⧸ K) = QuotientAddGroup.mk a₀ := by
    intro x hx
    refine QuotientAddGroup.eq.2 ?_
    rw [neg_add_eq_sub]; exact hK a₀ ha₀ x hx
  obtain ⟨P, hP⟩ := ham_single C (QuotientAddGroup.mk a₀) (fun y hy => by
      rw [hm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx h
      exact hy (h ▸ hlab x hx))
    (by rw [hm, Finset.filter_true_of_mem hlab]; omega)
  exact hC P hP
end K363
end

section
/-! CHAR `exists_char_sum` (mo-363834, section 4.7): from the faithful character of `exists_char`,
a power `χ0 ^ c` (c prime to |K|) has nonzero sum on F; otherwise the indicator of F along a
generator of K is periodic with period |K|/p (Fourier inversion on ZMod |K|), so F is a union of
J-cosets. -/

namespace K363
open Finset
open scoped Classical

namespace CS

theorem pw_mod {k : Type} [Field k] {N : ℕ} {ζ : k} (hz : ζ ^ N = 1) (n : ℕ) :
    ζ ^ (n % N) = ζ ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n N, pow_add, pow_mul, hz, one_pow, one_mul]

theorem pw_add {k : Type} [Field k] {N : ℕ} [NeZero N] {ζ : k} (hz : ζ ^ N = 1)
    (e f : ZMod N) : ζ ^ (e + f).val = ζ ^ e.val * ζ ^ f.val := by
  rw [ZMod.val_add, pw_mod hz, pow_add]

theorem pw_mul {k : Type} [Field k] {N : ℕ} [NeZero N] {ζ : k} (hz : ζ ^ N = 1)
    (e f : ZMod N) : ζ ^ (e * f).val = (ζ ^ f.val) ^ e.val := by
  rw [ZMod.val_mul, pw_mod hz, ← pow_mul, mul_comm]

theorem sum_val {k : Type} [Field k] {N : ℕ} [NeZero N] (g : ℕ → k) :
    ∑ c : ZMod N, g c.val = ∑ i ∈ range N, g i := by
  refine Finset.sum_nbij (fun c => c.val) ?_ ?_ ?_ ?_
  · intro c _
    exact Finset.mem_range.2 (ZMod.val_lt c)
  · intro c _ c' _ h
    exact ZMod.val_injective N h
  · intro i hi
    refine ⟨(i : ZMod N), Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 hi)
  · intro c _
    rfl

theorem orth {k : Type} [Field k] {N : ℕ} [NeZero N] {ζ : k} (hz : ζ ^ N = 1)
    (hzn : ∀ d : ZMod N, d ≠ 0 → ζ ^ d.val ≠ 1) (d : ZMod N) :
    ∑ c : ZMod N, ζ ^ (c * d).val = if d = 0 then (N : k) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [ZMod.card]
  · rw [if_neg hd]
    simp_rw [pw_mul hz]
    rw [sum_val (fun i => (ζ ^ d.val) ^ i), geom_sum_eq (hzn d hd)]
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow, sub_self, zero_div]

/-- periodicity from vanishing sums on all `c` with `ζ^(c m) ≠ 1` -/
theorem core {k : Type} [Field k] {N : ℕ} [NeZero N] (ζ : k) (hz : ζ ^ N = 1)
    (hzn : ∀ d : ZMod N, d ≠ 0 → ζ ^ d.val ≠ 1) (hN : (N : k) ≠ 0) (a : ZMod N → k)
    (m : ZMod N) (hA : ∀ c : ZMod N, ζ ^ (c * m).val ≠ 1 → ∑ e, a e * ζ ^ (c * e).val = 0) :
    ∀ f, a (f + m) = a f := by
  have hz0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (NeZero.ne N)] at hz
    exact zero_ne_one hz
  have hB : ∀ c : ZMod N, ∑ e, (a (e + m) - a e) * ζ ^ (c * e).val = 0 := by
    intro c
    have hsh : ζ ^ (c * m).val * ∑ e, a (e + m) * ζ ^ (c * e).val =
        ∑ e, a e * ζ ^ (c * e).val := by
      rw [Finset.mul_sum]
      have : ∀ e, ζ ^ (c * m).val * (a (e + m) * ζ ^ (c * e).val) =
          a (e + m) * ζ ^ (c * (e + m)).val := by
        intro e
        rw [mul_add, pw_add hz]
        ring
      simp_rw [this]
      exact Fintype.sum_equiv (Equiv.addRight m) _ (fun e => a e * ζ ^ (c * e).val) (fun e => rfl)
    have hne : ζ ^ (c * m).val ≠ 0 := pow_ne_zero _ hz0
    have key : ζ ^ (c * m).val * ∑ e, (a (e + m) - a e) * ζ ^ (c * e).val = 0 := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, mul_sub, hsh]
      by_cases h1 : ζ ^ (c * m).val = 1
      · rw [h1, one_mul, sub_self]
      · rw [hA c h1, mul_zero, sub_self]
    exact (mul_eq_zero.1 key).resolve_left hne
  intro f
  have inv : ∑ c : ZMod N, ζ ^ (c * (-f)).val * ∑ e, (a (e + m) - a e) * ζ ^ (c * e).val =
      (N : k) * (a (f + m) - a f) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ e, ∑ c : ZMod N, ζ ^ (c * (-f)).val * ((a (e + m) - a e) * ζ ^ (c * e).val) =
        (a (e + m) - a e) * (if e - f = 0 then (N : k) else 0) := by
      intro e
      rw [← orth hz hzn (e - f), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [show c * (e - f) = c * e + c * (-f) by ring, pw_add hz]
      ring
    simp_rw [this]
    rw [Finset.sum_eq_single f]
    · simp [mul_comm]
    · intro e _ he
      rw [if_neg (sub_ne_zero.2 he), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ f) h
  have h0 : (N : k) * (a (f + m) - a f) = 0 := by
    rw [← inv]
    simp [hB]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hN)

end CS
end K363

namespace K363
open Finset
open scoped Classical

namespace CS

theorem char_ne_zero {H k : Type} [AddCommGroup H] [Field k] (χ : AddChar H k) (x : H) :
    χ x ≠ 0 := by
  intro h0
  have := χ.map_add_eq_mul x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
  exact one_ne_zero this

end CS

theorem exists_char_sum {H : Type} [AddCommGroup H] [Fintype H] (ho : Odd2 H)
    (K J : AddSubgroup H) [IsAddCyclic K] {p s : ℕ}
    (hp : p.Prime) (hK : Nat.card K = p ^ s) (hJ : Nat.card J = p) (hJK : J ≤ K)
    (F : Finset H) (hF : ∀ x ∈ F, ∀ y ∈ F, x - y ∈ K)
    (hn : ∃ x ∈ F, ∃ j ∈ J, x + j ∉ F) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k 2) (χ : AddChar H k),
      (∀ x ∈ K, χ x = 1 → x = 0) ∧ ∑ x ∈ F, χ x ≠ 0 := by
  obtain ⟨k, fk, ck, χ0, hχ0⟩ := exists_char ho K
  refine ⟨k, fk, ck, ?_⟩
  obtain ⟨x, hxF, j, hjJ, hxj⟩ := hn
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := K)
  have hs : 1 ≤ s := by
    by_contra h0
    have : s = 0 := by omega
    have h1 := AddSubgroup.card_le_of_le hJK
    rw [hJ, hK, this, pow_zero] at h1
    have := hp.two_le
    omega
  set N := Nat.card K with hNdef
  have hNp : N = p * p ^ (s - 1) := by
    rw [hK, ← pow_succ']
    congr 1
    omega
  have hNpos : 0 < N := by rw [hK]; exact pow_pos hp.pos s
  haveI : NeZero N := ⟨by omega⟩
  set g' : H := (g : H) with hg'
  have hord : addOrderOf g' = N := by
    rw [hg', AddSubgroup.addOrderOf_coe, addOrderOf_eq_card_of_forall_mem_zmultiples hg]
  have f1 : ∀ n : ℕ, n • g' = 0 ↔ N ∣ n := by
    intro n
    rw [← hord]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.symm
  have f2 : ∀ y ∈ K, ∃ e : ZMod N, y = e.val • g' := by
    intro y hy
    have h1 : (⟨y, hy⟩ : K) ∈ AddSubmonoid.multiples g :=
      mem_multiples_iff_mem_zmultiples.2 (hg _)
    obtain ⟨n, hn⟩ := h1
    refine ⟨(n : ZMod N), ?_⟩
    have hn' : n • g' = y := by
      have := congrArg Subtype.val hn
      simpa [hg'] using this
    rw [ZMod.val_natCast, ← hn']
    rw [← hord]
    exact (mod_addOrderOf_nsmul g' n).symm
  set ζ := χ0 g' with hζ
  have hgK : g' ∈ K := g.2
  have f3 : ∀ n : ℕ, ζ ^ n = 1 ↔ N ∣ n := by
    intro n
    rw [hζ, ← AddChar.map_nsmul_eq_pow, ← f1]
    constructor
    · exact hχ0 _ (AddSubgroup.nsmul_mem K hgK n)
    · intro h0
      rw [h0, AddChar.map_zero_eq_one]
  have hzN : ζ ^ N = 1 := (f3 N).2 dvd_rfl
  have hzn : ∀ d : ZMod N, d ≠ 0 → ζ ^ d.val ≠ 1 := by
    intro d hd h1
    have h2 := Nat.eq_zero_of_dvd_of_lt ((f3 _).1 h1) (ZMod.val_lt d)
    exact hd ((ZMod.val_eq_zero d).1 h2)
  have hN0 : (N : k) ≠ 0 := by
    intro h0
    have h2 : 2 ∣ N := (CharP.cast_eq_zero_iff k 2 N).1 h0
    have h3 : N ∣ Fintype.card H := by
      have := AddSubgroup.card_addSubgroup_dvd_card K
      rwa [Nat.card_eq_fintype_card (α := H)] at this
    exact (Nat.not_even_iff_odd.2 (odd_card_of_odd2 ho)) (even_iff_two_dvd.2 (h2.trans h3))
  let a : ZMod N → k := fun e => if x + e.val • g' ∈ F then 1 else 0
  set M := p ^ (s - 1) with hMdef
  have hMN : M < N := by
    rw [hNp]
    have := hp.two_le
    have : 0 < M := pow_pos hp.pos _
    nlinarith
  let m : ZMod N := (M : ZMod N)
  have hmv : m.val = M := ZMod.val_cast_of_lt hMN
  -- the sum over `F` through the index map
  have hsum : ∀ cv : ℕ, ∑ y ∈ F, χ0 y ^ cv =
      χ0 x ^ cv * ∑ e : ZMod N, a e * (ζ ^ e.val) ^ cv := by
    intro cv
    rw [Finset.mul_sum]
    have e1 : ∀ e : ZMod N, χ0 x ^ cv * (a e * (ζ ^ e.val) ^ cv) =
        if x + e.val • g' ∈ F then χ0 (x + e.val • g') ^ cv else 0 := by
      intro e
      simp only [a]
      split_ifs
      · rw [one_mul, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, mul_pow]
      · rw [zero_mul, mul_zero]
    simp_rw [e1]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij (fun e => x + e.val • g') ?_ ?_ ?_ ?_
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · intro e _ e' _ he
      have h1 : e.val • g' = e'.val • g' := add_left_cancel he
      rw [nsmul_eq_nsmul_iff_modEq, hord] at h1
      exact ZMod.val_injective N (Nat.ModEq.eq_of_lt_of_lt h1 (ZMod.val_lt e) (ZMod.val_lt e'))
    · intro y hy
      obtain ⟨e, he⟩ := f2 (y - x) (hF y (Finset.mem_coe.1 hy) x hxF)
      refine ⟨e, ?_, ?_⟩
      · rw [Finset.coe_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← he, add_sub_cancel]
        exact Finset.mem_coe.1 hy
      · show x + e.val • g' = y
        rw [← he, add_sub_cancel]
    · intro e _
      rfl
  by_cases hex : ∃ c : ZMod N, ζ ^ (c * m).val ≠ 1 ∧ ∑ e, a e * ζ ^ (c * e).val ≠ 0
  · obtain ⟨c, hc1, hc2⟩ := hex
    have hpc : ¬ p ∣ c.val := by
      rintro ⟨t, ht⟩
      apply hc1
      rw [ZMod.val_mul, hmv, ht, show p * t * M = t * N by rw [hNp]; ring, Nat.mul_mod_left,
        pow_zero]
    have hcop : Nat.Coprime c.val (p ^ s) := by
      exact Nat.Coprime.pow_right s (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpc))
    refine ⟨χ0 ^ c.val, ?_, ?_⟩
    · intro y hy h1
      rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow] at h1
      have h2 := hχ0 _ (AddSubgroup.nsmul_mem K hy _) h1
      have h3 : addOrderOf y ∣ c.val := addOrderOf_dvd_of_nsmul_eq_zero h2
      have h4 : addOrderOf y ∣ N := by
        have := addOrderOf_dvd_natCard (⟨y, hy⟩ : K)
        rwa [← AddSubgroup.addOrderOf_coe] at this
      have h4' : addOrderOf y ∣ p ^ s := by
        rw [← hK]
        exact h4
      have h5 : addOrderOf y ∣ Nat.gcd c.val (p ^ s) := Nat.dvd_gcd h3 h4'
      rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h5
      exact h5
    · simp_rw [AddChar.pow_apply]
      rw [hsum c.val]
      refine mul_ne_zero (pow_ne_zero _ (CS.char_ne_zero χ0 x)) ?_
      have e2 : ∀ e : ZMod N, (ζ ^ e.val) ^ c.val = ζ ^ (c * e).val := by
        intro e
        rw [CS.pw_mul hzN]
      simp_rw [e2]
      exact hc2
  · exfalso
    push Not at hex
    have per := CS.core ζ hzN hzn hN0 a m hex
    have iter : ∀ t : ℕ, ∀ f, a (f + t • m) = a f := by
      intro t
      induction t with
      | zero => intro f; simp
      | succ t ih =>
        intro f
        rw [succ_nsmul, ← add_assoc, per, ih]
    obtain ⟨e, he⟩ := f2 j (hJK hjJ)
    have hpj : p • j = 0 := by
      have h1 := addOrderOf_dvd_natCard (⟨j, hjJ⟩ : J)
      rw [← AddSubgroup.addOrderOf_coe, hJ] at h1
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
    have hMe : M ∣ e.val := by
      rw [he, ← mul_nsmul', f1] at hpj
      have h2 : p * M ∣ p * e.val := by
        rw [← hNp]
        exact hpj
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos h2
    obtain ⟨t, ht⟩ := hMe
    have het : e = t • m := by
      rw [nsmul_eq_mul]
      have : ((t : ℕ) : ZMod N) * m = ((M * t : ℕ) : ZMod N) := by
        simp only [m]
        push_cast
        ring
      rw [this, ← ht, ZMod.natCast_zmod_val]
    have h0 : a 0 = 1 := by
      simp [a, hxF]
    have h1 : a e = 0 := by
      simp only [a]
      rw [if_neg]
      rw [← he]
      exact hxj
    have := iter t 0
    rw [zero_add, ← het, h0, h1] at this
    exact zero_ne_one this

end K363
end

section
/-! LIFT: Lemma 2 of the paper. -/

namespace K363
open Finset
open scoped Classical

section Lift
variable {H : Type} [AddCommGroup H] [Fintype H]

/-! ### The fibre and image definitions -/

/-- fibre of `A` over `y` -/
noncomputable def Fib (A : Finset H) (K : AddSubgroup H) (y : H ⧸ K) : Finset H :=
  A.filter fun x => (QuotientAddGroup.mk x : H ⧸ K) = y
/-- image of `A` -/
noncomputable def Img (A : Finset H) (K : AddSubgroup H) : Finset (H ⧸ K) :=
  A.image QuotientAddGroup.mk

/-! ### Enumerations: from and to `Rainbow` -/

private lemma cast_ne_zero_Lift {n a : ℕ} [NeZero n] (ha : 0 < a) (han : a < n) :
    ((a : ℕ) : ZMod n) ≠ 0 := by
  intro hc
  have h := congrArg ZMod.val hc
  rw [ZMod.val_cast_of_lt han, ZMod.val_zero] at h
  omega

private lemma shift_Lift {n : ℕ} [NeZero n] (c d : ZMod n) (hd : d = 1 ∨ d = -1) :
    (∀ i < n, ∀ j < n, c + (i : ZMod n) * d = c + (j : ZMod n) * d → i = j) ∧
      (∀ z, ∃ i < n, c + (i : ZMod n) * d = z) := by
  have hdd : d * d = 1 := by rcases hd with rfl | rfl <;> ring
  constructor
  · intro i hi j hj h
    have h1 : (i : ZMod n) * d = (j : ZMod n) * d := add_left_cancel h
    have h2 : (i : ZMod n) = (j : ZMod n) := by
      have h3 := congrArg (fun x : ZMod n => x * d) h1
      simpa [mul_assoc, hdd] using h3
    have h4 := congrArg ZMod.val h2
    rwa [ZMod.val_cast_of_lt hi, ZMod.val_cast_of_lt hj] at h4
  · intro z
    refine ⟨(((z - c) * d)).val, ZMod.val_lt _, ?_⟩
    rw [ZMod.natCast_rightInverse ((z - c) * d), mul_assoc, hdd, mul_one]
    ring

lemma unpack {G : Type*} [AddCommGroup G] {D : Finset G} (hD : 0 < D.card)
    (hr : Rainbow D) :
    ∃ g : ZMod D.card → G, (∀ y, y ∈ D ↔ ∃ z, g z = y) ∧ Function.Injective g ∧
      Function.Injective (fun z => g z + g (z + 1)) := by
  have : NeZero D.card := ⟨by omega⟩
  obtain ⟨f, hf⟩ := hr
  have key : ∀ z : ZMod D.card, (ZMod.finEquiv D.card).symm (z + 1)
      = finRotate D.card ((ZMod.finEquiv D.card).symm z) := by
    intro z
    rw [finRotate_apply, map_add, map_one]
  refine ⟨fun z => (f ((ZMod.finEquiv D.card).symm z) : G), ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy
      exact ⟨ZMod.finEquiv D.card (f.symm ⟨y, hy⟩), by simp⟩
    · rintro ⟨z, rfl⟩
      exact (f _).2
  · intro z z' h
    exact (ZMod.finEquiv D.card).symm.injective (f.injective (Subtype.coe_injective h))
  · intro z z' h
    simp only [key] at h
    exact (ZMod.finEquiv D.card).symm.injective (hf h)

/-- a cyclic enumeration of `A` with distinct adjacent sums IS a rainbow ordering -/
lemma pack {A : Finset H} (hN : 0 < A.card) (q : ℕ → H)
    (hcov : ∀ y, y ∈ A ↔ ∃ j < A.card, q j = y)
    (hinj : ∀ i < A.card, ∀ j < A.card, q i = q j → i = j)
    (hper : q A.card = q 0)
    (hcol : ∀ i < A.card, ∀ j < A.card, q i + q (i + 1) = q j + q (j + 1) → i = j) :
    Rainbow A := by
  have : NeZero A.card := ⟨by omega⟩
  set e : Fin A.card → A := fun i => ⟨q i, (hcov _).mpr ⟨i, i.isLt, rfl⟩⟩ with he
  have hei : Function.Injective e := by
    intro i j h
    have h1 : q i = q j := congrArg Subtype.val h
    exact Fin.ext (hinj i i.isLt j j.isLt h1)
  have hb : Function.Bijective e :=
    (Fintype.bijective_iff_injective_and_card e).mpr ⟨hei, by simp⟩
  have hrot : ∀ i : Fin A.card, q ((finRotate A.card i : Fin A.card) : ℕ) = q ((i : ℕ) + 1) := by
    intro i
    have h1 : ((finRotate A.card i : Fin A.card) : ℕ) = ((i : ℕ) + 1) % A.card := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [h1]
    rcases Nat.lt_or_ge ((i : ℕ) + 1) A.card with h | h
    · rw [Nat.mod_eq_of_lt h]
    · have h2 : (i : ℕ) + 1 = A.card := by have := i.isLt; omega
      rw [h2, Nat.mod_self, ← h2] at *
      exact hper.symm ▸ rfl
  refine ⟨Equiv.ofBijective e hb, ?_⟩
  intro i j h
  simp only [Equiv.ofBijective_apply, he, hrot] at h
  exact Fin.ext (hcol i i.isLt j j.isLt h)

/-! ### Odd order passes to quotients -/

private lemma no_two (ho : Odd2 H) : ¬ (2 ∣ Nat.card H) := by
  intro hdvd
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2
    (by simpa [Nat.card_eq_fintype_card] using hdvd)
  have h0 : x + x = 0 := by
    have h := (addOrderOf_dvd_iff_nsmul_eq_zero (n := 2) (x := x)).mp (hx ▸ dvd_rfl)
    simpa [two_nsmul] using h
  rw [ho x h0] at hx
  simp at hx

private lemma odd2_of_no_two {G : Type*} [AddCommGroup G] [Fintype G]
    (h : ¬ (2 ∣ Nat.card G)) : Odd2 G := by
  intro y hy
  have h2 : addOrderOf y ∣ 2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, two_nsmul]
    exact hy
  have hc : addOrderOf y ∣ Nat.card G := addOrderOf_dvd_natCard y
  rcases (Nat.prime_two.eq_one_or_self_of_dvd _ h2) with h1 | h1
  · have := (addOrderOf_dvd_iff_nsmul_eq_zero (n := 1) (x := y)).mp (h1 ▸ dvd_rfl)
    simpa using this
  · exact absurd (h1 ▸ hc) h

lemma oddQuot (ho : Odd2 H) (K : AddSubgroup H) : Odd2 (H ⧸ K) := by
  refine odd2_of_no_two ?_
  intro h2
  exact no_two ho (h2.trans ⟨Nat.card K, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K⟩)


/-- every three-point set is a rainbow triangle: this is why part (3) of Lemma 2 needs no
hypothesis on its two fibres -/
lemma rainbow_three {F : Finset H} (h3 : F.card = 3) : Rainbow F := by
  obtain ⟨a, c, d, hac, had, hcd, hF⟩ := Finset.card_eq_three.mp h3
  set q : ℕ → H := fun j => if j = 0 then a else if j = 1 then c else if j = 2 then d else a
    with hqdef
  have hq0 : q 0 = a := by simp [hqdef]
  have hq1 : q 1 = c := by simp [hqdef]
  have hq2 : q 2 = d := by simp [hqdef]
  have hq3 : q 3 = a := by simp [hqdef]
  refine pack (by omega) q ?_ ?_ ?_ ?_
  · intro y
    rw [h3, hF]
    constructor
    · intro hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨0, by omega, hq0⟩
      · exact ⟨1, by omega, hq1⟩
      · exact ⟨2, by omega, hq2⟩
    · rintro ⟨j, hj, hjy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [hq0] at hjy
        exact Or.inl hjy.symm
      · rw [hq1] at hjy
        exact Or.inr (Or.inl hjy.symm)
      · rw [hq2] at hjy
        exact Or.inr (Or.inr hjy.symm)
  · rw [h3]
    intro i hi j hj hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rfl
      · rw [hq0, hq1] at hij
        exact absurd hij hac
      · rw [hq0, hq2] at hij
        exact absurd hij had
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [hq1, hq0] at hij
        exact absurd hij.symm hac
      · rfl
      · rw [hq1, hq2] at hij
        exact absurd hij hcd
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [hq2, hq0] at hij
        exact absurd hij.symm had
      · rw [hq2, hq1] at hij
        exact absurd hij.symm hcd
      · rfl
  · rw [h3, hq3, hq0]
  · rw [h3]
    intro i hi j hj hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exfalso
        rw [hq0, hq1, hq2] at hij
        exact had (add_right_cancel (b := c) (by rw [hij, add_comm c d]))
      · exfalso
        rw [hq0, hq1, hq2, hq3] at hij
        exact hcd (add_right_cancel (b := a) (by rw [add_comm c a, hij]))
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exfalso
        rw [hq0, hq1, hq2] at hij
        exact had (add_right_cancel (b := c) (by rw [← hij, add_comm c d]))
      · rfl
      · exfalso
        rw [hq1, hq2, hq3] at hij
        exact hac (add_right_cancel (b := d) (by rw [hij, add_comm d a]))
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exfalso
        rw [hq0, hq1, hq2, hq3] at hij
        exact hcd (add_right_cancel (b := a) (by rw [add_comm c a, ← hij]))
      · exfalso
        rw [hq1, hq2, hq3] at hij
        exact hac (add_right_cancel (b := d) (by rw [← hij, add_comm d a]))
      · rfl

/-! ### Paths inside a fibre -/

/-- `r` enumerates `F` in a line: all points once, all `F.card - 1` adjacent sums distinct -/
def PathOn (F : Finset H) (r : ℕ → H) : Prop :=
  (∀ y, y ∈ F ↔ ∃ j < F.card, r j = y) ∧
    (∀ i < F.card, ∀ j < F.card, r i = r j → i = j) ∧
      (∀ i, i + 1 < F.card → ∀ j, j + 1 < F.card → r i + r (i + 1) = r j + r (j + 1) → i = j)

/-- singletons, pairs, and sets carrying a rainbow cycle all have such a line -/
lemma fibpath (F : Finset H) (hpos : 0 < F.card)
    (hF : 3 ≤ F.card → Rainbow F) : ∃ r : ℕ → H, PathOn F r := by
  rcases Nat.lt_or_ge F.card 3 with hc | hc
  · rcases (show F.card = 1 ∨ F.card = 2 by omega) with h | h
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
      subst hx
      refine ⟨fun _ => x, ?_, ?_, ?_⟩
      · intro z
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨0, by omega, rfl⟩
        · rintro ⟨j, _, hj⟩
          exact hj.symm
      · intro i hi j hj _
        omega
      · intro i hi j hj _
        omega
    · obtain ⟨x, y, hxy, hF2⟩ := Finset.card_eq_two.mp h
      subst hF2
      refine ⟨fun j => if j = 0 then x else y, ?_, ?_, ?_⟩
      · intro z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, by omega, by simp⟩
          · exact ⟨1, by omega, by simp⟩
        · rintro ⟨j, hj, hjz⟩
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
          · simp only [if_pos rfl] at hjz
            exact Or.inl hjz.symm
          · simp only [if_neg one_ne_zero] at hjz
            exact Or.inr hjz.symm
      · intro i hi j hj hij
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
            simp_all
      · intro i hi j hj _
        omega
  · -- at least three points: cut the rainbow cycle open
    have : NeZero F.card := ⟨by omega⟩
    obtain ⟨g, hmem, hgi, hci⟩ := unpack hpos (hF hc)
    have hcast : ∀ j : ℕ, ((j : ZMod F.card)) = (0 : ZMod F.card) + (j : ZMod F.card) * 1 := by
      intro j; ring
    refine ⟨fun j => g (j : ZMod F.card), ?_, ?_, ?_⟩
    · intro y
      rw [hmem y]
      constructor
      · rintro ⟨z, rfl⟩
        obtain ⟨i, hi, hiz⟩ := (shift_Lift (0 : ZMod F.card) 1 (Or.inl rfl)).2 z
        refine ⟨i, hi, ?_⟩
        show g (i : ZMod F.card) = g z
        rw [hcast i, hiz]
      · rintro ⟨j, _, hj⟩
        exact ⟨_, hj⟩
    · intro i hi j hj hij
      replace hij : g (i : ZMod F.card) = g (j : ZMod F.card) := hij
      refine (shift_Lift (0 : ZMod F.card) 1 (Or.inl rfl)).1 i hi j hj ?_
      rw [← hcast, ← hcast]
      exact hgi hij
    · intro i hi j hj hij
      replace hij : g (i : ZMod F.card) + g ((i + 1 : ℕ) : ZMod F.card)
          = g (j : ZMod F.card) + g ((j + 1 : ℕ) : ZMod F.card) := hij
      refine (shift_Lift (0 : ZMod F.card) 1 (Or.inl rfl)).1 i (by omega) j (by omega) ?_
      rw [← hcast, ← hcast]
      refine hci ?_
      have e : ∀ l : ℕ, ((l + 1 : ℕ) : ZMod F.card) = (l : ZMod F.card) + 1 := by
        intro l; push_cast; ring
      simpa only [e] using hij

/-- the reversed line -/
lemma path_rev {F : Finset H} {r : ℕ → H} (h : PathOn F r) :
    PathOn F (fun j => r (F.card - 1 - j)) := by
  obtain ⟨hcov, hinj, hcol⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [hcov y]
    constructor
    · rintro ⟨j, hj, hjy⟩
      refine ⟨F.card - 1 - j, by omega, ?_⟩
      show r (F.card - 1 - (F.card - 1 - j)) = y
      rw [show F.card - 1 - (F.card - 1 - j) = j by omega]
      exact hjy
    · rintro ⟨j, hj, hjy⟩
      exact ⟨F.card - 1 - j, by omega, hjy⟩
  · intro i hi j hj hij
    replace hij : r (F.card - 1 - i) = r (F.card - 1 - j) := hij
    have := hinj (F.card - 1 - i) (by omega) (F.card - 1 - j) (by omega) hij
    omega
  · intro i hi j hj hij
    replace hij : r (F.card - 1 - i) + r (F.card - 1 - (i + 1))
        = r (F.card - 1 - j) + r (F.card - 1 - (j + 1)) := hij
    rw [show F.card - 1 - i = (F.card - 1 - (i + 1)) + 1 by omega,
      show F.card - 1 - j = (F.card - 1 - (j + 1)) + 1 by omega, add_comm (r _) (r _),
      add_comm (r (F.card - 1 - (j + 1) + 1)) (r _)] at hij
    have := hcol (F.card - 1 - (i + 1)) (by omega) (F.card - 1 - (j + 1)) (by omega) hij
    omega


/-- walking a rainbow cycle from a chosen start: the ℕ-indexed cyclic enumeration -/
lemma mkcyc {G : Type*} [AddCommGroup G] {D : Finset G} (hD : 0 < D.card)
    (g : ZMod D.card → G) (hmem : ∀ y, y ∈ D ↔ ∃ z, g z = y) (hgi : Function.Injective g)
    (hci : Function.Injective (fun z => g z + g (z + 1))) (z0 : ZMod D.card) :
    ∃ p : ℕ → G, p 0 = g z0 ∧ p D.card = g z0 ∧ (∀ y, y ∈ D ↔ ∃ j < D.card, p j = y) ∧
      (∀ i < D.card, ∀ j < D.card, p i = p j → i = j) ∧
      (∀ i < D.card, p i + p (i + 1) = g (z0 + (i : ZMod D.card)) + g (z0 + (i : ZMod D.card) + 1)) ∧
      (∀ i < D.card, ∀ j < D.card, p i + p (i + 1) = p j + p (j + 1) → i = j) := by
  have : NeZero D.card := ⟨by omega⟩
  have hc1 : ∀ l : ℕ, ((l + 1 : ℕ) : ZMod D.card) = (l : ZMod D.card) + 1 := by
    intro l; push_cast; ring
  have hmul : ∀ l : ℕ, z0 + (l : ZMod D.card) = z0 + (l : ZMod D.card) * 1 := by
    intro l; ring
  refine ⟨fun j => g (z0 + (j : ZMod D.card)), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ZMod.natCast_self, add_zero]
  · intro y
    rw [hmem y]
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨i, hi, hiz⟩ := (shift_Lift z0 1 (Or.inl rfl)).2 z
      refine ⟨i, hi, ?_⟩
      show g (z0 + (i : ZMod D.card)) = g z
      rw [hmul i, hiz]
    · rintro ⟨j, _, hj⟩
      exact ⟨_, hj⟩
  · intro i hi j hj hij
    replace hij : g (z0 + (i : ZMod D.card)) = g (z0 + (j : ZMod D.card)) := hij
    refine (shift_Lift z0 1 (Or.inl rfl)).1 i hi j hj ?_
    rw [← hmul, ← hmul]
    exact hgi hij
  · intro i _
    show g (z0 + (i : ZMod D.card)) + g (z0 + ((i + 1 : ℕ) : ZMod D.card)) = _
    rw [hc1 i, ← add_assoc]
  · intro i hi j hj hij
    replace hij : g (z0 + (i : ZMod D.card)) + g (z0 + ((i + 1 : ℕ) : ZMod D.card))
        = g (z0 + (j : ZMod D.card)) + g (z0 + ((j + 1 : ℕ) : ZMod D.card)) := hij
    rw [hc1 i, hc1 j, ← add_assoc, ← add_assoc] at hij
    refine (shift_Lift z0 1 (Or.inl rfl)).1 i hi j hj ?_
    rw [← hmul, ← hmul]
    exact hci hij

/-- a spanning line of a fibre avoiding one prescribed colour -/
lemma fibpath_avoid (F : Finset H) (hc3 : 3 ≤ F.card) (hR : Rainbow F) (c : H) :
    ∃ r : ℕ → H, PathOn F r ∧ ∀ i, i + 1 < F.card → r i + r (i + 1) ≠ c := by
  have hpos : 0 < F.card := by omega
  have : NeZero F.card := ⟨by omega⟩
  obtain ⟨g, hmem, hgi, hci⟩ := unpack hpos hR
  by_cases hc : ∃ z, g z + g (z + 1) = c
  · obtain ⟨z, hz⟩ := hc
    obtain ⟨p, _, _, hcov, hinj, hcolval, hcol⟩ := mkcyc hpos g hmem hgi hci (z + 1)
    refine ⟨p, ⟨hcov, hinj, fun i hi j hj hij => hcol i (by omega) j (by omega) hij⟩, ?_⟩
    intro i hi hceq
    rw [hcolval i (by omega), ← hz] at hceq
    have hz1 : z + 1 + (i : ZMod F.card) = z := hci hceq
    have hzero : ((i + 1 : ℕ) : ZMod F.card) = 0 := by
      have e : ((i + 1 : ℕ) : ZMod F.card) = (i : ZMod F.card) + 1 := by push_cast; ring
      rw [e]
      linear_combination hz1
    exact cast_ne_zero_Lift (n := F.card) (a := i + 1) (by omega) (by omega) hzero
  · push_neg at hc
    obtain ⟨p, _, _, hcov, hinj, hcolval, hcol⟩ := mkcyc hpos g hmem hgi hci 0
    refine ⟨p, ⟨hcov, hinj, fun i hi j hj hij => hcol i (by omega) j (by omega) hij⟩, ?_⟩
    intro i hi hceq
    rw [hcolval i (by omega)] at hceq
    exact hc _ hceq

/-! ### Gluing two fibres along the two joining edges -/

private lemma glue2 (ho : Odd2 H) {A : Finset H} {K : AddSubgroup H} {y₁ y₂ : H ⧸ K}
    (h12 : y₁ ≠ y₂)
    (hA : ∀ x ∈ A, (QuotientAddGroup.mk x : H ⧸ K) = y₁ ∨ (QuotientAddGroup.mk x : H ⧸ K) = y₂)
    (r s : ℕ → H) (hr : PathOn (Fib A K y₁) r) (hs : PathOn (Fib A K y₂) s)
    (h1 : 1 ≤ (Fib A K y₁).card) (h2 : 2 ≤ (Fib A K y₂).card)
    (hjoin : r ((Fib A K y₁).card - 1) + s 0 ≠ s ((Fib A K y₂).card - 1) + r 0) :
    Rainbow A := by
  obtain ⟨hcov1, hinj1, hcol1⟩ := hr
  obtain ⟨hcov2, hinj2, hcol2⟩ := hs
  set m := (Fib A K y₁).card with hmdef
  set n := (Fib A K y₂).card with hndef
  have hsub1 : Fib A K y₁ ⊆ A := Finset.filter_subset _ _
  have hsub2 : Fib A K y₂ ⊆ A := Finset.filter_subset _ _
  have hpi1 : ∀ x ∈ Fib A K y₁, (QuotientAddGroup.mk x : H ⧸ K) = y₁ := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hpi2 : ∀ x ∈ Fib A K y₂, (QuotientAddGroup.mk x : H ⧸ K) = y₂ := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hcard : A.card = m + n := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x => (QuotientAddGroup.mk x : H ⧸ K)) (s := A) (t := {y₁, y₂})
      (fun x hx => by simpa [Finset.mem_insert] using hA x hx)
    rw [h, Finset.sum_pair h12]
    rfl
  set q : ℕ → H := fun j => if j < m then r j else if j < m + n then s (j - m) else r 0 with hqdef
  have hq1 : ∀ j, j < m → q j = r j := by
    intro j hj
    simp only [hqdef, if_pos hj]
  have hq2 : ∀ j, m ≤ j → j < m + n → q j = s (j - m) := by
    intro j hj1 hj2
    simp only [hqdef, if_neg (Nat.not_lt.mpr hj1), if_pos hj2]
  have hqN : q (m + n) = r 0 := by
    simp only [hqdef, if_neg (by omega : ¬ (m + n < m)), if_neg (by omega : ¬ (m + n < m + n))]
  have hmem1 : ∀ j, j < m → r j ∈ Fib A K y₁ := fun j hj => (hcov1 _).mpr ⟨j, hj, rfl⟩
  have hmem2 : ∀ j, j < n → s j ∈ Fib A K y₂ := fun j hj => (hcov2 _).mpr ⟨j, hj, rfl⟩
  have hpiq1 : ∀ j, j < m → (QuotientAddGroup.mk (q j) : H ⧸ K) = y₁ := by
    intro j hj
    rw [hq1 j hj]
    exact hpi1 _ (hmem1 j hj)
  have hpiq2 : ∀ j, m ≤ j → j < m + n → (QuotientAddGroup.mk (q j) : H ⧸ K) = y₂ := by
    intro j hj1 hj2
    rw [hq2 j hj1 hj2]
    exact hpi2 _ (hmem2 _ (by omega))
  have hpiqN : (QuotientAddGroup.mk (q (m + n)) : H ⧸ K) = y₁ := by
    rw [hqN]
    exact hpi1 _ (hmem1 0 (by omega))
  -- the three hues are pairwise distinct
  have hoq : Odd2 (H ⧸ K) := oddQuot ho K
  have hd1 : y₁ + y₁ ≠ y₁ + y₂ := fun h => h12 (add_left_cancel h)
  have hd1' : y₁ + y₁ ≠ y₂ + y₁ := fun h => h12 (add_right_cancel h)
  have hd3 : y₁ + y₂ ≠ y₂ + y₂ := fun h => h12 (add_right_cancel h)
  have hd3' : y₂ + y₂ ≠ y₂ + y₁ := fun h => (h12 (add_left_cancel h).symm)
  have hd2 : y₁ + y₁ ≠ y₂ + y₂ := by
    intro h
    apply h12
    have e : (y₁ - y₂) + (y₁ - y₂) = (y₁ + y₁) - (y₂ + y₂) := by abel
    rw [h, sub_self] at e
    exact sub_eq_zero.mp (hoq _ e)
  -- the hue of each colour
  have hueA : ∀ i, i + 1 < m → (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K) = y₁ + y₁ := by
    intro i hi
    rw [QuotientAddGroup.mk_add, hpiq1 i (by omega), hpiq1 (i + 1) hi]
  have hueB : (QuotientAddGroup.mk (q (m - 1) + q (m - 1 + 1)) : H ⧸ K) = y₁ + y₂ := by
    rw [QuotientAddGroup.mk_add, hpiq1 (m - 1) (by omega), show m - 1 + 1 = m by omega,
      hpiq2 m (le_refl m) (by omega)]
  have hueC : ∀ i, m ≤ i → i + 1 < m + n →
      (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K) = y₂ + y₂ := by
    intro i hi1 hi2
    rw [QuotientAddGroup.mk_add, hpiq2 i hi1 (by omega), hpiq2 (i + 1) (by omega) hi2]
  have hueD : (QuotientAddGroup.mk (q (m + n - 1) + q (m + n - 1 + 1)) : H ⧸ K) = y₂ + y₁ := by
    rw [QuotientAddGroup.mk_add, hpiq2 (m + n - 1) (by omega) (by omega), show m + n - 1 + 1 = m + n by omega,
      hpiqN]
  -- the two joining colours, explicitly
  have hjB : q (m - 1) + q (m - 1 + 1) = r (m - 1) + s 0 := by
    rw [hq1 (m - 1) (by omega), show m - 1 + 1 = m by omega, hq2 m (le_refl m) (by omega),
      Nat.sub_self]
  have hjD : q (m + n - 1) + q (m + n - 1 + 1) = s (n - 1) + r 0 := by
    rw [hq2 (m + n - 1) (by omega) (by omega), show m + n - 1 + 1 = m + n by omega, hqN,
      show m + n - 1 - m = n - 1 by omega]
  refine pack (by omega) q ?_ ?_ ?_ ?_
  · -- covering
    intro y
    rw [hcard]
    constructor
    · intro hy
      rcases hA y hy with h | h
      · obtain ⟨j, hj, hjy⟩ := (hcov1 y).mp (Finset.mem_filter.mpr ⟨hy, h⟩)
        exact ⟨j, by omega, by rw [hq1 j hj]; exact hjy⟩
      · obtain ⟨j, hj, hjy⟩ := (hcov2 y).mp (Finset.mem_filter.mpr ⟨hy, h⟩)
        refine ⟨m + j, by omega, ?_⟩
        rw [hq2 (m + j) (by omega) (by omega), show m + j - m = j by omega]
        exact hjy
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j m with h | h
      · rw [hq1 j h]
        exact hsub1 (hmem1 j h)
      · rw [hq2 j h hj]
        exact hsub2 (hmem2 _ (by omega))
  · -- injectivity
    rw [hcard]
    intro i hi j hj hij
    rcases Nat.lt_or_ge i m with hi1 | hi1 <;> rcases Nat.lt_or_ge j m with hj1 | hj1
    · rw [hq1 i hi1, hq1 j hj1] at hij
      exact hinj1 i hi1 j hj1 hij
    · exfalso
      have e1 := hpiq1 i hi1
      have e2 := hpiq2 j hj1 hj
      rw [hij, e2] at e1
      exact h12 e1.symm
    · exfalso
      have e1 := hpiq1 j hj1
      have e2 := hpiq2 i hi1 hi
      rw [← hij, e2] at e1
      exact h12 e1.symm
    · rw [hq2 i hi1 hi, hq2 j hj1 hj] at hij
      have := hinj2 (i - m) (by omega) (j - m) (by omega) hij
      omega
  · -- closing up
    rw [hcard, hqN, hq1 0 (by omega)]
  · -- all colours distinct
    rw [hcard]
    intro i hi j hj hcij
    have hh : (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K)
        = (QuotientAddGroup.mk (q j + q (j + 1)) : H ⧸ K) := by rw [hcij]
    rcases (show i + 1 < m ∨ i + 1 = m ∨ (m ≤ i ∧ i + 1 < m + n) ∨ i + 1 = m + n by omega)
      with hi1 | hi1 | hi1 | hi1 <;>
      rcases (show j + 1 < m ∨ j + 1 = m ∨ (m ≤ j ∧ j + 1 < m + n) ∨ j + 1 = m + n by omega)
        with hj1 | hj1 | hj1 | hj1
    -- (A, *)
    · rw [hq1 i (by omega), hq1 (i + 1) hi1, hq1 j (by omega), hq1 (j + 1) hj1] at hcij
      exact hcol1 i hi1 j hj1 hcij
    · rw [hueA i hi1, show j = m - 1 by omega, hueB] at hh
      exact absurd hh hd1
    · rw [hueA i hi1, hueC j hj1.1 hj1.2] at hh
      exact absurd hh hd2
    · rw [hueA i hi1, show j = m + n - 1 by omega, hueD] at hh
      exact absurd hh hd1'
    -- (B, *)
    · rw [show i = m - 1 by omega, hueB, hueA j hj1] at hh
      exact absurd hh.symm hd1
    · omega
    · rw [show i = m - 1 by omega, hueB, hueC j hj1.1 hj1.2] at hh
      exact absurd hh hd3
    · exfalso
      rw [show i = m - 1 by omega, show j = m + n - 1 by omega, hjB, hjD] at hcij
      exact hjoin hcij
    -- (C, *)
    · rw [hueC i hi1.1 hi1.2, hueA j hj1] at hh
      exact absurd hh.symm hd2
    · rw [hueC i hi1.1 hi1.2, show j = m - 1 by omega, hueB] at hh
      exact absurd hh.symm hd3
    · rw [hq2 i hi1.1 (by omega), hq2 (i + 1) (by omega) hi1.2, hq2 j hj1.1 (by omega),
        hq2 (j + 1) (by omega) hj1.2, show i + 1 - m = (i - m) + 1 by omega,
        show j + 1 - m = (j - m) + 1 by omega] at hcij
      have := hcol2 (i - m) (by omega) (j - m) (by omega) hcij
      omega
    · rw [hueC i hi1.1 hi1.2, show j = m + n - 1 by omega, hueD] at hh
      exact absurd hh hd3'
    -- (D, *)
    · rw [show i = m + n - 1 by omega, hueD, hueA j hj1] at hh
      exact absurd hh.symm hd1'
    · exfalso
      rw [show i = m + n - 1 by omega, show j = m - 1 by omega, hjB, hjD] at hcij
      exact hjoin hcij.symm
    · rw [show i = m + n - 1 by omega, hueD, hueC j hj1.1 hj1.2] at hh
      exact absurd hh.symm hd3'
    · omega

/-- Lemma 2 (1): two fibres -/
private lemma glue_Lift (ho : Odd2 H) (A : Finset H) (K : AddSubgroup H) (y₁ y₂ : H ⧸ K)
    (h12 : y₁ ≠ y₂)
    (hA : ∀ x ∈ A, (QuotientAddGroup.mk x : H ⧸ K) = y₁ ∨ (QuotientAddGroup.mk x : H ⧸ K) = y₂)
    (h1 : 1 ≤ (Fib A K y₁).card) (h2 : 2 ≤ (Fib A K y₂).card)
    (hF : ∀ y, 3 ≤ (Fib A K y).card → Rainbow (Fib A K y)) : Rainbow A := by
  obtain ⟨r, hr⟩ := fibpath (Fib A K y₁) (by omega) (hF y₁)
  obtain ⟨s, hs⟩ := fibpath (Fib A K y₂) (by omega) (hF y₂)
  by_cases hj : r ((Fib A K y₁).card - 1) + s 0 = s ((Fib A K y₂).card - 1) + r 0
  · -- the first pairing clashes: reverse the second line
    refine glue2 ho h12 hA r (fun j => s ((Fib A K y₂).card - 1 - j)) hr (path_rev hs) h1 h2 ?_
    intro hc
    simp only [Nat.sub_zero, Nat.sub_self] at hc
    -- hj and hc force the two endpoints of the second line to coincide
    have e : (s 0 - s ((Fib A K y₂).card - 1)) + (s 0 - s ((Fib A K y₂).card - 1)) = 0 := by
      have e1 : r ((Fib A K y₁).card - 1) + s 0 - (s ((Fib A K y₂).card - 1) + r 0) = 0 := by
        rw [hj, sub_self]
      have e2 : r ((Fib A K y₁).card - 1) + s ((Fib A K y₂).card - 1) - (s 0 + r 0) = 0 := by
        rw [hc, sub_self]
      have := congrArg₂ (fun a b : H => a - b) e1 e2
      simp only [sub_zero] at this
      rw [← this]
      abel
    have heq := ho _ e
    have h0 : s 0 = s ((Fib A K y₂).card - 1) := sub_eq_zero.mp heq
    have := hs.2.1 0 (by omega) ((Fib A K y₂).card - 1) (by omega) h0
    omega
  · exact glue2 ho h12 hA r s hr hs h1 h2 hj

/-! ### Gluing one fibre and a cycle of singletons -/

/-- the glue_Lift edges of the construction sit on pairwise distinct edges of the image cycle, so the
only possible clash is between a colour inside the big fibre and the one singleton edge whose hue
is `y₀ + y₀`; `hav` excludes exactly that. -/
lemma glue_tail (ho : Odd2 H) {A : Finset H} {K : AddSubgroup H} {y₀ : H ⧸ K} {t m : ℕ}
    (htm : A.card = m + (t - 1)) (ht3 : 3 ≤ t) (hm1 : 1 ≤ m)
    (b : ℕ → H ⧸ K) (v r : ℕ → H)
    (hb0 : b 0 = y₀) (hbt : b t = y₀)
    (hbinj : ∀ i < t, ∀ j < t, b i = b j → i = j)
    (hbcol : ∀ i < t, ∀ j < t, b i + b (i + 1) = b j + b (j + 1) → i = j)
    (hvA : ∀ j, 1 ≤ j → j < t → v j ∈ A)
    (hvl : ∀ j, 1 ≤ j → j < t → (QuotientAddGroup.mk (v j) : H ⧸ K) = b j)
    (hvu : ∀ j, 1 ≤ j → j < t → ∀ x ∈ A, (QuotientAddGroup.mk x : H ⧸ K) = b j → x = v j)
    (hrm : m = (Fib A K y₀).card) (hr : PathOn (Fib A K y₀) r)
    (hA : ∀ x ∈ A, ∃ j < t, (QuotientAddGroup.mk x : H ⧸ K) = b j)
    (hav : ∀ i, i + 1 < m → ∀ j, 1 ≤ j → j + 1 < t → b j + b (j + 1) = y₀ + y₀ →
      r i + r (i + 1) ≠ v j + v (j + 1)) :
    Rainbow A := by
  obtain ⟨hcov1, hinj1, hcol1⟩ := hr
  rw [← hrm] at hcov1 hinj1 hcol1
  set N := A.card with hNdef
  have hN : N = m + (t - 1) := htm
  have hsub1 : Fib A K y₀ ⊆ A := Finset.filter_subset _ _
  have hpi1 : ∀ x ∈ Fib A K y₀, (QuotientAddGroup.mk x : H ⧸ K) = y₀ :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hmem1 : ∀ j, j < m → r j ∈ Fib A K y₀ := fun j hj => (hcov1 _).mpr ⟨j, hj, rfl⟩
  set q : ℕ → H := fun i => if i < m then r i else if i < N then v (i - m + 1) else r 0 with hqdef
  have hq1 : ∀ i, i < m → q i = r i := by
    intro i hi
    simp only [hqdef, if_pos hi]
  have hq2 : ∀ i, m ≤ i → i < N → q i = v (i - m + 1) := by
    intro i hi1 hi2
    simp only [hqdef, if_neg (Nat.not_lt.mpr hi1), if_pos hi2]
  have hqN : q N = r 0 := by
    simp only [hqdef, if_neg (by omega : ¬ (N < m)), if_neg (by omega : ¬ (N < N))]
  -- labels
  have hL1 : ∀ i, i < m → (QuotientAddGroup.mk (q i) : H ⧸ K) = y₀ := by
    intro i hi
    rw [hq1 i hi]
    exact hpi1 _ (hmem1 i hi)
  have hL2 : ∀ i, m ≤ i → i < N → (QuotientAddGroup.mk (q i) : H ⧸ K) = b (i - m + 1) := by
    intro i hi1 hi2
    rw [hq2 i hi1 hi2]
    exact hvl _ (by omega) (by omega)
  have hLN : (QuotientAddGroup.mk (q N) : H ⧸ K) = y₀ := by
    rw [hqN]
    exact hpi1 _ (hmem1 0 (by omega))
  set ed : ℕ → ℕ := fun i => if i < m then 0 else i - m + 1 with heddef
  have hed1 : ed (m - 1) = 0 := by simp only [heddef, if_pos (by omega : m - 1 < m)]
  have hed2 : ∀ i, m ≤ i → ed i = i - m + 1 := by
    intro i hi
    simp only [heddef, if_neg (Nat.not_lt.mpr hi)]
  -- the hue of every colour
  have hueINT : ∀ i, i + 1 < m →
      (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K) = y₀ + y₀ := by
    intro i hi
    rw [QuotientAddGroup.mk_add, hL1 i (by omega), hL1 (i + 1) hi]
  have hueTAIL : ∀ i, m - 1 ≤ i → i < N →
      (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K) = b (ed i) + b (ed i + 1) := by
    intro i hi1 hi2
    rw [QuotientAddGroup.mk_add]
    rcases Nat.lt_or_ge i m with hlt | hge
    · -- i = m - 1, the edge from the big fibre to the first singleton
      have him : i = m - 1 := by omega
      subst him
      rw [hL1 (m - 1) (by omega), show m - 1 + 1 = m by omega, hL2 m (by omega) (by omega), hed1,
        hb0, Nat.sub_self]
    · rcases Nat.lt_or_ge (i + 1) N with hlt2 | hge2
      · rw [hL2 i hge hi2, hL2 (i + 1) (by omega) hlt2, hed2 i hge,
          show i + 1 - m + 1 = i - m + 1 + 1 by omega]
      · have hiN : i = N - 1 := by omega
        subst hiN
        rw [hL2 (N - 1) hge hi2, show N - 1 + 1 = N by omega, hLN, hed2 (N - 1) hge,
          show N - 1 - m + 1 = t - 1 by omega, show t - 1 + 1 = t by omega, hbt]
  have hedinj : ∀ i, m - 1 ≤ i → i < N → ∀ j, m - 1 ≤ j → j < N → ed i = ed j → i = j := by
    intro i hi1 hi2 j hj1 hj2 hij
    rcases Nat.lt_or_ge i m with h1 | h1 <;> rcases Nat.lt_or_ge j m with h2 | h2
    · omega
    · rw [hed2 j h2] at hij
      simp only [heddef, if_pos h1] at hij
      omega
    · rw [hed2 i h1] at hij
      simp only [heddef, if_pos h2] at hij
      omega
    · rw [hed2 i h1, hed2 j h2] at hij
      omega
  have hedlt : ∀ i, m - 1 ≤ i → i < N → ed i < t := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge i m with h1 | h1
    · simp only [heddef, if_pos h1]; omega
    · rw [hed2 i h1]; omega
  -- the colour of a singleton-to-singleton edge
  have hcolmid : ∀ i, m ≤ i → i + 1 < N → q i + q (i + 1) = v (i - m + 1) + v (i - m + 2) := by
    intro i hi1 hi2
    rw [hq2 i hi1 (by omega), hq2 (i + 1) (by omega) hi2, show i + 1 - m + 1 = i - m + 2 by omega]
  refine pack (by omega) q ?_ ?_ ?_ ?_
  · -- covering
    intro y
    constructor
    · intro hy
      obtain ⟨j, hj, hjy⟩ := hA y hy
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hb0] at hjy
        obtain ⟨i, hi, hiy⟩ := (hcov1 y).mp (Finset.mem_filter.mpr ⟨hy, hjy⟩)
        exact ⟨i, by omega, by rw [hq1 i hi]; exact hiy⟩
      · refine ⟨m + j - 1, by omega, ?_⟩
        rw [hq2 (m + j - 1) (by omega) (by omega), show m + j - 1 - m + 1 = j by omega]
        exact (hvu j hj0 hj y hy hjy).symm
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j m with h | h
      · rw [hq1 j h]
        exact hsub1 (hmem1 j h)
      · rw [hq2 j h hj]
        exact hvA _ (by omega) (by omega)
  · -- injectivity
    intro i hi j hj hij
    rcases Nat.lt_or_ge i m with hi1 | hi1 <;> rcases Nat.lt_or_ge j m with hj1 | hj1
    · rw [hq1 i hi1, hq1 j hj1] at hij
      exact hinj1 i hi1 j hj1 hij
    · exfalso
      have e1 := hL1 i hi1
      have e2 := hL2 j hj1 hj
      rw [hij, e2, ← hb0] at e1
      exact absurd (hbinj _ (by omega) 0 (by omega) e1) (by omega)
    · exfalso
      have e1 := hL1 j hj1
      have e2 := hL2 i hi1 hi
      rw [← hij, e2, ← hb0] at e1
      exact absurd (hbinj _ (by omega) 0 (by omega) e1) (by omega)
    · have e1 := hL2 i hi1 hi
      have e2 := hL2 j hj1 hj
      rw [hij, e2] at e1
      have := hbinj _ (by omega) _ (by omega) e1
      omega
  · rw [hqN, hq1 0 (by omega)]
  · -- distinct colours
    intro i hi j hj hcij
    have hh : (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K)
        = (QuotientAddGroup.mk (q j + q (j + 1)) : H ⧸ K) := by rw [hcij]
    -- the hue of a glue_Lift edge pins down its edge of the image cycle
    have hkey : ∀ a, a + 1 < m → ∀ c, m - 1 ≤ c → c < N →
        q a + q (a + 1) = q c + q (c + 1) → False := by
      intro a ha c hc1 hc2 hcol
      have hhue : (QuotientAddGroup.mk (q a + q (a + 1)) : H ⧸ K)
          = (QuotientAddGroup.mk (q c + q (c + 1)) : H ⧸ K) := by rw [hcol]
      rw [hueINT a ha, hueTAIL c hc1 hc2] at hhue
      have hec : 1 ≤ ed c ∧ ed c + 1 < t := by
        constructor
        · by_contra hcon
          have h0 : ed c = 0 := by omega
          rw [h0, hb0] at hhue
          have : b 1 = b 0 := by
            rw [hb0]
            exact (add_left_cancel hhue).symm
          exact absurd (hbinj 1 (by omega) 0 (by omega) this) (by omega)
        · by_contra hcon
          have h0 : ed c = t - 1 := by
            have := hedlt c hc1 hc2
            omega
          rw [h0, show t - 1 + 1 = t by omega, hbt] at hhue
          have : b (t - 1) = b 0 := by
            rw [hb0]
            exact add_right_cancel hhue.symm
          exact absurd (hbinj (t - 1) (by omega) 0 (by omega) this) (by omega)
      have hcmid : m ≤ c ∧ c + 1 < N := by
        rcases Nat.lt_or_ge c m with h | h
        · exfalso
          simp only [heddef, if_pos h] at hec
          omega
        · rw [hed2 c h] at hec
          omega
      rw [hq1 a (by omega), hq1 (a + 1) ha, hcolmid c hcmid.1 hcmid.2] at hcol
      refine hav a ha (ed c) hec.1 hec.2 hhue.symm ?_
      rw [hed2 c hcmid.1, show c - m + 2 = c - m + 1 + 1 by omega]
      exact hcol
    rcases Nat.lt_or_ge (i + 1) m with hi1 | hi1 <;> rcases Nat.lt_or_ge (j + 1) m with hj1 | hj1
    · rw [hq1 i (by omega), hq1 (i + 1) hi1, hq1 j (by omega), hq1 (j + 1) hj1] at hcij
      exact hcol1 i hi1 j hj1 hcij
    · exact (hkey i hi1 j (by omega) hj hcij).elim
    · exact (hkey j hj1 i (by omega) hi hcij.symm).elim
    · rw [hueTAIL i (by omega) hi, hueTAIL j (by omega) hj] at hh
      exact hedinj i (by omega) hi j (by omega) hj
        (hbcol _ (hedlt i (by omega) hi) _ (hedlt j (by omega) hj) hh)

/-! ### The split order for a two-point distinguished fibre -/

/-- the paper's order `(x, v 1, x', v 2, ..., v (t-1))`: the pair of the distinguished fibre is
split, so that its forced internal colour disappears.  `hav2` is the only clash left open, namely
the third step against a singleton edge of the same hue; the caller kills it by swapping `x`
and `x'`. -/
lemma glue_split (ho : Odd2 H) {A : Finset H} {K : AddSubgroup H} {y₀ : H ⧸ K} {t : ℕ}
    (ht3 : 3 ≤ t) (hAcard : A.card = t + 1) (x x' : H) (hxx : x ≠ x')
    (hfib : Fib A K y₀ = {x, x'})
    (b : ℕ → H ⧸ K) (v : ℕ → H)
    (hb0 : b 0 = y₀) (hbt : b t = y₀)
    (hbinj : ∀ i < t, ∀ j < t, b i = b j → i = j)
    (hbcol : ∀ i < t, ∀ j < t, b i + b (i + 1) = b j + b (j + 1) → i = j)
    (hvA : ∀ j, 1 ≤ j → j < t → v j ∈ A)
    (hvl : ∀ j, 1 ≤ j → j < t → (QuotientAddGroup.mk (v j) : H ⧸ K) = b j)
    (hvu : ∀ j, 1 ≤ j → j < t → ∀ z ∈ A, (QuotientAddGroup.mk z : H ⧸ K) = b j → z = v j)
    (hA : ∀ z ∈ A, ∃ j < t, (QuotientAddGroup.mk z : H ⧸ K) = b j)
    (hav2 : ∀ j, 2 ≤ j → j + 1 < t → b j + b (j + 1) = b 0 + b 2 → x' + v 2 ≠ v j + v (j + 1)) :
    Rainbow A := by
  have hxA : x ∈ A ∧ (QuotientAddGroup.mk x : H ⧸ K) = y₀ := by
    have : x ∈ Fib A K y₀ := by rw [hfib]; simp
    exact ⟨(Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
  have hx'A : x' ∈ A ∧ (QuotientAddGroup.mk x' : H ⧸ K) = y₀ := by
    have : x' ∈ Fib A K y₀ := by rw [hfib]; simp
    exact ⟨(Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
  have hxu : ∀ z ∈ A, (QuotientAddGroup.mk z : H ⧸ K) = y₀ → z = x ∨ z = x' := by
    intro z hz hzy
    have : z ∈ Fib A K y₀ := Finset.mem_filter.mpr ⟨hz, hzy⟩
    rw [hfib] at this
    simpa using this
  set q : ℕ → H := fun i =>
    if i = 0 then x else if i = 1 then v 1 else if i = 2 then x' else
      if i ≤ t then v (i - 1) else x with hqdef
  have hq0 : q 0 = x := by simp [hqdef]
  have hq1 : q 1 = v 1 := by simp [hqdef]
  have hq2 : q 2 = x' := by simp [hqdef]
  have hqM : ∀ i, 3 ≤ i → i ≤ t → q i = v (i - 1) := by
    intro i hi1 hi2
    simp only [hqdef, if_neg (by omega : i ≠ 0), if_neg (by omega : i ≠ 1),
      if_neg (by omega : i ≠ 2), if_pos hi2]
  have hqN : q (t + 1) = x := by
    simp only [hqdef, if_neg (by omega : t + 1 ≠ 0), if_neg (by omega : t + 1 ≠ 1),
      if_neg (by omega : t + 1 ≠ 2), if_neg (by omega : ¬ (t + 1 ≤ t))]
  -- labels
  have hL0 : (QuotientAddGroup.mk (q 0) : H ⧸ K) = b 0 := by rw [hq0, hxA.2, hb0]
  have hL1 : (QuotientAddGroup.mk (q 1) : H ⧸ K) = b 1 := by
    rw [hq1]; exact hvl 1 (by omega) (by omega)
  have hL2 : (QuotientAddGroup.mk (q 2) : H ⧸ K) = b 0 := by rw [hq2, hx'A.2, hb0]
  have hLM : ∀ i, 3 ≤ i → i ≤ t → (QuotientAddGroup.mk (q i) : H ⧸ K) = b (i - 1) := by
    intro i hi1 hi2
    rw [hqM i hi1 hi2]
    exact hvl _ (by omega) (by omega)
  have hLN : (QuotientAddGroup.mk (q (t + 1)) : H ⧸ K) = b t := by rw [hqN, hxA.2, hbt]
  -- hues
  have hue0 : (QuotientAddGroup.mk (q 0 + q 1) : H ⧸ K) = b 0 + b 1 := by
    rw [QuotientAddGroup.mk_add, hL0, hL1]
  have hue1 : (QuotientAddGroup.mk (q 1 + q 2) : H ⧸ K) = b 1 + b 0 := by
    rw [QuotientAddGroup.mk_add, hL1, hL2]
  have hue2 : (QuotientAddGroup.mk (q 2 + q 3) : H ⧸ K) = b 0 + b 2 := by
    rw [QuotientAddGroup.mk_add, hL2, hLM 3 (by omega) (by omega)]
  have hueT : ∀ i, 3 ≤ i → i ≤ t →
      (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K) = b (i - 1) + b (i - 1 + 1) := by
    intro i hi1 hi2
    rw [QuotientAddGroup.mk_add, hLM i hi1 hi2]
    rcases Nat.lt_or_ge i t with hlt | hge
    · rw [hLM (i + 1) (by omega) (by omega), show i + 1 - 1 = i - 1 + 1 by omega]
    · have hit : i = t := by omega
      rw [hit, hLN, show t - 1 + 1 = t by omega]
  -- colours
  have hcol0 : q 0 + q 1 = x + v 1 := by rw [hq0, hq1]
  have hcol1 : q 1 + q 2 = v 1 + x' := by rw [hq1, hq2]
  have hcol2 : q 2 + q 3 = x' + v 2 := by rw [hq2, hqM 3 (by omega) (by omega)]
  have hcolM : ∀ i, 3 ≤ i → i + 1 ≤ t → q i + q (i + 1) = v (i - 1) + v i := by
    intro i hi1 hi2
    rw [hqM i hi1 (by omega), hqM (i + 1) (by omega) hi2, show i + 1 - 1 = i by omega]
  have hcolT : q t + q (t + 1) = v (t - 1) + x := by
    rw [hqM t (by omega) (by omega), hqN]
  refine pack (by omega) q ?_ ?_ ?_ ?_
  · -- covering
    intro y
    rw [hAcard]
    constructor
    · intro hy
      obtain ⟨j, hj, hjy⟩ := hA y hy
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hb0] at hjy
        rcases hxu y hy hjy with rfl | rfl
        · exact ⟨0, by omega, hq0⟩
        · exact ⟨2, by omega, hq2⟩
      · rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
        · exact ⟨1, by omega, by rw [hq1]; exact (hvu 1 (by omega) hj y hy hjy).symm⟩
        · refine ⟨j + 1, by omega, ?_⟩
          rw [hqM (j + 1) (by omega) (by omega), show j + 1 - 1 = j by omega]
          exact (hvu j (by omega) hj y hy hjy).symm
    · rintro ⟨j, hj, rfl⟩
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with h | h | h | h
      · rw [h, hq0]; exact hxA.1
      · rw [h, hq1]; exact hvA 1 (by omega) (by omega)
      · rw [h, hq2]; exact hx'A.1
      · rw [hqM j h (by omega)]
        exact hvA _ (by omega) (by omega)
  · -- injectivity
    rw [hAcard]
    intro i hi j hj hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ t) by omega) with h1 | h1 | h1 | h1 <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ (3 ≤ j ∧ j ≤ t) by omega) with h2 | h2 | h2 | h2
    · omega
    · exfalso; subst h1; subst h2
      exact absurd (hbinj 0 (by omega) 1 (by omega) (by rw [← hL0, ← hL1, hij])) (by omega)
    · exfalso; subst h1; subst h2
      rw [hq0, hq2] at hij
      exact hxx hij
    · exfalso; subst h1
      exact absurd (hbinj 0 (by omega) (j - 1) (by omega)
        (by rw [← hL0, ← hLM j h2.1 h2.2, hij])) (by omega)
    · exfalso; subst h1; subst h2
      exact absurd (hbinj 1 (by omega) 0 (by omega) (by rw [← hL1, ← hL0, hij])) (by omega)
    · omega
    · exfalso; subst h1; subst h2
      exact absurd (hbinj 1 (by omega) 0 (by omega) (by rw [← hL1, ← hL2, hij])) (by omega)
    · exfalso; subst h1
      exact absurd (hbinj 1 (by omega) (j - 1) (by omega)
        (by rw [← hL1, ← hLM j h2.1 h2.2, hij])) (by omega)
    · exfalso; subst h1; subst h2
      rw [hq0, hq2] at hij
      exact hxx hij.symm
    · exfalso; subst h1; subst h2
      exact absurd (hbinj 0 (by omega) 1 (by omega) (by rw [← hL2, ← hL1, hij])) (by omega)
    · omega
    · exfalso; subst h1
      exact absurd (hbinj 0 (by omega) (j - 1) (by omega)
        (by rw [← hL2, ← hLM j h2.1 h2.2, hij])) (by omega)
    · exfalso; subst h2
      exact absurd (hbinj (i - 1) (by omega) 0 (by omega)
        (by rw [← hLM i h1.1 h1.2, ← hL0, hij])) (by omega)
    · exfalso; subst h2
      exact absurd (hbinj (i - 1) (by omega) 1 (by omega)
        (by rw [← hLM i h1.1 h1.2, ← hL1, hij])) (by omega)
    · exfalso; subst h2
      exact absurd (hbinj (i - 1) (by omega) 0 (by omega)
        (by rw [← hLM i h1.1 h1.2, ← hL2, hij])) (by omega)
    · have := hbinj (i - 1) (by omega) (j - 1) (by omega)
        (by rw [← hLM i h1.1 h1.2, ← hLM j h2.1 h2.2, hij])
      omega
  · rw [hAcard, hqN, hq0]
  · -- distinct colours
    rw [hAcard]
    intro i hi j hj hcij
    have hh : (QuotientAddGroup.mk (q i + q (i + 1)) : H ⧸ K)
        = (QuotientAddGroup.mk (q j + q (j + 1)) : H ⧸ K) := by rw [hcij]
    -- hue of step 0 and step 1 is the edge `b 0 b 1` of the image cycle
    have hedge01 : ∀ c, 3 ≤ c → c ≤ t → b 0 + b 1 ≠ b (c - 1) + b (c - 1 + 1) := by
      intro c hc1 hc2 hcon
      exact absurd (hbcol 0 (by omega) (c - 1) (by omega) hcon) (by omega)
    have h12 : b 0 + b 1 ≠ b 0 + b 2 := by
      intro hcon
      exact absurd (hbinj 1 (by omega) 2 (by omega) (add_left_cancel hcon)) (by omega)
    -- the dangerous step is step 2 against a tail step
    have hkey : ∀ c, 3 ≤ c → c ≤ t → q 2 + q 3 = q c + q (c + 1) → False := by
      intro c hc1 hc2 hcol
      have hhue : (QuotientAddGroup.mk (q 2 + q 3) : H ⧸ K)
          = (QuotientAddGroup.mk (q c + q (c + 1)) : H ⧸ K) := by rw [hcol]
      rw [hue2, hueT c hc1 hc2] at hhue
      rcases Nat.lt_or_ge c t with hlt | hge
      · -- a singleton edge: excluded by hav2
        rw [hcol2, hcolM c hc1 (by omega)] at hcol
        exact hav2 (c - 1) (by omega) (by omega) (by rw [← hhue]) (by
          rw [show c - 1 + 1 = c by omega]
          exact hcol)
      · -- the closing edge: its hue forces t = 3, and then the two colours differ
        have hct : c = t := by omega
        subst hct
        rw [show c - 1 + 1 = c by omega, hbt, ← hb0] at hhue
        have hb2 : b 2 = b (c - 1) := by
          refine add_left_cancel (a := b 0) ?_
          rw [hhue, add_comm (b (c - 1)) (b 0)]
        have : (2 : ℕ) = c - 1 := hbinj 2 (by omega) (c - 1) (by omega) hb2
        rw [hcol2, hcolT, show c - 1 = 2 from this.symm] at hcol
        refine hxx ?_
        refine (add_right_cancel (a := x') (b := v 2) (c := x) ?_).symm
        rw [hcol, add_comm (v 2) x]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ t) by omega) with h1 | h1 | h1 | h1 <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ (3 ≤ j ∧ j ≤ t) by omega) with h2 | h2 | h2 | h2
    -- (0, *)
    · omega
    · exfalso
      subst h1; subst h2
      rw [hcol0, hcol1] at hcij
      refine hxx (add_right_cancel (a := x) (b := v 1) (c := x') ?_)
      rw [hcij, add_comm (v 1) x']
    · exfalso
      subst h1; subst h2
      rw [hue0, hue2] at hh
      exact h12 hh
    · exfalso
      subst h1
      rw [hue0, hueT j h2.1 h2.2] at hh
      exact hedge01 j h2.1 h2.2 hh
    -- (1, *)
    · exfalso
      subst h1; subst h2
      rw [hcol0, hcol1] at hcij
      refine hxx (add_right_cancel (a := x) (b := v 1) (c := x') ?_)
      rw [← hcij, add_comm (v 1) x']
    · omega
    · exfalso
      subst h1; subst h2
      rw [hue1, hue2, add_comm (b 1) (b 0)] at hh
      exact h12 hh
    · exfalso
      subst h1
      rw [hue1, hueT j h2.1 h2.2, add_comm (b 1) (b 0)] at hh
      exact hedge01 j h2.1 h2.2 hh
    -- (2, *)
    · exfalso
      subst h1; subst h2
      rw [hue0, hue2] at hh
      exact h12 hh.symm
    · exfalso
      subst h1; subst h2
      rw [hue1, hue2, add_comm (b 1) (b 0)] at hh
      exact h12 hh.symm
    · omega
    · exfalso
      subst h1
      exact hkey j h2.1 h2.2 hcij
    -- (tail, *)
    · exfalso
      subst h2
      rw [hue0, hueT i h1.1 h1.2] at hh
      exact hedge01 i h1.1 h1.2 hh.symm
    · exfalso
      subst h2
      rw [hue1, hueT i h1.1 h1.2, add_comm (b 1) (b 0)] at hh
      exact hedge01 i h1.1 h1.2 hh.symm
    · exfalso
      subst h2
      exact hkey i h1.1 h1.2 hcij.symm
    · rw [hueT i h1.1 h1.2, hueT j h2.1 h2.2] at hh
      have := hbcol _ (by omega) _ (by omega) hh
      omega

/-- Lemma 2 (2) whenever the distinguished fibre does not have exactly two points (the case that
needs the paper's pair-splitting order, see Lift/PROOF.md). -/
lemma lift_one_card_pos (ho : Odd2 H) (A : Finset H) (K : AddSubgroup H)
    (hB : 3 ≤ (Img A K).card) (hR : Rainbow (Img A K)) (y₀ : H ⧸ K)
    (h1 : ∀ y, y ≠ y₀ → (Fib A K y).card ≤ 1)
    (hF : 3 ≤ (Fib A K y₀).card → Rainbow (Fib A K y₀))
    (hm1 : 1 ≤ (Fib A K y₀).card) (hne : (Fib A K y₀).card ≠ 2) : Rainbow A := by
  set t := (Img A K).card with htdef
  set m := (Fib A K y₀).card with hmdef
  have hy₀ : y₀ ∈ Img A K := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Fib A K y₀).card)
    obtain ⟨hxA, hxy⟩ := Finset.mem_filter.mp hx
    exact hxy ▸ Finset.mem_image_of_mem _ hxA
  -- the image cycle, started at `y₀`
  obtain ⟨g, hmemg, hgi, hci⟩ := unpack (by omega : 0 < (Img A K).card) hR
  obtain ⟨z₀, hz₀⟩ := (hmemg y₀).mp hy₀
  obtain ⟨b, hb0, hbt, hbcov, hbinj, _, hbcol⟩ := mkcyc (by omega) g hmemg hgi hci z₀
  rw [hz₀] at hb0 hbt
  -- the singleton fibres
  have hfib1 : ∀ j, 1 ≤ j → j < t → (Fib A K (b j)).card = 1 := by
    intro j hj1 hj2
    have hne0 : b j ≠ y₀ := by
      intro hc
      rw [← hb0] at hc
      exact absurd (hbinj j hj2 0 (by omega) hc) (by omega)
    have hle := h1 (b j) hne0
    have hge : 1 ≤ (Fib A K (b j)).card := by
      obtain ⟨x, hxA, hxb⟩ := Finset.mem_image.mp ((hbcov (b j)).mpr ⟨j, hj2, rfl⟩)
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hxb⟩⟩
    omega
  have hex : ∀ j, 1 ≤ j → j < t → ∃ x, x ∈ A ∧ (QuotientAddGroup.mk x : H ⧸ K) = b j := by
    intro j hj1 hj2
    obtain ⟨x, hxA, hxb⟩ := Finset.mem_image.mp ((hbcov (b j)).mpr ⟨j, hj2, rfl⟩)
    exact ⟨x, hxA, hxb⟩
  set v : ℕ → H := fun j =>
    if h : ∃ x, x ∈ A ∧ (QuotientAddGroup.mk x : H ⧸ K) = b j then h.choose else 0 with hvdef
  have hvA : ∀ j, 1 ≤ j → j < t → v j ∈ A := by
    intro j hj1 hj2
    simp only [hvdef, dif_pos (hex j hj1 hj2)]
    exact (hex j hj1 hj2).choose_spec.1
  have hvl : ∀ j, 1 ≤ j → j < t → (QuotientAddGroup.mk (v j) : H ⧸ K) = b j := by
    intro j hj1 hj2
    simp only [hvdef, dif_pos (hex j hj1 hj2)]
    exact (hex j hj1 hj2).choose_spec.2
  have hvu : ∀ j, 1 ≤ j → j < t → ∀ x ∈ A, (QuotientAddGroup.mk x : H ⧸ K) = b j → x = v j := by
    intro j hj1 hj2 x hxA hxb
    have h1' : x ∈ Fib A K (b j) := Finset.mem_filter.mpr ⟨hxA, hxb⟩
    have h2' : v j ∈ Fib A K (b j) :=
      Finset.mem_filter.mpr ⟨hvA j hj1 hj2, hvl j hj1 hj2⟩
    exact Finset.card_le_one.mp (le_of_eq (hfib1 j hj1 hj2)) x h1' (v j) h2'
  -- the sizes
  have hAcard : A.card = m + (t - 1) := by
    have hfb := Finset.card_eq_sum_card_fiberwise
      (f := fun x => (QuotientAddGroup.mk x : H ⧸ K)) (s := A) (t := Img A K)
      (fun x hx => Finset.mem_image_of_mem _ hx)
    have hsplit : ∑ y ∈ Img A K, (A.filter fun x => (QuotientAddGroup.mk x : H ⧸ K) = y).card
        = m + ∑ y ∈ (Img A K).erase y₀,
            (A.filter fun x => (QuotientAddGroup.mk x : H ⧸ K) = y).card :=
      (Finset.add_sum_erase _ _ hy₀).symm
    have hones : ∀ y ∈ (Img A K).erase y₀,
        (A.filter fun x => (QuotientAddGroup.mk x : H ⧸ K) = y).card = 1 := by
      intro y hy
      obtain ⟨hyne, hyB⟩ := Finset.mem_erase.mp hy
      have hle := h1 y hyne
      have hge : 1 ≤ (Fib A K y).card := by
        obtain ⟨x, hxA, hxb⟩ := Finset.mem_image.mp hyB
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hxb⟩⟩
      have : (Fib A K y).card = 1 := by omega
      exact this
    rw [hfb, hsplit, Finset.sum_congr rfl hones, Finset.sum_const,
      Finset.card_erase_of_mem hy₀, smul_eq_mul, mul_one]
  have hAx : ∀ x ∈ A, ∃ j < t, (QuotientAddGroup.mk x : H ⧸ K) = b j := by
    intro x hx
    obtain ⟨j, hj, hbj⟩ := (hbcov _).mp (Finset.mem_image_of_mem _ hx)
    exact ⟨j, hj, hbj.symm⟩
  -- the line inside the distinguished fibre, avoiding the one dangerous singleton edge
  by_cases hdang : ∃ j, 1 ≤ j ∧ j + 1 < t ∧ b j + b (j + 1) = y₀ + y₀
  · obtain ⟨j₀, hj₀1, hj₀2, hj₀3⟩ := hdang
    rcases (show m = 1 ∨ 3 ≤ m by omega) with hm | hm
    · obtain ⟨r, hr⟩ := fibpath (Fib A K y₀) (by omega) hF
      exact glue_tail ho hAcard hB (by omega) b v r hb0 hbt hbinj hbcol hvA hvl hvu rfl hr hAx
        (fun i hi => by omega)
    · obtain ⟨r, hr, hravoid⟩ :=
        fibpath_avoid (Fib A K y₀) (by omega) (hF (by omega)) (v j₀ + v (j₀ + 1))
      refine glue_tail ho hAcard hB (by omega) b v r hb0 hbt hbinj hbcol hvA hvl hvu rfl hr hAx ?_
      intro i hi j hj1 hj2 hhue
      have hjj : j = j₀ := hbcol j (by omega) j₀ (by omega) (by rw [hhue, hj₀3])
      subst hjj
      exact hravoid i (by omega)
  · push_neg at hdang
    obtain ⟨r, hr⟩ := fibpath (Fib A K y₀) (by omega) hF
    refine glue_tail ho hAcard hB (by omega) b v r hb0 hbt hbinj hbcol hvA hvl hvu rfl hr hAx ?_
    intro i hi j hj1 hj2 hhue
    exact absurd hhue (hdang j hj1 hj2)

/-- Lemma 2 (2) with the two-point case left out -/
lemma lift_one_card_ne_two (ho : Odd2 H) (A : Finset H) (K : AddSubgroup H)
    (hB : 3 ≤ (Img A K).card) (hR : Rainbow (Img A K)) (y₀ : H ⧸ K)
    (h1 : ∀ y, y ≠ y₀ → (Fib A K y).card ≤ 1)
    (hF : 3 ≤ (Fib A K y₀).card → Rainbow (Fib A K y₀))
    (hne : (Fib A K y₀).card ≠ 2) : Rainbow A := by
  rcases Nat.eq_zero_or_pos (Fib A K y₀).card with h0 | hpos
  · -- the distinguished fibre is empty: every fibre is a singleton, start at any image point
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < (Img A K).card)
    have hy₁1 : (Fib A K y₁).card = 1 := by
      have hge : 1 ≤ (Fib A K y₁).card := by
        obtain ⟨x, hxA, hxb⟩ := Finset.mem_image.mp hy₁
        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxA, hxb⟩⟩
      have hne1 : y₁ ≠ y₀ := by
        intro hc
        rw [hc] at hge
        omega
      have := h1 y₁ hne1
      omega
    refine lift_one_card_pos ho A K hB hR y₁ ?_ (by omega) (by omega) (by omega)
    intro y hy
    by_cases hc : y = y₀
    · subst hc
      omega
    · exact h1 y hc
  · exact lift_one_card_pos ho A K hB hR y₀ h1 hF (by omega) hne

/-- Lemma 2 (2) for a distinguished fibre with exactly two points: the pair is split, and the one
remaining clash is removed by swapping the two points. -/
lemma lift_one_card_two (ho : Odd2 H) (A : Finset H) (K : AddSubgroup H)
    (hB : 3 ≤ (Img A K).card) (hR : Rainbow (Img A K)) (y₀ : H ⧸ K)
    (h1 : ∀ y, y ≠ y₀ → (Fib A K y).card ≤ 1)
    (hcard2 : (Fib A K y₀).card = 2) : Rainbow A := by
  set t := (Img A K).card with htdef
  obtain ⟨x, x', hxx, hfib⟩ := Finset.card_eq_two.mp hcard2
  have hy₀ : y₀ ∈ Img A K := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Fib A K y₀).card)
    obtain ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
    exact hzy ▸ Finset.mem_image_of_mem _ hzA
  obtain ⟨g, hmemg, hgi, hci⟩ := unpack (by omega : 0 < (Img A K).card) hR
  obtain ⟨z₀, hz₀⟩ := (hmemg y₀).mp hy₀
  obtain ⟨b, hb0, hbt, hbcov, hbinj, _, hbcol⟩ := mkcyc (by omega) g hmemg hgi hci z₀
  rw [hz₀] at hb0 hbt
  have hfib1 : ∀ j, 1 ≤ j → j < t → (Fib A K (b j)).card = 1 := by
    intro j hj1 hj2
    have hne0 : b j ≠ y₀ := by
      intro hc
      rw [← hb0] at hc
      exact absurd (hbinj j hj2 0 (by omega) hc) (by omega)
    have hle := h1 (b j) hne0
    have hge : 1 ≤ (Fib A K (b j)).card := by
      obtain ⟨z, hzA, hzb⟩ := Finset.mem_image.mp ((hbcov (b j)).mpr ⟨j, hj2, rfl⟩)
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzA, hzb⟩⟩
    omega
  have hex : ∀ j, 1 ≤ j → j < t → ∃ z, z ∈ A ∧ (QuotientAddGroup.mk z : H ⧸ K) = b j := by
    intro j hj1 hj2
    obtain ⟨z, hzA, hzb⟩ := Finset.mem_image.mp ((hbcov (b j)).mpr ⟨j, hj2, rfl⟩)
    exact ⟨z, hzA, hzb⟩
  set v : ℕ → H := fun j =>
    if h : ∃ z, z ∈ A ∧ (QuotientAddGroup.mk z : H ⧸ K) = b j then h.choose else 0 with hvdef
  have hvA : ∀ j, 1 ≤ j → j < t → v j ∈ A := by
    intro j hj1 hj2
    simp only [hvdef, dif_pos (hex j hj1 hj2)]
    exact (hex j hj1 hj2).choose_spec.1
  have hvl : ∀ j, 1 ≤ j → j < t → (QuotientAddGroup.mk (v j) : H ⧸ K) = b j := by
    intro j hj1 hj2
    simp only [hvdef, dif_pos (hex j hj1 hj2)]
    exact (hex j hj1 hj2).choose_spec.2
  have hvu : ∀ j, 1 ≤ j → j < t → ∀ z ∈ A, (QuotientAddGroup.mk z : H ⧸ K) = b j → z = v j := by
    intro j hj1 hj2 z hzA hzb
    exact Finset.card_le_one.mp (le_of_eq (hfib1 j hj1 hj2)) z
      (Finset.mem_filter.mpr ⟨hzA, hzb⟩) (v j)
      (Finset.mem_filter.mpr ⟨hvA j hj1 hj2, hvl j hj1 hj2⟩)
  have hAcard : A.card = t + 1 := by
    have hfb := Finset.card_eq_sum_card_fiberwise
      (f := fun z => (QuotientAddGroup.mk z : H ⧸ K)) (s := A) (t := Img A K)
      (fun z hz => Finset.mem_image_of_mem _ hz)
    have hsplit : ∑ y ∈ Img A K, (A.filter fun z => (QuotientAddGroup.mk z : H ⧸ K) = y).card
        = (Fib A K y₀).card + ∑ y ∈ (Img A K).erase y₀,
            (A.filter fun z => (QuotientAddGroup.mk z : H ⧸ K) = y).card :=
      (Finset.add_sum_erase _ _ hy₀).symm
    have hones : ∀ y ∈ (Img A K).erase y₀,
        (A.filter fun z => (QuotientAddGroup.mk z : H ⧸ K) = y).card = 1 := by
      intro y hy
      obtain ⟨hyne, hyB⟩ := Finset.mem_erase.mp hy
      have hle := h1 y hyne
      have hge : 1 ≤ (Fib A K y).card := by
        obtain ⟨z, hzA, hzb⟩ := Finset.mem_image.mp hyB
        exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzA, hzb⟩⟩
      have : (Fib A K y).card = 1 := by omega
      exact this
    rw [hfb, hsplit, Finset.sum_congr rfl hones, Finset.sum_const,
      Finset.card_erase_of_mem hy₀, smul_eq_mul, mul_one, hcard2]
    omega
  have hAx : ∀ z ∈ A, ∃ j < t, (QuotientAddGroup.mk z : H ⧸ K) = b j := by
    intro z hz
    obtain ⟨j, hj, hbj⟩ := (hbcov _).mp (Finset.mem_image_of_mem _ hz)
    exact ⟨j, hj, hbj.symm⟩
  -- the pair is split; one of the two orders of `x`, `x'` avoids the last clash
  by_cases hP : ∀ j, 2 ≤ j → j + 1 < t → b j + b (j + 1) = b 0 + b 2 →
      x' + v 2 ≠ v j + v (j + 1)
  · exact glue_split ho (by omega) hAcard x x' hxx hfib b v hb0 hbt hbinj hbcol hvA hvl hvu hAx hP
  · push_neg at hP
    obtain ⟨j₁, hj₁a, hj₁b, hj₁c, hj₁d⟩ := hP
    have hfib' : Fib A K y₀ = {x', x} := by rw [hfib, Finset.pair_comm]
    refine glue_split ho (by omega) hAcard x' x (Ne.symm hxx) hfib' b v hb0 hbt hbinj hbcol
      hvA hvl hvu hAx ?_
    intro j hj1 hj2 hhue hc
    have hjj : j = j₁ := hbcol j (by omega) j₁ (by omega) (by rw [hhue, hj₁c])
    rw [hjj] at hc
    exact hxx (add_right_cancel (a := x) (b := v 2) (c := x') (by rw [hc, hj₁d]))

theorem lift_one (ho : Odd2 H) (A : Finset H) (K : AddSubgroup H)
    (hB : 3 ≤ (Img A K).card) (hR : Rainbow (Img A K)) (y₀ : H ⧸ K)
    (h1 : ∀ y, y ≠ y₀ → (Fib A K y).card ≤ 1)
    (hF : 3 ≤ (Fib A K y₀).card → Rainbow (Fib A K y₀)) : Rainbow A := by
  by_cases h2 : (Fib A K y₀).card = 2
  · exact lift_one_card_two ho A K hB hR y₀ h1 h2
  · exact lift_one_card_ne_two ho A K hB hR y₀ h1 hF h2

theorem lift_two (ho : Odd2 H) (A : Finset H) (hA : 3 ≤ A.card) (K : AddSubgroup H)
    (hB : (Img A K).card = 2)
    (hF : ∀ y, 3 ≤ (Fib A K y).card → Rainbow (Fib A K y)) : Rainbow A := by
  obtain ⟨y₁, y₂, h12, hImg⟩ := Finset.card_eq_two.mp hB
  have hmem : ∀ x ∈ A, (QuotientAddGroup.mk x : H ⧸ K) = y₁
      ∨ (QuotientAddGroup.mk x : H ⧸ K) = y₂ := by
    intro x hx
    have hxi : (QuotientAddGroup.mk x : H ⧸ K) ∈ Img A K := Finset.mem_image_of_mem _ hx
    rw [hImg] at hxi
    simpa [Finset.mem_insert] using hxi
  have hne : ∀ y : H ⧸ K, y ∈ Img A K → 1 ≤ (Fib A K y).card := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩⟩
  have hc1 : 1 ≤ (Fib A K y₁).card := hne y₁ (by rw [hImg]; simp)
  have hc2 : 1 ≤ (Fib A K y₂).card := hne y₂ (by rw [hImg]; simp)
  have hsum : A.card = (Fib A K y₁).card + (Fib A K y₂).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun x => (QuotientAddGroup.mk x : H ⧸ K)) (s := A) (t := {y₁, y₂})
      (fun x hx => by simpa [Finset.mem_insert] using hmem x hx)
    rw [h, Finset.sum_pair h12]
    rfl
  by_cases h2 : 2 ≤ (Fib A K y₂).card
  · exact glue_Lift ho A K y₁ y₂ h12 hmem hc1 h2 hF
  · exact glue_Lift ho A K y₂ y₁ (Ne.symm h12) (fun x hx => (hmem x hx).symm) hc2 (by omega) hF

end Lift
end K363
end

section
/-! LIFT, part (3) of Lemma 2: `lift_tri`.  Uses the lemmas of LIFT
(`PathOn`, `pack`, `unpack`, `mkcyc`, `path_rev`, `oddQuot`).
* `glue_blocks`: the general lift.  Each fibre over the image cycle `b 0, ..., b (t-1)` is walked
  along a line `R j`; consecutive lines are joined.  Colours of joining edges have pairwise
  distinct hues (the image cycle is rainbow), internal colours of distinct fibres have distinct
  hues (no 2-torsion in `H/K`), so the only clash left is an internal edge against a joining edge
  of the same hue: hypothesis `hav`.
* `tri_line`: a line of a triangle `X` starting at `u` avoids a colour `c` unless `u + c = ΣX`.
* `tri_pair`: the two triangles can be walked so that each avoids the one dangerous colour, which
  may depend on an end point of the other line: fix any `u` in `X`; of the three `w` in `Y` one
  avoids the two forbidden values (this replaces the 6 + 6 - 9 count of the paper). -/

namespace K363
namespace LT
open Finset
open scoped Classical

variable {H : Type} [AddCommGroup H]

lemma dbl_inj {Y : Type*} [AddCommGroup Y] (ho : Odd2 Y) {x y : Y} (h : x + x = y + y) :
    x = y := by
  have h2 : (x - y) + (x - y) = 0 := by
    rw [show (x - y) + (x - y) = (x + x) - (y + y) by abel, h, sub_self]
  exact sub_eq_zero.mp (ho _ h2)

/-- start of block `j` -/
def off (m : ℕ → ℕ) (j : ℕ) : ℕ := ∑ l ∈ range j, m l

lemma off_zero (m : ℕ → ℕ) : off m 0 = 0 := by simp [off]

lemma off_succ (m : ℕ → ℕ) (j : ℕ) : off m (j + 1) = off m j + m j := sum_range_succ _ _

lemma off_le (m : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : off m i ≤ off m j :=
  sum_le_sum_of_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega)

section Glue
variable [Fintype H]

/-- the general lift of lines along a rainbow image cycle -/
lemma glue_blocks (ho : Odd2 H) {A : Finset H} {K : AddSubgroup H} {t : ℕ} (ht : 1 ≤ t)
    (b : ℕ → H ⧸ K) (hbt : b t = b 0)
    (hbinj : ∀ i < t, ∀ j < t, b i = b j → i = j)
    (hbcol : ∀ i < t, ∀ j < t, b i + b (i + 1) = b j + b (j + 1) → i = j)
    (hA : ∀ x ∈ A, ∃ j < t, (QuotientAddGroup.mk x : H ⧸ K) = b j)
    (m : ℕ → ℕ) (hm : ∀ j < t, m j = (Fib A K (b j)).card) (hm1 : ∀ j < t, 1 ≤ m j)
    (R : ℕ → ℕ → H) (hR : ∀ j < t, PathOn (Fib A K (b j)) (R j)) (hRt : R t = R 0)
    (hav : ∀ j < t, ∀ i, i + 1 < m j → ∀ j' < t, b j + b j = b j' + b (j' + 1) →
      R j i + R j (i + 1) ≠ R j' (m j' - 1) + R (j' + 1) 0) :
    Rainbow A := by
  have hoq : Odd2 (H ⧸ K) := oddQuot ho K
  set N := off m t with hN
  -- the cardinality
  have hAc : A.card = N := by
    have hU : A = (range t).biUnion (fun j => Fib A K (b j)) := by
      ext x
      simp only [mem_biUnion, mem_range, Fib, mem_filter]
      constructor
      · intro hx
        obtain ⟨j, hj, hxj⟩ := hA x hx
        exact ⟨j, hj, hx, hxj⟩
      · rintro ⟨j, _, hx, _⟩
        exact hx
    rw [hU, card_biUnion]
    · simp only [hN, off]
      exact sum_congr rfl (fun j hj => (hm j (mem_range.mp hj)).symm)
    · intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      simp only [Fib, mem_filter] at hxi hxj
      exact hij (hbinj i (mem_range.mp hi) j (mem_range.mp hj) (hxi.2.symm.trans hxj.2))
  -- lines
  have hRm : ∀ j < t, ∀ i < m j, R j i ∈ Fib A K (b j) := by
    intro j hj i hi
    exact ((hR j hj).1 _).mpr ⟨i, by rw [← hm j hj]; exact hi, rfl⟩
  have hRl : ∀ j < t, ∀ i < m j, (QuotientAddGroup.mk (R j i) : H ⧸ K) = b j :=
    fun j hj i hi => (mem_filter.mp (hRm j hj i hi)).2
  have hRA : ∀ j < t, ∀ i < m j, R j i ∈ A :=
    fun j hj i hi => (mem_filter.mp (hRm j hj i hi)).1
  have hRinj : ∀ j < t, ∀ i < m j, ∀ i' < m j, R j i = R j i' → i = i' := by
    intro j hj i hi i' hi' h
    exact (hR j hj).2.1 i (by rw [← hm j hj]; exact hi) i' (by rw [← hm j hj]; exact hi') h
  have hRcol : ∀ j < t, ∀ i, i + 1 < m j → ∀ i', i' + 1 < m j →
      R j i + R j (i + 1) = R j i' + R j (i' + 1) → i = i' := by
    intro j hj i hi i' hi' h
    exact (hR j hj).2.2 i (by rw [← hm j hj]; exact hi) i' (by rw [← hm j hj]; exact hi') h
  have hl0 : ∀ j < t, (QuotientAddGroup.mk (R (j + 1) 0) : H ⧸ K) = b (j + 1) := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) t with h | h
    · exact hRl (j + 1) h 0 (hm1 _ h)
    · rw [show j + 1 = t by omega, hRt, hbt]
      exact hRl 0 (by omega) 0 (hm1 0 (by omega))
  -- the block of a position
  set β : ℕ → ℕ := fun n => Nat.findGreatest (fun j => off m j ≤ n) t with hβ
  have hβle : ∀ n, β n ≤ t := fun n => Nat.findGreatest_le t
  have hβlo : ∀ n, off m (β n) ≤ n := fun n =>
    Nat.findGreatest_spec (P := fun j => off m j ≤ n) (Nat.zero_le t) (by simp [off_zero])
  have hβlt : ∀ n < N, β n < t := by
    intro n hn
    rcases (hβle n).lt_or_eq with h | h
    · exact h
    · exfalso
      have := hβlo n
      rw [h] at this
      omega
  have hβhi : ∀ n < N, n < off m (β n + 1) := by
    intro n hn
    by_contra hc
    exact Nat.findGreatest_is_greatest (P := fun j => off m j ≤ n) (Nat.lt_succ_self _)
      (hβlt n hn) (by simpa using hc)
  have hβeq : ∀ n j, j < t → off m j ≤ n → n < off m (j + 1) → β n = j := by
    intro n j hj h1 h2
    have hn : n < N := lt_of_lt_of_le h2 (off_le m hj)
    have a1 := hβlo n
    have a2 := hβhi n hn
    rcases lt_trichotomy (β n) j with h | h | h
    · have := off_le m (show β n + 1 ≤ j by omega)
      omega
    · exact h
    · have := off_le m (show j + 1 ≤ β n by omega)
      omega
  -- the enumeration
  set q : ℕ → H := fun n => if n < N then R (β n) (n - off m (β n)) else R 0 0 with hq
  have hqv : ∀ j < t, ∀ i < m j, q (off m j + i) = R j i := by
    intro j hj i hi
    have hlt : off m j + i < off m (j + 1) := by rw [off_succ]; omega
    have hb := hβeq (off m j + i) j hj (by omega) hlt
    have hn : off m j + i < N := lt_of_lt_of_le hlt (off_le m hj)
    simp only [hq, if_pos hn, hb, Nat.add_sub_cancel_left]
  have hqN : q N = R 0 0 := by simp only [hq, lt_irrefl, if_false]
  have hqjoin : ∀ j < t, q (off m (j + 1)) = R (j + 1) 0 := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) t with h | h
    · have := hqv (j + 1) h 0 (hm1 _ h)
      rwa [Nat.add_zero] at this
    · rw [show j + 1 = t by omega, ← hN, hqN, hRt]
  have hqn : ∀ n < N, β n < t ∧ n - off m (β n) < m (β n) ∧ n = off m (β n) + (n - off m (β n)) := by
    intro n hn
    refine ⟨hβlt n hn, ?_, ?_⟩
    · have := hβhi n hn
      rw [off_succ] at this
      have := hβlo n
      omega
    · have := hβlo n
      omega
  -- every step is internal or a join
  have hstep : ∀ n < N, (∃ j < t, ∃ i, i + 1 < m j ∧ n = off m j + i) ∨
      (∃ j < t, n + 1 = off m (j + 1)) := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hqn n hn
    rcases Nat.lt_or_ge (n - off m (β n) + 1) (m (β n)) with h | h
    · exact Or.inl ⟨β n, h1, _, h, h3⟩
    · refine Or.inr ⟨β n, h1, ?_⟩
      rw [off_succ]
      omega
  have hcI : ∀ j < t, ∀ i, i + 1 < m j →
      q (off m j + i) + q (off m j + i + 1) = R j i + R j (i + 1) := by
    intro j hj i hi
    rw [hqv j hj i (by omega), show off m j + i + 1 = off m j + (i + 1) by omega,
      hqv j hj (i + 1) hi]
  have hcJ : ∀ j < t, ∀ n, n + 1 = off m (j + 1) →
      q n + q (n + 1) = R j (m j - 1) + R (j + 1) 0 := by
    intro j hj n hn
    have hn' : n = off m j + (m j - 1) := by
      rw [off_succ] at hn
      have := hm1 j hj
      omega
    rw [hn, hqjoin j hj, hn', hqv j hj (m j - 1) (by have := hm1 j hj; omega)]
  have hN0 : 0 < A.card := by
    rw [hAc]
    have h1 := off_le m ht
    rw [off_succ, off_zero] at h1
    have := hm1 0 (by omega)
    omega
  refine pack hN0 q ?_ ?_ ?_ ?_ <;> rw [hAc]
  · -- covering
    intro y
    constructor
    · intro hy
      obtain ⟨j, hj, hyj⟩ := hA y hy
      have hyF : y ∈ Fib A K (b j) := mem_filter.mpr ⟨hy, hyj⟩
      obtain ⟨i, hi, hiy⟩ := ((hR j hj).1 y).mp hyF
      rw [← hm j hj] at hi
      refine ⟨off m j + i, ?_, by rw [hqv j hj i hi]; exact hiy⟩
      have := off_le m (show j + 1 ≤ t by omega)
      rw [off_succ] at this
      omega
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hqn n hn
      rw [h3, hqv _ h1 _ h2]
      exact hRA _ h1 _ h2
  · -- injectivity
    intro n hn n' hn' hnn
    obtain ⟨h1, h2, h3⟩ := hqn n hn
    obtain ⟨h1', h2', h3'⟩ := hqn n' hn'
    rw [h3, hqv _ h1 _ h2, h3', hqv _ h1' _ h2'] at hnn
    have hl := congrArg (fun x : H => (QuotientAddGroup.mk x : H ⧸ K)) hnn
    rw [hRl _ h1 _ h2, hRl _ h1' _ h2'] at hl
    have hjj := hbinj _ h1 _ h1' hl
    rw [← hjj] at h2' hnn h3'
    have hii := hRinj _ h1 _ h2 _ h2' hnn
    omega
  · -- closing
    rw [hqN]
    have := hqv 0 (by omega) 0 (hm1 0 (by omega))
    rw [off_zero] at this
    exact this.symm
  · -- distinct colours
    have mixed : ∀ n < N, ∀ n' < N, ∀ j < t, ∀ i, i + 1 < m j → n = off m j + i →
        ∀ j' < t, n' + 1 = off m (j' + 1) → q n + q (n + 1) ≠ q n' + q (n' + 1) := by
      intro n _ n' _ j hj i hi hn j' hj' hn' hc
      rw [hn, hcI j hj i hi, hcJ j' hj' n' hn'] at hc
      have hl := congrArg (fun x : H => (QuotientAddGroup.mk x : H ⧸ K)) hc
      simp only [QuotientAddGroup.mk_add] at hl
      rw [hRl j hj i (by omega), hRl j hj (i + 1) hi,
        hRl j' hj' _ (by have := hm1 j' hj'; omega), hl0 j' hj'] at hl
      exact hav j hj i hi j' hj' hl hc
    intro n hn n' hn' hc
    rcases hstep n hn with ⟨j, hj, i, hi, hni⟩ | ⟨j, hj, hnj⟩ <;>
      rcases hstep n' hn' with ⟨j', hj', i', hi', hni'⟩ | ⟨j', hj', hnj'⟩
    · have hc' := hc
      rw [hni, hcI j hj i hi, hni', hcI j' hj' i' hi'] at hc'
      have hl := congrArg (fun x : H => (QuotientAddGroup.mk x : H ⧸ K)) hc'
      simp only [QuotientAddGroup.mk_add] at hl
      rw [hRl j hj i (by omega), hRl j hj (i + 1) hi, hRl j' hj' i' (by omega),
        hRl j' hj' (i' + 1) hi'] at hl
      have hjj := hbinj _ hj _ hj' (dbl_inj hoq hl)
      subst hjj
      have := hRcol j hj i hi i' hi' hc'
      omega
    · exact absurd hc (mixed n hn n' hn' j hj i hi hni j' hj' hnj')
    · exact absurd hc.symm (mixed n' hn' n hn j' hj' i' hi' hni' j hj hnj)
    · have hc' := hc
      rw [hcJ j hj n hnj, hcJ j' hj' n' hnj'] at hc'
      have hl := congrArg (fun x : H => (QuotientAddGroup.mk x : H ⧸ K)) hc'
      simp only [QuotientAddGroup.mk_add] at hl
      rw [hRl j hj _ (by have := hm1 j hj; omega), hl0 j hj,
        hRl j' hj' _ (by have := hm1 j' hj'; omega), hl0 j' hj'] at hl
      have := hbcol _ hj _ hj' hl
      subst this
      omega

end Glue

/-! ### Triangles -/

/-- the end point of a three-point line at the start (`true`) or at the end (`false`) -/
def ep (p : Bool) (r : ℕ → H) : H := if p then r 0 else r 2

lemma line3 {u e f : H} (hue : u ≠ e) (huf : u ≠ f) (hef : e ≠ f) :
    PathOn ({u, e, f} : Finset H) (fun i => if i = 0 then u else if i = 1 then e else f) := by
  have hc : ({u, e, f} : Finset H).card = 3 := by
    rw [card_insert_of_notMem (by simp [hue, huf]), card_pair hef]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hc]
  · intro y
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨2, by norm_num, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      interval_cases j <;> simp
  · intro i hi j hj h
    interval_cases i <;> interval_cases j <;> simp_all
  · intro i hi j hj h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rfl
    · exfalso
      have h' : u + e = e + f := h
      rw [add_comm e f] at h'
      exact huf (add_right_cancel h')
    · exfalso
      have h' : e + f = u + e := h
      rw [add_comm e f] at h'
      exact huf (add_right_cancel h').symm
    · rfl

/-- a line of a triangle from `u` avoiding the colour `c`, unless `u + c` is the sum of the
triangle -/
lemma tri_line {X : Finset H} (hX : X.card = 3) {u c : H} (hu : u ∈ X)
    (huc : u + c ≠ ∑ x ∈ X, x) :
    ∃ r : ℕ → H, PathOn X r ∧ r 0 = u ∧ ∀ i, i + 1 < 3 → r i + r (i + 1) ≠ c := by
  have h2 : (X.erase u).card = 2 := by rw [card_erase_of_mem hu, hX]
  obtain ⟨e, f, hef, hEF⟩ := card_eq_two.mp h2
  have he : e ∈ X.erase u := by rw [hEF]; simp
  have hf : f ∈ X.erase u := by rw [hEF]; simp
  have hue : u ≠ e := fun h => (mem_erase.mp he).1 h.symm
  have huf : u ≠ f := fun h => (mem_erase.mp hf).1 h.symm
  have hXe : X = {u, e, f} := by rw [← hEF, insert_erase hu]
  have hsum : ∑ x ∈ X, x = u + (e + f) := by
    rw [hXe, sum_insert (by simp [hue, huf]), sum_pair hef]
  have hc : c ≠ e + f := fun h => huc (by rw [hsum, h])
  by_cases h1 : c = u + e
  · refine ⟨fun i => if i = 0 then u else if i = 1 then f else e, ?_, rfl, ?_⟩
    · rw [hXe, show ({u, e, f} : Finset H) = {u, f, e} by rw [pair_comm]]
      exact line3 huf hue hef.symm
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · show u + f ≠ c
        intro h
        exact hef (add_left_cancel (h.trans h1)).symm
      · show f + e ≠ c
        intro h
        exact huf (add_right_cancel (h.trans h1)).symm
  · refine ⟨fun i => if i = 0 then u else if i = 1 then e else f, ?_, rfl, ?_⟩
    · rw [hXe]
      exact line3 hue huf hef
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · show u + e ≠ c
        exact fun h => h1 h.symm
      · show e + f ≠ c
        exact fun h => hc h.symm

/-- the same with `u` at a prescribed end -/
lemma tri_line_ep [Fintype H] {X : Finset H} (hX : X.card = 3) {u c : H} (hu : u ∈ X)
    (huc : u + c ≠ ∑ x ∈ X, x) (p : Bool) :
    ∃ r : ℕ → H, PathOn X r ∧ ep p r = u ∧ ∀ i, i + 1 < 3 → r i + r (i + 1) ≠ c := by
  obtain ⟨r, hr, hr0, hra⟩ := tri_line hX hu huc
  cases p
  · refine ⟨fun j => r (X.card - 1 - j), path_rev hr, ?_, ?_⟩
    · simp only [ep, hX]
      exact hr0
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [hX]
        rw [add_comm]
        exact hra 1 (by norm_num)
      · simp only [hX]
        rw [add_comm]
        exact hra 0 (by norm_num)
  · exact ⟨r, hr, hr0, hra⟩

lemma exists_avoid {X : Finset H} (hX : X.card = 3) (a b : H) : ∃ u ∈ X, u ≠ a ∧ u ≠ b := by
  have h1 := pred_card_le_card_erase (s := X) (a := a)
  have h2 := pred_card_le_card_erase (s := X.erase a) (a := b)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < ((X.erase a).erase b).card by omega)
  have hu1 := mem_erase.mp hu
  have hu2 := mem_erase.mp hu1.2
  exact ⟨u, hu2.2, hu2.1, hu1.1⟩

/-- the two triangles, each avoiding one colour that may depend on an end of the other line -/
lemma tri_pair [Fintype H] {X Y : Finset H} (hX : X.card = 3) (hY : Y.card = 3)
    (c0 c1 : (ℕ → H) → H)
    (h0 : (∃ c, ∀ r, c0 r = c) ∨ ∃ (p : Bool) (v : H), ∀ r, c0 r = ep p r + v)
    (h1 : (∃ c, ∀ r, c1 r = c) ∨ ∃ (p : Bool) (v : H), ∀ r, c1 r = ep p r + v) :
    ∃ rX rY : ℕ → H, PathOn X rX ∧ PathOn Y rY ∧
      (∀ i, i + 1 < 3 → rX i + rX (i + 1) ≠ c0 rY) ∧
      (∀ i, i + 1 < 3 → rY i + rY (i + 1) ≠ c1 rX) := by
  rcases h0 with ⟨c, hc⟩ | ⟨p0, v0, hc0⟩
  · obtain ⟨u, hu, hu1, -⟩ := exists_avoid hX (∑ x ∈ X, x - c) 0
    obtain ⟨rX, hrX, -, hXa⟩ := tri_line hX hu (c := c) (fun h => hu1 (eq_sub_of_add_eq h))
    obtain ⟨w, hw, hw1, -⟩ := exists_avoid hY (∑ x ∈ Y, x - c1 rX) 0
    obtain ⟨rY, hrY, -, hYa⟩ := tri_line hY hw (c := c1 rX) (fun h => hw1 (eq_sub_of_add_eq h))
    exact ⟨rX, rY, hrX, hrY, fun i hi => by rw [hc]; exact hXa i hi, hYa⟩
  rcases h1 with ⟨c, hc⟩ | ⟨p1, v1, hc1⟩
  · obtain ⟨w, hw, hw1, -⟩ := exists_avoid hY (∑ x ∈ Y, x - c) 0
    obtain ⟨rY, hrY, -, hYa⟩ := tri_line hY hw (c := c) (fun h => hw1 (eq_sub_of_add_eq h))
    obtain ⟨u, hu, hu1, -⟩ := exists_avoid hX (∑ x ∈ X, x - c0 rY) 0
    obtain ⟨rX, hrX, -, hXa⟩ := tri_line hX hu (c := c0 rY) (fun h => hu1 (eq_sub_of_add_eq h))
    exact ⟨rX, rY, hrX, hrY, hXa, fun i hi => by rw [hc]; exact hYa i hi⟩
  obtain ⟨u, hu, -, -⟩ := exists_avoid hX 0 0
  obtain ⟨w, hw, hw1, hw2⟩ := exists_avoid hY (∑ x ∈ X, x - u - v0) (∑ x ∈ Y, x - u - v1)
  obtain ⟨rX, hrX, hepX, hXa⟩ := tri_line_ep hX hu (c := w + v0)
    (fun h => hw1 (by rw [← h]; abel)) p1
  obtain ⟨rY, hrY, hepY, hYa⟩ := tri_line_ep hY hw (c := u + v1)
    (fun h => hw2 (by rw [← h]; abel)) p0
  refine ⟨rX, rY, hrX, hrY, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hc0, hepY]
    exact hXa i hi
  · rw [hc1, hepX]
    exact hYa i hi

/-- the lines over the image cycle: `rX` over `b 0 = b t`, `rY` over `b k`, `S j` elsewhere -/
def Rf (t k : ℕ) (S : ℕ → ℕ → H) (rX rY : ℕ → H) (j : ℕ) : ℕ → H :=
  if j = 0 ∨ j = t then rX else if j = k then rY else S j

lemma Rf_0 (t k : ℕ) (S : ℕ → ℕ → H) (rX rY : ℕ → H) : Rf t k S rX rY 0 = rX := by
  simp [Rf]

lemma Rf_t (t k : ℕ) (S : ℕ → ℕ → H) (rX rY : ℕ → H) : Rf t k S rX rY t = rX := by
  simp [Rf]

lemma Rf_k {t k : ℕ} (S : ℕ → ℕ → H) (rX rY : ℕ → H) (h0 : k ≠ 0) (ht : k ≠ t) :
    Rf t k S rX rY k = rY := by
  simp [Rf, h0, ht]

lemma Rf_o {t k j : ℕ} (S : ℕ → ℕ → H) (rX rY : ℕ → H) (h0 : j ≠ 0) (ht : j ≠ t) (hk : j ≠ k) :
    Rf t k S rX rY j = S j := by
  simp [Rf, h0, ht, hk]

lemma Rf_iX {t k j : ℕ} (S : ℕ → ℕ → H) (rX rX' rY : ℕ → H) (h0 : j ≠ 0) (ht : j ≠ t) :
    Rf t k S rX rY j = Rf t k S rX' rY j := by
  simp [Rf, h0, ht]

lemma Rf_iY {t k j : ℕ} (S : ℕ → ℕ → H) (rX rY rY' : ℕ → H) (hk : j ≠ k) :
    Rf t k S rX rY j = Rf t k S rX rY' j := by
  simp [Rf, hk]

end LT

/-! ### Lemma 2 (3) -/

section LiftTri
variable {H : Type} [AddCommGroup H] [Fintype H]
open Finset K363.LT
open scoped Classical

theorem lift_tri (ho : Odd2 H) (A : Finset H) (K : AddSubgroup H)
    (hB : 3 ≤ (Img A K).card) (hR : Rainbow (Img A K)) (y₀ y₁ : H ⧸ K) (h01 : y₀ ≠ y₁)
    (h0 : (Fib A K y₀).card = 3) (h1 : (Fib A K y₁).card = 3)
    (h2 : ∀ y, y ≠ y₀ → y ≠ y₁ → (Fib A K y).card ≤ 1) : Rainbow A := by
  have hoq : Odd2 (H ⧸ K) := oddQuot ho K
  set T := (Img A K).card with hT
  have hpos : 0 < T := by omega
  have hImg : ∀ y, y ∈ Img A K ↔ 0 < (Fib A K y).card := by
    intro y
    rw [card_pos]
    simp only [Img, Fib, mem_image, Finset.Nonempty, mem_filter]
  obtain ⟨g, hgm, hgi, hgc⟩ := unpack hpos hR
  have hy0 : y₀ ∈ Img A K := (hImg y₀).mpr (by omega)
  have hy1 : y₁ ∈ Img A K := (hImg y₁).mpr (by omega)
  obtain ⟨z0, hz0⟩ := (hgm y₀).mp hy0
  obtain ⟨b, hb0, hbT, hbcov, hbinj, -, hbcol⟩ := mkcyc hpos g hgm hgi hgc z0
  rw [hz0] at hb0 hbT
  have hbt : b T = b 0 := by rw [hb0, hbT]
  have hA : ∀ x ∈ A, ∃ j < T, (QuotientAddGroup.mk x : H ⧸ K) = b j := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := (hbcov _).mp (mem_image_of_mem _ hx)
    exact ⟨j, hj, hjx.symm⟩
  obtain ⟨k, hk, hbk⟩ := (hbcov y₁).mp hy1
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact h01 (hb0.symm.trans hbk)
  have hm1 : ∀ j < T, 1 ≤ (Fib A K (b j)).card := fun j hj =>
    (hImg _).mp ((hbcov _).mpr ⟨j, hj, rfl⟩)
  have hsing : ∀ j < T, j ≠ 0 → j ≠ k → (Fib A K (b j)).card = 1 := by
    intro j hj hj0 hjk
    have a := h2 (b j) (fun h => hj0 (hbinj j hj 0 hpos (h.trans hb0.symm)))
      (fun h => hjk (hbinj j hj k hk (h.trans hbk.symm)))
    have := hm1 j hj
    omega
  have hS : ∀ j, ∃ r : ℕ → H, j < T → j ≠ 0 → j ≠ k → PathOn (Fib A K (b j)) r := by
    intro j
    by_cases hj : j < T ∧ j ≠ 0 ∧ j ≠ k
    · obtain ⟨r, hr⟩ := fibpath (Fib A K (b j)) (by rw [hsing j hj.1 hj.2.1 hj.2.2]; norm_num)
        (fun h => by rw [hsing j hj.1 hj.2.1 hj.2.2] at h; omega)
      exact ⟨r, fun _ _ _ => hr⟩
    · exact ⟨0, fun a b c => absurd ⟨a, b, c⟩ hj⟩
  choose S hS using hS
  have hm0 : (Fib A K (b 0)).card = 3 := by rw [hb0]; exact h0
  have hmk : (Fib A K (b k)).card = 3 := by rw [hbk]; exact h1
  have hT3 : 3 ≤ T := hB
  -- the colour to avoid in the triangle over `y₀`
  have hc0 : ∃ c0 : (ℕ → H) → H,
      ((∃ c, ∀ r, c0 r = c) ∨ ∃ (p : Bool) (v : H), ∀ r, c0 r = ep p r + v) ∧
      ∀ rX rY, ∀ j' < T, b 0 + b 0 = b j' + b (j' + 1) →
        Rf T k S rX rY j' ((Fib A K (b j')).card - 1) + Rf T k S rX rY (j' + 1) 0 = c0 rY := by
    by_cases hex : ∃ j' < T, b 0 + b 0 = b j' + b (j' + 1)
    · obtain ⟨j', hj', hh⟩ := hex
      have hj'0 : j' ≠ 0 := by
        rintro rfl
        exact absurd (hbinj 0 hpos 1 (by omega) (add_left_cancel hh)) (by omega)
      have hj't : j' + 1 ≠ T := by
        intro h
        rw [h, hbt] at hh
        exact hj'0 (hbinj j' hj' 0 hpos (add_right_cancel hh).symm)
      refine ⟨fun rY => Rf T k S 0 rY j' ((Fib A K (b j')).card - 1) + Rf T k S 0 rY (j' + 1) 0,
        ?_, ?_⟩
      · by_cases hjk : j' = k
        · subst hjk
          refine Or.inr ⟨false, S (j' + 1) 0, fun r => ?_⟩
          simp only [ep]
          rw [Rf_k S 0 r hj'0 (by omega), hmk, Rf_o S 0 r (by omega) hj't (by omega)]
          rfl
        · by_cases hjk' : j' + 1 = k
          · refine Or.inr ⟨true, S j' ((Fib A K (b j')).card - 1), fun r => ?_⟩
            simp only [ep]
            rw [Rf_o S 0 r hj'0 (by omega) hjk, hjk', Rf_k S 0 r hk0 (by omega), add_comm]
            rfl
          · refine Or.inl ⟨S j' ((Fib A K (b j')).card - 1) + S (j' + 1) 0, fun r => ?_⟩
            simp only
            rw [Rf_o S 0 r hj'0 (by omega) hjk, Rf_o S 0 r (by omega) hj't hjk']
      · intro rX rY j'' hj'' hh''
        have := hbcol j'' hj'' j' hj' (hh''.symm.trans hh)
        subst this
        simp only
        rw [Rf_iX S rX 0 rY hj'0 (by omega), Rf_iX S rX 0 rY (by omega) hj't]
    · exact ⟨fun _ => 0, Or.inl ⟨0, fun _ => rfl⟩,
        fun rX rY j' hj' hh => absurd ⟨j', hj', hh⟩ hex⟩
  -- the colour to avoid in the triangle over `y₁`
  have hc1 : ∃ c1 : (ℕ → H) → H,
      ((∃ c, ∀ r, c1 r = c) ∨ ∃ (p : Bool) (v : H), ∀ r, c1 r = ep p r + v) ∧
      ∀ rX rY, ∀ j' < T, b k + b k = b j' + b (j' + 1) →
        Rf T k S rX rY j' ((Fib A K (b j')).card - 1) + Rf T k S rX rY (j' + 1) 0 = c1 rX := by
    by_cases hex : ∃ j' < T, b k + b k = b j' + b (j' + 1)
    · obtain ⟨j', hj', hh⟩ := hex
      have hjk : j' ≠ k := by
        rintro rfl
        have e := add_left_cancel hh
        rcases Nat.lt_or_ge (j' + 1) T with h | h
        · exact absurd (hbinj j' hj' (j' + 1) h e) (by omega)
        · rw [show j' + 1 = T by omega, hbt] at e
          exact hk0 (hbinj j' hj' 0 hpos e)
      have hjk' : j' + 1 ≠ k := by
        intro h
        rw [h] at hh
        exact hjk (hbinj j' hj' k hk (add_right_cancel hh).symm)
      refine ⟨fun rX => Rf T k S rX 0 j' ((Fib A K (b j')).card - 1) + Rf T k S rX 0 (j' + 1) 0,
        ?_, ?_⟩
      · by_cases hj0 : j' = 0
        · subst hj0
          refine Or.inr ⟨false, S 1 0, fun r => ?_⟩
          simp only [ep]
          rw [Rf_0, hm0, Rf_o S r 0 (by omega) (by omega) hjk']
          rfl
        · by_cases hjt : j' + 1 = T
          · refine Or.inr ⟨true, S j' ((Fib A K (b j')).card - 1), fun r => ?_⟩
            simp only [ep]
            rw [Rf_o S r 0 hj0 (by omega) hjk, hjt, Rf_t, add_comm]
            rfl
          · refine Or.inl ⟨S j' ((Fib A K (b j')).card - 1) + S (j' + 1) 0, fun r => ?_⟩
            simp only
            rw [Rf_o S r 0 hj0 (by omega) hjk, Rf_o S r 0 (by omega) hjt hjk']
      · intro rX rY j'' hj'' hh''
        have := hbcol j'' hj'' j' hj' (hh''.symm.trans hh)
        subst this
        simp only
        rw [Rf_iY S rX rY 0 hjk, Rf_iY S rX rY 0 hjk']
    · exact ⟨fun _ => 0, Or.inl ⟨0, fun _ => rfl⟩,
        fun rX rY j' hj' hh => absurd ⟨j', hj', hh⟩ hex⟩
  obtain ⟨c0, hc0f, hc0⟩ := hc0
  obtain ⟨c1, hc1f, hc1⟩ := hc1
  obtain ⟨rX, rY, hrX, hrY, hXa, hYa⟩ := tri_pair h0 h1 c0 c1 hc0f hc1f
  refine glue_blocks ho (t := T) (by omega) b hbt hbinj hbcol hA
    (fun j => (Fib A K (b j)).card) (fun _ _ => rfl) hm1 (Rf T k S rX rY) ?_ ?_ ?_
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [Rf_0, hb0]
      exact hrX
    · by_cases hjk : j = k
      · subst hjk
        rw [Rf_k S rX rY hj0 (by omega), hbk]
        exact hrY
      · rw [Rf_o S rX rY hj0 (by omega) hjk]
        exact hS j hj hj0 hjk
  · rw [Rf_t, Rf_0]
  · intro j hj i hi j' hj' hh
    by_cases hj0 : j = 0
    · subst hj0
      rw [Rf_0, hc0 rX rY j' hj' hh]
      exact hXa i (by rw [hm0] at hi; exact hi)
    · by_cases hjk : j = k
      · subst hjk
        rw [Rf_k S rX rY hj0 (by omega), hc1 rX rY j' hj' hh]
        exact hYa i (by rw [hmk] at hi; exact hi)
      · rw [hsing j hj hj0 hjk] at hi
        omega

end LiftTri
end K363
end

section
/-! Remaining definitions. -/

namespace K363
open Finset
open scoped Classical

/-! ### ENG: determinant engine -/

/-! ### CERT: from forced shape to nonvanishing -/

/-! ### CUT: shared combinatorial lemmas -/

section Cut
variable {k Y : Type} [Field k] [AddCommGroup Y] {C : Cfg k Y}

end Cut

/-! ### CASES: the constructions of the paper, on abstract fibre data -/

section Cases
variable {k Y : Type} [Field k] [CharP k 2] [AddCommGroup Y] [Fintype Y]
  {C : Cfg k Y} {a b : Y} {m₀ h r : ℕ}

end Cases

/-! ### LIFT: Lemma 2 and the cyclic case (Lemma 4) -/

section Lift
variable {H : Type} [AddCommGroup H] [Fintype H]

/-- labels of the fibres with more than `j` points -/
noncomputable def Lev (A : Finset H) (K : AddSubgroup H) (j : ℕ) : Finset (H ⧸ K) :=
  univ.filter fun y => j < (Fib A K y).card

end Lift

/-! ### CHAR: characters in characteristic two (section 4.7) -/

section Char
variable {H : Type} [AddCommGroup H] [Fintype H]
end Char

/-! ### FIN: smallest counterexample and counting (sections 5, 6) -/

end K363
end

section
/-! FIN: sections 5 and 6 of the paper. Main result `K363.fin_final`, the statement of `final`. -/

namespace K363
open Finset
open scoped Classical
theorem fin_rot_cast {a b : ℕ} (h : a = b) (i : Fin a) : finRotate b (finCongr h i) = finCongr h (finRotate a i) := by
  subst h; rfl
theorem rb_transport {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] {A : Finset G} {B : Finset G'} (φ : B ≃ A)
    (hs : ∀ u v u' v' : B, (φ u : G) + φ v = φ u' + φ v' → (u : G') + v = u' + v') (h : Rainbow B) : Rainbow A := by
  obtain ⟨e, he⟩ := h
  have hc : B.card = A.card := by
    have := Fintype.card_congr φ; simpa using this
  refine ⟨(finCongr hc).symm.trans (e.trans φ), fun i j hij => ?_⟩
  simp only [Equiv.trans_apply] at hij
  have k := hs _ _ _ _ hij
  have r : ∀ i : Fin A.card, (finCongr hc).symm (finRotate A.card i) = finRotate B.card ((finCongr hc).symm i) := by
    intro i
    have := fin_rot_cast hc ((finCongr hc).symm i)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, Equiv.symm_apply_apply]
  rw [r, r] at k
  exact (finCongr hc).symm.injective (he k)
theorem rb_of_image {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] [DecidableEq G'] (f : G →+ G') {A : Finset G}
    (hf : Set.InjOn f A) (h : Rainbow (A.image f)) : Rainbow A := by
  let φ : A ≃ A.image f := Equiv.ofBijective (fun x => ⟨f x, Finset.mem_image_of_mem f x.2⟩) ⟨fun x y hxy => by
      have : f x = f y := congrArg Subtype.val hxy
      exact Subtype.ext (hf x.2 y.2 this), fun y => by
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
  refine rb_transport φ.symm (fun u v u' v' huv => ?_) h
  have e : ∀ w, ((φ (φ.symm w) : A.image f) : G') = w := fun w => by rw [Equiv.apply_symm_apply]
  have := congrArg f huv
  rw [map_add, map_add] at this
  have g : ∀ w, f (φ.symm w : G) = w := fun w => e w
  rwa [g, g, g, g] at this
theorem odd2_of_odd {H : Type} [AddCommGroup H] [Fintype H] (ho : Odd (Fintype.card H)) : Odd2 H := by
  intro y hy
  have h1 : addOrderOf y ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact hy)
  have h2 : addOrderOf y ∣ Fintype.card H := addOrderOf_dvd_card
  have h3 : addOrderOf y ∣ Nat.gcd 2 (Fintype.card H) := Nat.dvd_gcd h1 h2
  have h4 : Nat.gcd 2 (Fintype.card H) = 1 := by
    obtain ⟨k, hk⟩ := ho; rw [hk]; simp [Nat.gcd_comm]
  rw [h4, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h3; exact h3
theorem card_quot_dvd {H : Type} [AddCommGroup H] [Fintype H] (K : AddSubgroup H) :
    Fintype.card (H ⧸ K) * Nat.card K = Fintype.card H := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K).symm
theorem odd_quot {H : Type} [AddCommGroup H] [Fintype H] (ho : Odd (Fintype.card H)) (K : AddSubgroup H) :
    Odd (Fintype.card (H ⧸ K)) := by
  rw [← card_quot_dvd K] at ho; exact (Nat.odd_mul.1 ho).1
theorem quot_lt {H : Type} [AddCommGroup H] [Fintype H] (K : AddSubgroup H) (hK : K ≠ ⊥) :
    Fintype.card (H ⧸ K) < Fintype.card H := by
  rw [← card_quot_dvd K]
  have h1 : 1 < Nat.card K := by
    rw [AddSubgroup.one_lt_card_iff_ne_bot]; exact hK
  have h0 : 0 < Fintype.card (H ⧸ K) := Fintype.card_pos
  nlinarith
end K363
namespace K363
open Finset
open scoped Classical
structure MinCx {H : Type} [AddCommGroup H] [Fintype H] (A : Finset H) : Prop where
  nr : ¬ Rainbow A
  ho : Odd (Fintype.card H)
  big : 2 < A.card
  ih1 : ∀ (H' : Type) [AddCommGroup H'] [Fintype H'], Odd (Fintype.card H') → ∀ A' : Finset H', 2 < A'.card →
    A'.card < A.card → Rainbow A'
  ih2 : ∀ (H' : Type) [AddCommGroup H'] [Fintype H'], Odd (Fintype.card H') → Fintype.card H' < Fintype.card H →
    ∀ A' : Finset H', A'.card = A.card → Rainbow A'
def TallM {Y : Type} (m : Y → ℕ) (a b : Y) (m₀ h r : ℕ) : Prop :=
  a ≠ b ∧ m a = h ∧ m b = r ∧ h ≤ r ∧ m₀ ≤ h ∧ 1 ≤ m₀ ∧ (∀ y, y ≠ a → y ≠ b → m y ≤ m₀) ∧ ∃ y, y ≠ a ∧ y ≠ b ∧ m y = m₀
theorem TallM.tall {k Y : Type} [Field k] [AddCommGroup Y] [Fintype Y] {C : Cfg k Y} {m : Y → ℕ} (hm : ∀ y, C.m y = m y)
    {a b : Y} {m₀ h r : ℕ} (t : TallM m a b m₀ h r) : Tall C a b m₀ h r := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := t
  exact ⟨t1, by rw [hm]; exact t2, by rw [hm]; exact t3, t4, t5, t6, fun y h1 h2 => by rw [hm]; exact t7 y h1 h2,
    by obtain ⟨y, h1, h2, h3⟩ := t8; exact ⟨y, h1, h2, by rw [hm]; exact h3⟩⟩
theorem TallM.swap {Y : Type} {m : Y → ℕ} {a b : Y} {m₀ r : ℕ} (t : TallM m a b m₀ r r) : TallM m b a m₀ r r := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := t
  exact ⟨t1.symm, t3, t2, le_rfl, t5, t6, fun y h1 h2 => t7 y h2 h1, by
    obtain ⟨y, h1, h2, h3⟩ := t8; exact ⟨y, h2, h1, h3⟩⟩
theorem tall_exists {Y : Type} [Fintype Y] (m : Y → ℕ) (h3 : 3 ≤ (univ.filter fun y => 0 < m y).card)
    (h2 : 2 ≤ (univ.filter fun y => 2 ≤ m y).card) : ∃ a b m₀ h r, TallM m a b m₀ h r ∧ 2 ≤ h := by
  have ne : (univ : Finset Y).Nonempty := by
    by_contra e; rw [not_nonempty_iff_eq_empty] at e; rw [e] at h3; simp at h3
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ m ne
  have ne2 : (univ.erase b).Nonempty := by
    by_contra e; rw [not_nonempty_iff_eq_empty] at e
    have : (univ.filter fun y => 0 < m y) ⊆ {b} := fun y _ => by
      by_contra g; have : y ∈ univ.erase b := mem_erase.2 ⟨by simpa using g, mem_univ _⟩
      rw [e] at this; simp at this
    have := card_le_card this; simp at this; omega
  obtain ⟨a, ha, ha'⟩ := Finset.exists_max_image (univ.erase b) m ne2
  have hab : a ≠ b := (mem_erase.1 ha).1
  have ne3 : ((univ.erase b).erase a).Nonempty := by
    by_contra e; rw [not_nonempty_iff_eq_empty] at e
    have : (univ.filter fun y => 0 < m y) ⊆ {a, b} := fun y _ => by
      by_contra g; simp only [mem_insert, mem_singleton, not_or] at g
      have : y ∈ (univ.erase b).erase a := mem_erase.2 ⟨g.1, mem_erase.2 ⟨g.2, mem_univ _⟩⟩
      rw [e] at this; simp at this
    have := (card_le_card this).trans (card_le_two); omega
  obtain ⟨c, hc, hc'⟩ := Finset.exists_max_image ((univ.erase b).erase a) m ne3
  have hca : c ≠ a := (mem_erase.1 hc).1
  have hcb : c ≠ b := (mem_erase.1 (mem_erase.1 hc).2).1
  have mem3 : ∀ y, y ≠ a → y ≠ b → y ∈ (univ.erase b).erase a := fun y h1 h2 => mem_erase.2 ⟨h1, mem_erase.2 ⟨h2, mem_univ _⟩⟩
  refine ⟨a, b, m c, m a, m b, ⟨hab, rfl, rfl, hb a (mem_univ _), ha' c (mem_erase.2 ⟨hcb, mem_univ _⟩), ?_,
    fun y h1 h2 => hc' y (mem3 y h1 h2), c, hca, hcb, rfl⟩, ?_⟩
  · by_contra g
    have : (univ.filter fun y => 0 < m y) ⊆ {a, b} := fun y hy => by
      by_contra g'; simp only [mem_insert, mem_singleton, not_or] at g'
      have := hc' y (mem3 y g'.1 g'.2); simp at hy; omega
    have := (card_le_card this).trans (card_le_two); omega
  · by_contra g
    have : (univ.filter fun y => 2 ≤ m y) ⊆ {b} := fun y hy => by
      by_contra g'; simp at g' hy
      have := ha' y (mem_erase.2 ⟨g', mem_univ _⟩); omega
    have := card_le_card this; simp at this; omega
section Kern
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H}
theorem mem_img (K : AddSubgroup H) (y : H ⧸ K) : y ∈ Img A K ↔ 0 < (Fib A K y).card := by
  simp only [Img, Fib, mem_image, card_pos, Finset.Nonempty, mem_filter]
theorem img_filter (K : AddSubgroup H) : (univ.filter fun y => 0 < (Fib A K y).card) = Img A K := by
  ext y; simp [mem_img]
theorem MinCx.not_coset (M : MinCx A) (K : AddSubgroup H) [IsAddCyclic K] : ¬ ∀ x ∈ A, ∀ y ∈ A, x - y ∈ K :=
  fun h => M.nr (cyclic_case (odd2_of_odd M.ho) A (by have := M.big; omega) K h)
theorem MinCx.not_inj (M : MinCx A) (K : AddSubgroup H) (hK : K ≠ ⊥) : ¬ Set.InjOn (QuotientAddGroup.mk' K) A := by
  intro hi
  apply M.nr
  refine rb_of_image (QuotientAddGroup.mk' K) hi ?_
  exact M.ih2 (H ⧸ K) (odd_quot M.ho K) (quot_lt K hK) _ (card_image_of_injOn hi)
theorem MinCx.img_lt (M : MinCx A) (K : AddSubgroup H) (hK : K ≠ ⊥) : (Img A K).card < A.card := by
  have := M.not_inj K hK
  rw [← Finset.card_image_iff] at this
  exact lt_of_le_of_ne card_image_le this
theorem MinCx.small (M : MinCx A) (K : AddSubgroup H) (hK : K ≠ ⊥) (D : Finset (H ⧸ K)) (hD : D ⊆ Img A K)
    (h3 : 3 ≤ D.card) : Rainbow D :=
  M.ih1 (H ⧸ K) (odd_quot M.ho K) D (by omega) (lt_of_le_of_lt (card_le_card hD) (M.img_lt K hK))
theorem fib_sub (K : AddSubgroup H) (y : H ⧸ K) : ∀ x ∈ Fib A K y, ∀ x' ∈ Fib A K y, x - x' ∈ K := by
  intro x hx x' hx'
  simp only [Fib, mem_filter] at hx hx'
  have : (QuotientAddGroup.mk x : H ⧸ K) = QuotientAddGroup.mk x' := hx.2.trans hx'.2.symm
  rw [QuotientAddGroup.eq] at this
  have := K.neg_mem this; simpa [sub_eq_add_neg, add_comm] using this
theorem MinCx.fib_rb (M : MinCx A) (K : AddSubgroup H) [IsAddCyclic K] (y : H ⧸ K) (h3 : 3 ≤ (Fib A K y).card) :
    Rainbow (Fib A K y) :=
  cyclic_case (odd2_of_odd M.ho) _ h3 K (fib_sub K y)
theorem MinCx.three (M : MinCx A) (K : AddSubgroup H) [IsAddCyclic K] (hK : K ≠ ⊥) : 3 ≤ (Img A K).card := by
  by_contra g
  have hne : (Img A K).Nonempty := by
    have : 0 < A.card := by have := M.big; omega
    obtain ⟨x, hx⟩ := card_pos.1 this; exact ⟨_, mem_image_of_mem _ hx⟩
  by_cases h1 : (Img A K).card = 1
  · obtain ⟨y, hy⟩ := card_eq_one.1 h1
    apply M.not_coset K
    intro x hx x' hx'
    have e1 : (QuotientAddGroup.mk x : H ⧸ K) ∈ Img A K := mem_image_of_mem _ hx
    have e2 : (QuotientAddGroup.mk x' : H ⧸ K) ∈ Img A K := mem_image_of_mem _ hx'
    rw [hy, mem_singleton] at e1 e2
    exact fib_sub K y x (by simp only [Fib, mem_filter]; exact ⟨hx, e1⟩) x' (by simp only [Fib, mem_filter]; exact ⟨hx', e2⟩)
  · have h2 : (Img A K).card = 2 := by have := card_pos.2 hne; omega
    exact M.nr (lift_two (odd2_of_odd M.ho) A (by have := M.big; omega) K h2 (fun y h => M.fib_rb K y h))
theorem MinCx.two (M : MinCx A) (K : AddSubgroup H) [IsAddCyclic K] (hK : K ≠ ⊥) :
    2 ≤ (univ.filter fun y => 2 ≤ (Fib A K y).card).card := by
  by_contra g
  have hni := M.not_inj K hK
  simp only [Set.InjOn, not_forall] at hni
  obtain ⟨x, hx, x', hx', he, hne⟩ := hni
  set y₀ : H ⧸ K := QuotientAddGroup.mk x
  have hy : 2 ≤ (Fib A K y₀).card := by
    have : ({x, x'} : Finset H) ⊆ Fib A K y₀ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · simp only [Fib, mem_filter, y₀]; exact ⟨Finset.mem_coe.1 hx, trivial⟩
      · simp only [Fib, mem_filter, y₀]; exact ⟨Finset.mem_coe.1 hx', he.symm⟩
    have := card_le_card this; rw [card_pair hne] at this; exact this
  have h1 : ∀ y, y ≠ y₀ → (Fib A K y).card ≤ 1 := by
    intro y hy'
    by_contra g'
    have : ({y, y₀} : Finset (H ⧸ K)) ⊆ univ.filter fun y => 2 ≤ (Fib A K y).card := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp <;> omega
    have := card_le_card this; rw [card_pair hy'] at this; omega
  exact M.nr (lift_one (odd2_of_odd M.ho) A K (M.three K hK) (M.small K hK _ subset_rfl (M.three K hK)) y₀ h1
    (fun h => M.fib_rb K y₀ h))
theorem MinCx.tall (M : MinCx A) (K : AddSubgroup H) [IsAddCyclic K] (hK : K ≠ ⊥) :
    ∃ a b m₀ h r, TallM (fun y => (Fib A K y).card) a b m₀ h r ∧ 2 ≤ h :=
  tall_exists _ (by rw [img_filter]; exact M.three K hK) (M.two K hK)
theorem MinCx.eng (M : MinCx A) (K : AddSubgroup H) (hK : K ≠ ⊥) (k : Type) [Field k] [CharP k 2] (χ : AddChar H k)
    (hχ : ∀ x ∈ K, χ x = 1 → x = 0)
    (hc : ∀ C : Cfg k (H ⧸ K), (∀ y, C.m y = (Fib A K y).card) → Levels C → Odd2 (H ⧸ K) →
      (∀ y, 0 < C.m y → C.ρ y (C.m y) (C.m y - 1) = ∑ x ∈ Fib A K y, χ x) →
      (∀ y, C.m y = Nat.card K → ∀ i, 0 < i → C.ρ y (Nat.card K) i = 0) → ∃ P : Plan C, P.HamNZ) : False := by
  obtain ⟨C, h1, h2, h3, h4⟩ := engine A (by have := M.big; omega) K χ hχ
  have hl : Levels C := by
    intro j hj
    refine M.small K hK _ ?_ hj
    intro y hy
    simp only [Cfg.D, mem_filter, mem_univ, true_and] at hy
    rw [mem_img, ← show C.m y = (Fib A K y).card from h1 y]; omega
  obtain ⟨P, hP⟩ := hc C h1 hl (odd2_of_odd (odd_quot M.ho K)) h2 h3
  exact M.nr (h4 P hP)
end Kern
end K363
namespace K363
open Finset
open scoped Classical
section P
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H}
theorem fib_le (K : AddSubgroup H) (y : H ⧸ K) : (Fib A K y).card ≤ Nat.card K := by
  rcases (Fib A K y).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]; simp
  · rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun x : Fib A K y => (⟨x - x₀, fib_sub K y x x.2 x₀ hx₀⟩ : K)) ?_
    intro u v huv
    have := congrArg Subtype.val huv
    simp only [sub_left_inj] at this
    exact Subtype.ext this
theorem fib_full (K : AddSubgroup H) (y : H ⧸ K) {x₀ : H} (hx : x₀ ∈ Fib A K y) (h : ∀ j ∈ K, x₀ + j ∈ Fib A K y) :
    Nat.card K ≤ (Fib A K y).card := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun j : K => (⟨x₀ + j, h j j.2⟩ : Fib A K y)) ?_
  intro u v huv
  have := congrArg Subtype.val huv
  simp only [add_right_inj] at this
  exact Subtype.ext this
theorem card_dvd (K : AddSubgroup H) : Nat.card K ∣ Fintype.card H := by
  rw [← Nat.card_eq_fintype_card]; exact AddSubgroup.card_addSubgroup_dvd_card K
theorem odd_of_dvd {p : ℕ} (ho : Odd (Fintype.card H)) (K : AddSubgroup H) (hK : Nat.card K = p) : Odd p := by
  obtain ⟨c, hc⟩ := card_dvd K; rw [hK] at hc; rw [hc] at ho; exact (Nat.odd_mul.1 ho).1
theorem char2_ne {k : Type} [Field k] [CharP k 2] {u v : k} (h : u ≠ v) : u + v ≠ 0 := by
  intro e; apply h
  have : u = -v := eq_neg_of_add_eq_zero_left e
  rw [this, CharTwo.neg_eq]
theorem MinCx.lemma5 (M : MinCx A) (K : AddSubgroup H) {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p) {a b : H ⧸ K} {m₀ h r : ℕ}
    (t : TallM (fun y => (Fib A K y).card) a b m₀ h r) (h2 : 2 ≤ h) : h = p ∧ r = p ∧ m₀ = p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsAddCyclic K := isAddCyclic_of_prime_card hK
  have hK0 : K ≠ ⊥ := by rw [← AddSubgroup.one_lt_card_iff_ne_bot, hK]; exact hp.one_lt
  have ho := odd2_of_odd M.ho
  have tt := t
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := tt
  have hrp : r ≤ p := by have := fib_le (A := A) K b; rw [hK] at this; simp only at t3; omega
  have hpo : Odd p := odd_of_dvd M.ho K hK
  obtain ⟨k, _, _, χ, hχ⟩ := exists_char ho K
  rcases Nat.even_or_odd (h - m₀) with hd | hd
  · exfalso
    by_cases hr3 : 3 ≤ r
    · by_cases hn : r = 3 ∧ h = 3 ∧ m₀ = 1
      · obtain ⟨e1, e2, e3⟩ := hn
        refine M.nr (lift_tri ho A K (M.three K hK0) (M.small K hK0 _ subset_rfl (M.three K hK0)) a b t1 ?_ ?_ ?_)
        · rw [show (Fib A K a).card = h from t2, e2]
        · rw [show (Fib A K b).card = r from t3, e1]
        · intro y h1 h2; have := t7 y h1 h2; simp only at this; omega
      · exact M.eng K hK0 k χ hχ fun C hm hl ho' _ _ => caseX ho' (t.tall hm) hl h2 hd hr3 hn
    · have er : r = 2 := by omega
      have eh : h = 2 := by omega
      have em : m₀ = 2 := by
        obtain ⟨c, hc⟩ := hd; omega
      subst er eh em
      refine M.eng K hK0 k χ hχ fun C hm hl ho' hs _ => caseY1 ho' (t.tall hm) hl fun y hy => ?_
      have := hs y (by omega); rw [hy] at this; rw [this]
      have hy' : (Fib A K y).card = 2 := by rw [← hm]; exact hy
      obtain ⟨u, v, huv, e⟩ := card_eq_two.1 hy'
      rw [e, sum_pair huv]
      refine char2_ne fun g => huv ?_
      have hd : u - v ∈ K := fib_sub K y u (by rw [e]; simp) v (by rw [e]; simp)
      have : χ (u - v) = 1 := by
        rw [AddChar.map_sub_eq_div, g, div_self]
        intro z; have := congrArg (fun w => w * χ (-v)) z
        simp only [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, zero_mul] at this
        exact one_ne_zero this
      exact sub_eq_zero.1 (hχ _ hd this)
  · by_cases hh : h < p
    · exfalso
      have hne : ∃ x ∈ Fib A K a, ∃ j ∈ K, x + j ∉ Fib A K a := by
        have : 0 < (Fib A K a).card := by simp only at t2; omega
        obtain ⟨x, hx⟩ := card_pos.1 this
        by_contra g; push Not at g
        have := fib_full K a hx (g x hx); rw [hK] at this; simp only at t2; omega
      obtain ⟨k, _, _, χ, hχ, hs⟩ := exists_char_sum ho K K hp (by rw [hK, pow_one]) hK le_rfl (Fib A K a) (fib_sub K a) hne
      refine M.eng K hK0 k χ hχ fun C hm hl ho' hs' _ => caseY2 ho' (t.tall hm) hl hd ?_
      have ha : C.m a = h := by rw [hm]; exact t2
      have := hs' a (by omega); rw [ha] at this; rw [this]; exact hs
    · have eh : h = p := by have := fib_le (A := A) K a; rw [hK] at this; simp only at t2; omega
      have er : r = p := by omega
      refine ⟨eh, er, ?_⟩
      by_contra g
      have hd3 : 3 ≤ r - m₀ := by obtain ⟨c, hc⟩ := hd; omega
      exfalso
      subst eh er
      refine M.eng K hK0 k χ hχ fun C hm hl ho' _ hf => caseZ ho' (t.tall hm) hl hpo hd hd3 ?_ ?_
      · intro i hi; have := hf a (by rw [hm]; exact t2.trans hK.symm) i hi; rwa [hK] at this
      · intro i hi; have := hf b (by rw [hm]; exact t3.trans hK.symm) i hi; rwa [hK] at this
end P
end K363
namespace K363
open Finset
open scoped Classical
section P6
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H}
noncomputable def EE (A : Finset H) (K : AddSubgroup H) (p : ℕ) : Finset (H ⧸ K) := univ.filter fun y => p - 2 < (Fib A K y).card
theorem MinCx.half6 (M : MinCx A) (K : AddSubgroup H) {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p) {a b : H ⧸ K}
    (t : TallM (fun y => (Fib A K y).card) a b (p - 1) p p) {Q : Finset (H ⧸ K)}
    (hQ : ∀ x ∈ EE A K p, ∀ a : H ⧸ K, ∃ v ∈ EE A K p, v ≠ a ∧ v ≠ x ∧ ∃ q : ℕ → H ⧸ K,
      q 0 = v ∧ q ((EE A K p).card - 1) = x ∧ q (EE A K p).card = v ∧ (∀ y, y ∈ EE A K p ↔ ∃ j < (EE A K p).card, q j = y) ∧
      (∀ i < (EE A K p).card, ∀ j < (EE A K p).card, q i = q j → i = j) ∧
      (∀ s, s ∈ Q ↔ ∃ i < (EE A K p).card, q i + q (i + 1) = s) ∧
      (∀ i < (EE A K p).card, ∀ j < (EE A K p).card, q i + q (i + 1) = q j + q (j + 1) → i = j)) :
    ∀ x ∈ EE A K p, a + x ∈ Q := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsAddCyclic K := isAddCyclic_of_prime_card hK
  have hK0 : K ≠ ⊥ := by rw [← AddSubgroup.one_lt_card_iff_ne_bot, hK]; exact hp.one_lt
  have hpo : Odd p := odd_of_dvd M.ho K hK
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨c, hc⟩ := hpo; omega
  have ho := odd2_of_odd M.ho
  intro x hx
  obtain ⟨v, hv, hvb, hvx, q, q0, q1, q2, qc, qi, qQ, qcol⟩ := hQ x hx b
  have hn : 0 < (EE A K p).card := card_pos.2 ⟨x, hx⟩
  by_cases hva : v = a
  · rw [qQ]; refine ⟨(EE A K p).card - 1, by omega, ?_⟩
    rw [q1, show (EE A K p).card - 1 + 1 = (EE A K p).card by omega, q2, hva, add_comm]
  obtain ⟨k, _, _, χ, hχ⟩ := exists_char ho K
  obtain ⟨C, h1, h2, h3, h4⟩ := engine A (by have := M.big; omega) K χ hχ
  have h1' : ∀ y, C.m y = (Fib A K y).card := h1
  have hl : Levels C := by
    intro j hj
    refine M.small K hK0 _ ?_ hj
    intro y hy
    simp only [Cfg.D, mem_filter, mem_univ, true_and] at hy
    rw [mem_img, ← h1' y]; omega
  have hD : C.D (p - 2) = EE A K p := by ext y; simp only [Cfg.D, EE, mem_filter, mem_univ, true_and, h1']
  have hfa : ∀ c, (Fib A K c).card = p → ∀ i, 0 < i → C.ρ c p i = 0 := fun c hc i hi => by
    have := h3 c ((h1' c).trans (hc.trans hK.symm)) i hi; rwa [hK] at this
  have tt := t
  obtain ⟨-, t2, t3, -⟩ := tt
  obtain ⟨i, hi, e⟩ := caseW (C := C) (x := x) (v := v) (p := q) (odd2_of_odd (odd_quot M.ho K)) (t.tall h1') hp3 hl (hfa a t2) (hfa b t3) (fun P hP => M.nr (h4 P hP))
    hva hvb q0 (by rw [hD]; exact q1) (by rw [hD]; exact q2) (by rw [hD]; exact qc) (by rw [hD]; exact qi)
    (by rw [hD]; exact qcol)
  rw [hD] at hi
  rw [qQ]; exact ⟨i, hi, e⟩
theorem MinCx.lemma6 (M : MinCx A) (K : AddSubgroup H) {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p) {a b : H ⧸ K}
    (t : TallM (fun y => (Fib A K y).card) a b (p - 1) p p) :
    (EE A K p).image (a + ·) = (EE A K p).image (b + ·) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hK0 : K ≠ ⊥ := by rw [← AddSubgroup.one_lt_card_iff_ne_bot, hK]; exact hp.one_lt
  have hpo : Odd p := odd_of_dvd M.ho K hK
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨c, hc⟩ := hpo; omega
  have hsub : EE A K p ⊆ Img A K := fun y hy => by simp only [EE, mem_filter] at hy; rw [mem_img]; omega
  have h3 : 3 ≤ (EE A K p).card := by
    obtain ⟨t1, t2, t3, -, -, -, -, c, hca, hcb, hc⟩ := t
    have : ({a, b, c} : Finset (H ⧸ K)) ⊆ EE A K p := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      simp only [EE, mem_filter, mem_univ, true_and]
      rcases hy with rfl | rfl | rfl
      · simp only at t2; omega
      · simp only at t3; omega
      · simp only at hc; omega
    have := card_le_card this
    rw [card_insert_of_notMem (by simp [t1, hca.symm]), card_pair hcb.symm] at this; exact this
  obtain ⟨Q, hQc, hQ⟩ := cut_cycle_nbr h3 (M.small K hK0 _ hsub h3)
  have ka := M.half6 K hp hK t hQ
  have kb := M.half6 K hp hK t.swap hQ
  have ea : (EE A K p).image (a + ·) = Q := eq_of_subset_of_card_le (fun s hs => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hs; exact ka x hx) (by rw [hQc, card_image_of_injective _ (add_right_injective a)])
  have eb : (EE A K p).image (b + ·) = Q := eq_of_subset_of_card_le (fun s hs => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hs; exact kb x hx) (by rw [hQc, card_image_of_injective _ (add_right_injective b)])
  rw [ea, eb]
end P6
end K363
namespace K363
open Finset
open scoped Classical
section S6
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H}
structure Six (A : Finset H) where
  p : ℕ
  K : AddSubgroup H
  a : H ⧸ K
  b : H ⧸ K
  hp : p.Prime
  hK : Nat.card K = p
  hmax : ∀ ℓ, ℓ.Prime → ℓ ∣ Fintype.card H → ℓ ≤ p
  t : TallM (fun y => (Fib A K y).card) a b (p - 1) p p
  cl : ∀ y ∈ EE A K p, y + (b - a) ∈ EE A K p ∧ y - (b - a) ∈ EE A K p
theorem MinCx.prime_tall (M : MinCx A) (K : AddSubgroup H) {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p) :
    ∃ a b, TallM (fun y => (Fib A K y).card) a b (p - 1) p p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : IsAddCyclic K := isAddCyclic_of_prime_card hK
  have hK0 : K ≠ ⊥ := by rw [← AddSubgroup.one_lt_card_iff_ne_bot, hK]; exact hp.one_lt
  obtain ⟨a, b, m₀, h, r, t, h2⟩ := M.tall K hK0
  obtain ⟨rfl, rfl, rfl⟩ := M.lemma5 K hp hK t h2
  exact ⟨a, b, t⟩
theorem MinCx.six (M : MinCx A) : Nonempty (Six A) := by
  have h1 : 1 < Fintype.card H := by
    have := card_le_univ A; have := M.big; omega
  set P := (Fintype.card H).primeFactors
  have hne : P.Nonempty := by
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show Fintype.card H ≠ 1 by omega)
    exact ⟨q, Nat.mem_primeFactors.2 ⟨hq, hd, by omega⟩⟩
  set p := P.max' hne
  have hpP : p ∈ P := P.max'_mem hne
  obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.1 hpP
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpd
  set K := AddSubgroup.zmultiples x
  have hK : Nat.card K = p := by rw [Nat.card_zmultiples, hx]
  obtain ⟨a, b, t⟩ := M.prime_tall K hp hK
  have e := M.lemma6 K hp hK t
  refine ⟨⟨p, K, a, b, hp, hK, fun ℓ hℓ hd => P.le_max' ℓ (Nat.mem_primeFactors.2 ⟨hℓ, hd, by omega⟩), t, fun y hy => ⟨?_, ?_⟩⟩⟩
  · have : b + y ∈ (EE A K p).image (b + ·) := mem_image_of_mem _ hy
    rw [← e] at this
    obtain ⟨y', hy', h'⟩ := mem_image.1 this
    have : y' = y + (b - a) := by
      have h'' : a + y' = b + y := h'
      calc y' = (a + y') - a := by abel
        _ = (b + y) - a := by rw [h'']
        _ = y + (b - a) := by abel
    rwa [← this]
  · have : a + y ∈ (EE A K p).image (a + ·) := mem_image_of_mem _ hy
    rw [e] at this
    obtain ⟨y', hy', h'⟩ := mem_image.1 this
    have : y' = y - (b - a) := by
      have h'' : b + y' = a + y := h'
      calc y' = (b + y') - b := by abel
        _ = (a + y) - b := by rw [h'']
        _ = y - (b - a) := by abel
    rwa [← this]
variable (X : Six A)
noncomputable def Six.g : H ⧸ X.K := X.b - X.a
noncomputable def Six.S : Finset (H ⧸ X.K) := univ.filter fun y => y - X.a ∈ AddSubgroup.zmultiples X.g
noncomputable def Six.L : AddSubgroup H := (AddSubgroup.zmultiples X.g).comap (QuotientAddGroup.mk' X.K)
noncomputable def Six.T : Finset H := univ.filter fun x => (QuotientAddGroup.mk x : H ⧸ X.K) ∈ X.S
noncomputable def Six.q : ℕ := addOrderOf X.g
theorem Six.S_E : X.S ⊆ EE A X.K X.p := by
  intro y hy
  simp only [Six.S, mem_filter, mem_univ, true_and] at hy
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
  have ha : X.a ∈ EE A X.K X.p := by
    have h1 := X.t.2.1; have := X.hp.two_le; simp only [EE, mem_filter, mem_univ, true_and]; simp only at h1; omega
  have key : ∀ k : ℤ, X.a + k • X.g ∈ EE A X.K X.p := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using ha
    | succ n ih => have := (X.cl _ ih).1; rw [add_smul, one_smul, ← add_assoc]; exact this
    | pred n ih => have := (X.cl _ ih).2; rw [sub_smul, one_smul, ← add_sub_assoc]; exact this
  have := key k; rw [hk] at this; simpa using this
theorem Six.card_S : X.S.card = X.q := by
  have : X.S = (univ.filter fun y => y ∈ AddSubgroup.zmultiples X.g).image (X.a + ·) := by
    ext y; simp only [Six.S, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => ⟨y - X.a, h, by abel⟩, fun ⟨z, hz, e⟩ => by rw [← e]; simpa using hz⟩
  rw [this, card_image_of_injective _ (add_right_injective _), Six.q, ← Nat.card_zmultiples, Nat.card_eq_fintype_card,
    ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
theorem Six.a_S : X.a ∈ X.S := by simp [Six.S]
theorem Six.b_S : X.b ∈ X.S := by
  simp only [Six.S, mem_filter, mem_univ, true_and]; exact AddSubgroup.mem_zmultiples _
theorem Six.ab : X.a ≠ X.b := X.t.1
theorem Six.full_iff (y : H ⧸ X.K) : (Fib A X.K y).card = X.p ↔ y = X.a ∨ y = X.b := by
  obtain ⟨t1, t2, t3, -, -, -, t7, -⟩ := X.t
  simp only at t2 t3 t7
  constructor
  · intro h; by_contra g; push Not at g; have := t7 y g.1 g.2; have := X.hp.two_le; omega
  · rintro (rfl | rfl) <;> assumption
theorem Six.p3 (ho : Odd (Fintype.card H)) : 3 ≤ X.p := by
  obtain ⟨c, hc⟩ := odd_of_dvd ho X.K X.hK
  have := X.hp.two_le; omega
theorem fib_univ (K : AddSubgroup H) (y : H ⧸ K) : (Fib (univ : Finset H) K y).card = Nat.card K := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine le_antisymm (fib_le K _) (fib_full K _ (x₀ := x₀) (by simp [Fib]) fun j hj => ?_)
  simp only [Fib, mem_filter, mem_univ, true_and]
  rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff j).2 hj, add_zero]
theorem Six.mem_T {x : H} : x ∈ X.T ↔ (QuotientAddGroup.mk x : H ⧸ X.K) ∈ X.S := by simp [Six.T]
theorem Six.mem_L {x : H} : x ∈ X.L ↔ (QuotientAddGroup.mk x : H ⧸ X.K) ∈ AddSubgroup.zmultiples X.g := by
  simp [Six.L]
theorem Six.T_add {x l : H} (hx : x ∈ X.T) (hl : l ∈ X.L) : x + l ∈ X.T := by
  rw [Six.mem_T] at hx ⊢; rw [Six.mem_L] at hl
  simp only [Six.S, mem_filter, mem_univ, true_and] at hx ⊢
  rw [QuotientAddGroup.mk_add, show (QuotientAddGroup.mk x : H ⧸ X.K) + QuotientAddGroup.mk l - X.a =
    (QuotientAddGroup.mk x - X.a) + QuotientAddGroup.mk l by abel]
  exact AddSubgroup.add_mem _ hx hl
theorem Six.T_sub {x x' : H} (hx : x ∈ X.T) (hx' : x' ∈ X.T) : x - x' ∈ X.L := by
  rw [Six.mem_T] at hx hx'; rw [Six.mem_L]
  simp only [Six.S, mem_filter, mem_univ, true_and] at hx hx'
  rw [QuotientAddGroup.mk_sub, show (QuotientAddGroup.mk x : H ⧸ X.K) - QuotientAddGroup.mk x' =
    (QuotientAddGroup.mk x - X.a) - (QuotientAddGroup.mk x' - X.a) by abel]
  exact AddSubgroup.sub_mem _ hx hx'
theorem Six.K_L : X.K ≤ X.L := fun k hk => by
  rw [Six.mem_L, (QuotientAddGroup.eq_zero_iff k).2 hk]; exact AddSubgroup.zero_mem _
theorem Six.card_T : X.T.card = X.p * X.q := by
  rw [card_eq_sum_card_fiberwise (f := fun x => (QuotientAddGroup.mk x : H ⧸ X.K)) (t := X.S) (fun x hx => (X.mem_T).1 hx)]
  rw [← X.card_S, mul_comm, card_eq_sum_ones, sum_mul, one_mul]
  refine sum_congr rfl fun y hy => ?_
  rw [← X.hK, ← fib_univ X.K y]; congr 1; ext x
  simp only [mem_filter, Fib, mem_univ, true_and, Six.mem_T]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
theorem Six.card_TA : (X.T.filter (· ∈ A)).card = X.q * (X.p - 1) + 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun x => (QuotientAddGroup.mk x : H ⧸ X.K)) (t := X.S)
    (fun x hx => (X.mem_T).1 (mem_filter.1 hx).1)]
  have e : ∀ y ∈ X.S, ((X.T.filter (· ∈ A)).filter fun x => (QuotientAddGroup.mk x : H ⧸ X.K) = y).card =
      (X.p - 1) + if y = X.a ∨ y = X.b then 1 else 0 := by
    intro y hy
    have e1 : ((X.T.filter (· ∈ A)).filter fun x => (QuotientAddGroup.mk x : H ⧸ X.K) = y) = Fib A X.K y := by
      ext x; simp only [mem_filter, Fib, Six.mem_T]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2 ▸ hy, h.1⟩, h.2⟩⟩
    rw [e1]
    have hE := X.S_E hy
    simp only [EE, mem_filter, mem_univ, true_and] at hE
    have hle : (Fib A X.K y).card ≤ X.p := X.hK ▸ fib_le X.K y
    have hf := X.full_iff y
    have h2 := X.hp.two_le
    split_ifs with h
    · have := hf.2 h; omega
    · have : (Fib A X.K y).card ≠ X.p := fun e => h ((X.full_iff y).1 e); omega
  rw [sum_congr rfl e, sum_add_distrib, sum_const, X.card_S, smul_eq_mul, ← card_filter]
  have : X.S.filter (fun y => y = X.a ∨ y = X.b) = {X.a, X.b} := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (fun e => e ▸ X.a_S) (fun e => e ▸ X.b_S), h⟩⟩
  rw [this, card_pair X.ab]
theorem Six.q_pos : 0 < X.q := addOrderOf_pos _
theorem Six.q3 (ho : Odd (Fintype.card H)) : 3 ≤ X.q := by
  have h1 : X.q ≠ 1 := by
    rw [Six.q, Ne, AddMonoid.addOrderOf_eq_one_iff, Six.g, sub_eq_zero]; exact X.ab.symm
  have h2 : X.q ∣ Fintype.card (H ⧸ X.K) := addOrderOf_dvd_card
  obtain ⟨c, hc⟩ := odd_quot ho X.K
  have h3 : ¬ 2 ∣ X.q := fun h => by have := h.trans h2; omega
  have := X.q_pos; omega
theorem Six.card_TnA : (X.T.filter (· ∉ A)).card = X.q - 2 := by
  have := card_filter_add_card_filter_not (s := X.T) (fun x => x ∈ A)
  rw [X.card_TA, X.card_T] at this
  have : X.p * X.q = X.q * (X.p - 1) + X.q := by
    have := X.hp.two_le
    rw [mul_comm, ← Nat.mul_succ]; congr 1; omega
  omega
theorem Six.sub_L (M : MinCx A) (J : AddSubgroup H) (hJL : J ≤ X.L) {ℓ : ℕ} (hℓ : ℓ.Prime) (hJ : Nat.card J = ℓ) :
    ℓ = X.p ∧ Set.InjOn (QuotientAddGroup.mk' J) (X.T.filter (· ∉ A) : Set H) := by
  obtain ⟨a', b', t'⟩ := M.prime_tall J hℓ hJ
  set U := X.T.image (QuotientAddGroup.mk' J)
  set B := X.T.filter (· ∉ A)
  have hfu : ∀ u ∈ U, (X.T.filter fun x => QuotientAddGroup.mk' J x = u).card = ℓ := by
    intro u hu
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hu
    refine le_antisymm (hJ ▸ fib_le (A := X.T) J _) (hJ ▸ fib_full (A := X.T) J _ (x₀ := x₀) ?_ fun j hj => ?_)
    · simp only [Fib, mem_filter]; exact ⟨hx₀, rfl⟩
    · simp only [Fib, mem_filter]
      refine ⟨X.T_add hx₀ (hJL hj), ?_⟩
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff j).2 hj, add_zero]; rfl
  have cT : X.T.card = ℓ * U.card := by
    rw [card_eq_sum_card_fiberwise (f := QuotientAddGroup.mk' J) (t := U) (fun x hx => mem_image_of_mem _ hx),
      sum_congr rfl hfu, sum_const, smul_eq_mul, mul_comm]
  have hU : U ⊆ (univ.filter fun y => (Fib A J y).card = ℓ) ∪ B.image (QuotientAddGroup.mk' J) := by
    intro u hu
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hu
    by_contra g
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at g
    have hall : ∀ z ∈ X.T, QuotientAddGroup.mk' J z = QuotientAddGroup.mk' J x₀ → z ∈ A := fun z hz e => by
      by_contra hzA; exact g.2 (mem_image.2 ⟨z, mem_filter.2 ⟨hz, hzA⟩, e⟩)
    have hx₀A := hall x₀ hx₀ rfl
    have : ℓ ≤ (Fib A J (QuotientAddGroup.mk' J x₀)).card := hJ ▸ fib_full J _ (x₀ := x₀) (by simp only [Fib, mem_filter]; exact ⟨hx₀A, rfl⟩)
      (fun j hj => by
        have hz := X.T_add hx₀ (hJL hj)
        have e : QuotientAddGroup.mk' J (x₀ + j) = QuotientAddGroup.mk' J x₀ := by
          have hj0 : QuotientAddGroup.mk' J j = 0 := (QuotientAddGroup.eq_zero_iff j).2 hj
          rw [map_add, hj0, add_zero]
        simp only [Fib, mem_filter]; exact ⟨hall _ hz e, e⟩)
    exact g.1 (le_antisymm (hJ ▸ fib_le J _) this)
  have hfull : (univ.filter fun y => (Fib A J y).card = ℓ).card ≤ 2 := by
    obtain ⟨-, -, -, -, -, -, t7, -⟩ := t'
    have : (univ.filter fun y => (Fib A J y).card = ℓ) ⊆ {a', b'} := by
      intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      by_contra g; simp only [mem_insert, mem_singleton, not_or] at g
      have := t7 y g.1 g.2; simp only at this; have := hℓ.two_le; omega
    exact (card_le_card this).trans card_le_two
  have hcU : U.card ≤ 2 + (B.image (QuotientAddGroup.mk' J)).card :=
    (card_le_card hU).trans ((card_union_le _ _).trans (by omega))
  have hBi : (B.image (QuotientAddGroup.mk' J)).card ≤ X.q - 2 := card_image_le.trans X.card_TnA.le
  have q3 : 3 ≤ X.q := X.q3 M.ho
  have hlp : ℓ ≤ X.p := X.hmax ℓ hℓ (hJ ▸ card_dvd J)
  rw [X.card_T] at cT
  have hpl : X.p ≤ ℓ := by
    by_contra g
    have : U.card ≤ X.q := by omega
    have : X.p * X.q ≤ ℓ * X.q := by rw [cT]; exact Nat.mul_le_mul_left _ this
    have := Nat.le_of_mul_le_mul_right this X.q_pos; omega
  have el : ℓ = X.p := le_antisymm hlp hpl
  refine ⟨el, ?_⟩
  have hUq : U.card = X.q := by
    rw [el] at cT; exact (Nat.eq_of_mul_eq_mul_left X.hp.pos cT).symm
  refine card_image_iff.1 (le_antisymm card_image_le ?_)
  rw [X.card_TnA]; omega
end S6
end K363
namespace K363
open Finset
open scoped Classical
section S6
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H} (X : Six A)
theorem TallM.le_r {Y : Type} {m : Y → ℕ} {a b : Y} {m₀ h r : ℕ} (t : TallM m a b m₀ h r) (y : Y) : m y ≤ r := by
  obtain ⟨-, t2, t3, t4, t5, -, t7, -⟩ := t
  by_cases ha : y = a
  · subst ha; omega
  by_cases hb : y = b
  · subst hb; omega
  have := t7 y ha hb; omega
theorem mem_fib {K : AddSubgroup H} {y : H ⧸ K} {x : H} : x ∈ Fib A K y ↔ x ∈ A ∧ (QuotientAddGroup.mk x : H ⧸ K) = y := by
  simp [Fib]
theorem mk_eq_of_sub {L : AddSubgroup H} {x y : H} (h : x - y ∈ L) : (QuotientAddGroup.mk x : H ⧸ L) = QuotientAddGroup.mk y := by
  rw [QuotientAddGroup.eq, show -x + y = -(x - y) by abel]; exact L.neg_mem h
theorem Six.L_ne (M : MinCx A) : X.L ≠ ⊥ := by
  intro h
  have : X.K ≤ ⊥ := h ▸ X.K_L
  have h1 : Nat.card X.K = 1 := by rw [le_bot_iff.1 this]; simp
  have := X.hp.two_le; rw [X.hK] at h1; omega
theorem Six.card_L : Nat.card X.L = X.p * X.q := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ ∈ X.T := by
    refine ⟨Quotient.out X.a, ?_⟩; rw [Six.mem_T]; rw [show (QuotientAddGroup.mk (Quotient.out X.a) : H ⧸ X.K) = X.a from
      Quotient.out_eq _]; exact X.a_S
  rw [← X.card_T, Nat.card_eq_fintype_card, ← Fintype.card_coe X.T]
  refine Fintype.card_congr ⟨fun l => ⟨t₀ + l, X.T_add ht₀ l.2⟩, fun x => ⟨x - t₀, X.T_sub x.2 ht₀⟩,
    fun l => by ext; simp, fun x => by ext; simp⟩
theorem Six.pgroup (M : MinCx A) : Nat.card X.L = X.p ^ (Nat.card X.L).primeFactorsList.length := by
  refine Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos.ne') fun {d} hd hdv => ?_
  haveI : Fact d.Prime := ⟨hd⟩
  rw [Nat.card_eq_fintype_card] at hdv
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card d hdv
  have hJ : Nat.card (AddSubgroup.zmultiples (y : H)) = d := by
    rw [Nat.card_zmultiples, AddSubgroup.addOrderOf_coe, hy]
  have hJL : AddSubgroup.zmultiples (y : H) ≤ X.L := (AddSubgroup.zmultiples_le).2 y.2
  exact (X.sub_L M _ hJL hd hJ).1
theorem Six.not_cyc (M : MinCx A) [IsAddCyclic X.L] : False := by
  have hL0 := X.L_ne M
  have ho := odd2_of_odd M.ho
  obtain ⟨a', b', m₀, h, r, t, h2⟩ := M.tall X.L hL0
  have q3 := X.q3 M.ho
  have p3 := X.p3 M.ho
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ ∈ X.T := by
    refine ⟨Quotient.out X.a, ?_⟩; rw [Six.mem_T]; rw [show (QuotientAddGroup.mk (Quotient.out X.a) : H ⧸ X.K) = X.a from
      Quotient.out_eq _]; exact X.a_S
  have hTf : X.T.filter (· ∈ A) ⊆ Fib A X.L (QuotientAddGroup.mk t₀) := by
    intro x hx; rw [mem_filter] at hx; rw [mem_fib]
    exact ⟨hx.2, mk_eq_of_sub (X.T_sub hx.1 ht₀)⟩
  have hr8 : 8 ≤ r := by
    have := (card_le_card hTf).trans (t.le_r (QuotientAddGroup.mk t₀))
    rw [X.card_TA] at this
    have : 3 * 2 ≤ X.q * (X.p - 1) := Nat.mul_le_mul q3 (by omega)
    omega
  rcases Nat.even_or_odd (h - m₀) with hd | hd
  · obtain ⟨k, _, _, χ, hχ⟩ := exists_char ho X.L
    exact M.eng X.L hL0 k χ hχ fun C hm hl ho' _ _ =>
      caseX ho' (t.tall hm) hl h2 hd (by omega) (by omega)
  · -- a point of the fibre of `a'` in a non-full `K`-coset
    have tt := t
    obtain ⟨-, t2, -⟩ := tt
    have hF : 0 < (Fib A X.L a').card := by simp only at t2; omega
    obtain ⟨x₁, hx₁⟩ := card_pos.1 hF
    have key : ∃ x ∈ Fib A X.L a', (QuotientAddGroup.mk x : H ⧸ X.K) ≠ X.a ∧ (QuotientAddGroup.mk x : H ⧸ X.K) ≠ X.b := by
      by_cases g : (QuotientAddGroup.mk x₁ : H ⧸ X.K) ≠ X.a ∧ (QuotientAddGroup.mk x₁ : H ⧸ X.K) ≠ X.b
      · exact ⟨x₁, hx₁, g⟩
      have hx₁T : x₁ ∈ X.T := by
        rw [Six.mem_T]; rw [not_and_or, not_not, not_not] at g
        rcases g with e | e <;> rw [e]; exacts [X.a_S, X.b_S]
      set y := X.b + X.g
      have hyS : y ∈ X.S := by
        have e : y - X.a = (2 : ℤ) • X.g := by simp only [y, Six.g]; rw [two_zsmul]; abel
        simp only [Six.S, mem_filter, mem_univ, true_and]; rw [e]
        exact AddSubgroup.zsmul_mem_zmultiples _ _
      have hg0 : X.g ≠ 0 := by rw [Six.g, sub_ne_zero]; exact X.ab.symm
      have hya : y ≠ X.a := by
        intro e; apply hg0
        have : X.g + X.g = 0 := by
          have : X.b + X.g - X.a = 0 := by rw [show X.b + X.g = y from rfl, e, sub_self]
          rw [← this, Six.g]; abel
        exact odd2_of_odd (odd_quot M.ho X.K) _ this
      have hyb : y ≠ X.b := by intro e; apply hg0; simpa [y] using e
      have hyE := X.S_E hyS
      simp only [EE, mem_filter, mem_univ, true_and] at hyE
      obtain ⟨x, hx⟩ := card_pos.1 (show 0 < (Fib A X.K y).card by omega)
      rw [mem_fib] at hx
      have hxT : x ∈ X.T := by rw [Six.mem_T, hx.2]; exact hyS
      refine ⟨x, ?_, by rw [hx.2]; exact hya, by rw [hx.2]; exact hyb⟩
      rw [mem_fib] at hx₁ ⊢
      exact ⟨hx.1, (mk_eq_of_sub (X.T_sub hxT hx₁T)).trans hx₁.2⟩
    obtain ⟨x, hx, hxa, hxb⟩ := key
    have hn : ∃ x ∈ Fib A X.L a', ∃ j ∈ X.K, x + j ∉ Fib A X.L a' := by
      refine ⟨x, hx, ?_⟩
      by_contra g; push Not at g
      have hfull : X.p ≤ (Fib A X.K (QuotientAddGroup.mk x)).card := X.hK ▸ fib_full X.K _ (x₀ := x)
        (by rw [mem_fib]; exact ⟨(mem_fib.1 hx).1, rfl⟩) (fun j hj => by
          rw [mem_fib]; refine ⟨(mem_fib.1 (g j hj)).1, ?_⟩
          rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff j).2 hj, add_zero])
      have := (X.full_iff _).1 (le_antisymm (X.hK ▸ fib_le X.K _) hfull)
      tauto
    obtain ⟨k, _, _, χ, hχ, hs⟩ := exists_char_sum ho X.L X.K X.hp (X.pgroup M) X.hK X.K_L (Fib A X.L a') (fib_sub X.L a') hn
    exact M.eng X.L hL0 k χ hχ fun C hm hl ho' hs' _ => caseY2 ho' (t.tall hm) hl hd (by
      have ha : C.m a' = h := by rw [hm]; exact t2
      have := hs' a' (by omega); rw [ha] at this; rw [this]; exact hs)
end S6
end K363
namespace K363
open Finset
open scoped Classical
theorem two_lines {G : Type} [AddCommGroup G] [Finite G] {p s : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ s)
    (hnc : ¬ IsAddCyclic G) : ∃ w₁ w₂ : G, p • w₁ = 0 ∧ w₁ ≠ 0 ∧ p • w₂ = 0 ∧ w₂ ∉ AddSubgroup.zmultiples w₁ := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := AddMonoid.exists_addOrderOf_eq_exponent (AddMonoid.ExponentExists.of_finite (G := G))
  have he : AddMonoid.exponent G ∣ p ^ s := hG ▸ AddGroup.exponent_dvd_nat_card
  obtain ⟨t, hts, het⟩ := (Nat.dvd_prime_pow hp).1 he
  have hne : AddMonoid.exponent G ≠ Nat.card G := fun e => hnc (IsAddCyclic.of_exponent_eq_card e)
  have hts' : t < s := by
    rcases lt_or_eq_of_le hts with h | h
    · exact h
    · exact absurd (het.trans (h ▸ hG.symm)) hne
  set C := AddSubgroup.zmultiples u
  have hC : Nat.card C = p ^ t := by rw [Nat.card_zmultiples, hu, het]
  have hQ : Nat.card (G ⧸ C) = p ^ (s - t) := by
    have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C
    rw [hG, hC] at this
    have h2 : p ^ s = p ^ (s - t) * p ^ t := by rw [← pow_add]; congr 1; omega
    rw [h2] at this
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos t) this).symm
  haveI : Fintype (G ⧸ C) := Fintype.ofFinite _
  obtain ⟨zb, hzb⟩ := exists_prime_addOrderOf_dvd_card (G := G ⧸ C) p (by
    rw [← Nat.card_eq_fintype_card, hQ]; exact dvd_pow_self p (by omega))
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective zb
  have hzC : z ∉ C := by
    intro h; rw [(QuotientAddGroup.eq_zero_iff z).2 h, addOrderOf_zero] at hzb; exact hp.one_lt.ne hzb
  have hpz : p • z ∈ C := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← hzb]; exact addOrderOf_nsmul_eq_zero _
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hpz
  have t1 : 1 ≤ t := by
    by_contra g
    have : t = 0 := by omega
    rw [this, pow_zero, ← hu] at het
    have : ∀ x : G, x = 0 := fun x => by
      have := AddMonoid.exponent_nsmul_eq_zero x; rwa [← hu, het, one_smul] at this
    exact hzC (by rw [this z]; exact C.zero_mem)
  have hdk : (p : ℤ) ∣ k := by
    have h0 : ((p ^ (t - 1) : ℕ) : ℤ) • (p • z) = 0 := by
      rw [natCast_zsmul, ← mul_nsmul, ← pow_succ', show t - 1 + 1 = t by omega, ← het, AddMonoid.exponent_nsmul_eq_zero]
    rw [← hk, ← mul_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hu, het] at h0
    have : ((p ^ t : ℕ) : ℤ) = (p : ℤ) ^ (t - 1) * p := by
      push_cast; rw [← pow_succ, show t - 1 + 1 = t by omega]
    rw [this] at h0; push_cast at h0
    exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) h0
  obtain ⟨k', rfl⟩ := hdk
  set w := z - k' • u
  have hw : p • w = 0 := by
    rw [← natCast_zsmul]
    simp only [w, zsmul_sub, ← mul_zsmul]
    rw [hk, natCast_zsmul, sub_self]
  have hwC : w ∉ C := fun h => hzC (by
    have : z = w + k' • u := by simp [w]
    rw [this]; exact C.add_mem h (AddSubgroup.zsmul_mem_zmultiples _ _))
  refine ⟨p ^ (t - 1) • u, w, ?_, ?_, hw, fun h => hwC ((AddSubgroup.zmultiples_le_of_mem
    (AddSubgroup.nsmul_mem_zmultiples _ _)) h)⟩
  · rw [← mul_nsmul', ← pow_succ', show t - 1 + 1 = t by omega, ← het, AddMonoid.exponent_nsmul_eq_zero]
  · intro h0
    have := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hu, het] at this
    have := Nat.pow_dvd_pow_iff_le_right hp.one_lt |>.1 this; omega
end K363
namespace K363
open Finset
open scoped Classical
section S6
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H} (X : Six A)
theorem card_stable (J : AddSubgroup H) (F : Finset H) (hF : ∀ x ∈ F, ∀ j ∈ J, x + j ∈ F) :
    F.card = Nat.card J * (F.image (QuotientAddGroup.mk' J)).card := by
  have hfu : ∀ u ∈ F.image (QuotientAddGroup.mk' J), (F.filter fun x => QuotientAddGroup.mk' J x = u).card = Nat.card J := by
    intro u hu
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hu
    refine le_antisymm (fib_le (A := F) J _) (fib_full (A := F) J _ (x₀ := x₀) ?_ fun j hj => ?_)
    · simp only [Fib, mem_filter]; exact ⟨hx₀, rfl⟩
    · simp only [Fib, mem_filter]
      refine ⟨hF _ hx₀ j hj, ?_⟩
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff j).2 hj, add_zero]; rfl
  rw [card_eq_sum_card_fiberwise (f := QuotientAddGroup.mk' J) (t := F.image (QuotientAddGroup.mk' J))
    (fun x hx => mem_image_of_mem _ hx), sum_congr rfl hfu, sum_const, smul_eq_mul, mul_comm]
theorem sub_mem_zm {w x : H} {k : ℤ} (h : k • w = x) : x ∈ AddSubgroup.zmultiples w := h ▸ AddSubgroup.zsmul_mem_zmultiples _ _
theorem Six.nc (M : MinCx A) (hnc : ¬ IsAddCyclic X.L) : X.p = 3 ∧ X.q = 3 ∧ ∃ w₁ ∈ X.L, ∃ w₂ ∈ X.L,
    3 • w₁ = 0 ∧ 3 • w₂ = 0 ∧ w₁ ≠ 0 ∧ w₂ ∉ AddSubgroup.zmultiples w₁ ∧
    X.L = AddSubgroup.zmultiples w₁ ⊔ AddSubgroup.zmultiples w₂ := by
  have hP := X.pgroup M
  obtain ⟨w₁, w₂, h1, h10, h2, h12⟩ := two_lines X.hp hP hnc
  set J1 := AddSubgroup.zmultiples (w₁ : H)
  set J2 := AddSubgroup.zmultiples (w₂ : H)
  set W := J1 ⊔ J2
  have hJ1 : J1 ≤ X.L := (AddSubgroup.zmultiples_le).2 w₁.2
  have hJ2 : J2 ≤ X.L := (AddSubgroup.zmultiples_le).2 w₂.2
  have hWL : W ≤ X.L := sup_le hJ1 hJ2
  have h1' : X.p • (w₁ : H) = 0 := by rw [← AddSubgroup.coe_nsmul, h1]; rfl
  have h2' : X.p • (w₂ : H) = 0 := by rw [← AddSubgroup.coe_nsmul, h2]; rfl
  have hel : ∀ x ∈ W, X.p • x = 0 := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨i, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    rw [smul_add, smul_comm, h1', smul_comm, h2', smul_zero, smul_zero, add_zero]
  have w2n : (w₂ : H) ∉ J1 := by
    intro h; obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    exact h12 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, Subtype.ext (by rw [AddSubgroup.coe_zsmul]; exact hk)⟩)
  haveI : Fact X.p.Prime := ⟨X.hp⟩
  have cJ1 : Nat.card J1 = X.p := by
    rw [Nat.card_zmultiples, AddSubgroup.addOrderOf_coe]; exact addOrderOf_eq_prime h1 h10
  have hW2 : X.p ^ 2 ∣ Nat.card W := by
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow X.hp).1 (hP ▸ AddSubgroup.card_dvd_of_le hWL)
    have : 2 ≤ i := by
      by_contra g
      have hle : Nat.card W ≤ X.p := by
        rw [hi]; calc X.p ^ i ≤ X.p ^ 1 := Nat.pow_le_pow_right X.hp.pos (by omega)
          _ = X.p := pow_one _
      have := AddSubgroup.eq_of_le_of_card_ge (le_sup_left : J1 ≤ W) (by rw [cJ1]; exact hle)
      exact w2n (this ▸ (le_sup_right : J2 ≤ W) (AddSubgroup.mem_zmultiples _))
    rw [hi]; exact pow_dvd_pow _ this
  have hinj : Set.InjOn (QuotientAddGroup.mk' W) (X.T.filter (· ∉ A) : Set H) := by
    intro x hx x' hx' e
    by_contra hne
    have hd : x - x' ∈ W := by
      have := (QuotientAddGroup.eq).1 e
      have := W.neg_mem this; simpa [sub_eq_add_neg, add_comm] using this
    have hd0 : x - x' ≠ 0 := sub_ne_zero.2 hne
    have cJ : Nat.card (AddSubgroup.zmultiples (x - x')) = X.p := by
      rw [Nat.card_zmultiples]; exact addOrderOf_eq_prime (hel _ hd) hd0
    have hJL : AddSubgroup.zmultiples (x - x') ≤ X.L := (AddSubgroup.zmultiples_le).2 (hWL hd)
    have := (X.sub_L M _ hJL X.hp cJ).2 hx hx' (by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
        show -x + x' = (-1 : ℤ) • (x - x') by rw [neg_one_zsmul]; abel]
      exact AddSubgroup.zsmul_mem_zmultiples _ _)
    exact hne this
  have cT := card_stable W X.T (fun x hx j hj => X.T_add hx (hWL hj))
  have hB : (X.T.filter (· ∉ A)).card ≤ (X.T.image (QuotientAddGroup.mk' W)).card := by
    rw [← card_image_of_injOn hinj]; exact card_le_card (image_subset_image (filter_subset _ _))
  rw [X.card_T, X.card_TnA] at *
  have cL := X.card_L
  have hpq : X.p ∣ X.q := by
    have : X.p ^ 2 ∣ X.p * X.q := cL ▸ (hW2.trans (AddSubgroup.card_dvd_of_le hWL))
    rw [pow_two] at this; exact Nat.dvd_of_mul_dvd_mul_left X.hp.pos this
  obtain ⟨c, hc⟩ := hpq
  obtain ⟨d, hd⟩ := hW2
  have q3 := X.q3 M.ho
  have p3 := X.p3 M.ho
  set n := (X.T.image (QuotientAddGroup.mk' W)).card
  have e1 : X.p * X.q = X.p ^ 2 * d * n := by rw [cT, hd]
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at e1; simp at e1; have := X.hp.pos; have := X.q_pos; omega
    · exact h
  have e2 : X.q ≥ X.p * n := by
    have : X.p * X.q ≥ X.p * (X.p * n) := by rw [e1]; nlinarith
    exact Nat.le_of_mul_le_mul_left this X.hp.pos
  have hp3 : X.p = 3 := by
    by_contra g
    have : 5 ≤ X.p := by
      obtain ⟨k, hk⟩ := odd_of_dvd M.ho X.K X.hK; omega
    have := Nat.mul_le_mul_right n this; omega
  have hq3 : X.q = 3 := by rw [hp3] at e2; omega
  refine ⟨hp3, hq3, w₁, w₁.2, w₂, w₂.2, hp3 ▸ h1', hp3 ▸ h2', fun h => h10 (Subtype.ext h), w2n, ?_⟩
  symm; refine AddSubgroup.eq_of_le_of_card_ge hWL ?_
  rw [cL, hd, hp3, hq3]
  have : 1 ≤ d := hd1
  have : 3 ^ 2 * d = 9 * d := by norm_num
  omega
end S6
end K363
namespace K363
open Finset
open scoped Classical
section S6
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H} (X : Six A)
noncomputable def Six.Cs (c : H) : Finset H := univ.filter fun x => x - c ∈ X.L
theorem Six.mem_Cs {c x : H} : x ∈ X.Cs c ↔ x - c ∈ X.L := by simp [Six.Cs]
theorem Six.Cs_add {c x l : H} (hx : x ∈ X.Cs c) (hl : l ∈ X.L) : x + l ∈ X.Cs c := by
  rw [Six.mem_Cs] at *; rw [show x + l - c = (x - c) + l by abel]; exact X.L.add_mem hx hl
theorem Six.card_Cs (c : H) : (X.Cs c).card = Nat.card X.L := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (X.Cs c)]
  refine Fintype.card_congr ⟨fun x => ⟨x - c, X.mem_Cs.1 x.2⟩, fun l => ⟨c + l, X.mem_Cs.2 (by simp)⟩,
    fun x => by ext; simp, fun l => by ext; simp⟩
theorem Six.T_Cs {t₀ : H} (ht : t₀ ∈ X.T) : X.T = X.Cs t₀ := by
  ext x; rw [Six.mem_Cs]
  exact ⟨fun h => X.T_sub h ht, fun h => by have := X.T_add ht h; rwa [add_sub_cancel] at this⟩
theorem Six.Cs_lab {J : AddSubgroup H} (hJ : J ≤ X.L) {c x x' : H} (hx : x ∈ X.Cs c)
    (e : (QuotientAddGroup.mk x' : H ⧸ J) = QuotientAddGroup.mk x) : x' ∈ X.Cs c := by
  have : x' - x ∈ J := by
    have := (QuotientAddGroup.eq).1 e.symm; rw [show x' - x = -x + x' by abel]; exact this
  have := X.Cs_add hx (hJ this); rwa [add_sub_cancel] at this
structure Six.NC (X : Six A) where
  m : H
  hm : m ∈ X.T
  hmA : m ∉ A
  hTA : ∀ x ∈ X.T, x ≠ m → x ∈ A
  e3 : ∀ x ∈ X.L, 3 • x = 0
  c9 : Nat.card X.L = 9
  p3 : X.p = 3
theorem Six.fullT (M : MinCx A) (N : X.NC) (J : AddSubgroup H) (hJ : J ≤ X.L) (cJ : Nat.card J = 3)
    {y : H ⧸ J} (hy : (Fib A J y).card = 3) : y ∈ (X.Cs N.m).image (QuotientAddGroup.mk' J) := by
  obtain ⟨a', b', t'⟩ := M.prime_tall J Nat.prime_three cJ
  have hst : ∀ x ∈ X.Cs N.m, ∀ j ∈ J, x + j ∈ X.Cs N.m := fun x hx j hj => X.Cs_add hx (hJ hj)
  have c3 : ((X.Cs N.m).image (QuotientAddGroup.mk' J)).card = 3 := by
    have := card_stable J _ hst; rw [X.card_Cs, N.c9, cJ] at this; omega
  have hfull : ((X.Cs N.m).image (QuotientAddGroup.mk' J)).erase (QuotientAddGroup.mk' J N.m) ⊆
      univ.filter fun y => (Fib A J y).card = 3 := by
    intro z hz
    obtain ⟨hzm, hz⟩ := mem_erase.1 hz
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hz
    have hT : X.T = X.Cs N.m := X.T_Cs N.hm
    have inA : ∀ x, (QuotientAddGroup.mk x : H ⧸ J) = QuotientAddGroup.mk x₀ → x ∈ A := fun x e => by
      have hx := X.Cs_lab hJ hx₀ e
      refine N.hTA x (hT ▸ hx) fun h => hzm ?_
      rw [h] at e; exact e.symm
    simp only [mem_filter, mem_univ, true_and]
    refine le_antisymm (cJ ▸ fib_le J _) (cJ ▸ fib_full J _ (x₀ := x₀) (mem_fib.2 ⟨inA x₀ rfl, rfl⟩) fun j hj => ?_)
    have e : (QuotientAddGroup.mk (x₀ + j) : H ⧸ J) = QuotientAddGroup.mk x₀ := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff j).2 hj, add_zero]
    exact mem_fib.2 ⟨inA _ e, e⟩
  have hle : (univ.filter fun y => (Fib A J y).card = 3).card ≤ 2 := by
    obtain ⟨-, -, -, -, -, -, t7, -⟩ := t'
    have : (univ.filter fun y => (Fib A J y).card = 3) ⊆ {a', b'} := by
      intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      by_contra g; simp only [mem_insert, mem_singleton, not_or] at g
      have := t7 y g.1 g.2; simp only at this; omega
    exact (card_le_card this).trans card_le_two
  have e2 : ((X.Cs N.m).image (QuotientAddGroup.mk' J)).erase (QuotientAddGroup.mk' J N.m) =
      univ.filter fun y => (Fib A J y).card = 3 := by
    refine eq_of_subset_of_card_le hfull ?_
    rw [card_erase_of_mem (mem_image_of_mem _ (X.mem_Cs.2 (by simp))), c3]; exact hle
  have : y ∈ univ.filter fun y => (Fib A J y).card = 3 := by simp [hy]
  rw [← e2] at this; exact mem_of_mem_erase this
theorem Six.stepA (M : MinCx A) (N : X.NC) (J : AddSubgroup H) (hJ : J ≤ X.L) (cJ : Nat.card J = 3)
    {c : H} (hc : c ∉ X.T) :
    (X.Cs c).image (QuotientAddGroup.mk' J) ⊆ ((X.Cs c).filter (· ∉ A)).image (QuotientAddGroup.mk' J) := by
  intro z hz
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hz
  by_contra g
  have inA : ∀ x, (QuotientAddGroup.mk x : H ⧸ J) = QuotientAddGroup.mk x₀ → x ∈ A := fun x e => by
    by_contra hxA; exact g (mem_image.2 ⟨x, mem_filter.2 ⟨X.Cs_lab hJ hx₀ e, hxA⟩, e⟩)
  have hf : (Fib A J (QuotientAddGroup.mk x₀)).card = 3 := by
    refine le_antisymm (cJ ▸ fib_le J _) (cJ ▸ fib_full J _ (x₀ := x₀) (mem_fib.2 ⟨inA x₀ rfl, rfl⟩) fun j hj => ?_)
    have e : (QuotientAddGroup.mk (x₀ + j) : H ⧸ J) = QuotientAddGroup.mk x₀ := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff j).2 hj, add_zero]
    exact mem_fib.2 ⟨inA _ e, e⟩
  obtain ⟨t, ht, e⟩ := mem_image.1 (X.fullT M N J hJ cJ hf)
  have := X.Cs_lab hJ ht e.symm
  rw [← X.T_Cs N.hm] at this
  apply hc
  have h2 : c - x₀ ∈ X.L := by have := X.mem_Cs.1 hx₀; have := X.L.neg_mem this; simpa using this
  have := X.T_add this h2; rwa [add_sub_cancel] at this
end S6
end K363
namespace K363
open Finset
open scoped Classical
theorem MinCx.clos {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H} (M : MinCx A) (K : AddSubgroup H)
    {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p) {a b : H ⧸ K}
    (t : TallM (fun y => (Fib A K y).card) a b (p - 1) p p) : ∀ y ∈ EE A K p, y + (b - a) ∈ EE A K p := by
  intro y hy
  have e := M.lemma6 K hp hK t
  have : b + y ∈ (EE A K p).image (b + ·) := mem_image_of_mem _ hy
  rw [← e] at this
  obtain ⟨y', hy', h'⟩ := mem_image.1 this
  have : y' = y + (b - a) := by
    have h'' : a + y' = b + y := h'
    calc y' = (a + y') - a := by abel
      _ = (b + y) - a := by rw [h'']
      _ = y + (b - a) := by abel
  rwa [← this]
section S6
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H} (X : Six A)
theorem Six.cimg (N : X.NC) (J : AddSubgroup H) (hJ : J ≤ X.L) (cJ : Nat.card J = 3) (c : H) :
    ((X.Cs c).image (QuotientAddGroup.mk' J)).card = 3 := by
  have := card_stable J (X.Cs c) fun x hx j hj => X.Cs_add hx (hJ hj)
  rw [X.card_Cs, N.c9, cJ] at this; omega
theorem Six.Cs_sub {c x y : H} (hx : x ∈ X.Cs c) (hy : y ∈ X.Cs c) : x - y ∈ X.L := by
  rw [Six.mem_Cs] at hx hy
  have := X.L.sub_mem hx hy; rwa [show x - c - (y - c) = x - y by abel] at this
theorem Six.ord3 (N : X.NC) {z : H} (hz : z ∈ X.L) (h0 : z ≠ 0) :
    Nat.card (AddSubgroup.zmultiples z) = 3 := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Nat.card_zmultiples]; exact addOrderOf_eq_prime (N.e3 z hz) h0
theorem Six.stepB (M : MinCx A) (N : X.NC) {c : H} (hc : c ∉ X.T) {u u' : H}
    (hu : u ∈ A) (hu' : u' ∈ A) (hcu : u ∈ X.Cs c) (hcu' : u' ∈ X.Cs c) : u = u' := by
  by_contra hne
  set J := AddSubgroup.zmultiples (u - u')
  have hJ : J ≤ X.L := (AddSubgroup.zmultiples_le).2 (X.Cs_sub hcu hcu')
  have cJ : Nat.card J = 3 := X.ord3 N (X.Cs_sub hcu hcu') (sub_ne_zero.2 hne)
  obtain ⟨a', b', t'⟩ := M.prime_tall J Nat.prime_three cJ
  have cl := M.clos J Nat.prime_three cJ t'
  have fa : (Fib A J a').card = 3 := t'.2.1
  have fb : (Fib A J b').card = 3 := t'.2.2.1
  obtain ⟨ta, hta, ea⟩ := mem_image.1 (X.fullT M N J hJ cJ fa)
  obtain ⟨tb, htb, eb⟩ := mem_image.1 (X.fullT M N J hJ cJ fb)
  set D := tb - ta
  have hD : D ∈ X.L := X.Cs_sub htb hta
  set d : H ⧸ J := QuotientAddGroup.mk D
  have hd : b' - a' = d := by rw [← ea, ← eb]; rfl
  have d0 : d ≠ 0 := by rw [← hd]; exact sub_ne_zero.2 (Ne.symm t'.1)
  have d3 : d + d + d = 0 := by
    have : (3 : ℕ) • D = 0 := N.e3 D hD
    have h3 : (QuotientAddGroup.mk ((3 : ℕ) • D) : H ⧸ J) = 0 := by rw [this]; rfl
    rw [QuotientAddGroup.mk_nsmul] at h3
    rw [show d + d + d = (3 : ℕ) • d by rw [succ_nsmul, succ_nsmul, one_nsmul]]; exact h3
  set y₀ : H ⧸ J := QuotientAddGroup.mk u
  set I := (X.Cs c).image (QuotientAddGroup.mk' J)
  have hI : I = {y₀, y₀ + d, y₀ + d + d} := by
    symm; refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_image_of_mem _ hcu
      · exact mem_image.2 ⟨u + D, X.Cs_add hcu hD, by simp [y₀, d]⟩
      · exact mem_image.2 ⟨u + D + D, X.Cs_add (X.Cs_add hcu hD) hD, by simp [y₀, d]⟩
    · rw [X.cimg N J hJ cJ c]
      have n1 : y₀ ≠ y₀ + d := fun h => d0 (by
        have := congrArg (· - y₀) h; simpa using this.symm)
      have n2 : y₀ ≠ y₀ + d + d := fun h => d0 (by
        have h' : d + d = 0 := by
          have := congrArg (· - y₀) h
          calc d + d = y₀ + d + d - y₀ := by abel
            _ = y₀ - y₀ := this.symm
            _ = 0 := sub_self _
        calc d = d + d + d - (d + d) := by abel
          _ = 0 := by rw [d3, h']; abel)
      have n3 : y₀ + d ≠ y₀ + d + d := fun h => d0 (by
        have := congrArg (· - (y₀ + d)) h; simpa using this.symm)
      rw [card_insert_of_notMem (by simp [n1, n2]), card_insert_of_notMem (by simp [n3]), card_singleton]
  have hy₀ : y₀ ∈ EE A J 3 := by
    simp only [EE, mem_filter, mem_univ, true_and]
    have : u' ∈ Fib A J y₀ := mem_fib.2 ⟨hu', mk_eq_of_sub (by
      rw [show u' - u = (-1 : ℤ) • (u - u') by rw [neg_one_zsmul]; abel]
      exact AddSubgroup.zsmul_mem_zmultiples _ _)⟩
    exact one_lt_card.2 ⟨u, mem_fib.2 ⟨hu, rfl⟩, u', this, hne⟩
  have hE : ∀ y ∈ I, y ∈ EE A J 3 := by
    intro y hy; rw [hI] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hy₀
    · rw [← hd]; exact cl _ hy₀
    · rw [← hd]; exact cl _ (hd ▸ cl _ hy₀)
  set s := (X.Cs c).filter (· ∈ A)
  have h6 : 6 ≤ s.card := by
    rw [card_eq_sum_card_fiberwise (f := QuotientAddGroup.mk' J) (t := I) (fun x hx =>
      mem_image_of_mem _ (mem_filter.1 hx).1)]
    have : ∀ y ∈ I, 2 ≤ (s.filter fun x => QuotientAddGroup.mk' J x = y).card := by
      intro y hy
      have h2 : 1 < (Fib A J y).card := by
        have := hE y hy; simp only [EE, mem_filter, mem_univ, true_and] at this; exact this
      refine h2.trans_le (card_le_card fun x hx => ?_)
      obtain ⟨x₀, hx₀, e⟩ := mem_image.1 hy
      have hx' := mem_fib.1 hx
      refine mem_filter.2 ⟨mem_filter.2 ⟨X.Cs_lab hJ hx₀ (hx'.2.trans e.symm), hx'.1⟩, hx'.2⟩
    have := card_nsmul_le_sum I _ 2 this
    have cI : I.card = 3 := X.cimg N J hJ cJ c
    rw [smul_eq_mul, cI] at this; omega
  set M' := (X.Cs c).filter (· ∉ A)
  have hM' : M'.card ≤ 3 := by
    have := card_filter_add_card_filter_not (s := X.Cs c) (fun x => x ∈ A)
    have e2 : ((X.Cs c).filter (fun x => ¬ x ∈ A)).card = M'.card := by congr 1
    have e1 : ((X.Cs c).filter (fun x => x ∈ A)).card = s.card := by congr 1
    rw [X.card_Cs, N.c9, e1, e2] at this; omega
  have h3 : 3 ≤ M'.card := by
    have := card_le_card (X.stepA M N J hJ cJ hc)
    rw [X.cimg N J hJ cJ c] at this
    exact this.trans card_image_le
  obtain ⟨m1, hm1, m2, hm2, h12⟩ := one_lt_card.1 (show 1 < M'.card by omega)
  have hm1c := (mem_filter.1 hm1).1
  have hm2c := (mem_filter.1 hm2).1
  set J' := AddSubgroup.zmultiples (m1 - m2)
  have hJ' : J' ≤ X.L := (AddSubgroup.zmultiples_le).2 (X.Cs_sub hm1c hm2c)
  have cJ' : Nat.card J' = 3 := X.ord3 N (X.Cs_sub hm1c hm2c) (sub_ne_zero.2 h12)
  have hA' := card_le_card (X.stepA M N J' hJ' cJ' hc)
  rw [X.cimg N J' hJ' cJ' c] at hA'
  have hsub : M'.image (QuotientAddGroup.mk' J') ⊆ (M'.erase m1).image (QuotientAddGroup.mk' J') := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    by_cases hx1 : x = m1
    · subst hx1
      refine mem_image.2 ⟨m2, mem_erase.2 ⟨Ne.symm h12, hm2⟩, ?_⟩
      exact mk_eq_of_sub (by
        rw [show m2 - x = (-1 : ℤ) • (x - m2) by rw [neg_one_zsmul]; abel]
        exact AddSubgroup.zsmul_mem_zmultiples _ _)
    · exact mem_image_of_mem _ (mem_erase.2 ⟨hx1, hx⟩)
  have := hA'.trans ((card_le_card hsub).trans card_image_le)
  rw [card_erase_of_mem hm1] at this
  omega
end S6
end K363
namespace K363
open Finset
open scoped Classical
theorem rb_vec {G : Type*} [AddCommGroup G] {n : ℕ} (v : Fin n → G) (hv : Function.Injective v)
    (hs : Function.Injective fun i => v i + v (finRotate n i)) : Rainbow (univ.image v) := by
  have hc : (univ.image v).card = n := by rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  let φ : Fin n ≃ (univ.image v) := Equiv.ofBijective (fun i => ⟨v i, mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun i j h => hv (congrArg Subtype.val h), fun y => by
      obtain ⟨i, -, e⟩ := mem_image.1 y.2; exact ⟨i, Subtype.ext e⟩⟩
  refine ⟨(finCongr hc).trans φ, fun i j hij => ?_⟩
  simp only [Equiv.trans_apply] at hij
  rw [← fin_rot_cast hc, ← fin_rot_cast hc] at hij
  exact (finCongr hc).injective (hs hij)
section Z3
variable {H : Type} [AddCommGroup H]
theorem zs3 {w : H} (h3 : (3 : ℤ) • w = 0) (k : ℤ) : k • w = (k % 3) • w := by
  have : (3 * (k / 3)) • w = 0 := by rw [mul_comm, mul_smul, h3, smul_zero]
  calc k • w = (k % 3 + 3 * (k / 3)) • w := by congr 1; omega
    _ = (k % 3) • w := by rw [add_zsmul, this, add_zero]
theorem unit3 {w x : H} (h3 : (3 : ℤ) • w = 0) {k : ℤ} (hk : k % 3 ≠ 0) (hx : k • w = x) : w = k • x := by
  rw [← hx, smul_smul, zs3 h3 (k * k)]
  have : k * k % 3 = 1 := by
    rw [Int.mul_emod]
    obtain ⟨r, hr⟩ : ∃ r, k % 3 = r := ⟨_, rfl⟩
    have h0 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
    rw [hr] at h0 h1 hk ⊢
    interval_cases r <;> omega
  rw [this, one_zsmul]
theorem lin3 {w₁ w₂ : H} (h1 : (3 : ℤ) • w₁ = 0) (h2 : (3 : ℤ) • w₂ = 0) (h0 : w₁ ≠ 0)
    (hn : w₂ ∉ AddSubgroup.zmultiples w₁) {a b : ℤ} (h : a • w₁ + b • w₂ = 0) : a % 3 = 0 ∧ b % 3 = 0 := by
  rw [zs3 h1 a, zs3 h2 b] at h
  have hb : b % 3 = 0 := by
    by_contra hb
    apply hn
    have e : (b % 3) • w₂ = (-(a % 3)) • w₁ := by
      rw [neg_zsmul]; exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    have := unit3 h2 (by rwa [Int.emod_emod_of_dvd _ (dvd_refl _)]) e
    rw [this, smul_smul]
    exact AddSubgroup.zsmul_mem_zmultiples _ _
  refine ⟨?_, hb⟩
  rw [hb, zero_zsmul, add_zero] at h
  by_contra ha
  exact h0 (by rw [unit3 h1 (by rwa [Int.emod_emod_of_dvd _ (dvd_refl _)]) h, smul_zero])
end Z3
def P8a : Fin 8 → ℤ := ![0, 1, 1, 2, 0, 2, 2, 1]
def P8b : Fin 8 → ℤ := ![1, 0, 1, 1, 2, 0, 2, 2]
theorem p8_inj : ∀ i j : Fin 8, (P8a i - P8a j) % 3 = 0 → (P8b i - P8b j) % 3 = 0 → i = j := by decide
theorem p8_sum : ∀ i j : Fin 8, (P8a i + P8a (i + 1) - (P8a j + P8a (j + 1))) % 3 = 0 →
    (P8b i + P8b (i + 1) - (P8b j + P8b (j + 1))) % 3 = 0 → i = j := by decide
theorem p8_nz : ∀ i : Fin 8, P8a i % 3 = 0 → P8b i % 3 = 0 → False := by decide
section S6
variable {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H} (X : Six A)
omit [Fintype H] in
theorem nsm3 {w : H} (h : 3 • w = 0) : (3 : ℤ) • w = 0 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, natCast_zsmul]; exact h
theorem Six.eight (N : X.NC) {w₁ w₂ : H} (hw1 : w₁ ∈ X.L) (hw2 : w₂ ∈ X.L) (h1 : 3 • w₁ = 0) (h2 : 3 • w₂ = 0)
    (h0 : w₁ ≠ 0) (hn : w₂ ∉ AddSubgroup.zmultiples w₁) (hq : X.q = 3) :
    Rainbow (X.T.filter (· ∈ A)) := by
  have z1 := nsm3 h1
  have z2 := nsm3 h2
  set v : Fin 8 → H := fun i => N.m + P8a i • w₁ + P8b i • w₂
  have hv : Function.Injective v := by
    intro i j e
    have : (P8a i - P8a j) • w₁ + (P8b i - P8b j) • w₂ = 0 := by
      have : v i - v j = 0 := sub_eq_zero.2 e
      rw [← this]; simp only [v, sub_zsmul]; abel
    have := lin3 z1 z2 h0 hn this
    exact p8_inj i j this.1 this.2
  have hs : Function.Injective fun i => v i + v (finRotate 8 i) := by
    intro i j e
    simp only [show ∀ k : Fin 8, finRotate 8 k = k + 1 from fun k => finRotate_apply k] at e
    have : (P8a i + P8a (i + 1) - (P8a j + P8a (j + 1))) • w₁ +
        (P8b i + P8b (i + 1) - (P8b j + P8b (j + 1))) • w₂ = 0 := by
      have : v i + v (i + 1) - (v j + v (j + 1)) = 0 := sub_eq_zero.2 e
      rw [← this]; simp only [v, sub_zsmul, add_zsmul]; abel
    have := lin3 z1 z2 h0 hn this
    exact p8_sum i j this.1 this.2
  have himg : univ.image v = X.T.filter (· ∈ A) := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      have hT : v i ∈ X.T := X.T_add (X.T_add N.hm (X.L.zsmul_mem hw1 _)) (X.L.zsmul_mem hw2 _)
      refine mem_filter.2 ⟨hT, N.hTA _ hT fun e => ?_⟩
      have : P8a i • w₁ + P8b i • w₂ = 0 := by
        have : v i - N.m = 0 := sub_eq_zero.2 e
        rw [← this]; simp only [v]; abel
      have := lin3 z1 z2 h0 hn this
      exact p8_nz i this.1 this.2
    · rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin, X.card_TA, hq, N.p3]
  rw [← himg]; exact rb_vec v hv hs
theorem Six.mkNC (hp : X.p = 3) (hq : X.q = 3) {w₁ w₂ : H} (h1 : 3 • w₁ = 0) (h2 : 3 • w₂ = 0)
    (hL : X.L = AddSubgroup.zmultiples w₁ ⊔ AddSubgroup.zmultiples w₂) : Nonempty X.NC := by
  have c1 : (X.T.filter (· ∉ A)).card = 1 := by rw [X.card_TnA, hq]
  obtain ⟨m, hm⟩ := card_eq_one.1 c1
  have hmf : m ∈ X.T.filter (· ∉ A) := by rw [hm]; exact mem_singleton_self m
  refine ⟨⟨m, (mem_filter.1 hmf).1, (mem_filter.1 hmf).2, fun x hx hxm => ?_, fun x hx => ?_, ?_, hp⟩⟩
  · by_contra hxA
    have : x ∈ X.T.filter (· ∉ A) := mem_filter.2 ⟨hx, hxA⟩
    rw [hm] at this; exact hxm (mem_singleton.1 this)
  · rw [hL] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨i, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    rw [smul_add, smul_comm, h1, smul_comm, h2, smul_zero, smul_zero, add_zero]
  · rw [X.card_L, hp, hq]
end S6
theorem MinCx.sec6 {H : Type} [AddCommGroup H] [Fintype H] {A : Finset H} (M : MinCx A) : False := by
  obtain ⟨X⟩ := M.six
  by_cases hc : IsAddCyclic X.L
  · exact X.not_cyc M
  obtain ⟨hp, hq, w₁, hw1, w₂, hw2, h1, h2, h0, hn, hL⟩ := X.nc M hc
  obtain ⟨N⟩ := X.mkNC hp hq h1 h2 hL
  have hR := X.eight N hw1 hw2 h1 h2 h0 hn hq
  set y₀ : H ⧸ X.L := QuotientAddGroup.mk N.m
  have hTm : X.T = X.Cs N.m := X.T_Cs N.hm
  have hF0 : Fib A X.L y₀ = X.T.filter (· ∈ A) := by
    ext x
    rw [mem_fib, mem_filter, hTm, Six.mem_Cs]
    constructor
    · rintro ⟨hx, e⟩
      refine ⟨?_, hx⟩
      have := X.L.neg_mem ((QuotientAddGroup.eq).1 e)
      rwa [show -(-x + N.m) = x - N.m by abel] at this
    · rintro ⟨e, hx⟩; exact ⟨hx, mk_eq_of_sub e⟩
  have hF1 : ∀ y, y ≠ y₀ → (Fib A X.L y).card ≤ 1 := by
    intro y hy
    refine card_le_one.2 fun u hu u' hu' => ?_
    obtain ⟨huA, eu⟩ := mem_fib.1 hu
    obtain ⟨hu'A, eu'⟩ := mem_fib.1 hu'
    have hcT : u ∉ X.T := fun h => hy (by
      rw [← eu]; rw [hTm, Six.mem_Cs] at h; exact mk_eq_of_sub h)
    refine X.stepB M N hcT huA hu'A (X.mem_Cs.2 (by simp)) (X.mem_Cs.2 ?_)
    have := X.L.neg_mem ((QuotientAddGroup.eq).1 (eu'.trans eu.symm))
    rwa [show -(-u' + u) = u' - u by abel] at this
  have hO := odd2_of_odd M.ho
  apply M.nr
  by_cases hall : ∀ x ∈ A, (QuotientAddGroup.mk x : H ⧸ X.L) = y₀
  · have : Fib A X.L y₀ = A := filter_true_of_mem hall
    rw [← this, hF0]; exact hR
  push Not at hall
  obtain ⟨x, hx, hxy⟩ := hall
  have hne : (X.T.filter (· ∈ A)).Nonempty := by
    rw [← card_pos, X.card_TA]; positivity
  obtain ⟨z, hz⟩ := hne
  have hz' : z ∈ Fib A X.L y₀ := by rw [hF0]; exact hz
  have h2 : 2 ≤ (Img A X.L).card := by
    refine one_lt_card.2 ⟨_, mem_image_of_mem _ (mem_fib.1 hz').1, _, mem_image_of_mem _ hx, ?_⟩
    rw [(mem_fib.1 hz').2]; exact Ne.symm hxy
  have hFR : ∀ y, 3 ≤ (Fib A X.L y).card → Rainbow (Fib A X.L y) := by
    intro y hy
    by_cases e : y = y₀
    · rw [e, hF0]; exact hR
    · have := hF1 y e; omega
  by_cases hI : (Img A X.L).card = 2
  · exact lift_two hO A (by have := M.big; omega) X.L hI hFR
  · exact lift_one hO A X.L (by omega) (M.small X.L (X.L_ne M) _ (subset_refl _) (by omega)) y₀ hF1 (hFR y₀)
theorem fin_final {H : Type} [AddCommGroup H] [Fintype H] (ho : Odd (Fintype.card H))
    (A : Finset H) (hA : 2 < A.card) : Rainbow A := by
  suffices key : ∀ n N : ℕ, ∀ (H : Type) [AddCommGroup H] [Fintype H], Odd (Fintype.card H) →
      ∀ A : Finset H, A.card = n → Fintype.card H = N → 2 < A.card → Rainbow A from
    key _ _ H ho A rfl rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro H _ _ ho A hn hN hA
  by_contra nr
  exact MinCx.sec6 (A := A) ⟨nr, ho, hA,
    fun H' _ _ ho' A' hA' hlt => ihn _ (hn ▸ hlt) _ H' ho' A' rfl rfl hA',
    fun H' _ _ ho' hlt A' hA' => ihN _ (hN ▸ hlt) H' ho' A' (hA'.trans hn) rfl (hA' ▸ hA)⟩
end K363
end

theorem K363.sun : type_of% @OMA.S_mo_363834.main := fun G _ _ hG A hA => K363.fin_final hG A hA

theorem OMA.solution : OMA.R_mo_363834_R2.H2 := by
  intro G _ _ _ hG _ A hA _ _
  exact K363.sun G hG A (by omega)
