import OMAStatements.S_mo_496091

/-!
# MO-496091. Uniform coefficientwise monotonicity from the first stretch

Source: https://mathoverflow.net/questions/496091
Registered statement credited to @betaww.
Developed with OpenAI Codex. The proof uses polynomial multiplication and an elementary
type-A square completion inspired by W. Slofstra, A Brylinski filtration for affine
Kac–Moody algebras, section 4 (arXiv:1012.2095). All required identities are proved below.

The key intermediate result is Kostka.Grading.dimension_all. The signed count is evaluated
by the Cauchy determinant. Weighted adjoints and a polynomial minor identify this count
with a simultaneous kernel dimension. The multiplier exists by the simple-root flow.
-/

/- Minor -/
/-! # A full-rank minor for the contraction equations of MO-496091

Use the row Y = E_(i,j-1) for the root (i,j), including diagonal units for simple roots.
The variables are extended by zero off the strictly upper triangle. -/

namespace RootMinor

open Matrix

abbrev Root (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]

/-- The coefficient of contraction at b in the row indexed by a, before height scaling. -/
def minor (z : ℕ → ℕ → R) : Matrix (Root n) (Root n) R :=
  Matrix.of fun a b ↦
    (if a.val.2.val = b.val.2.val + 1 then z b.val.1.val a.val.1.val else 0) -
    (if b.val.1 = a.val.1 then z (a.val.2.val - 1) b.val.2.val else 0)

/-- Specialising only the matrix to the simple-root point proves injectivity over the
original domain, even if the unknown polynomials all vanish at that point. -/
theorem contraction_zero (z : ℕ → ℕ → R) (ev : R →+* ℚ)
    (hz : ∀ i j, ev (z i j) = if j = i + 1 ∧ j < n then 1 else 0)
    (v : Root n → R) (hv : minor z *ᵥ v = 0) : v = 0 := by
  by_contra h
  have hd : (minor (n := n) z).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, h, hv⟩
  have he : (ev.mapMatrix (minor (n := n) z)).det = 0 := by
    rw [← RingHom.map_det, hd, map_zero]
  obtain ⟨w, hw, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  apply hw
  funext a
  change w a = 0
  suffices ∀ k : ℕ, ∀ b : Root n, b.val.1.val < k → w b = 0 from
    this n a a.val.1.isLt
  intro k
  induction k with
  | zero => exact fun b hb ↦ by omega
  | succ k ih =>
    intro b hb
    have eq := congrFun heq b
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b] at eq
    · have lt := b.property
      have pos : b.val.2.val - 1 + 1 = b.val.2.val := by omega
      simp [RingHom.mapMatrix_apply, minor, hz, pos, b.val.2.isLt] at eq
      exact eq
    · intro c _ hcb
      by_cases hc : c.val.1.val < k
      · simp [ih c hc]
      have lt := b.property
      have ne : c.val.1 ≠ b.val.1 ∨ c.val.2 ≠ b.val.2 := by
        by_contra! e
        exact hcb (Subtype.ext (Prod.ext e.1 e.2))
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minor, Matrix.of_apply,
        map_sub, apply_ite ev, map_zero, hz]
      split_ifs <;> first | omega | simp
    · simp

end RootMinor

/- Height -/
/-! # Sharp upper degree and positivity of the balanced leading coefficient -/

namespace OMA.S_mo_496091
open Finset

variable {n : ℕ}

lemma row_sub (x y : Fin n → ℤ) :
    rowStat (fun i ↦ x i - y i) = rowStat x - rowStat y := by
  simp [rowStat, mul_sub, sum_sub_distrib]

lemma row_add (x y : Fin n → ℤ) :
    rowStat (fun i ↦ x i + y i) = rowStat x + rowStat y := by
  simp [rowStat, mul_add, sum_add_distrib]

lemma height_flow (a : PositiveRoot n → ℕ) (β : Fin n → ℤ)
    (h : ∀ i, ∑ p, (a p : ℤ) * rootCoord p i = β i) :
    -rowStat β = ∑ p, (a p : ℤ) * ((p.val.2.val : ℤ) - p.val.1.val) := by
  unfold rowStat
  simp_rw [← h, Finset.mul_sum]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp [rootCoord, mul_sub, sum_sub_distrib]
  ring

lemma degree_le_height {m : ℕ} {β : Fin n → ℤ} (h : rootWays m β ≠ 0) :
    (m : ℤ) ≤ -rowStat β := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨_, hsize, hnet⟩ := mem_filter.mp ha
  rw [height_flow (fun p ↦ (a p).val) β hnet]
  conv_lhs => rw [← hsize]
  push_cast
  refine sum_le_sum fun p _ ↦ le_mul_of_one_le_right (by positivity) ?_
  have := p.property
  omega

lemma perm_penalty (L : Fin n → ℤ) (hL : Antitone L) (σ : Equiv.Perm (Fin n))
    (hσ : σ ≠ 1) :
    rowStat (fun i ↦ L i + weylShift i) <
      rowStat (fun i ↦ L (σ i) + weylShift (σ i)) := by
  let g := fun i ↦ L i + weylShift i
  have hg : StrictAnti g := by
    intro i j hij
    have := hL hij.le
    simp only [g, weylShift]
    omega
  have hv : Antivary (fun i : Fin n ↦ (i.val : ℤ)) g := by
    intro i j hij
    have h : j ≤ i := le_of_not_gt fun h ↦ (hg h).asymm hij
    exact Int.ofNat_le.mpr h
  refine lt_of_le_of_ne (hv.sum_mul_le_sum_mul_comp_perm (σ := σ)) ?_
  intro eq
  have h := (hv.sum_mul_eq_sum_mul_comp_perm_iff (σ := σ)).mp eq.symm
  have hs : StrictMono σ := by
    intro i j hij
    by_contra! hji
    have hlt := lt_of_le_of_ne hji (σ.injective.ne hij.ne')
    have := h (i := i) (j := j) (hg hlt)
    dsimp at this
    omega
  exact hσ (Equiv.ext fun i ↦ congrFun hs.eq_id i)

lemma top_identity (L E : Fin n → ℤ) (hL : Antitone L)
    (m : ℤ) (hm : 0 ≤ m) (ht : rowStat E - rowStat L ≤ m) :
    kostkaCoeff L E m = (rootWays m.toNat (fun i ↦ L i - E i) : ℤ) := by
  rw [kostkaCoeff, if_neg (not_lt.mpr hm), sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    have h := perm_penalty L hL σ hσ
    rw [row_add] at h
    suffices rootWays m.toNat (fun i ↦ L (σ i) + weylShift (σ i) - (E i + weylShift i)) = 0 by
      simp [this]
    by_contra hn
    have hh := degree_le_height hn
    rw [row_sub, row_add E] at hh
    omega
  · simp

def prefSum (x : Fin n → ℤ) (k : ℕ) := ∑ i, if i.val < k then x i else 0

lemma prefSum_nonneg (x : Fin n → ℤ) (hx : Antitone x) (hs : ∑ i, x i = 0) (k : ℕ) :
    0 ≤ prefSum x k := by
  by_cases ht : ∀ i : Fin n, i.val < k → 0 ≤ x i
  · exact sum_nonneg fun i _ ↦ by split; exact ht i ‹_›; exact le_rfl
  push Not at ht
  obtain ⟨j,hj,hneg⟩ := ht
  rw [← hs]
  refine sum_le_sum fun i _ ↦ ?_
  split
  · exact le_rfl
  · exact (hx (show j ≤ i by omega)).trans hneg.le

def simpleFlow (x : Fin n → ℤ) (p : PositiveRoot n) : ℕ :=
  if p.val.1.val + 1 = p.val.2.val then (prefSum x p.val.2.val).toNat else 0

lemma simple_net (x : Fin n → ℤ) (hx : Antitone x) (hs : ∑ i, x i = 0) (i : Fin n) :
    ∑ p : PositiveRoot n, (simpleFlow x p : ℤ) * rootCoord p i = x i := by
  have out : (∑ p : PositiveRoot n,
      if p.val.1 = i then (simpleFlow x p : ℤ) else 0) = prefSum x (i.val+1) := by
    by_cases hi : i.val + 1 < n
    · let p : PositiveRoot n := ⟨(i, ⟨i.val+1, hi⟩), by change i.val < i.val+1; omega⟩
      rw [sum_eq_single p]
      · simp [p, simpleFlow, Int.toNat_of_nonneg (prefSum_nonneg x hx hs _)]
      · intro q _ hq
        have := q.property
        simp only [simpleFlow]
        split_ifs <;> first | rfl | exact (hq (Subtype.ext
          (Prod.ext (Fin.ext (by dsimp [p]; omega)) (Fin.ext (by dsimp [p]; omega))))).elim
      · simp
    · have he : prefSum x (i.val+1) = 0 := by
        simpa [prefSum, show ∀ j : Fin n, j.val < i.val + 1 from fun j ↦ by omega] using hs
      rw [he]
      refine sum_eq_zero fun q _ ↦ if_neg ?_
      have := q.property
      omega
  have inc : (∑ p : PositiveRoot n,
      if p.val.2 = i then (simpleFlow x p : ℤ) else 0) = prefSum x i.val := by
    by_cases hi : 0 < i.val
    · let p : PositiveRoot n := ⟨(⟨i.val-1, by omega⟩, i), by change i.val-1 < i.val; omega⟩
      rw [sum_eq_single p]
      · simp [p, simpleFlow, show i.val - 1 + 1 = i.val by omega,
          Int.toNat_of_nonneg (prefSum_nonneg x hx hs _)]
      · intro q _ hq
        simp only [simpleFlow]
        split_ifs <;> first | rfl | exact (hq (Subtype.ext
          (Prod.ext (Fin.ext (by dsimp [p]; omega)) (Fin.ext (by dsimp [p]; omega))))).elim
      · simp
    · rw [show i.val = 0 by omega, show prefSum x 0 = 0 by simp [prefSum]]
      refine sum_eq_zero fun q _ ↦ if_neg ?_
      have := q.property
      omega
  simp only [rootCoord, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, out, inc]
  unfold prefSum
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j _ hj
    split_ifs <;> omega
  · simp

end OMA.S_mo_496091

/- Leading -/
namespace OMA.S_mo_496091
open Finset

variable {n : ℕ}

lemma simple_size (x : Fin n → ℤ) (hx : Antitone x) (hs : ∑ i, x i = 0) :
    -rowStat x = ((∑ p, simpleFlow x p : ℕ) : ℤ) := by
  rw [height_flow (simpleFlow x) x (simple_net x hx hs), Nat.cast_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold simpleFlow
  split
  · rw [show (p.val.2.val : ℤ) - p.val.1.val = 1 by omega, mul_one]
  · simp

lemma simple_ways (x : Fin n → ℤ) (hx : Antitone x) (hs : ∑ i, x i = 0) :
    0 < rootWays (-rowStat x).toNat x := by
  rw [simple_size x hx hs, Int.toNat_natCast]
  let a := simpleFlow x
  let m := ∑ p, a p
  let b : PositiveRoot n → Fin (m+1) := fun p ↦ ⟨a p, Nat.lt_succ_of_le
    (single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ p))⟩
  exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, rfl, simple_net x hx hs⟩⟩

theorem balanced_leading (L : Fin n → ℤ) (r : ℤ) (hl : Antitone L)
    (hs : ∑ i, L i = r * n) :
    0 < kostkaCoeff L (fun _ ↦ r) (rowStat (fun _ : Fin n ↦ r) - rowStat L) := by
  have hx : Antitone (fun i ↦ L i - r) := fun _ _ h ↦ by dsimp; gcongr; exact hl h
  have hz : (∑ i, (L i - r)) = 0 := by
    rw [sum_sub_distrib, hs]
    simp [mul_comm]
  have hh := simple_size _ hx hz
  have hw := simple_ways _ hx hz
  rw [row_sub, neg_sub] at hh hw
  rw [top_identity _ _ hl _ (by omega) le_rfl]
  exact_mod_cast hw

end OMA.S_mo_496091

/- Kernel -/
/-! # The actual polynomial kernels, with the dummy row variables omitted -/
namespace OMA.S_mo_496091
namespace Kernel

open MvPolynomial Module
open scoped Pointwise

abbrev Var (n : ℕ) := (Fin n × Fin n) ⊕ PositiveRoot n
abbrev Poly (n : ℕ) := MvPolynomial (Var n) ℚ
abbrev Grade (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ) × ℤ

variable {n : ℕ}

def wt : Var n → Grade n
  | .inl (i,j) => (fun a ↦ if i = a then 1 else 0, fun a ↦ if j = a then 1 else 0, 0)
  | .inr p => (0, -rootCoord p, 1)

noncomputable def grade (s : Var n →₀ ℕ) : Grade n := ∑ v, s v • wt v

lemma grade_add (s t : Var n →₀ ℕ) : grade (s+t) = grade s + grade t := by
  simp [grade, add_smul, Finset.sum_add_distrib]

noncomputable def z (i j : Fin n) : Poly n :=
  if h : i < j then X (.inr ⟨(i,j),h⟩) else 0

/-- First summand acts on the rows. Second acts on columns and lower matrix units. -/
noncomputable def action : PositiveRoot n ⊕ PositiveRoot n → Var n → Poly n
  | .inl p, .inl (k,l) => if p.val.2 = k then X (.inl (p.val.1,l)) else 0
  | .inr p, .inl (k,l) => if p.val.2 = l then X (.inl (k,p.val.1)) else 0
  | .inl _, .inr _ => 0
  | .inr p, .inr b =>
    (if p.val.2 = b.val.2 then z b.val.1 p.val.1 else 0) -
    (if b.val.1 = p.val.1 then z p.val.2 b.val.2 else 0)

noncomputable def raiseOp (a : PositiveRoot n ⊕ PositiveRoot n) :
    Derivation ℚ (Poly n) (Poly n) := mkDerivation ℚ (action a)

def fits (g : Grade n) (s : Var n →₀ ℕ) : Prop :=
  grade s = g ∧ ∀ v, (s v : ℤ) ≤ (∑ i, g.1 i) + g.2.2

lemma fits_add {g h : Grade n} {s t : Var n →₀ ℕ} (hs : fits g s) (ht : fits h t) :
    fits (g+h) (s+t) := by
  refine ⟨by rw [grade_add, hs.1, ht.1], fun v ↦ ?_⟩
  simp only [Finsupp.add_apply, Nat.cast_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Finset.sum_add_distrib]
  linarith [hs.2 v, ht.2 v]

noncomputable def space (g : Grade n) : Submodule ℚ (Poly n) :=
  restrictSupport ℚ {s | fits g s} ⊓ ⨅ a, LinearMap.ker (raiseOp a).toLinearMap

lemma mem_space (g : Grade n) (f : Poly n) :
    f ∈ space g ↔ (∀ s ∈ f.support, fits g s) ∧ ∀ a, raiseOp a f = 0 := by
  simp only [space, Submodule.mem_inf, mem_restrictSupport_iff, Submodule.mem_iInf,
    LinearMap.mem_ker]
  rfl

instance finite_space (g : Grade n) : FiniteDimensional ℚ (space g) := by
  let W := restrictDegree (Var n) ℚ ((∑ i, g.1 i) + g.2.2).toNat
  have le : space g ≤ W := by
    intro f hf
    apply (mem_restrictDegree _ _ _).mpr
    intro s hs v
    have := ((mem_space g f).mp hf).1 s hs |>.2 v
    omega
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

theorem product {g h : Grade n} {f v : Poly n} (hf : f ∈ space g) (hv : v ∈ space h) :
    f * v ∈ space (g+h) := by
  rw [mem_space] at *
  constructor
  · intro s hs
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul f v hs)
    exact fits_add (hf.1 i hi) (hv.1 j hj)
  · intro a
    rw [Derivation.leibniz, hf.2 a, hv.2 a, smul_zero, smul_zero, add_zero]

theorem grow (g h : Grade n) (hh : 0 < finrank ℚ (space h)) :
    finrank ℚ (space g) ≤ finrank ℚ (space (g+h)) := by
  have : Nontrivial (space h) := (Module.finrank_pos_iff_of_free ..).mp hh
  obtain ⟨v,hv⟩ := exists_ne (0 : space h)
  have hn : (v : Poly n) ≠ 0 := fun eq ↦ hv (Subtype.ext eq)
  let F : space g →ₗ[ℚ] space (g+h) :=
    { toFun := fun f ↦ ⟨f.val * v.val, product f.property v.property⟩
      map_add' := fun f f' ↦ Subtype.ext (add_mul f.val f'.val v.val)
      map_smul' := fun r f ↦ Subtype.ext (smul_mul_assoc r f.val v.val) }
  apply LinearMap.finrank_le_finrank_of_injective (f := F)
  intro x y hxy
  exact Subtype.ext (mul_right_cancel₀ hn (congrArg Subtype.val hxy))

end Kernel
end OMA.S_mo_496091

/- Assembly -/
namespace OMA.S_mo_496091
open Kernel Module

/-- The sole interface needed from the kernel calculation. -/
def DimensionFormula (n : ℕ) : Prop :=
  ∀ (L E : Fin n → ℤ), Antitone L → Antitone E → (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ E i) →
    ∀ m : ℤ, 0 ≤ m → kostkaCoeff L E m = (finrank ℚ (space (L,E,m)) : ℤ)

variable {n : ℕ}

lemma nonneg_of_dimension (bridge : DimensionFormula n)
    {L E : Fin n → ℤ} (hl : Antitone L) (he : Antitone E)
    (pl : ∀ i, 0 ≤ L i) (pe : ∀ i, 0 ≤ E i) (m : ℤ) : 0 ≤ kostkaCoeff L E m := by
  by_cases h : m < 0
  · simp [kostkaCoeff, h]
  rw [bridge L E hl he pl pe m (le_of_not_gt h)]
  exact Int.natCast_nonneg _

lemma grow_of_dimension (bridge : DimensionFormula n)
    {L E M B : Fin n → ℤ} (hl : Antitone L) (he : Antitone E)
    (hm : Antitone M) (hb : Antitone B)
    (pl : ∀ i, 0 ≤ L i) (pe : ∀ i, 0 ≤ E i)
    (pm : ∀ i, 0 ≤ M i) (pb : ∀ i, 0 ≤ B i)
    (m h : ℤ) (pos : 0 < kostkaCoeff M B h) :
    kostkaCoeff L E m ≤ kostkaCoeff (L+M) (E+B) (m+h) := by
  have hlm : Antitone (L+M) := hl.add hm
  have heb : Antitone (E+B) := he.add hb
  have plm : ∀ i, 0 ≤ (L+M) i := fun i ↦ add_nonneg (pl i) (pm i)
  have peb : ∀ i, 0 ≤ (E+B) i := fun i ↦ add_nonneg (pe i) (pb i)
  by_cases neg : m < 0
  · rw [show kostkaCoeff L E m = 0 by simp [kostkaCoeff, neg]]
    exact nonneg_of_dimension bridge hlm heb plm peb _
  have hp : 0 ≤ h := by
    by_contra! hn
    simp [kostkaCoeff, hn] at pos
  rw [bridge M B hm hb pm pb h hp] at pos
  rw [bridge L E hl he pl pe m (by omega), bridge _ _ hlm heb plm peb _ (by omega)]
  exact_mod_cast grow (L,E,m) (M,B,h) (by exact_mod_cast pos)

theorem stretch_of_dimension (bridge : DimensionFormula n)
    (lam mu : Fin n → ℕ) (hl : Antitone lam) (he : Antitone mu)
    (r : ℕ) (k : ℤ) (hs : ∑ i, lam i = r * n) (N d : ℕ) :
    sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N+1) d := by
  let M : Fin n → ℤ := fun i ↦ lam i
  let B : Fin n → ℤ := fun _ ↦ r
  let L : Fin n → ℤ := fun i ↦ (N : ℤ) * lam i
  let E : Fin n → ℤ := fun i ↦ (mu i : ℤ) + ((N : ℤ) - 1) * r + k
  have hm : Antitone M := fun _ _ h ↦ Int.ofNat_le.mpr (hl h)
  have hb : Antitone B := antitone_const
  have hL : Antitone L := fun i j h ↦
    mul_le_mul_of_nonneg_left (hm h) (Int.natCast_nonneg _)
  have hE : Antitone E := by
    intro i j h
    dsimp [E]
    gcongr
    exact he h
  have pL : ∀ i, 0 ≤ L i := fun i ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have pm : ∀ i, 0 ≤ M i := fun _ ↦ Int.natCast_nonneg _
  have pb : ∀ i, 0 ≤ B i := fun _ ↦ Int.natCast_nonneg _
  have h1 : (fun i ↦ ((↑(N+1) : ℤ) * lam i)) = L+M := by
    ext i
    simp [L, M, add_mul]
  have h2 : (fun i ↦ (mu i : ℤ) + ((↑(N+1) : ℤ) - 1) * r + k) = E+B := by
    ext i
    simp [E, B]
    ring
  let coeff := fun (x y : Fin n → ℤ) ↦
    if ∃ i, y i < 0 then 0 else kostkaCoeff x y (rowStat y - rowStat x - d)
  change coeff L E ≤ coeff (fun i ↦ ((↑(N+1) : ℤ) * lam i))
    (fun i ↦ (mu i : ℤ) + ((↑(N+1) : ℤ) - 1) * r + k)
  rw [h1,h2]
  unfold coeff
  by_cases hn : ∃ i, E i < 0
  · rw [if_pos hn]
    split
    · exact le_rfl
    · rename_i hn'
      push Not at hn'
      exact nonneg_of_dimension bridge (hL.add hm) (hE.add hb)
        (fun i ↦ add_nonneg (pL i) (pm i)) hn' _
  rw [if_neg hn]
  push Not at hn
  have hne : ¬∃ i, (E+B) i < 0 := fun ⟨i,hi⟩ ↦
    (not_lt.mpr (add_nonneg (hn i) (pb i))) hi
  rw [if_neg hne]
  have hstat : rowStat (E+B) - rowStat (L+M) - d =
      rowStat E - rowStat L - d + (rowStat B - rowStat M) := by
    rw [show rowStat (E+B) = _ from row_add E B, show rowStat (L+M) = _ from row_add L M]
    ring
  rw [hstat]
  apply grow_of_dimension bridge hL hE hm hb pL hn pm pb
  apply balanced_leading M r hm
  unfold M
  exact_mod_cast hs

/-- Conditional reduction with the exact registered conclusion. -/
theorem main_of_dimension (bridge : ∀ n, 0 < n → DimensionFormula n) :
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d := by
  intro n hn lam mu hl he r k hs _
  exact ⟨1, le_rfl, fun N _ d ↦ stretch_of_dimension (bridge n hn) lam mu hl he r k hs N d⟩

end OMA.S_mo_496091

/- Cauchy -/
/-! # Cauchy's double alternant over a commutative ring, including truncated series -/

namespace Kostka
open Matrix Fin Finset

variable {R : Type*} [CommRing R]

private lemma pivot {x y s t a b c : R} (ha : (1-x*y)*a = 1)
    (hb : (1-x*t)*b = 1) (hc : (1-s*y)*c = 1) :
    a + (-(b*(1-s*t))) * c = ((s-x)*b) * (((t-y)*c) * a) := by
  linear_combination
    (1-s*t)*b*c * ha - a*c*(1-s*y) * hb - a * hc

def vand {n : ℕ} (x : Fin n → R) := ∏ i, ∏ j ∈ Ioi i, (x i - x j)

lemma vand_succ {n : ℕ} (x : Fin (n+1) → R) :
    vand x = (∏ i : Fin n, (x 0 - x i.succ)) * vand (fun i ↦ x i.succ) := by
  unfold vand
  rw [Fin.prod_univ_succ]
  simp only [Ioi_zero_eq_map, prod_map, coe_succEmb, prod_Ioi_succ]

theorem double_alternant {n : ℕ} (x y : Fin n → R) (A : Matrix (Fin n) (Fin n) R)
    (h : ∀ i j, (1 - x i * y j) * A i j = 1) :
    A.det = vand x * vand y * ∏ i, ∏ j, A i j := by
  induction n with
  | zero => simp [vand]
  | succ n ih =>
    let c : Fin (n+1) → R := fun i ↦ if i = 0 then 0 else -(A i 0 * (1-x 0*y 0))
    let B := Matrix.of fun i j ↦ A i j + c i * A 0 j
    have b0 : B 0 0 = A 0 0 := by simp [B,c]
    have bz : ∀ i, i ≠ 0 → B i 0 = 0 := by
      intro i hi
      simp only [B, of_apply, c, if_neg hi, neg_mul, mul_assoc, h, mul_one, add_neg_cancel]
    let r : Fin n → R := fun i ↦ (x 0 - x i.succ) * A i.succ 0
    let s : Fin n → R := fun j ↦ (y 0 - y j.succ) * A 0 j.succ
    let D := A.submatrix Fin.succ Fin.succ
    have sub : B.submatrix Fin.succ Fin.succ =
        Matrix.of fun i j ↦ r i * (Matrix.of fun k l ↦ s l * D k l) i j := by
      ext i j
      simp only [B, submatrix_apply, of_apply, c, Fin.succ_ne_zero, if_false, r, s, D]
      exact pivot (h _ _) (h _ _) (h _ _)
    rw [← det_eq_of_forall_row_eq_smul_add_const (A := B) (B := A) c 0 (by simp [c])
      (fun _ _ ↦ rfl), det_succ_column_zero, sum_eq_single 0]
    · rw [Fin.succAbove_zero, sub, det_mul_column, det_mul_row, b0,
        ih (fun i ↦ x i.succ) (fun j ↦ y j.succ) D (fun i j ↦ h _ _),
        vand_succ, vand_succ]
      simp only [r, s, prod_mul_distrib, Fin.val_zero, pow_zero, one_mul,
        D, submatrix_apply]
      rw [Fin.prod_univ_succ (f := fun i ↦ ∏ j, A i j)]
      simp_rw [Fin.prod_univ_succ (f := fun j ↦ A _ j), prod_mul_distrib]
      ring
    · intro i _ hi
      rw [bz _ hi, mul_zero, zero_mul]
    · simp

end Kostka

/- Series -/
namespace Kostka
open PowerSeries Finset
variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable def geo (x : R) := PowerSeries.mk fun k ↦ x ^ k

lemma geo_inverse (x : R) : (1 - X * C x) * geo x = 1 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext k
  cases k with
  | zero => simp [geo]
  | succ k =>
    rw [map_sub, coeff_succ_X_mul, coeff_C_mul]
    simp [geo, pow_succ', sub_self]

def stair (n : ℕ) := ∑ i : Fin n, (n-1-i.val)

lemma vand_scale (x : Fin n → R) (a : R) :
    vand (fun i ↦ a * x i) = a ^ stair n * vand x := by
  simp only [vand, ← mul_sub, prod_mul_distrib, prod_const, Fin.card_Ioi, stair,
    ← Finset.prod_pow_eq_pow_sum]

lemma vand_map (x : Fin n → R) :
    vand (fun i ↦ C (x i)) = C (vand x) := by
  simp [vand]

lemma finite_cauchy (x y : Fin n → R) (d : ℕ) :
    vand x * vand y *
      (∑ l ∈ finsuppAntidiag (univ : Finset (Fin n × Fin n)) d,
        ∏ p : Fin n × Fin n, (x p.1 * y p.2) ^ l p) =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
      ∑ l ∈ finsuppAntidiag univ (d + stair n), ∏ j : Fin n, (x (σ j) * y j) ^ l j := by
  let A := Matrix.of fun i j ↦ geo (x i * y j)
  have h := double_alternant (fun i ↦ X * C (x i)) (fun j ↦ C (y j)) A
    (fun i j ↦ by rw [mul_assoc, ← map_mul]; exact geo_inverse _)
  rw [vand_scale, vand_map, vand_map, mul_assoc (X ^ _) _ (C _), ← map_mul,
    mul_assoc, mul_comm (X ^ _)] at h
  have e := congrArg (coeff (d + stair n)) h.symm
  rw [coeff_mul_X_pow, coeff_C_mul, Matrix.det_apply, map_sum] at e
  have p : (∏ i, ∏ j, A i j) = ∏ ij : Fin n × Fin n, A ij.1 ij.2 :=
    (Fintype.prod_prod_type (fun ij : Fin n × Fin n ↦ A ij.1 ij.2)).symm
  rw [p, coeff_prod] at e
  simp only [A, Matrix.of_apply, geo, Units.smul_def, map_zsmul, coeff_prod, coeff_mk] at e
  exact e

end Kostka

/- Character -/
/-! # Laurent characters for the two weight coordinates -/
namespace Kostka
open OMA.S_mo_496091 Finset

noncomputable section

variable {G : Type*} [AddCommGroup G] {n : ℕ}

abbrev Ch (G : Type*) [AddCommGroup G] := AddMonoidAlgebra ℤ G

def ex (a : G) : Ch G := AddMonoidAlgebra.single a 1

def atWt (w : G) : Ch G →+ ℤ :=
  (Finsupp.applyAddHom w).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma at_ex [DecidableEq G] (v w : G) : atWt w (ex v) = if v = w then 1 else 0 :=
  Finsupp.single_apply

lemma ex_mul (a b : G) : ex a * ex b = ex (a+b) := by
  simp [ex]

lemma ex_pow (a : G) (k : ℕ) : ex a ^ k = ex (k • a) := by
  simp [ex]

lemma prod_ex {ι : Type*} (s : Finset ι) (f : ι → G) :
    ∏ i ∈ s, ex (f i) = ex (∑ i ∈ s, f i) := by
  simp [ex]

lemma root_prod {R : Type*} [CommMonoid R] (f : Fin n → Fin n → R) :
    (∏ i, ∏ j ∈ Ioi i, f i j) = ∏ p : PositiveRoot n, f p.val.1 p.val.2 := by
  rw [← Finset.prod_subtype (univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
    (by simp) (fun p ↦ f p.1 p.2)]
  rw [prod_filter, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  apply prod_congr _ (fun _ _ ↦ rfl)
  ext j
  simp

def shift (u : Fin n → G) := ∑ i, (n-1-i.val) • u i
def diff (u : Fin n → G) (p : PositiveRoot n) := u p.val.2 - u p.val.1
def wedgeChar (u : Fin n → G) := ∏ a : PositiveRoot n, (1 - ex (diff u a))

lemma vand_ex (u : Fin n → G) :
    vand (fun i ↦ ex (u i)) = ex (shift u) * wedgeChar u := by
  have e : ∀ i j, ex (u i) - ex (u j) = ex (u i) * (1 - ex (u j - u i)) := by
    intro i j
    rw [mul_sub, mul_one, ex_mul, add_sub_cancel]
  unfold vand
  simp only [e, prod_mul_distrib, prod_const, Fin.card_Ioi, ex_pow]
  rw [prod_ex, root_prod (fun i j ↦ 1 - ex (u j - u i))]
  rfl

lemma wedge_expand (u : Fin n → G) :
    wedgeChar u = ∑ t : Finset (PositiveRoot n), ((-1 : ℤ)^t.card) •
      ex (∑ a ∈ t, diff u a) := by
  unfold wedgeChar
  rw [Finset.prod_sub (fun _ ↦ 1) (fun a ↦ ex (diff u a))]
  simp [prod_ex, zsmul_eq_mul]

abbrev W (n : ℕ) := Fin n → ℤ
abbrev Pair (n : ℕ) := W n × W n

def unitW (i : Fin n) : W n := fun j ↦ if i = j then 1 else 0
def row (i : Fin n) : Pair n := (unitW i,0)
def col (i : Fin n) : Pair n := (0,unitW i)

lemma row_eval (a : Fin n → ℕ) :
    (∑ i, a i • row i) = ((fun i ↦ (a i : ℤ)), (0 : W n)) := by
  ext j <;> simp [row, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, unitW, nsmul_eq_mul]

lemma col_eval (a : Fin n → ℕ) :
    (∑ i, a i • col i) = ((0 : W n), fun i ↦ (a i : ℤ)) := by
  ext j <;> simp [col, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, unitW, nsmul_eq_mul]

lemma shifts : (shift row + shift col : Pair n) = (weylShift,weylShift) := by
  unfold shift
  rw [row_eval, col_eval]
  ext i <;> simp [weylShift] <;> omega

def matrixWt (a : Fin n × Fin n →₀ ℕ) : Pair n :=
  ∑ p : Fin n × Fin n, a p • (row p.1 + col p.2)

def permWt (σ : Equiv.Perm (Fin n)) (l : Fin n →₀ ℕ) : Pair n :=
  ∑ j, l j • (row (σ j) + col j)

lemma perm_eval (σ : Equiv.Perm (Fin n)) (l : Fin n →₀ ℕ) :
    permWt σ l = (fun i ↦ (l (σ.symm i) : ℤ), fun j ↦ (l j : ℤ)) := by
  unfold permWt
  simp only [smul_add, sum_add_distrib]
  rw [← Equiv.sum_comp σ.symm (fun j ↦ l j • row (σ j))]
  simp only [Equiv.apply_symm_apply, row_eval, col_eval]
  simp

lemma character_cauchy (n d : ℕ) :
    ex ((weylShift,weylShift) : Pair n) * (wedgeChar row * wedgeChar col) *
      (∑ a ∈ finsuppAntidiag univ d, ex (matrixWt (n := n) a)) =
    ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
      ∑ l ∈ finsuppAntidiag univ (d + stair n), ex (permWt σ l) := by
  have h := finite_cauchy (fun i : Fin n ↦ ex (row i)) (fun j ↦ ex (col j)) d
  simp only [vand_ex, ex_mul, ex_pow, prod_ex] at h
  rw [mul_mul_mul_comm (ex _) (wedgeChar _) (ex _), ex_mul, shifts] at h
  exact h

end
end Kostka

/- Extraction -/
/-! # Extracting the registered signed root count from the determinant -/
namespace Kostka
open OMA.S_mo_496091 Finset

noncomputable section
variable {n : ℕ}

def boxes (L : W n) := ∑ i, (L i).toNat

def solution (L : W n) (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (L (σ i)).toNat + (n-1-(σ i).val)

lemma sol_mem (L : W n) (σ : Equiv.Perm (Fin n)) :
    solution L σ ∈ finsuppAntidiag univ (boxes L + stair n) := by
  simp only [mem_finsuppAntidiag, subset_univ, and_true]
  rw [← Equiv.sum_comp σ.symm]
  simp [solution, boxes, stair, sum_add_distrib]

lemma sol_val (L : W n) (hl : ∀ i, 0 ≤ L i) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (solution L σ i : ℤ) = L (σ i) + weylShift (σ i) := by
  simp [solution, weylShift, Int.toNat_of_nonneg (hl _)]
  omega

def flow {m : ℕ} (u : PositiveRoot n → Fin (m+1)) : W n :=
  fun i ↦ ∑ p, ((u p).val : ℤ) * rootCoord p i

def zWt {m : ℕ} (u : PositiveRoot n → Fin (m+1)) : Pair n := (0,-flow u)

def tgt (L E : W n) : Pair n := (L+weylShift,E+weylShift)

lemma perm_match (L E : W n) (hl : ∀ i, 0 ≤ L i) (σ : Equiv.Perm (Fin n))
    {m : ℕ} (u : PositiveRoot n → Fin (m+1)) (l : Fin n →₀ ℕ) :
    permWt σ l + zWt u = tgt L E ↔
      l = solution L σ ∧
      ∀ i, flow u i = L (σ i) + weylShift (σ i) - (E i + weylShift i) := by
  rw [perm_eval]
  simp only [zWt, tgt, Prod.mk_add_mk, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩
    have he : l = solution L σ := by
      ext i
      have t := congrFun h (σ i)
      simp only [Equiv.symm_apply_apply, Pi.add_apply] at t
      have := sol_val L hl σ i
      omega
    refine ⟨he, fun i ↦ ?_⟩
    subst l
    have t := congrFun k i
    simp only [Pi.add_apply, Pi.neg_apply, sol_val L hl] at t
    omega
  · rintro ⟨rfl,h⟩
    constructor
    · ext i
      simp [sol_val L hl]
    · ext i
      simp only [Pi.add_apply, Pi.neg_apply, sol_val L hl, h]
      ring

def arrays (n m : ℕ) : Finset (PositiveRoot n → Fin (m+1)) :=
  univ.filter fun u ↦ ∑ p, (u p).val = m

def rootChar (n m : ℕ) : Ch (Pair n) := ∑ u ∈ arrays n m, ex (zWt u)

lemma perm_extract (L E : W n) (hl : ∀ i, 0 ≤ L i) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
    atWt (tgt L E)
      ((∑ l ∈ finsuppAntidiag univ (boxes L + stair n), ex (permWt σ l)) * rootChar n m) =
      (rootWays m (fun i ↦ L (σ i) + weylShift (σ i) - (E i + weylShift i)) : ℤ) := by
  unfold rootChar
  simp only [mul_sum, sum_mul, map_sum, ex_mul, at_ex, perm_match L E hl]
  conv_lhs =>
    enter [2, u]
    rw [sum_eq_single_of_mem (solution L σ) (sol_mem L σ)
      (fun l _ h ↦ by simp [h])]
  simp only [true_and, eq_self, sum_boole, arrays, filter_filter, flow, rootWays]

def signedChar (L : W n) (m : ℕ) :=
  (wedgeChar row * wedgeChar col) *
    (∑ a ∈ finsuppAntidiag univ (boxes L), ex (matrixWt (n := n) a)) * rootChar n m

lemma translate_at {G : Type*} [AddCommGroup G] (w b : G) (x : Ch G) :
    atWt (w+b) (ex w * x) = atWt b x := by
  classical
  change (ex w * x).coeff (w+b) = x.coeff b
  simp [ex, AddMonoidAlgebra.coeff_single_mul_apply]

theorem signed_kostka (L E : W n) (hl : ∀ i, 0 ≤ L i) (m : ℕ) :
    atWt (L,E) (signedChar L m) = kostkaCoeff L E m := by
  rw [← translate_at (weylShift,weylShift), show (weylShift,weylShift) + (L,E) = tgt L E by
    simp [tgt, add_comm]]
  unfold signedChar
  rw [← mul_assoc, ← mul_assoc, character_cauchy, sum_mul, map_sum,
    kostkaCoeff, if_neg (by omega), Int.toNat_natCast]
  apply sum_congr rfl
  intro σ _
  rw [smul_mul_assoc, map_zsmul, perm_extract _ _ hl, zsmul_eq_mul, Int.cast_id]

end
end Kostka

/- Signed -/
/-! # The signed count on the four finite indices -/
namespace Kostka
open OMA.S_mo_496091 Finset

noncomputable section

abbrev Exterior (n : ℕ) := Finset (PositiveRoot n)
abbrev Index (n m : ℕ) := Exterior n × Exterior n ×
  ((Fin n × Fin n) →₀ ℕ) × (PositiveRoot n → Fin (m+1))

variable {n m : ℕ}

def weight (b : Index n m) : Pair n :=
  ((∑ a ∈ b.1, diff row a) + (∑ a ∈ b.2.1, diff col a)) +
    matrixWt b.2.2.1 + zWt b.2.2.2

def parity (b : Index n m) : ℕ := (b.1.card + b.2.1.card) % 2

def allIndices (n d m : ℕ) : Finset (Index n m) :=
  univ ×ˢ (univ ×ˢ ((finsuppAntidiag univ d) ×ˢ arrays n m))

def block (L E : W n) (m p : ℕ) : Finset (Index n m) :=
  (allIndices n (boxes L) m).filter fun b ↦ weight b = (L,E) ∧ parity b = p

lemma signed_expand (L : W n) (m : ℕ) :
    signedChar L m = ∑ b ∈ allIndices n (boxes L) m, ((-1 : ℤ) ^ parity b) • ex (weight b) := by
  unfold signedChar allIndices rootChar
  simp only [wedge_expand, sum_product, mul_sum, sum_mul, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, ex_mul, smul_smul]
  rw [sum_comm]
  conv_lhs => enter [2,a]; rw [sum_comm]; enter [2,j]; rw [sum_comm]
  conv_lhs => enter [2,a]; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => enter [2,i]; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro u _
  simp only [parity, weight, ← pow_add, add_comm j.card i.card]
  rw [neg_one_pow_eq_pow_mod_two (i.card+j.card)]

lemma signed_count (L E : W n) (m : ℕ) :
    atWt (L,E) (signedChar L m) =
      ((block L E m 0).card : ℤ) - (block L E m 1).card := by
  rw [signed_expand, map_sum]
  unfold block
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_zsmul, at_ex, zsmul_eq_mul, Int.cast_id]
  have hp : parity b = 0 ∨ parity b = 1 := by unfold parity; omega
  rcases hp with h | h <;> by_cases e : weight b = (L,E) <;> simp [h,e]

theorem signed_block_formula (L E : W n) (hl : ∀ i, 0 ≤ L i) (m : ℕ) :
    kostkaCoeff L E m = ((block L E m 0).card : ℤ) - (block L E m 1).card :=
  (signed_kostka L E hl m).symm.trans (signed_count L E m)

end
end Kostka

/- Parity -/
/-! # A parity reduction without Hodge decomposition -/

namespace Kostka

open OMA.S_mo_496091 Module LinearMap

variable {A V W : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- An invertible square on the odd side alone forces the forward map onto.
The kernel on the even side is identified by an explicit embedding. -/
theorem parity_dimension [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (f : V →ₗ[ℚ] W) (g : W →ₗ[ℚ] V) (a : A →ₗ[ℚ] V)
    (inj : Function.Injective a) (cl : ∀ x, f (a x) = 0)
    (even : ∀ x, g (f x) = 0 → x ∈ range a)
    (odd : ∀ x, f (g x) = 0 → x = 0) :
    (finrank ℚ A : ℤ) = finrank ℚ V - (finrank ℚ W : ℤ) := by
  have hs : Function.Surjective (f.comp g) :=
    LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr odd))
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hs y
    exact ⟨g x,hx⟩
  have hk : ker f = range a := by
    ext x
    constructor
    · intro h
      exact even x (by rw [mem_ker.mp h, map_zero])
    · rintro ⟨u,rfl⟩
      exact cl u
  have eq := f.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hf, finrank_top, hk, finrank_range_of_inj inj] at eq
  omega

noncomputable section

abbrev BlockVec {n : ℕ} (L E : Kostka.W n) (m p : ℕ) := ↥(block L E m p) → ℚ

variable {n : ℕ}

/-- Linear data for splitting an individual signed block. -/
structure Splitting (L E : Kostka.W n) (m : ℕ) where
  forward : BlockVec L E m 0 →ₗ[ℚ] BlockVec L E m 1
  backward : BlockVec L E m 1 →ₗ[ℚ] BlockVec L E m 0
  inc : Kernel.space (L,E,(m : ℤ)) →ₗ[ℚ] BlockVec L E m 0
  inj : Function.Injective inc
  closed : ∀ x, forward (inc x) = 0
  even : ∀ x, backward (forward x) = 0 → x ∈ range inc
  odd : ∀ x, forward (backward x) = 0 → x = 0

theorem split_dimension (L E : Kostka.W n) (hl : ∀ i, 0 ≤ L i) (m : ℕ)
    (s : Splitting L E m) :
    kostkaCoeff L E m = (finrank ℚ (Kernel.space (L,E,m)) : ℤ) := by
  rw [signed_block_formula L E hl m]
  have h := parity_dimension s.forward s.backward s.inc s.inj s.closed s.even s.odd
  simp only [BlockVec, finrank_pi, Fintype.card_coe] at h
  exact h.symm

def HaveSplittings (n : ℕ) : Prop :=
  ∀ L E : Kostka.W n, Antitone L → Antitone E → (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ E i) →
    ∀ m : ℕ, Nonempty (Splitting L E m)

lemma dimension_of_splittings (hs : HaveSplittings n) : DimensionFormula n := by
  intro L E hL hE pl pe m hm
  lift m to ℕ using hm
  obtain ⟨s⟩ := hs L E hL hE pl pe m
  exact split_dimension L E pl m s

theorem registered_of_splittings (h : ∀ n, 0 < n → HaveSplittings n) :
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d :=
  main_of_dimension fun n hn ↦ dimension_of_splittings (h n hn)

end
end Kostka

/- Completion -/
/-! # Square completion in an associative algebra

All indices run over one finite root set, possibly a disjoint union. The sign convention is
[E_c,E_b] = ∑ a, N c b a E_a. The calculation never commutes arbitrary endomorphisms.
-/

namespace Kostka.Completion
open Finset

noncomputable section

variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℚ A]

def lower (N : I → I → I → ℚ) (c i : I → A) (r : I) : A :=
  ∑ b, ∑ a, N r b a • (c b * i a)

def dual (N : I → I → I → ℚ) (t : I → ℚ) (T c i : I → A) (r : I) : A :=
  T r - ∑ b, ∑ a, (t a / t b * N r b a) • (c b * i a)

def adj (t : I → ℚ) (U i : I → A) : A := ∑ a, t a • (U a * i a)

def diag (t : I → ℚ) (c i H : I → A) : A := ∑ a, t a • (c a * i a * H a)

def remTerm (D : I → I → A) (t : I → ℚ) (c i : I → A) : A :=
  ∑ a, t a • ((∑ b, c b * D b a) * i a)

def moved (N : I → I → I → ℚ) (U c : I → A) (a : I) : A :=
  ∑ r, ∑ b, N r b a • (c b * U r)

variable (N : I → I → I → ℚ) (t h : I → ℚ) (T U c i H : I → A)
  (D : I → I → A) (d : A)

lemma move_one
    (hc : ∀ r b, c b * U r = U r * c b + ∑ l, N r b l • c l)
    [DecidableEq I] (hm : ∀ a l, ∑ r, ∑ b, N r b a * N r b l =
      if a = l then 2 * (h a - 1) else 0) (a : I) :
    moved N U c a =
      (∑ r, ∑ b, N r b a • (U r * c b)) + (2 * (h a - 1)) • c a := by
  unfold moved
  simp only [hc, smul_add, sum_add_distrib, Finset.smul_sum, smul_smul]
  congr 1
  conv_lhs =>
    enter [2, r]
    rw [sum_comm]
  rw [sum_comm]
  simp only [← Finset.sum_smul, hm]
  simp

lemma combine (ht : ∀ r b a, (t r - t a) * N r b a = t r * (t a / t b * N r b a)) :
    (∑ r, t r • (U r * (T r - lower N c i r))) +
      (∑ a, t a • ((∑ r, ∑ b, N r b a • (U r * c b)) * i a)) =
      ∑ r, t r • (U r * dual N t T c i r) := by
  simp only [lower, dual, mul_sub, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul, mul_assoc]
  conv_lhs =>
    rhs
    rw [sum_comm]
    enter [2,r]
    rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [smul_sub, Finset.smul_sum, smul_smul]
  rw [show ∀ x y z : A, x - y + z = x - (y - z) from fun x y z ↦ by abel]
  simp only [← sum_sub_distrib, ← sub_smul, ← sub_mul, ht]

omit [Fintype I] in
lemma cartan_move (hh : ∀ a, H a * i a = i a * H a + (2 : ℚ) • i a)
    (a : I) :
    (c a * H a) * i a + ((2 * (h a - 1)) • c a) * i a =
      c a * i a * H a + (2 * h a) • (c a * i a) := by
  rw [mul_assoc, hh, mul_add, mul_smul_comm, smul_mul_assoc, add_assoc,
    ← add_smul, show (2 : ℚ) + 2 * (h a - 1) = 2 * h a by ring, mul_assoc]

lemma expand_one [DecidableEq I]
    (hc : ∀ r b, c b * U r = U r * c b + ∑ l, N r b l • c l)
    (hm : ∀ a l, ∑ r, ∑ b, N r b a * N r b l =
      if a = l then 2 * (h a - 1) else 0)
    (hh : ∀ a, H a * i a = i a * H a + (2 : ℚ) • i a)
    (hi : ∀ a, d * i a + i a * d = T a - lower N c i a)
    (hu : ∀ a, d * U a - U a * d = c a * H a + moved N U c a + ∑ b, c b * D b a)
    (a : I) :
    d * (U a * i a) + (U a * i a) * d =
      U a * (T a - lower N c i a) +
      (∑ r, ∑ b, N r b a • (U r * c b)) * i a +
      c a * i a * H a + (2 * h a) • (c a * i a) + (∑ b, c b * D b a) * i a := by
  calc
    _ = U a * (d * i a + i a * d) + (d * U a - U a * d) * i a := by
      simp only [mul_add, sub_mul, mul_assoc]
      abel
    _ = _ := by
      rw [hi, hu, move_one N h U c hc hm, add_mul, add_mul, add_mul,
        ← add_assoc, ← add_assoc]
      have hh' := cartan_move h c i H hh a
      rw [← add_assoc, add_assoc (_ + _) (c a * i a * H a), ← hh']
      abel

/-- Algebraic part of the weighted Laplacian formula. -/
theorem complete [DecidableEq I]
    (hc : ∀ r b, c b * U r = U r * c b + ∑ l, N r b l • c l)
    (hm : ∀ a l, ∑ r, ∑ b, N r b a * N r b l =
      if a = l then 2 * (h a - 1) else 0)
    (hh : ∀ a, H a * i a = i a * H a + (2 : ℚ) • i a)
    (hi : ∀ a, d * i a + i a * d = T a - lower N c i a)
    (hu : ∀ a, d * U a - U a * d = c a * H a + moved N U c a + ∑ b, c b * D b a)
    (ht : ∀ r b a, (t r - t a) * N r b a = t r * (t a / t b * N r b a)) :
    d * adj t U i + adj t U i * d =
      (∑ r, t r • (U r * dual N t T c i r)) + diag t c i H +
      ((∑ a, t a • ((2 * h a) • (c a * i a))) + remTerm D t c i) := by
  unfold adj diag remTerm
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add,
    expand_one N h T U c i H D d hc hm hh hi hu]
  simp only [smul_add, sum_add_distrib]
  rw [combine N t T U c i ht, add_assoc _ _ (∑ a, t a • ((∑ b, c b * D b a) * i a))]

end
end Kostka.Completion

/- Squares -/
namespace Kostka.Completion
open Finset

noncomputable section

variable {I A Y : Type*} [Fintype I] [Fintype Y] [Ring A] [Algebra ℚ A]
variable (t h : I → ℚ) (c i : I → A) (D : I → I → A) (Z P : Y → I → A)

def contract (y : Y) : A := ∑ a, t a • (Z y a * i a)
def contractDual (y : Y) : A := ∑ b, c b * P y b

lemma contract_sum [DecidableEq I]
    (hz : ∀ b a, ∑ y, P y b * Z y a = D b a + if b = a then (2 * h a) • (1:A) else 0) :
    (∑ y, contractDual c P y * contract t i Z y) =
      (∑ a, t a • ((2 * h a) • (c a * i a))) + remTerm D t c i := by
  unfold contract contractDual remTerm
  simp only [mul_sum, mul_smul_comm]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← Finset.smul_sum, ← smul_add]
  congr 1
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_assoc (P _ _) (Z _ _), ← mul_sum, ← sum_mul, hz]
  simp only [add_mul, mul_add, sum_add_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
    smul_mul_assoc, mul_smul_comm, one_mul, sum_ite_eq', mem_univ, if_true, add_comm]

variable (N : I → I → I → ℚ) (T U H : I → A) (d : A)

structure Identities [DecidableEq I] : Prop where
  move : ∀ r b, c b * U r = U r * c b + ∑ l, N r b l • c l
  gram : ∀ a l, ∑ r, ∑ b, N r b a * N r b l =
      if a = l then 2 * (h a - 1) else 0
  shift : ∀ a, H a * i a = i a * H a + (2 : ℚ) • i a
  cartan : ∀ a, d * i a + i a * d = T a - lower N c i a
  comm : ∀ a, d * U a - U a * d = c a * H a + moved N U c a + ∑ b, c b * D b a
  height : ∀ r b a, (t r - t a) * N r b a = t r * (t a / t b * N r b a)
  normal : ∀ b a, ∑ y, P y b * Z y a = D b a + if b = a then (2 * h a) • (1:A) else 0
  nil : d * d = 0
  conil : adj t U i * adj t U i = 0

theorem laplacian [DecidableEq I] (e : Identities t h c i D Z P N T U H d) :
    (d + adj t U i) * (d + adj t U i) =
      (∑ r, t r • (U r * dual N t T c i r)) + diag t c i H +
      (∑ y, contractDual c P y * contract t i Z y) := by
  rw [add_mul, mul_add, mul_add, e.nil, e.conil, zero_add, add_zero,
    complete N t h T U c i H D d e.move e.gram e.shift e.cartan e.comm e.height,
    contract_sum t h c i D Z P e.normal]

end
end Kostka.Completion

/- Positive -/
namespace Kostka.Completion

open Module Finset

noncomputable section

variable {I Y V : Type*} [Fintype I] [Fintype Y] [DecidableEq I]
  [AddCommGroup V] [Module ℚ V]

/-- The form lives on the whole direct sum. In particular the contraction need not map
the chosen weight or commuting degree to itself. -/
structure Operators (I Y V : Type*) [Fintype I] [Fintype Y] [DecidableEq I]
    [AddCommGroup V] [Module ℚ V] where
  t : I → ℚ
  h : I → ℚ
  c : I → End ℚ V
  i : I → End ℚ V
  D : I → I → End ℚ V
  Z : Y → I → End ℚ V
  P : Y → I → End ℚ V
  N : I → I → I → ℚ
  T : I → End ℚ V
  U : I → End ℚ V
  H : I → End ℚ V
  d : End ℚ V
  identities : Identities t h c i D Z P N T U H d
  pair : V →ₗ[ℚ] V →ₗ[ℚ] ℚ
  positive : ∀ x, x ≠ 0 → 0 < pair x x
  tp : ∀ a, 0 < t a
  ua : ∀ a x y, pair x (U a y) = pair (dual N t T c i a x) y
  ca : ∀ a x y, pair x (c a y) = t a * pair (i a x) y
  sa : ∀ a x y, pair x (contractDual c P a y) = pair (contract t i Z a x) y

namespace Operators

variable (o : Operators I Y V)

def Q : End ℚ V := o.d + adj o.t o.U o.i

def S (y : Y) := contract o.t o.i o.Z y

def R (a : I) := dual o.N o.t o.T o.c o.i a

def Dominant (x : V) : Prop := ∀ a, ∃ k : ℚ, 0 ≤ k ∧ o.H a x = k • x

lemma nn (x : V) : 0 ≤ o.pair x x := by
  by_cases h : x = 0
  · simp [h]
  exact (o.positive x h).le

lemma energy (x : V) :
    o.pair x (o.Q (o.Q x)) =
      (∑ a, o.t a * o.pair (o.R a x) (o.R a x)) +
      (∑ a, o.t a * (o.t a * o.pair (o.i a x) (o.i a (o.H a x)))) +
      (∑ y, o.pair (o.S y x) (o.S y x)) := by
  change o.pair x ((o.Q * o.Q) x) = _
  unfold Q
  rw [laplacian _ _ _ _ _ _ _ _ _ _ _ _ o.identities]
  simp only [diag, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    End.mul_apply, map_add, map_sum, map_smul, smul_eq_mul, o.ua, o.ca, o.sa, R, S]

theorem contracts_zero (x : V) (dom : o.Dominant x) (hz : o.Q (o.Q x) = 0) :
    ∀ y, o.S y x = 0 := by
  have e := o.energy x
  rw [hz, map_zero] at e
  have h₁ : 0 ≤ ∑ a, o.t a * o.pair (o.R a x) (o.R a x) :=
    sum_nonneg fun a _ ↦ mul_nonneg (o.tp a).le (o.nn _)
  have h₂ : 0 ≤ ∑ a, o.t a * (o.t a * o.pair (o.i a x) (o.i a (o.H a x))) := by
    apply sum_nonneg
    intro a _
    obtain ⟨k,hk,he⟩ := dom a
    rw [he, map_smul, map_smul, smul_eq_mul]
    exact mul_nonneg (o.tp a).le (mul_nonneg (o.tp a).le (mul_nonneg hk (o.nn _)))
  intro y
  by_contra hn
  have h₃ := (o.positive _ hn).trans_le
    (single_le_sum (f := fun j ↦ o.pair (o.S j x) (o.S j x)) (fun _ _ ↦ o.nn _) (mem_univ y))
  exact (add_pos_of_nonneg_of_pos (add_nonneg h₁ h₂) h₃).ne e

end Operators
end
end Kostka.Completion

/- Deletion -/
/-! # Detecting operators by deletion, without a graded derivation hierarchy -/

namespace Kostka
open Module Finset

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]

/-- There is no scalar component in the image of a strictly raising operator.
Only this consequence of a grading is used. -/
def NoScalar (i : I → End ℚ V) (R : End ℚ V) : Prop :=
  ∀ x, (∀ a, i a (R x) = 0) → R x = 0

structure Deletes (i : I → End ℚ V) : Prop where
  twice : ∀ a, i a * i a = 0
  skew : ∀ a b, i a * i b = -(i b * i a)

/-- The possible nonzero deletions of i a x are strictly fewer than those allowed for x.
This replaces induction on a homogeneous decomposition. -/
theorem Deletes.detect {i : I → End ℚ V} (hi : Deletes i)
    (R : End ℚ V) (h : NoScalar i R)
    (pass : ∀ a x, R (i a x) = 0 → i a (R x) = 0) : R = 0 := by
  classical
  suffices ∀ s : Finset I, ∀ x : V, (∀ a ∉ s, i a x = 0) → R x = 0 by
    exact LinearMap.ext fun x ↦ this univ x (by simp)
  intro s
  induction s using Finset.strongInductionOn
  · rename_i s ih
    intro x hx
    apply h
    intro a
    apply pass
    by_cases ha : a ∈ s
    · apply ih (s.erase a) (erase_ssubset ha)
      intro b hb
      change (i b * i a) x = 0
      by_cases he : b = a
      · rw [he, hi.twice]; rfl
      have hn : b ∉ s := fun e ↦ hb (mem_erase.mpr ⟨he,e⟩)
      rw [hi.skew, LinearMap.neg_apply, End.mul_apply, hx b hn, map_zero, neg_zero]
    · rw [hx a ha, map_zero]

theorem Deletes.odd_ext {i : I → End ℚ V} (hi : Deletes i)
    (R S : End ℚ V) (h : NoScalar i (R-S))
    (he : ∀ a, R * i a + i a * R = S * i a + i a * S) : R = S := by
  apply sub_eq_zero.mp
  apply hi.detect _ h
  intro a x hx
  have h₁ : (R-S)*i a + i a*(R-S) = 0 := by
    rw [sub_mul, mul_sub, sub_add_sub_comm, he, sub_self]
  have h₂ := LinearMap.congr_fun h₁ x
  simpa only [LinearMap.add_apply, End.mul_apply, hx, zero_add, LinearMap.zero_apply] using h₂

theorem Deletes.square_zero {i : I → End ℚ V} (hi : Deletes i)
    (d : End ℚ V) (h : NoScalar i (d*d))
    (he : ∀ a, d * (d * i a + i a * d) = (d * i a + i a * d) * d) : d*d = 0 := by
  apply hi.detect _ h
  intro a x hx
  have eq := he a
  rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, add_comm _ (i a * d * d), add_left_inj] at eq
  change (i a * (d*d)) x = _
  rw [← mul_assoc, ← eq, End.mul_apply, hx]

end Kostka

/- Commutator -/
/-! # Equation (6) by deletion
The residual mixed matrix bracket is even and can be checked separately on X, z and θ.
-/
namespace Kostka.Completion
open Module Finset

noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℚ V]

def anti (v : End ℚ V) : End ℚ V →ₗ[ℚ] End ℚ V where
  toFun x := x*v + v*x
  map_add' x y := by simp only [add_mul, mul_add]; abel
  map_smul' k x := by simp [smul_add]

lemma anti_mul (c u v : End ℚ V) :
    anti v (c*u) = (c*v + v*c) * u + c*(u*v-v*u) := by
  change c*u*v+v*(c*u) = _
  simp only [add_mul, mul_sub, mul_assoc]
  abel

lemma anti_bracket (d u v : End ℚ V) :
    anti v (d*u-u*d) =
      (anti v d * u - u * anti v d) + (d*(u*v-v*u) + (u*v-v*u)*d) := by
  change (d*u-u*d)*v+v*(d*u-u*d) =
    ((d*v+v*d)*u-u*(d*v+v*d)) + _
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
  abel

variable (N : I → I → I → ℚ) (w : I → I → ℚ)
  (c i U H A : I → End ℚ V) (D : I → I → End ℚ V) (d : End ℚ V)

def extra (a b : I) : End ℚ V :=
  w a b • (c a * i b) + ∑ r, ∑ k, ∑ l, (N r k a * N r l b) • (c k * i l)

def target (a : I) : End ℚ V :=
  c a * H a + moved N U c a + ∑ b, c b * D b a

lemma anti_target
    (car : ∀ k b, c k * i b + i b * c k = if k = b then 1 else 0)
    (lu : ∀ r b, U r * i b - i b * U r = ∑ l, N r l b • i l)
    (lh : ∀ a b, H a * i b - i b * H a = w a b • i b)
    (ld : ∀ k a b, D k a * i b - i b * D k a = 0) (a b : I) :
    anti (i b) (target N c U H D a) =
      (if a = b then H a else 0) + (∑ r, N r b a • U r) + D b a +
      extra N w c i a b := by
  unfold target moved extra
  simp only [map_add, map_sum, map_smul, anti_mul, car, lu, lh, ld, mul_zero, add_zero,
    ite_mul, one_mul, zero_mul, mul_smul_comm, mul_sum, smul_add, Finset.smul_sum, smul_smul,
    sum_add_distrib, smul_ite, smul_zero, sum_ite_eq', mem_univ, if_true]
  abel

omit [DecidableEq I] in
lemma anti_left
    (lu : ∀ r b, U r * i b - i b * U r = ∑ l, N r l b • i l)
    (cart : ∀ a, d * i a + i a * d = A a) (a b : I) :
    anti (i b) (d * U a - U a * d) =
      (A b * U a - U a * A b) + ∑ l, N a l b • A l := by
  rw [anti_bracket, lu]
  change ((d * i b + i b * d) * _ - _ * (d * i b + i b * d)) + _ = _
  rw [cart, mul_sum, sum_mul, ← sum_add_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, cart]

/-- From the mixed *even* matrix commutator to the odd relation on every exterior degree. -/
theorem equation_six
    (di : Deletes i)
    (car : ∀ k b, c k * i b + i b * c k = if k = b then 1 else 0)
    (lu : ∀ r b, U r * i b - i b * U r = ∑ l, N r l b • i l)
    (lh : ∀ a b, H a * i b - i b * H a = w a b • i b)
    (ld : ∀ k a b, D k a * i b - i b * D k a = 0)
    (cart : ∀ a, d * i a + i a * d = A a)
    (mix : ∀ a b, A b * U a - U a * A b =
      (if a = b then H a else 0) + (∑ r, N r b a • U r) + D b a +
      extra N w c i a b - ∑ l, N a l b • A l)
    (ns : ∀ a, NoScalar i (d * U a - U a * d - target N c U H D a)) (a : I) :
    d * U a - U a * d = c a * H a + moved N U c a + ∑ b, c b * D b a := by
  apply di.odd_ext _ (target N c U H D a) (ns a)
  intro b
  change anti (i b) _ = anti (i b) _
  rw [anti_left N i U A d lu cart, mix, sub_add_cancel,
    anti_target N w c i U H D car lu lh ld]

end
end Kostka.Completion

/- Exterior -/
/-! # Exterior coordinates, acting on functions with arbitrary rational coefficients -/
namespace Kostka.Ext

open Finset Module
noncomputable section
variable {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℚ V]

def sign (a : I) (s : Finset I) : ℚ := (-1) ^ (s.filter (· < a)).card

lemma sign_sq (a : I) (s : Finset I) : sign a s * sign a s = 1 := by
  unfold sign
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

lemma sign_insert (a b : I) {s : Finset I} (hb : b ∉ s) :
    sign a (insert b s) = (if b < a then -1 else 1) * sign a s := by
  unfold sign
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [hb]), pow_succ, mul_comm]
  · simp

lemma sign_erase (a b : I) {s : Finset I} (hb : b ∈ s) :
    sign a (s.erase b) = (if b < a then -1 else 1) * sign a s := by
  have h := sign_insert a b (notMem_erase b s)
  rw [insert_erase hb] at h
  rw [h, ← mul_assoc]
  split <;> simp

abbrev ExteriorSpace (I V : Type*) := Finset I → V

def c (a : I) : End ℚ (ExteriorSpace I V) where
  toFun x s := if a ∈ s then sign a s • x (s.erase a) else 0
  map_add' x y := by ext s; by_cases h : a ∈ s <;> simp [h,smul_add]
  map_smul' k x := by ext s; by_cases h : a ∈ s <;> simp [h,smul_comm k]

def i (a : I) : End ℚ (ExteriorSpace I V) where
  toFun x s := if a ∈ s then 0 else sign a s • x (insert a s)
  map_add' x y := by ext s; by_cases h : a ∈ s <;> simp [h,smul_add]
  map_smul' k x := by ext s; by_cases h : a ∈ s <;> simp [h,smul_comm k]

lemma c_apply (a : I) (x : ExteriorSpace I V) (s : Finset I) :
    c a x s = if a ∈ s then sign a s • x (s.erase a) else 0 := rfl

lemma i_apply (a : I) (x : ExteriorSpace I V) (s : Finset I) :
    i a x s = if a ∈ s then 0 else sign a s • x (insert a s) := rfl

lemma ci (a : I) (x : ExteriorSpace I V) (s : Finset I) :
    c a (i a x) s = if a ∈ s then x s else 0 := by
  by_cases h : a ∈ s
  · simp [c_apply, i_apply, h, sign_erase a a h, insert_erase h, smul_smul, sign_sq]
  · simp [c_apply,h]

lemma car (a b : I) : c (V := V) a * i b + i b * c a = if a = b then 1 else 0 := by
  ext x s
  by_cases e : a = b
  · subst b
    by_cases h : a ∈ s <;>
      simp [i_apply, c_apply, h, sign_insert, sign_erase, smul_smul, sign_sq]
  by_cases ha : a ∈ s
  · by_cases hb : b ∈ s
    · simp [c_apply, i_apply, ha, hb, e, Ne.symm e]
    · simp only [LinearMap.add_apply, End.mul_apply, Pi.add_apply, c_apply, i_apply,
        mem_erase, mem_insert, ha, hb, e, if_true, if_false,
        and_false, false_or, LinearMap.zero_apply, Pi.zero_apply, sign_erase b a ha,
        sign_insert a b hb, smul_smul, erase_insert_of_ne (Ne.symm e)]
      rcases lt_or_gt_of_ne e with h|h <;> simp [h,h.not_gt,mul_comm]
  · simp [c_apply, i_apply, ha, e]

lemma deletes : Deletes (i (I := I) (V := V)) where
  twice a := by ext x s; by_cases h : a ∈ s <;> simp [i_apply,h]
  skew a b := by
    ext x s
    by_cases e : a = b
    · subst b
      by_cases h : a ∈ s <;> simp [i_apply,h]
    by_cases ha : a ∈ s
    · simp [i_apply,ha]
    by_cases hb : b ∈ s
    · simp [i_apply,hb]
    simp only [End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, i_apply, mem_insert, ha,
      hb, e, Ne.symm e, false_or, if_false, sign_insert a b hb, sign_insert b a ha, smul_smul]
    rw [insert_comm]
    rcases lt_or_gt_of_ne e with h|h <;> simp [h,h.not_gt,mul_comm]

lemma scalar_only (x : ExteriorSpace I V) (h : ∀ a, i a x = 0)
    (s : Finset I) (hs : s.Nonempty) : x s = 0 := by
  obtain ⟨a,ha⟩ := hs
  have he := ci a x s
  rw [h a, map_zero, if_pos ha] at he
  exact he.symm

lemma noScalar (R : End ℚ (ExteriorSpace I V)) (h : ∀ x, R x ∅ = 0) :
    NoScalar i R := by
  intro x hx
  ext s
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact h x
  · exact scalar_only _ hx s hs

end
end Kostka.Ext

/- Contractions -/
namespace Kostka
open OMA.S_mo_496091 Completion Module Finset Matrix
noncomputable section

abbrev Copies (n : ℕ) := Bool × PositiveRoot n
abbrev ExteriorV (I R : Type*) := Finset I → R

variable {I Y R : Type*} [Fintype I] [Fintype Y] [LinearOrder I] [CommRing R]
  [IsDomain R] [Algebra ℚ R] {n : ℕ}

/-- The two triangular systems use just the indicated rows of the multiplication maps Z. -/
structure RootRows (n : ℕ) (o : Operators I Y (ExteriorV I R)) where
  label : Copies n ≃ I
  z : Bool → ℕ → ℕ → R
  point : R →+* ℚ
  value : ∀ b k l, point (z b k l) = if l = k+1 ∧ l < n then 1 else 0
  selected : Bool → PositiveRoot n → Y
  entries : ∀ b p b' q x s,
    o.Z (selected b p) (label (b', q)) x s =
      if b = b' then RootMinor.minor (z b) p q * x s else 0
  deletion : ∀ a, o.i a = Ext.i a

namespace RootRows
variable {o : Operators I Y (ExteriorV I R)} (r : RootRows n o)

include r in
lemma kill (x : ExteriorV I R) (hz : ∀ y, o.S y x = 0) : ∀ a, Ext.i a x = 0 := by
  intro a
  obtain ⟨⟨b,q⟩,rfl⟩ := r.label.surjective a
  ext s
  let v : PositiveRoot n → R := fun j ↦ o.t (r.label (b,j)) • o.i (r.label (b,j)) x s
  have hv : RootMinor.minor (r.z b) *ᵥ v = 0 := by
    ext p
    have e := congrFun (hz (r.selected b p)) s
    unfold Operators.S contract at e
    rw [← Equiv.sum_comp r.label] at e
    simp only [Copies, Fintype.sum_prod_type, LinearMap.sum_apply, Finset.sum_apply,
      LinearMap.smul_apply, Pi.smul_apply, End.mul_apply, r.entries, smul_ite, smul_zero,
      Pi.zero_apply, ← Finset.ite_sum_zero, sum_ite_eq, mem_univ, if_true] at e
    simpa only [Matrix.mulVec, dotProduct, v, mul_smul_comm, Pi.zero_apply] using e
  have eq := congrFun (RootMinor.contraction_zero (r.z b) r.point (r.value b) v hv) q
  change o.t (r.label (b,q)) • o.i (r.label (b,q)) x s = 0 at eq
  rw [r.deletion, smul_eq_zero] at eq
  exact eq.resolve_left (o.tp _).ne'

include r in
theorem vanishing (x : ExteriorV I R) (h : o.Dominant x) (hz : o.Q (o.Q x) = 0) :
    ∀ s : Finset I, s.Nonempty → x s = 0 :=
  Ext.scalar_only x (r.kill x (o.contracts_zero x h hz))

end RootRows
end
end Kostka

/- Reduction -/
/-! # Connecting the square calculation to the registered inequality -/
namespace Kostka
open OMA.S_mo_496091 Completion Module LinearMap
noncomputable section

variable {n m : ℕ} {L E : W n}
variable {I Y R : Type*} [Fintype I] [Fintype Y] [LinearOrder I] [CommRing R]
  [IsDomain R] [Algebra ℚ R]

/-- Block restrictions and the behaviour of Q on the empty exterior component.
No surjectivity or vanishing in positive exterior degree is assumed. -/
structure Coordinates (o : Operators I Y (ExteriorV I R)) (L E : W n) (m : ℕ) where
  even : BlockVec L E m 0 →ₗ[ℚ] ExteriorV I R
  odd : BlockVec L E m 1 →ₗ[ℚ] ExteriorV I R
  faithful : Function.Injective odd
  noEmpty : ∀ x, odd x ∅ = 0
  domEven : ∀ x, o.Dominant (even x)
  domOdd : ∀ x, o.Dominant (odd x)
  f : BlockVec L E m 0 →ₗ[ℚ] BlockVec L E m 1
  g : BlockVec L E m 1 →ₗ[ℚ] BlockVec L E m 0
  forward : ∀ x, o.Q (even x) = odd (f x)
  backward : ∀ x, o.Q (odd x) = even (g x)
  inc : Kernel.space (L,E,(m : ℤ)) →ₗ[ℚ] BlockVec L E m 0
  inj : Function.Injective inc
  closed : ∀ v, o.Q (even (inc v)) = 0
  scalar : ∀ x, (∀ s : Finset I, s.Nonempty → even x s = 0) →
    o.Q (even x) = 0 → x ∈ range inc

namespace Coordinates
variable {o : Operators I Y (ExteriorV I R)}
    (u : Coordinates o L E m) (r : RootRows n o)

include r in
theorem odd_zero (x : BlockVec L E m 1) (h : u.f (u.g x) = 0) : x = 0 := by
  have eq : o.Q (o.Q (u.odd x)) = 0 := by
    rw [u.backward, u.forward, h, map_zero]
  have van := r.vanishing _ (u.domOdd x) eq
  apply u.faithful
  rw [map_zero]
  funext s
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact u.noEmpty x
  · exact van s hs

include r in
theorem even_kernel (x : BlockVec L E m 0) (h : u.g (u.f x) = 0) : x ∈ range u.inc := by
  have hf := u.odd_zero r (u.f x) (by rw [h, map_zero])
  have hx : o.Q (u.even x) = 0 := by rw [u.forward, hf, map_zero]
  exact u.scalar x (r.vanishing _ (u.domEven x) (by rw [hx, map_zero])) hx

def splitBlock (u : Coordinates o L E m) (r : RootRows n o) : Splitting L E m where
  forward := u.f
  backward := u.g
  inc := u.inc
  inj := u.inj
  closed v := u.faithful (by rw [← u.forward, u.closed, map_zero])
  even := u.even_kernel r
  odd := u.odd_zero r

end Coordinates

/-- Realisation of the operators and coordinates, with fixed small universes sufficient for polynomials. -/
def Realized (L E : W n) (m : ℕ) : Prop :=
  ∃ (I Y R : Type) (_ : Fintype I) (_ : Fintype Y) (_ : LinearOrder I)
    (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℚ R)
    (o : Operators I Y (ExteriorV I R)), Nonempty (RootRows n o) ∧ Nonempty (Coordinates o L E m)

theorem conditional_root
    (h : ∀ n, 0 < n → ∀ L E : W n, Antitone L → Antitone E →
      (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ E i) → ∀ m, Realized L E m) :
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d := by
  apply registered_of_splittings
  intro n hn L E hL hE pL pE m
  obtain ⟨I,Y,R,fi,fy,li,cr,idom,al,o,⟨rows⟩,⟨u⟩⟩ := h n hn L E hL hE pL pE m
  exact ⟨u.splitBlock rows⟩

end
end Kostka

/- Roots -/
/-! # Structure constants for the two strictly triangular copies -/
namespace Kostka.Root
open OMA.S_mo_496091 Finset
variable {n : ℕ}

abbrev lo (a : Copies n) := a.2.val.1
abbrev hi (a : Copies n) := a.2.val.2
lemma ord (a : Copies n) : lo a < hi a := a.2.property

lemma unique {a b : Copies n} (hs : a.1 = b.1) (hl : lo a = lo b) (hu : hi a = hi b) :
    a = b := Prod.ext hs (Subtype.ext (Prod.ext hl hu))

def joins (r b a : Copies n) : Prop :=
  r.1 = a.1 ∧ b.1 = a.1 ∧ lo r = lo a ∧ hi r = lo b ∧ hi b = hi a

instance (r b a : Copies n) : Decidable (joins r b a) := by unfold joins; infer_instance

lemma exclusive {r b a : Copies n} (j : joins r b a) : ¬joins b r a := by
  intro k
  exact (ord r).ne (j.2.2.1.trans (k.2.2.1.symm.trans j.2.2.2.1.symm))

lemma out_eq {r b a l : Copies n} (j : joins r b a) (k : joins r b l) : a = l :=
  unique (j.1.symm.trans k.1) (j.2.2.1.symm.trans k.2.2.1)
    (j.2.2.2.2.symm.trans k.2.2.2.2)

def N (r b a : Copies n) : ℚ :=
  (if joins r b a then 1 else 0) - (if joins b r a then 1 else 0)

lemma skew (r b a : Copies n) : N r b a = -N b r a := by
  unfold N
  abel

def height (a : Copies n) : ℚ := ((hi a).val : ℚ) - (lo a).val
def t (a : Copies n) := (height a)⁻¹

lemma hp (a : Copies n) : 0 < height a := by
  apply sub_pos.mpr
  exact_mod_cast (show (lo a).val < (hi a).val from ord a)

lemma tp (a : Copies n) : 0 < t a := inv_pos.mpr (hp a)

lemma ht_add {r b a : Copies n} (h : joins r b a) : height a = height r + height b := by
  obtain ⟨_,_,e,f,g⟩ := h
  unfold height
  rw [e,f,g]
  ring

lemma ht_of_nonzero {r b a : Copies n} (h : N r b a ≠ 0) :
    height a = height r + height b := by
  by_cases j : joins r b a
  · exact ht_add j
  by_cases k : joins b r a
  · rw [add_comm]; exact ht_add k
  simp [N,j,k] at h

lemma weight_identity (r b a : Copies n) :
    (t r - t a) * N r b a = t r * (t a / t b * N r b a) := by
  by_cases e : N r b a = 0
  · simp [e]
  have hr := hp r
  have hb := hp b
  unfold t
  rw [ht_of_nonzero e]
  field_simp
  ring

lemma metric_identity (r b a : Copies n) (h : N r b a ≠ 0) :
    t r * t b / t a = t r + t b := by
  have hr := hp r
  have hb := hp b
  unfold t
  rw [ht_of_nonzero h]
  field_simp
  ring

lemma split_card (a : Copies n) :
    #{p : Copies n × Copies n | joins p.1 p.2 a} = #(Ioo (lo a) (hi a)) := by
  apply card_bij (fun p _ ↦ hi p.1)
  · intro p h
    obtain ⟨_,_,e,f,g⟩ := (mem_filter.mp h).2
    rw [mem_Ioo, ← e, ← g]
    exact ⟨ord p.1, f.symm ▸ ord p.2⟩
  · intro p hp q hq eq
    obtain ⟨i,j,k,l,m⟩ := (mem_filter.mp hp).2
    obtain ⟨u,v,w,x,y⟩ := (mem_filter.mp hq).2
    exact Prod.ext (unique (i.trans u.symm) (k.trans w.symm) eq)
      (unique (j.trans v.symm) (l.symm.trans (eq.trans x)) (m.trans y.symm))
  · intro k hk
    obtain ⟨i,j⟩ := mem_Ioo.mp hk
    exact ⟨((a.1,⟨(lo a,k),i⟩),(a.1,⟨(k,hi a),j⟩)), mem_filter.mpr
      ⟨mem_univ _,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

lemma split_sum (a : Copies n) :
    (∑ r, ∑ b, if joins r b a then (1:ℚ) else 0) = height a - 1 := by
  rw [← Fintype.sum_prod_type (fun p : Copies n × Copies n ↦
    if joins p.1 p.2 a then (1:ℚ) else 0), sum_boole, split_card, Fin.card_Ioo]
  have h : (lo a).val + 1 ≤ (hi a).val := ord a
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rfl

lemma pair (r b a l : Copies n) :
    N r b a * N r b l =
    if a = l then (if joins r b a then 1 else 0) + (if joins b r a then 1 else 0)
    else 0 := by
  have disj : ∀ {x y u v : Copies n}, joins x y u → joins y x v → False := by
    intro x y u v p q
    have h := ord x
    have k := ord y
    rw [p.2.2.2.1, ← q.2.2.2.1] at h
    exact h.asymm k
  unfold N
  split_ifs <;> first | ring1 | solve_by_elim [out_eq,disj] | grind [out_eq]

theorem gram (a l : Copies n) :
    (∑ r, ∑ b, N r b a * N r b l) = if a = l then 2 * (height a - 1) else 0 := by
  simp only [pair]
  by_cases h : a = l
  · simp only [h, if_true, sum_add_distrib]
    rw [sum_comm (f := fun r b ↦ if joins b r l then (1:ℚ) else 0), split_sum]
    ring
  · simp [h]

end Kostka.Root

/- Fischer -/
/-! # Positive rational factorial pairing on the whole polynomial ring -/
namespace Kostka.Fischer
open MvPolynomial Finset Module
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
abbrev P (σ : Type*) := MvPolynomial σ ℚ

def fac (a : σ →₀ ℕ) : ℚ := ∏ j, (Nat.factorial (a j) : ℚ)

omit [DecidableEq σ] in
lemma fac_pos (a : σ →₀ ℕ) : 0 < fac a := by
  apply prod_pos
  intro j _
  exact_mod_cast Nat.factorial_pos _

lemma fac_succ (a : σ →₀ ℕ) (j : σ) :
    fac (a + Finsupp.single j 1) = ((a j : ℚ) + 1) * fac a := by
  unfold fac
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun k ↦
    (Nat.factorial (a k) : ℚ)) (mem_univ j), ← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · refine prod_congr rfl fun i hi ↦ ?_
    simp [(mem_erase.mp hi).1]

def form : P σ →ₗ[ℚ] P σ →ₗ[ℚ] ℚ :=
  (basisMonomials σ ℚ).constr ℚ fun a ↦ fac a • lcoeff ℚ a

omit [DecidableEq σ] in
lemma left_one (a : σ →₀ ℕ) (y : P σ) :
    form (monomial a 1) y = fac a * coeff a y := by
  change form (basisMonomials σ ℚ a) y = _
  rw [form, Basis.constr_basis]
  rfl

omit [DecidableEq σ] in
lemma left (a : σ →₀ ℕ) (v : ℚ) (y : P σ) :
    form (monomial a v) y = v * (fac a * coeff a y) := by
  have h : monomial a v = v • (monomial a 1 : P σ) := by simp [smul_monomial]
  rw [h, map_smul, LinearMap.smul_apply, left_one, smul_eq_mul]

omit [DecidableEq σ] in
lemma total (x y : P σ) : form x y =
    ∑ a ∈ x.support, coeff a x * (fac a * coeff a y) := by
  conv_lhs => lhs; rw [x.as_sum]
  simp only [map_sum, LinearMap.sum_apply, left]

omit [DecidableEq σ] in
lemma pos (x : P σ) (hx : x ≠ 0) : 0 < form x x := by
  rw [total]
  apply sum_pos
  · intro a ha
    rw [← mul_assoc, mul_comm _ (fac a), mul_assoc]
    exact mul_pos (fac_pos a) (mul_self_pos.mpr (mem_support_iff.mp ha))
  · exact support_nonempty.mpr hx

lemma symm (x y : P σ) : form x y = form y x := by
  rw [total, total]
  have e : ∀ f g : P σ, (∑ a ∈ f.support, coeff a f * (fac a * coeff a g)) =
      ∑ a ∈ f.support ∩ g.support, coeff a f * (fac a * coeff a g) := by
    intro f g
    symm
    apply sum_subset inter_subset_left
    intro a hf hn
    have hg : a ∉ g.support := fun h ↦ hn (mem_inter.mpr ⟨hf,h⟩)
    simp [notMem_support_iff.mp hg]
  rw [e x y, e y x, inter_comm]
  exact sum_congr rfl fun a _ ↦ by ring

lemma adjoint (j : σ) (x y : P σ) :
    form (X j * x) y = form x (pderiv j y) := by
  induction x using MvPolynomial.induction_on' with
  | add a b ha hb => simp [mul_add, ha, hb]
  | monomial a v =>
    rw [mul_comm, X, monomial_mul, mul_one, left, left, coeff_pderiv, fac_succ]
    ring

end
end Kostka.Fischer

/- Metric -/
namespace Kostka.Metric
open Finset Module Ext Fischer
noncomputable section
variable {I σ : Type*} [Fintype I] [LinearOrder I] [Fintype σ] [DecidableEq σ]

abbrev V (I σ : Type*) := Finset I → P σ

def form (t : I → ℚ) : V I σ →ₗ[ℚ] V I σ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun f g ↦ ∑ s, (∏ j ∈ s, t j) * Fischer.form (f s) (g s))
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_sum, mul_left_comm])
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_sum, mul_left_comm])

omit [LinearOrder I] [DecidableEq σ] in
theorem form_apply (t : I → ℚ) (f g : V I σ) :
    form t f g = ∑ s, (∏ j ∈ s, t j) * Fischer.form (f s) (g s) := rfl

omit [LinearOrder I] [DecidableEq σ] in
lemma pos (t : I → ℚ) (ht : ∀ i, 0 < t i) (x : V I σ) (hx : x ≠ 0) : 0 < form t x x := by
  rw [form_apply]
  apply sum_pos'
  · intro s _
    by_cases h : x s = 0
    · simp [h]
    exact (mul_pos (prod_pos fun i _ ↦ ht i) (Fischer.pos _ h)).le
  · obtain ⟨s,h⟩ := Function.ne_iff.mp hx
    exact ⟨s,mem_univ _,mul_pos (prod_pos fun i _ ↦ ht i) (Fischer.pos _ h)⟩

omit [LinearOrder I] in
lemma symm (t : I → ℚ) (f g : V I σ) : form t f g = form t g f := by
  rw [form_apply, form_apply]
  exact sum_congr rfl fun s _ ↦ by rw [Fischer.symm]

def flipAt (a : I) (s : Finset I) := if a ∈ s then s.erase a else insert a s

omit [Fintype I] in
lemma invol (a : I) : Function.Involutive (flipAt a) := by
  intro s
  by_cases h : a ∈ s <;> simp [flipAt,h,insert_erase]

omit [DecidableEq σ] in
lemma insertion (t : I → ℚ) (a : I) (x y : V I σ) :
    form t x (c a y) = t a * form t (i a x) y := by
  rw [form_apply, form_apply, mul_sum]
  rw [← Equiv.sum_comp (invol a).toPerm]
  apply sum_congr rfl
  intro s _
  change (∏ j ∈ flipAt a s, t j) * Fischer.form (x (flipAt a s)) (c a y (flipAt a s)) = _
  by_cases h : a ∈ s
  · simp [flipAt,h,c_apply,i_apply]
  · simp [flipAt,h,prod_insert,c_apply,i_apply,sign_insert,mul_assoc]

def liftOp (T : End ℚ (P σ)) : End ℚ (V I σ) where
  toFun f s := T (f s)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def create (j : σ) : End ℚ (V I σ) := liftOp (LinearMap.mul ℚ _ (MvPolynomial.X j))
def destroy (j : σ) : End ℚ (V I σ) := liftOp (MvPolynomial.pderiv j).toLinearMap

omit [LinearOrder I] in
lemma boson (t : I → ℚ) (j : σ) (x y : V I σ) :
    form t (create j x) y = form t x (destroy j y) := by
  rw [form_apply,form_apply]
  refine sum_congr rfl fun s _ ↦ congrArg _ ?_
  exact Fischer.adjoint j (x s) (y s)

omit [Fintype I] [LinearOrder I] [DecidableEq σ] [Fintype σ] in
lemma create_apply (j : σ) (x : V I σ) (s : Finset I) :
    create j x s = MvPolynomial.X j * x s := rfl

omit [Fintype I] [LinearOrder I] [DecidableEq σ] [Fintype σ] in
lemma destroy_apply (j : σ) (x : V I σ) (s : Finset I) :
    destroy j x s = MvPolynomial.pderiv j (x s) := rfl

omit [Fintype I] [LinearOrder I] [Fintype σ] in
lemma canonical (j k : σ) :
    destroy (I := I) j * create k = create k * destroy j + if j = k then 1 else 0 := by
  apply LinearMap.ext
  intro x
  funext s
  simp only [End.mul_apply, LinearMap.add_apply, Pi.add_apply, create_apply, destroy_apply]
  by_cases h : j = k
  · simp [h,add_comm]
  · simp [h,MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

end
end Kostka.Metric

/- WedgeOps -/
namespace Kostka.Completion
open Module Finset
noncomputable section
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℚ V]
variable (c i : I → End ℚ V)

def act (M : I → I → ℚ) : End ℚ V := ∑ b, ∑ a, M b a • (c b * i a)

variable (car : ∀ k b, c k * i b + i b * c k = if k = b then 1 else 0)
  (di : Deletes i)
include car di in
lemma act_del (M : I → I → ℚ) (b : I) :
    act c i M * i b - i b * act c i M = -∑ a, M b a • i a := by
  have key : ∀ k a, c k * i a * i b - i b * (c k * i a) =
      -(if k = b then i a else 0) := by
    intro k a
    calc
      _ = -((c k * i b + i b * c k) * i a) := by
        rw [mul_assoc, di.skew a b, mul_neg, add_mul]
        simp only [mul_assoc]
        abel
      _ = _ := by rw [car, ite_mul, one_mul, zero_mul]
  unfold act
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_sub_distrib,
    ← smul_sub, key, smul_neg, smul_ite, smul_zero, sum_neg_distrib, ← ite_sum_zero,
    sum_ite_eq', mem_univ, if_true]

variable (dc : Deletes c)
include car dc in
lemma act_ins (M : I → I → ℚ) (b : I) :
    act c i M * c b - c b * act c i M = ∑ k, M k b • c k := by
  have key : ∀ k a, c k * i a * c b - c b * (c k * i a) =
      if b = a then c k else 0 := by
    intro k a
    calc
      _ = c k * (c b * i a + i a * c b) := by
        rw [← mul_assoc (c b), dc.skew b k, neg_mul, mul_add]
        simp only [mul_assoc]
        abel
      _ = _ := by rw [car, mul_ite, mul_one, mul_zero]
  unfold act
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_sub_distrib,
    ← smul_sub, key, smul_ite, smul_zero, sum_ite_eq, mem_univ, if_true]

variable (N : I → I → I → ℚ) (t : I → ℚ) (T F : I → End ℚ V)

def up (r : I) := T r - act c i (N r)
def down (r : I) := F r - act c i (fun b a ↦ N r a b)
def delta := ∑ r, c r * dual N t T c i r

include car di in
lemma sub_del (M : I → I → ℚ) (b : I) (f : End ℚ V) (hf : f * i b = i b * f) :
    (f - act c i M) * i b - i b * (f - act c i M) = ∑ a, M b a • i a := by
  rw [sub_mul, mul_sub, sub_sub_sub_comm, hf, sub_self, act_del c i car di]
  abel

include car dc in
lemma move_ins (hf : ∀ r b, F r * c b = c b * F r) (r b : I) :
    c b * down c i N F r = down c i N F r * c b + ∑ l, N r b l • c l := by
  unfold down
  rw [mul_sub, sub_mul, hf, ← act_ins c i car dc (fun k l ↦ N r l k) b]
  abel

include car di in
lemma cartan
    (hf : ∀ r b, T r * i b = i b * T r)
    (skew : ∀ r b a, N r b a = -N b r a)
    (rat : ∀ r b a, (t a / t b + t a / t r) * N r b a = N r b a) (b : I) :
    delta c i N t T * i b + i b * delta c i N t T = up c i N T b := by
  have comm : ∀ r, dual N t T c i r * i b - i b * dual N t T c i r =
      ∑ a, (t a / t b * N r b a) • i a := fun r ↦
    sub_del c i car di (fun k a ↦ t a / t k * N r k a) b (T r) (hf r b)
  change anti (i b) (delta c i N t T) = _
  unfold delta
  simp only [map_sum, anti_mul, car, comm, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq', mem_univ, if_true, mul_sum, mul_smul_comm]
  unfold dual up act
  rw [show ∀ x y z : End ℚ V, x-y+z = x-(y-z) from fun _ _ _ ↦ by abel]
  congr 1
  simp only [← sum_sub_distrib, ← sub_smul]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro a _
  rw [skew r b a, mul_neg, sub_neg_eq_add, ← add_mul, rat]

end
end Kostka.Completion

/- Raise -/
namespace Kostka.Ext
open Module Finset
noncomputable section
variable {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℚ V]

lemma creates : Deletes (c (I := I) (V := V)) where
  twice a := by ext x s; by_cases h : a ∈ s <;> simp [c_apply,h]
  skew a b := by
    ext x s
    by_cases e : a = b
    · subst b
      by_cases h : a ∈ s <;> simp [c_apply,h]
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · simp only [End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, c_apply, mem_erase,
          ha,hb,sign_erase a b hb,
          sign_erase b a ha]
        rw [erase_right_comm]
        rcases lt_or_gt_of_ne e with h|h <;> simp [e,Ne.symm e,h,h.not_gt,mul_comm,smul_smul]
      · simp [c_apply,hb]
    · simp [c_apply,ha]

end
end Kostka.Ext

namespace Kostka.Completion
open Module Finset Ext
noncomputable section
variable {I σ : Type*} [Fintype I] [LinearOrder I]


def quiet (u : (End ℚ (Metric.V I σ))) : Prop := ∀ x : Metric.V I σ, x ∅ = 0 → u x ∅ = 0

omit [Fintype I] in
lemma vanish_c (r : I) (x : Metric.V I σ) : (c (V := Fischer.P σ) (I := I)) r x ∅ = 0 := by simp [c_apply]
lemma vanish_act (M : I → I → ℚ) (x : Metric.V I σ) : act (c (V := Fischer.P σ) (I := I)) i M x ∅ = 0 := by
  simp [act, LinearMap.sum_apply, Finset.sum_apply, vanish_c]

variable (N : I → I → I → ℚ) (t : I → ℚ) (T F : I → (End ℚ (Metric.V I σ)))

lemma vanish_delta (x : Metric.V I σ) : delta (c (V := Fischer.P σ) (I := I)) i N t T x ∅ = 0 := by
  simp [delta, LinearMap.sum_apply, Finset.sum_apply, vanish_c]

lemma quiet_sub (f : (End ℚ (Metric.V I σ))) (h : quiet f) (M : I → I → ℚ) : quiet (f - act (c (V := Fischer.P σ) (I := I)) i M) := by
  intro x hx
  simp [h x hx, vanish_act]

omit [Fintype I] in
lemma anti_quiet (d u v : (End ℚ (Metric.V I σ))) (hd : ∀ x, d x ∅ = 0) (hu : quiet u)
    (hv : ∀ x, v x ∅ = 0) : NoScalar i (d*u-u*d-v) := by
  apply noScalar
  intro x
  simp only [LinearMap.sub_apply, Pi.sub_apply, End.mul_apply, hd, hu _ (hd _), hv, sub_zero]

lemma no_target (U H : I → (End ℚ (Metric.V I σ))) (D : I → I → (End ℚ (Metric.V I σ))) (a : I) (x : Metric.V I σ) :
    target N (c (V := Fischer.P σ) (I := I)) U H D a x ∅ = 0 := by
  simp [target, moved, LinearMap.sum_apply, Finset.sum_apply, vanish_c]

omit [LinearOrder I] in
lemma square_of_bracket {B : Type*} [AddCommGroup B] [Module ℚ B]
    (j E : I → End ℚ B) (d : End ℚ B) (dj : Deletes j)
    (hd : NoScalar j (d*d)) (hz : ∀ a, NoScalar j (d * E a - E a * d - 0))
    (hc : ∀ a, d * j a + j a * d = E a)
    (he : ∀ a b, E a * j b - j b * E a = ∑ l, N a b l • j l)
    (br : ∀ a b, E b * E a - E a * E b = -∑ l, N a b l • E l) : d*d = 0 := by
  apply dj.square_zero d hd
  intro a
  rw [hc]
  apply sub_eq_zero.mp
  apply dj.odd_ext _ _ (hz a)
  intro b
  change anti (j b) (d * E a - E a * d) = _
  rw [anti_left (fun r l b ↦ N r b l) j E E d he hc a b, zero_mul, mul_zero, add_zero, br, neg_add_cancel]

lemma nil
    (hf : ∀ r b, T r * i b = i b * T r)
    (hq : ∀ r, quiet (T r))
    (skew : ∀ r b a, N r b a = -N b r a)
    (rat : ∀ r b a, (t a / t b + t a / t r) * N r b a = N r b a)
    (br : ∀ a b, up (c (V := Fischer.P σ) (I := I)) i N T b * up (c (V := Fischer.P σ) (I := I)) i N T a - up (c (V := Fischer.P σ) (I := I)) i N T a * up (c (V := Fischer.P σ) (I := I)) i N T b =
      -∑ l, N a b l • up (c (V := Fischer.P σ) (I := I)) i N T l) :
    delta (c (V := Fischer.P σ) (I := I)) i N t T * delta (c (V := Fischer.P σ) (I := I)) i N t T = 0 := by
  let d := delta (c (V := Fischer.P σ) (I := I)) i N t T
  let E := up (c (V := Fischer.P σ) (I := I)) i N T
  have hd : ∀ x, d x ∅ = 0 := vanish_delta N t T
  exact square_of_bracket N i E d deletes (noScalar _ fun x ↦ hd (d x))
    (fun a ↦ anti_quiet d (E a) 0 hd (quiet_sub _ (hq a) (N a)) (by simp))
    (cartan (c (V := Fischer.P σ) (I := I)) i car deletes N t T hf skew rat)
    (fun a b ↦ sub_del (c (V := Fischer.P σ) (I := I)) i car deletes (N a) b (T a) (hf a b)) br

lemma mixed
    (w : I → I → ℚ) (H : I → (End ℚ (Metric.V I σ))) (D : I → I → (End ℚ (Metric.V I σ)))
    (hf : ∀ r b, T r * i b = i b * T r)
    (hF : ∀ r b, F r * i b = i b * F r)
    (hq : ∀ r, quiet (F r))
    (skew : ∀ r b a, N r b a = -N b r a)
    (rat : ∀ r b a, (t a / t b + t a / t r) * N r b a = N r b a)
    (lh : ∀ a b, H a * i b - i b * H a = w a b • i b)
    (ld : ∀ k a b, D k a * i b - i b * D k a = 0)
    (mix : ∀ a b, up (c (V := Fischer.P σ) (I := I)) i N T b * down (c (V := Fischer.P σ) (I := I)) i N F a - down (c (V := Fischer.P σ) (I := I)) i N F a * up (c (V := Fischer.P σ) (I := I)) i N T b =
      (if a = b then H a else 0) + (∑ r, N r b a • down (c (V := Fischer.P σ) (I := I)) i N F r) + D b a +
      extra N w (c (V := Fischer.P σ) (I := I)) i a b - ∑ l, N a l b • up (c (V := Fischer.P σ) (I := I)) i N T l)
    (a : I) :
    delta (c (V := Fischer.P σ) (I := I)) i N t T * down (c (V := Fischer.P σ) (I := I)) i N F a - down (c (V := Fischer.P σ) (I := I)) i N F a * delta (c (V := Fischer.P σ) (I := I)) i N t T =
      target N (c (V := Fischer.P σ) (I := I)) (down (c (V := Fischer.P σ) (I := I)) i N F) H D a := by
  apply equation_six N w (c (V := Fischer.P σ) (I := I)) i (down (c (V := Fischer.P σ) (I := I)) i N F) H (up (c (V := Fischer.P σ) (I := I)) i N T) D (delta (c (V := Fischer.P σ) (I := I)) i N t T)
    deletes car _ lh ld (cartan (c (V := Fischer.P σ) (I := I)) i car deletes N t T hf skew rat) mix _ a
  · exact fun r b ↦ sub_del (c (V := Fischer.P σ) (I := I)) i car deletes (fun k l ↦ N r l k) b (F r) (hF r b)
  · exact fun r ↦ anti_quiet _ _ _ (vanish_delta N t T) (quiet_sub _ (hq r) _)
      (no_target N _ _ _ _)

end
end Kostka.Completion

/- Adjoints -/
namespace Kostka.Metric
open Module Finset Ext Completion
noncomputable section
variable {I σ : Type*} [Fintype I] [LinearOrder I] [Fintype σ] [DecidableEq σ]
variable (t : I → ℚ) (ht : ∀ a, 0 < t a)

include ht in
lemma deletion (a : I) (x y : V I σ) :
    form t x (i a y) = (t a)⁻¹ * form t (c a x) y := by
  rw [symm t (c a x), insertion, inv_mul_cancel_left₀ (ht a).ne', symm]

variable (N : I → I → I → ℚ) (T F : I → End ℚ (V I σ))
  (tf : ∀ a x y, form t x (F a y) = form t (T a x) y)

include ht tf in
lemma down_pair (r : I) (x y : V I σ) :
    form t x (down (c (V := Fischer.P σ) (I := I)) i N F r y) = form t (dual N t T (c (V := Fischer.P σ) (I := I)) i r x) y := by
  unfold down act dual
  rw [sum_comm]
  simp only [LinearMap.sub_apply, map_sub, tf, LinearMap.sum_apply, map_sum,
    LinearMap.smul_apply, map_smul, End.mul_apply, smul_eq_mul, insertion, deletion t ht]
  congr 1
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

include ht tf in
lemma delta_pair (x y : V I σ) :
    form t x (adj t (down (c (V := Fischer.P σ) (I := I)) i N F) i y) = form t (delta (c (V := Fischer.P σ) (I := I)) i N t T x) y := by
  unfold adj delta
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, End.mul_apply,
    smul_eq_mul, down_pair t ht N T F tf, deletion t ht]
  exact sum_congr rfl fun a _ ↦ mul_inv_cancel_left₀ (ht a).ne' _

include ht tf in
theorem adj_nil (h : delta (c (V := Fischer.P σ) (I := I)) i N t T * delta (c (V := Fischer.P σ) (I := I)) i N t T = 0) :
    adj t (down (c (V := Fischer.P σ) (I := I)) i N F) i * adj t (down (c (V := Fischer.P σ) (I := I)) i N F) i = 0 := by
  apply LinearMap.ext
  intro y
  change _ = (0 : V I σ)
  by_contra ne
  apply (pos t ht _ ne).ne'
  let u := adj t (down (c (V := Fischer.P σ) (I := I)) i N F) i
  let d := delta (c (V := Fischer.P σ) (I := I)) i N t T
  change form t ((u*u) y) (u (u y)) = 0
  have he : ∀ x z, form t x (u z) = form t (d x) z := delta_pair t ht N T F tf
  rw [he, he, ← End.mul_apply, show d*d = 0 from h, LinearMap.zero_apply, map_zero]
  rfl

omit [DecidableEq σ] in
lemma contract_pair {Y : Type*} (Z P : Y → I → End ℚ (V I σ))
    (zp : ∀ a b x y, form t x (P a b y) = form t (Z a b x) y)
    (a : Y) (x y : V I σ) :
    form t x (contractDual (c (V := Fischer.P σ) (I := I)) P a y) = form t (contract t i Z a x) y := by
  simp only [contractDual, contract, LinearMap.sum_apply, map_sum, End.mul_apply, insertion,
    zp, LinearMap.smul_apply, map_smul, smul_eq_mul]

end
end Kostka.Metric

/- Realization -/
/-! Build the odd operators from the even ones. -/
namespace Kostka
open OMA.S_mo_496091 Module Finset Ext Completion Kostka.Metric
noncomputable section
variable {n : ℕ} {I Y σ : Type} [Fintype I] [LinearOrder I] [Fintype Y]
  [Fintype σ] [DecidableEq σ]

namespace Root
lemma rat (r b a : Copies n) :
    (t a / t b + t a / t r) * N r b a = N r b a := by
  by_cases e : N r b a = 0
  · simp [e]
  have u := hp r
  have v := hp b
  unfold t
  rw [ht_of_nonzero e]
  field_simp; ring

def coeff (e : I ≃ Copies n) (r b a : I) : ℚ := N (e r) (e b) (e a)

lemma gram_eq (e : I ≃ Copies n) (a l : I) :
    ∑ r, ∑ b, coeff e r b a * coeff e r b l =
    if a = l then 2 * (height (e a) - 1) else 0 := by
  have h := gram (e a) (e l)
  rw [← Equiv.sum_comp e] at h
  simp only [e.injective.eq_iff] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun r _ ↦ Equiv.sum_comp e (fun b ↦ N (e r) b (e a) * N (e r) b (e l))
end Root

open Root in
structure EvenData (e : I ≃ Copies n) (Y σ : Type) [Fintype Y]
    [Fintype σ] [DecidableEq σ] where
  w : I → I → ℚ
  T : I → End ℚ (V I σ)
  F : I → End ℚ (V I σ)
  H : I → End ℚ (V I σ)
  D : I → I → End ℚ (V I σ)
  Z : Y → I → End ℚ (V I σ)
  P : Y → I → End ℚ (V I σ)
  tf : ∀ a x y, form (t ∘ e) x (F a y) = form (t ∘ e) (T a x) y
  zp : ∀ y a x v, form (t ∘ e) x (P y a v) = form (t ∘ e) (Z y a x) v
  norm : ∀ b a, ∑ y, P y b * Z y a =
    D b a + if b = a then (2 * height (e a)) • 1 else 0
  ti : ∀ a b, T a * i b = i b * T a
  fi : ∀ a b, F a * i b = i b * F a
  fc : ∀ a b, F a * c b = c b * F a
  tq : ∀ a, quiet (T a)
  fq : ∀ a, quiet (F a)
  hiEq : ∀ a b, H a * i b - i b * H a = w a b • i b
  self : ∀ a, w a a = 2
  di : ∀ k a b, D k a * i b - i b * D k a = 0
  upper : ∀ a b, up (c (V := Fischer.P σ) (I := I)) i (coeff e) T b * up (c (V := Fischer.P σ) (I := I)) i (coeff e) T a -
    up (c (V := Fischer.P σ) (I := I)) i (coeff e) T a * up (c (V := Fischer.P σ) (I := I)) i (coeff e) T b =
    -∑ l, coeff e a b l • up (c (V := Fischer.P σ) (I := I)) i (coeff e) T l
  cross : ∀ a b, up (c (V := Fischer.P σ) (I := I)) i (coeff e) T b * down (c (V := Fischer.P σ) (I := I)) i (coeff e) F a -
    down (c (V := Fischer.P σ) (I := I)) i (coeff e) F a * up (c (V := Fischer.P σ) (I := I)) i (coeff e) T b =
    (if a = b then H a else 0) + (∑ r, coeff e r b a • down (c (V := Fischer.P σ) (I := I)) i (coeff e) F r) +
    D b a + extra (coeff e) w (c (V := Fischer.P σ) (I := I)) i a b - ∑ l, coeff e a l b • up (c (V := Fischer.P σ) (I := I)) i (coeff e) T l

open Root
variable {e : I ≃ Copies n}
set_option maxHeartbeats 600000 in
def EvenData.ops (u : EvenData e Y σ) : Operators I Y (V I σ) :=
  let p : ∀ a, 0 < (t ∘ e) a := fun a ↦ tp (e a)
  let s : ∀ a b l, coeff e a b l = -coeff e b a l :=
    fun a b l ↦ skew (e a) (e b) (e l)
  let f := fun a b l ↦ rat (e a) (e b) (e l)
  let d2 := Completion.nil (coeff e) (t ∘ e) u.T u.ti u.tq s f u.upper
  { t := t ∘ e
    h := height ∘ e
    c := (c (V := Fischer.P σ) (I := I))
    i := i
    D := u.D
    Z := u.Z
    P := u.P
    N := coeff e
    T := u.T
    U := down (c (V := Fischer.P σ) (I := I)) i (coeff e) u.F
    H := u.H
    d := delta (c (V := Fischer.P σ) (I := I)) i (coeff e) (t ∘ e) u.T
    pair := form (t ∘ e)
    positive := Metric.pos _ p
    tp := p
    ua := down_pair _ p _ _ _ u.tf
    ca := insertion _
    sa := contract_pair _ _ _ u.zp
    identities := {
      move := move_ins (c (V := Fischer.P σ) (I := I)) i car creates _ _ u.fc
      gram := gram_eq e
      shift := fun a ↦ by
        have q := u.hiEq a a
        rw [u.self, sub_eq_iff_eq_add, add_comm] at q
        exact q
      cartan := cartan (c (V := Fischer.P σ) (I := I)) i car deletes _ _ _ u.ti s f
      comm := mixed (coeff e) (t ∘ e) u.T u.F u.w u.H u.D u.ti u.fi u.fq s f
        u.hiEq u.di u.cross
      height := fun r b a ↦ weight_identity (e r) (e b) (e a)
      normal := u.norm
      nil := d2
      conil := adj_nil _ p _ _ _ u.tf d2 } }

end
end Kostka

/- Normal -/
namespace Kostka.Normal
open Module Finset Completion Kostka.Metric
noncomputable section
variable {I J σ : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype σ] [DecidableEq σ]
  (z : I ↪ σ) (N : I → I → I → ℚ) (v : J → I → ℚ)

def weight (a b : I) : ℚ := ∑ j, v j a * v j b

def channel {A : Type} [AddCommGroup A] [Module ℚ A] (C : I → A) : I ⊕ J → I → A
  | .inl r, a => -∑ k, N r k a • C k
  | .inr j, a => -(v j a • C a)

def C (a : I) : End ℚ (V I σ) := create (z a)
def P (a : I) : End ℚ (V I σ) := destroy (z a)

omit [Fintype I] [Fintype σ] in
lemma swap (a b : I) : P z b * C z a = C z a * P z b + if b = a then 1 else 0 := by
  simp only [P,C,canonical,z.injective.eq_iff]

omit [DecidableEq I] [Fintype J] in
lemma zp (t : I → ℚ) (y : I ⊕ J) (a : I) (x u : V I σ) :
    form t x (channel N v (P z) y a u) = form t (channel N v (C z) y a x) u := by
  cases y <;> simp [channel, P, C, LinearMap.sum_apply, boson]

variable {A : Type} [Ring A] [Algebra ℚ A] (X B : I → A)
  (sw : ∀ a b, B b * X a = X a * B b + if b = a then 1 else 0)
include sw
omit [Fintype J] in
lemma upper (r b a : I) :
    channel N v (B) (.inl r) b * channel N v (X) (.inl r) a =
      (∑ k, ∑ l, (N r k a * N r l b) • (X k * B l)) +
      (∑ k, N r k a * N r k b) • 1 := by
  rw [channel, channel, neg_mul_neg]
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_smul, sw, smul_add, sum_add_distrib, smul_ite, smul_zero, sum_ite_eq',
    mem_univ, if_true, sum_smul]

lemma diagonal (b a : I) :
    ∑ j : J, channel N v (B) (.inr j) b * channel N v (X) (.inr j) a =
      weight v a b • (X a * B b) + weight v a b • (if b = a then 1 else 0) := by
  simp only [weight, sum_smul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [channel, channel, neg_mul_neg, mul_smul_comm, smul_mul_assoc, smul_smul, sw, smul_add]

theorem normal (h : I → ℚ)
    (g : ∀ a b, ∑ r, ∑ k, N r k a * N r k b =
      if a = b then 2 * (h a - 1) else 0)
    (s : ∀ a, weight v a a = 2) (b a : I) :
    ∑ y, channel N v (B) y b * channel N v (X) y a =
      (weight v a b • (X a * B b) + ∑ r, ∑ k, ∑ l, (N r k a * N r l b) • (X k * B l)) +
        if b = a then (2 * h a) • (1 : A) else 0 := by
  rw [Fintype.sum_sum_type, diagonal N v X B sw]
  simp only [upper N v X B sw, sum_add_distrib, ← sum_smul, g]
  by_cases e : b = a
  · subst b
    simp only [if_true, s]
    rw [show 2 * h a = 2 * (h a - 1) + 2 by ring, add_smul]
    abel
  · simp [e, Ne.symm e, add_comm]

end
end Kostka.Normal

/- Channels -/
namespace Kostka.Normal
open OMA.S_mo_496091 Root Finset Module Kostka.Metric
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I]
abbrev Diag (n : ℕ) := Bool × Fin n
def coord (j : Diag n) (a : Copies n) : ℚ :=
  (if (a.1, lo a) = j then 1 else 0) - (if (a.1, hi a) = j then 1 else 0)

lemma length_sq (a : Copies n) : weight coord a a = 2 := by
  have h := (ord a).ne
  simp [weight,coord, sub_mul, ite_mul, sum_sub_distrib,h,Ne.symm h]
  norm_num

abbrev Var (n : ℕ) := (Fin n × Fin n) ⊕ Copies n
abbrev Poly (n : ℕ) := Fischer.P (Var n)

def var (a : Copies n) : Poly n := MvPolynomial.X (.inr a)
def extZ (n : ℕ) (b : Bool) (k l : ℕ) : Poly n :=
  if h : k < l ∧ l < n then var (b, ⟨(⟨k,by omega⟩,⟨l,h.2⟩),h.1⟩) else 0
def point (n : ℕ) : Poly n →+* ℚ :=
  MvPolynomial.eval fun x : Var n ↦ match x with
    | .inl _ => 0
    | .inr a => if (hi a).val = (lo a).val + 1 then 1 else 0

lemma spec (b : Bool) (k l : ℕ) :
    point n (extZ n b k l) = if l = k+1 ∧ l < n then 1 else 0 := by
  by_cases h : k < l ∧ l < n
  · simp [point,extZ,h,var,hi,lo]
  · simp [extZ,h,show ¬(l = k+1 ∧ l < n) by omega]

lemma joinL (r a : Copies n) :
    (∑ k, if joins k r a then var k else 0) =
    if r.1 = a.1 ∧ hi r = hi a then extZ n a.1 (lo a) (lo r) else 0 := by
  by_cases h : (lo a).val < (lo r).val
  · let u : Copies n := (a.1, ⟨(lo a,lo r),h⟩)
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp [joins,u,lo,hi,extZ,show (lo a).val < (lo r).val from h, (lo r).isLt]
    intro k _ ne
    exact if_neg fun j ↦ ne (unique j.1 j.2.2.1 j.2.2.2.1)
  · rw [sum_eq_zero]
    · simp [extZ,h]
    intro k _
    apply if_neg
    intro j
    exact h (show lo a < lo r by rw [← j.2.2.1, ← j.2.2.2.1]; exact ord k)

lemma joinR (r a : Copies n) :
    (∑ k, if joins r k a then var k else 0) =
    if r.1 = a.1 ∧ lo r = lo a then extZ n a.1 (hi r) (hi a) else 0 := by
  by_cases h : (hi r).val < (hi a).val
  · let u : Copies n := (a.1, ⟨(hi r,hi a),h⟩)
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp [joins,u,lo,hi,extZ,show (hi r).val < (hi a).val from h, (hi a).isLt]
    intro k _ ne
    exact if_neg fun j ↦ ne (unique j.2.1 j.2.2.2.1.symm j.2.2.2.2)
  · rw [sum_eq_zero]
    · simp [extZ,h]
    intro k _
    apply if_neg
    intro j
    exact h (show hi r < hi a by rw [j.2.2.2.1, ← j.2.2.2.2]; exact ord k)

lemma channel_upper (r a : Copies n) :
    channel N coord var (.inl r) a =
    (if r.1 = a.1 ∧ hi r = hi a then extZ n a.1 (lo a) (lo r) else 0) -
    (if r.1 = a.1 ∧ lo r = lo a then extZ n a.1 (hi r) (hi a) else 0) := by
  simp only [channel,N,sub_smul,ite_smul,one_smul,zero_smul,sum_sub_distrib,joinL,joinR,neg_sub]



lemma ext_var (a : Copies n) : extZ n a.1 (lo a) (hi a) = var a := by
  have h : (lo a).val < (hi a).val := ord a
  rw [extZ, dif_pos ⟨h,(hi a).isLt⟩]

def unit (b : Bool) (j k : Fin n) : Copies n ⊕ Diag n :=
  if h : j < k then .inl (b,⟨(j,k),h⟩) else .inr (b,j)

lemma unit_eq (b : Bool) (j k : Fin n) (h : j ≤ k) (a : Copies n) :
    channel N coord var (unit b j k) a =
    (if b = a.1 ∧ k = hi a then extZ n a.1 (lo a) j else 0) -
    (if b = a.1 ∧ j = lo a then extZ n a.1 k (hi a) else 0) := by
  rcases h.eq_or_lt with rfl|h
  · simp only [unit, lt_self_iff_false, ↓reduceDIte, channel, coord, Prod.mk.injEq,
      sub_smul, ite_smul, one_smul, zero_smul, neg_sub]
    congr 1
    · by_cases e : j = hi a
      · simp [e,ext_var,eq_comm]
      · simp [e,Ne.symm e]
    · by_cases e : j = lo a
      · simp [e,ext_var,eq_comm]
      · simp [e,Ne.symm e]
  · rw [unit,dif_pos h,channel_upper]

def selected (b : Bool) (p : PositiveRoot n) : Copies n ⊕ Diag n :=
  unit b p.val.1 ⟨p.val.2.val-1,by omega⟩

lemma selected_eq (b : Bool) (p : PositiveRoot n) (d : Bool) (q : PositiveRoot n) :
    channel N coord var (selected b p) (d,q) =
    if b = d then RootMinor.minor (extZ n b) p q else 0 := by
  have h := p.property
  have hk : (⟨p.val.2.val-1, by omega⟩ : Fin n) = q.val.2 ↔
      p.val.2.val = q.val.2.val + 1 := by rw [Fin.ext_iff]; simp; omega
  rw [selected, unit_eq _ _ _ (by simp [Fin.le_def]; omega)]
  by_cases e : b = d <;> simp [e,lo,hi,RootMinor.minor,hk,eq_comm (a := q.val.1)]

def embedding (e : I ≃ Copies n) : I ↪ Var n :=
  ⟨fun a ↦ .inr (e a), fun _ _ eq ↦ e.injective (Sum.inr.inj eq)⟩
def reindex (e : I ≃ Copies n) : Copies n ⊕ Diag n ≃ I ⊕ Diag n :=
  Equiv.sumCongr e.symm (Equiv.refl _)

omit [LinearOrder I] in
lemma transport (e : I ≃ Copies n) (y : Copies n ⊕ Diag n) (a : Copies n)
    (x : V I (Var n)) (s : Finset I) :
    channel (coeff e) (fun j r ↦ coord j (e r)) (C (embedding e)) (reindex e y)
      (e.symm a) x s = channel N coord var y a * x s := by
  cases y with
  | inl r =>
    simp only [reindex, Equiv.sumCongr_apply, Sum.map_inl, channel, LinearMap.neg_apply,
      Pi.neg_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      coeff, Equiv.apply_symm_apply, C, create_apply, neg_mul, sum_mul, smul_mul_assoc]
    rw [← Equiv.sum_comp e (fun k ↦ N r k a • (var k * x s))]
    rfl
  | inr j =>
    simp only [reindex, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, channel,
      LinearMap.neg_apply, Pi.neg_apply, LinearMap.smul_apply, Pi.smul_apply,
      Equiv.apply_symm_apply, C, create_apply, neg_mul, smul_mul_assoc,
      show embedding e (e.symm a) = Sum.inr a from congrArg Sum.inr (e.apply_symm_apply a), var]

end
end Kostka.Normal

/- Bosons -/
namespace Kostka.Normal
open Module Finset Completion Ext Kostka.Metric
noncomputable section
variable {I σ : Type} [Fintype I] [LinearOrder I] [Fintype σ] [DecidableEq σ]

def rho (M : σ → σ → ℚ) : End ℚ (V I σ) := act create destroy M

omit [LinearOrder I] in
lemma rho_pair (t : I → ℚ) (M : σ → σ → ℚ) (x y : V I σ) :
    form t x (rho (fun a b ↦ M b a) y) = form t (rho M x) y := by
  unfold rho act
  rw [sum_comm]
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, End.mul_apply,
    smul_eq_mul]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [Metric.symm t x, boson, Metric.symm, boson]

omit [LinearOrder I] [Fintype I] [DecidableEq σ] in
lemma rho_at (M : σ → σ → ℚ) (x : V I σ) (s : Finset I) :
    rho M x s = ∑ a, ∑ b, M a b • (MvPolynomial.X a * MvPolynomial.pderiv b (x s)) := by
  simp [rho,act,LinearMap.sum_apply,Finset.sum_apply,create_apply,destroy_apply]

omit [LinearOrder I] [Fintype I] [DecidableEq σ] in
lemma rho_q (M : σ → σ → ℚ) : quiet (rho (I := I) M) := by
  intro x hx
  simp [rho_at,hx]

omit [Fintype I] [DecidableEq σ] in
lemma rho_i (M : σ → σ → ℚ) (a : I) : rho M * i a = i a * rho M := by
  apply LinearMap.ext
  intro x
  funext s
  by_cases h : a ∈ s <;> simp [rho_at,i_apply,h,Finset.smul_sum,smul_comm (sign a s)]

omit [Fintype I] [DecidableEq σ] in
lemma rho_c (M : σ → σ → ℚ) (a : I) : rho M * c a = c a * rho M := by
  apply LinearMap.ext
  intro x
  funext s
  by_cases h : a ∈ s <;> simp [rho_at,c_apply,h,Finset.smul_sum,smul_comm (sign a s)]

def total (B : σ → σ → ℚ) (w : I → ℚ) : End ℚ (V I σ) :=
  rho B - act (c (V := Fischer.P σ) (I := I)) i (fun k l ↦ if k = l then w k else 0)

omit [DecidableEq σ] in
lemma total_i (B : σ → σ → ℚ) (w : I → ℚ) (a : I) :
    total B w * i a - i a * total B w = w a • i a := by
  unfold total
  rw [sub_del (c (V := Fischer.P σ) (I := I)) i car deletes _ _ _ (rho_i B a)]
  simp

omit [Fintype σ] [DecidableEq σ] in
lemma extra_i (z : I ↪ σ) (N : I → I → I → ℚ) (w : I → I → ℚ) (a b r : I) :
    extra N w (C z) (P z) a b * i r - i r * extra N w (C z) (P z) a b = 0 := by
  apply sub_eq_zero.mpr
  apply LinearMap.ext
  intro x
  funext s
  by_cases h : r ∈ s <;>
    simp [extra, C, P, LinearMap.sum_apply, Finset.sum_apply, create_apply, destroy_apply,
      i_apply,h,Finset.smul_sum,smul_add,smul_comm (sign r s)]

end
end Kostka.Normal

/- Model -/
namespace Kostka.Normal
open OMA.S_mo_496091 Root Completion Kostka.Metric Module Finset Ext
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

def M (a : Copies n) : Var n → Var n → ℚ
  | .inl (i,j), .inl (k,l) =>
    if a.1 then (if j = lo a ∧ l = hi a ∧ i = k then 1 else 0)
    else (if i = lo a ∧ k = hi a ∧ j = l then 1 else 0)
  | .inr b, .inr d => -N a b d
  | _, _ => 0

def eigen (a : Copies n) : Var n → ℚ
  | .inl (i,j) => coord (a.1, if a.1 then j else i) a
  | .inr b => -weight coord a b

def B (a : Copies n) (x y : Var n) : ℚ := if x = y then eigen a x else 0

def v (j : Diag n) (a : I) := coord j (e a)
def T (a : I) : End ℚ (V I (Var n)) := rho (M (e a))
def F (a : I) : End ℚ (V I (Var n)) := rho (fun x y ↦ M (e a) y x)
def H (a : I) : End ℚ (V I (Var n)) := total (B (e a)) (weight (v e) a)
def D (b a : I) := extra (coeff e) (weight (v e)) (C (embedding e)) (P (embedding e)) a b
def A := up (c (I := I) (V := Poly n)) i (coeff e) (T e)
def U := down (c (I := I) (V := Poly n)) i (coeff e) (F e)

/-- The two even commutators, now with completely specified entries. -/
structure Brackets : Prop where
  upper : ∀ a b, A e b * A e a - A e a * A e b = -∑ l, coeff e a b l • A e l
  cross : ∀ a b, A e b * U e a - U e a * A e b =
    (if a = b then H e a else 0) + (∑ r, coeff e r b a • U e r) +
    D e b a + extra (coeff e) (weight (v e)) (c (I := I) (V := Poly n)) i a b - ∑ l, coeff e a l b • A e l

set_option maxHeartbeats 800000 in
def data (h : Brackets e) : EvenData e (I ⊕ Diag n) (Var n) where
  w := weight (v e)
  T := T e
  F := F e
  H := H e
  D := D e
  Z := channel (coeff e) (v e) (C (embedding e))
  P := channel (coeff e) (v e) (P (embedding e))
  tf a := rho_pair _ (M (e a))
  zp := zp (embedding e) (coeff e) (v e) _
  norm := normal (coeff e) (v e) _ _ (swap (embedding e)) _ (gram_eq e)
    (fun a ↦ length_sq (e a))
  ti a := rho_i (M (e a))
  fi a := rho_i (fun x y ↦ M (e a) y x)
  fc a := rho_c (fun x y ↦ M (e a) y x)
  tq a := rho_q (M (e a))
  fq a := rho_q (fun x y ↦ M (e a) y x)
  hiEq a := total_i (B (e a)) (weight (v e) a)
  self a := length_sq (e a)
  di k a := extra_i _ _ _ a k
  upper := h.upper
  cross := h.cross

def rows (h : Brackets e) : RootRows n (data e h).ops where
  label := e.symm
  z := extZ n
  point := point n
  value := spec
  selected b p := reindex e (selected b p)
  entries b p d q x s := by
    change channel (coeff e) (fun j r ↦ coord j (e r)) (C (embedding e))
      (reindex e (selected b p)) (e.symm (d,q)) x s = _
    rw [transport,selected_eq,ite_mul,zero_mul]
  deletion _ := rfl

theorem scalar_vanishing (h : Brackets e) (x : V I (Var n))
    (dom : (data e h).ops.Dominant x)
    (hz : (data e h).ops.Q ((data e h).ops.Q x) = 0) :
    ∀ s : Finset I, s.Nonempty → x s = 0 :=
  (rows e h).vanishing _ dom hz

end
end Kostka.Normal

/- Scalar -/
namespace Kostka.Normal
open OMA.S_mo_496091 Root Completion Kostka.Metric Module Finset Ext
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

def empty (I : Type) [DecidableEq I] {σ : Type} : Fischer.P σ →ₗ[ℚ] V I σ where
  toFun x s := if s = ∅ then x else 0
  map_add' x y := by funext s; by_cases h : s = ∅ <;> simp [h]
  map_smul' a x := by funext s; by_cases h : s = ∅ <;> simp [h]

omit [Fintype I] in
lemma empty_at {σ : Type} (x : Fischer.P σ) : empty I x ∅ = x := by simp [empty]

omit [Fintype I] in
lemma empty_of {σ : Type} (x : V I σ) (hx : ∀ s : Finset I, s.Nonempty → x s = 0) :
    empty I (x ∅) = x := by
  funext s
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact empty_at _
  · simp [empty,hs.ne_empty,hx s hs]

omit [Fintype I] in
lemma i_empty {σ : Type} (a : I) (x : Fischer.P σ) : i a (empty I x) = 0 := by
  funext s
  simp [i_apply,empty]

omit [Fintype I] in
lemma at_empty (a : I) (x : Poly n) :
    T e a (empty I x) = empty I (T e a (empty I x) ∅) := by
  symm
  apply empty_of
  intro s hs
  simp [T,rho_at,empty,hs.ne_empty]

lemma Q_empty (h : Brackets e) (x : Poly n) :
    (data e h).ops.Q (empty I x) = ∑ a, c a (T e a (empty I x)) := by
  change (delta (c (I := I) (V := Poly n)) i (coeff e) (t ∘ e) (T e) + adj (t ∘ e) (U e) i) (empty I x) = _
  simp [delta,adj,dual,LinearMap.sum_apply,i_empty]

lemma closed_iff (h : Brackets e) (x : Poly n) :
    (data e h).ops.Q (empty I x) = 0 ↔ ∀ a, T e a (empty I x) ∅ = 0 := by
  rw [Q_empty]
  constructor
  · intro he a
    have k := congrFun he {a}
    simpa [Finset.sum_apply,c_apply,sign] using k
  intro hx
  exact sum_eq_zero fun a _ ↦ by rw [at_empty e a,hx,map_zero,map_zero]

end
end Kostka.Normal

/- Restrict -/
namespace Kostka.Normal
open OMA.S_mo_496091 Root Module Finset MvPolynomial
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

def incl : Kernel.Var n → Var n
  | .inl u => .inl u
  | .inr p => .inr (true,p)
def copy : Copies n → PositiveRoot n ⊕ PositiveRoot n
  | (false,p) => .inl p
  | (true,p) => .inr p

lemma incl_inj : Function.Injective (incl (n := n)) := by
  rintro (u|p) (v|q) <;> simp [incl]

lemma copy_onto : Function.Surjective (copy (n := n)) := by
  rintro (p|p)
  · exact ⟨(false,p),rfl⟩
  · exact ⟨(true,p),rfl⟩

def embed : Kernel.Poly n →ₐ[ℚ] Poly n := rename incl

lemma embed_z (i j : Fin n) : embed (Kernel.z i j) = extZ n true i j := by
  by_cases h : i < j
  · have lt : i.val < j.val := h
    simp [embed, Kernel.z,h,extZ,lt,j.isLt,var,incl]
  · have ne : ¬i.val < j.val := h
    simp [Kernel.z,h,extZ,ne]

lemma generators (a : Copies n) (u : Kernel.Var n) :
    (∑ j, M a j (incl u) • (X j : Poly n)) = embed (Kernel.action (copy a) u) := by
  cases u with
  | inl p =>
    rcases p with ⟨k,l⟩
    rcases a with ⟨_|_,r⟩ <;>
      simp [incl, M, lo, hi, Kernel.action, copy, embed, Fintype.sum_prod_type, ite_smul,
        ite_and, apply_ite] <;> split <;> grind
  | inr p =>
    rw [Fintype.sum_sum_type]
    simp only [incl,M,zero_smul,sum_const_zero,zero_add,neg_smul,sum_neg_distrib]
    change channel N coord var (.inl a) (true,p) = _
    rw [channel_upper]
    rcases a with ⟨_|_,r⟩
    · simp [copy, Kernel.action]
    · simp only [copy, Kernel.action, hi, lo, true_and, map_sub]
      split_ifs <;> simp_all only [embed_z,map_zero] <;> grind

variable {σ : Type} [Fintype σ]
def lin (L : σ → σ → ℚ) : Derivation ℚ (Fischer.P σ) (Fischer.P σ) :=
  ∑ a, ∑ b, L a b • ((X a : Fischer.P σ) • pderiv b)

lemma lin_at (L : σ → σ → ℚ) (x : Fischer.P σ) :
    lin L x = ∑ a, ∑ b, L a b • (X a * pderiv b x) := by
  let ev : Derivation ℚ (Fischer.P σ) (Fischer.P σ) →+ Fischer.P σ :=
    ⟨⟨fun d ↦ d x, rfl⟩, fun _ _ ↦ rfl⟩
  change ev (lin L) = _
  simp only [lin,map_sum]
  rfl

lemma lin_gen (L : σ → σ → ℚ) (j : σ) :
    lin L (X j) = ∑ a, L a j • X a := by
  classical
  simp [lin_at,Pi.single_apply,mul_ite,smul_ite]

lemma intertwine (a : Copies n) (x : Kernel.Poly n) :
    lin (M a) (embed x) = embed (Kernel.raiseOp (copy a) x) := by
  have g (u : Kernel.Var n) : lin (M a) (embed (X u)) =
      embed (Kernel.raiseOp (copy a) (X u)) := by
    rw [show embed (X u) = X (incl u) by simp [embed],lin_gen,Kernel.raiseOp,
      mkDerivation_X,generators]
  induction x using MvPolynomial.induction_on with
  | C k => simp [embed,derivation_C]
  | add x y hx hy => simp [hx,hy]
  | mul_X x j hx => rw [map_mul,Derivation.leibniz,Derivation.leibniz,hx,g]; simp

theorem kernel_iff (h : Brackets e) (x : Kernel.Poly n) :
    (data e h).ops.Q (empty I (embed x)) = 0 ↔ ∀ a, Kernel.raiseOp a x = 0 := by
  rw [closed_iff]
  have hx (a : I) : T e a (empty I (embed x)) ∅ = embed (Kernel.raiseOp (copy (e a)) x) := by
    rw [← intertwine,lin_at,T,rho_at,empty_at]
  have inj : Function.Injective (embed (n := n)) := rename_injective _ incl_inj
  have hz (y : Kernel.Poly n) : embed y = 0 ↔ y = 0 := map_eq_zero_iff _ inj
  simp only [hx, hz]
  exact ((copy_onto.comp e.surjective).forall (p := fun b ↦ Kernel.raiseOp b x = 0)).symm

end
end Kostka.Normal

/- Encoding -/
namespace Kostka.Normal
open OMA.S_mo_496091 Module Finset MvPolynomial Kostka.Metric
noncomputable section
variable {n m : ℕ} {I : Type} [Fintype I] (e : I ≃ Copies n)

def letters (b : Index n m) : Finset I := univ.filter fun j ↦
  if (e j).1 then (e j).2 ∈ b.2.1 else (e j).2 ∈ b.1

def powers (b : Index n m) : Var n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun x ↦ match x with
    | .inl p => b.2.2.1 p
    | .inr (false,_) => 0
    | .inr (true,p) => (b.2.2.2 p).val

lemma decoder {b d : Index n m} (hs : letters e b = letters e d) (ht : powers b = powers d) :
    b = d := by
  have h (c : Bool) (p : PositiveRoot n) := Finset.ext_iff.mp hs (e.symm (c,p))
  have k (x : Var n) := Finsupp.ext_iff.mp ht x
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · ext p
    simpa [letters] using h false p
  · ext p
    simpa [letters] using h true p
  · ext p
    simpa [powers] using k (.inl p)
  · funext p
    apply Fin.ext
    simpa [powers] using k (.inr (true,p))

lemma odd_letters {b : Index n m} (h : parity b = 1) : letters e b ≠ ∅ := by
  intro he
  have u (c : Bool) (p : PositiveRoot n) : e.symm (c,p) ∉ letters e b := by simp [he]
  have x : b.1 = ∅ := eq_empty_iff_forall_notMem.mpr fun p ↦ by simpa [letters] using u false p
  have y : b.2.1 = ∅ := eq_empty_iff_forall_notMem.mpr fun p ↦ by simpa [letters] using u true p
  simp [parity,x,y] at h

variable [DecidableEq I]
def atom (b : Index n m) : V I (Var n) :=
  fun s ↦ if letters e b = s then monomial (powers b) 1 else 0

variable {L E : W n} {p : ℕ}
def encode (L E : W n) (m p : ℕ) : BlockVec L E m p →ₗ[ℚ] V I (Var n) where
  toFun x := ∑ b : ↥(block L E m p), x b • atom e b.val
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' k x := by simp [Finset.smul_sum,smul_smul]

lemma enc_apply (x : BlockVec L E m p) :
    encode e L E m p x = ∑ b : ↥(block L E m p), x b • atom e b.val := rfl

lemma read_enc (x : BlockVec L E m p) (b : ↥(block L E m p)) :
    coeff (powers b.val) (encode e L E m p x (letters e b.val)) = x b := by
  rw [enc_apply,Finset.sum_apply,coeff_sum,sum_eq_single_of_mem b (mem_univ _)]
  · simp [atom,coeff_smul]
  intro d _ ne
  simp only [Pi.smul_apply,coeff_smul,atom]
  split
  · rename_i he
    have h : powers d.val ≠ powers b.val := fun ht ↦ ne (Subtype.ext (decoder e he ht))
    simp [coeff_monomial,h]
  · simp

lemma faithful : Function.Injective (encode e L E m p) := by
  intro x y he
  funext b
  rw [← read_enc e x b,← read_enc e y b,he]

lemma no_empty (x : BlockVec L E m 1) : encode e L E m 1 x ∅ = 0 := by
  rw [enc_apply,Finset.sum_apply]
  apply sum_eq_zero
  intro b _
  simp [atom, odd_letters e (mem_filter.mp b.property).2.2]

end
end Kostka.Normal

/- Grades -/
namespace Kostka.Normal
open OMA.S_mo_496091 Finset MvPolynomial
noncomputable section
variable {n m : ℕ} {I : Type} [Fintype I] (e : I ≃ Copies n)
    {L E : W n}

abbrev Small (n : ℕ) := Kernel.Var n →₀ ℕ
abbrev MatP (n : ℕ) := (Fin n × Fin n) →₀ ℕ
abbrev ZP (n m : ℕ) := PositiveRoot n → Fin (m+1)

def join (a : MatP n) (z : ZP n m) : Small n :=
  Finsupp.equivFunOnFinite.symm (Sum.elim a (fun p ↦ (z p).val))

set_option maxHeartbeats 800000 in
lemma join_grade (a : MatP n) (z : ZP n m) :
    Kernel.grade (join a z) =
    ((matrixWt a + zWt z).1, (matrixWt a + zWt z).2, ∑ p, ((z p).val : ℤ)) := by
  ext j <;>
    simp [Kernel.grade,join,Kernel.wt, Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,
      matrixWt,zWt,flow,row,col,unitW,nsmul_eq_mul]

lemma box_count (h : ∀ i, 0 ≤ L i) : (boxes L : ℤ) = ∑ i, L i := by
  simp [boxes,h]

lemma total_mat (a : MatP n) :
    ∑ i, (matrixWt a).1 i = ∑ p, (a p : ℤ) := by
  simp only [matrixWt, Prod.fst_sum,Finset.sum_apply,row,col,nsmul_eq_mul]
  rw [sum_comm]
  simp [unitW]

lemma small_fits (a : MatP n) (z : ZP n m) (he : matrixWt a + zWt z = (L,E))
    (hz : ∑ p, (z p).val = m) : Kernel.fits (L,E,(m : ℤ)) (join a z) := by
  have hs : ∑ i, L i = ∑ p, (a p : ℤ) := by
    have k := congrArg Prod.fst he
    simp [zWt] at k
    rw [← k,total_mat]
  constructor
  · rw [join_grade, he, ← Nat.cast_sum, hz]
  rintro (v|v) <;> rw [hs]
  · exact le_add_of_le_of_nonneg (single_le_sum (f := fun p ↦ (a p : ℤ))
      (fun _ _ ↦ by positivity) (mem_univ v)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (by change ((z v).val : ℤ) ≤ (m : ℤ); exact_mod_cast Nat.le_of_lt_succ (z v).isLt)

lemma unpack (s : Small n) (h : Kernel.fits (L,E,(m : ℤ)) s) (hl : ∀ i, 0 ≤ L i) :
    ∃ (a : MatP n) (z : ZP n m), join a z = s ∧
      ∑ p, a p = boxes L ∧ ∑ p, (z p).val = m ∧ matrixWt a + zWt z = (L,E) := by
  have hsum : ∑ p : PositiveRoot n, s (.inr p) = m := by
    have d := congrArg (fun u ↦ u.2.2) h.1
    simp [Kernel.grade,Kernel.wt,Prod.snd_sum] at d
    exact_mod_cast d
  let a : MatP n := Finsupp.equivFunOnFinite.symm fun i ↦ s (.inl i)
  let z : ZP n m := fun p ↦ ⟨s (.inr p), Nat.lt_succ_of_le (hsum ▸
    single_le_sum (f := fun q ↦ s (.inr q)) (fun _ _ ↦ Nat.zero_le _) (mem_univ p))⟩
  have hj : join a z = s := by ext (x|x) <;> rfl
  have g := h.1
  rw [← hj,join_grade] at g
  have he : matrixWt a + zWt z = (L,E) :=
    congrArg (fun x : Kernel.Grade n ↦ (x.1,x.2.1)) g
  refine ⟨a,z,hj,?_,hsum,he⟩
  have k := congrArg Prod.fst he
  simp [zWt] at k
  have ht := total_mat a
  rw [k,← box_count hl] at ht
  exact_mod_cast ht.symm

end
end Kostka.Normal

/- Bridge -/
namespace Kostka.Normal
open OMA.S_mo_496091 Module LinearMap Kostka.Metric
noncomputable section

section
variable {A B C : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] (f : A →ₗ[ℚ] C) (g : B →ₗ[ℚ] C)
  (i : Function.Injective g) (h : ∀ x, f x ∈ range g)

def restrictTo (i : Function.Injective g) (h : ∀ x, f x ∈ range g) : A →ₗ[ℚ] B :=
  (LinearEquiv.ofInjective g i).symm.toLinearMap.comp (f.codRestrict (range g) h)

lemma restrictTo_spec (x : A) : g (restrictTo f g i h x) = f x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective g i).apply_symm_apply
    (⟨f x,h x⟩ : range g))
end

variable {n m : ℕ} {I : Type} [Fintype I] [LinearOrder I] {e : I ≃ Copies n}
    {L E : W n}

def scalarMap (I : Type) [DecidableEq I] (L E : W n) (m : ℕ) :
    Kernel.space (L,E,(m : ℤ)) →ₗ[ℚ] V I (Var n) :=
  (empty I).comp (embed.toLinearMap.comp (Kernel.space (L,E,(m : ℤ))).subtype)

omit [Fintype I] in
lemma scalar_inj : Function.Injective (scalarMap I L E m) := by
  intro x y h
  have eq : empty I (embed x.val) = empty I (embed y.val) := h
  have eq' := congrFun eq ∅
  rw [empty_at, empty_at] at eq'
  exact Subtype.ext ((show Function.Injective (embed (n := n)) from
    MvPolynomial.rename_injective _ incl_inj) eq')

/-- Compatibility properties of the finite monomial blocks. -/
structure Blocks (h : Brackets e) (L E : W n) (m : ℕ) : Prop where
  dom : ∀ p x, (data e h).ops.Dominant (encode e L E m p x)
  stable : ∀ p x, (data e h).ops.Q (encode e L E m p x) ∈ range (encode e L E m (1-p))
  scalarGrade : ∀ x : V I (Var n), (∀ s : Finset I, s.Nonempty → x s = 0) →
    (x ∈ range (encode e L E m 0) ↔ ∃ y : Kernel.Poly n,
      (∀ u ∈ y.support, Kernel.fits (L,E,(m : ℤ)) u) ∧ empty I (embed y) = x)

variable {h : Brackets e} (b : Blocks h L E m)
include b in
lemma scalar_range (x : Kernel.space (L,E,(m : ℤ))) :
    scalarMap I L E m x ∈ range (encode e L E m 0) := by
  change empty I (embed x.val) ∈ _
  apply (b.scalarGrade _ (by intro s hs; simp [empty,hs.ne_empty])).mpr
  exact ⟨x.val, ((Kernel.mem_space _ _).mp x.property).1,rfl⟩

def coordinates (b : Blocks h L E m) : Coordinates (data e h).ops L E m where
  even := encode e L E m 0
  odd := encode e L E m 1
  faithful := faithful e
  noEmpty := no_empty e
  domEven := b.dom 0
  domOdd := b.dom 1
  f := restrictTo ((data e h).ops.Q.comp (encode e L E m 0)) (encode e L E m 1)
    (faithful e) (b.stable 0)
  g := restrictTo ((data e h).ops.Q.comp (encode e L E m 1)) (encode e L E m 0)
    (faithful e) (b.stable 1)
  forward x := (restrictTo_spec ((data e h).ops.Q.comp (encode e L E m 0))
    (encode e L E m 1) (faithful e) (b.stable 0) x).symm
  backward x := (restrictTo_spec ((data e h).ops.Q.comp (encode e L E m 1))
    (encode e L E m 0) (faithful e) (b.stable 1) x).symm
  inc := restrictTo (scalarMap I L E m) (encode e L E m 0) (faithful e) (scalar_range b)
  inj := by
    intro u v he
    apply scalar_inj (I := I)
    rw [← restrictTo_spec _ _ (faithful e) (scalar_range b) u,
      ← restrictTo_spec _ _ (faithful e) (scalar_range b) v, he]
  closed x := by
    rw [restrictTo_spec]
    exact (kernel_iff e h x.val).mpr ((Kernel.mem_space _ _).mp x.property).2
  scalar x hx hz := by
    obtain ⟨u, hu, eq⟩ := (b.scalarGrade _ hx).mp (mem_range_self _ x)
    rw [← eq, kernel_iff] at hz
    let y : Kernel.space (L,E,(m : ℤ)) := ⟨u,(Kernel.mem_space _ _).mpr ⟨hu,hz⟩⟩
    refine ⟨y, faithful e ?_⟩
    rw [restrictTo_spec]
    exact eq

abbrev Labels (n : ℕ) := Fin (Fintype.card (Copies n))
def labels (n : ℕ) : Labels n ≃ Copies n := (Fintype.equivFin _).symm

theorem remaining
    (br : ∀ n, 0 < n → Brackets (labels n))
    (blk : ∀ n, ∀ hn : 0 < n, ∀ L E : W n, Antitone L → Antitone E →
      (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ E i) → ∀ m, Blocks (br n hn) L E m) :
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d := by
  apply registered_of_splittings
  intro n hn L E hl he pl pe m
  exact ⟨(coordinates (blk n hn L E hl he pl pe m)).splitBlock (rows _ (br n hn))⟩

end
end Kostka.Normal

/- ScalarGrade -/
namespace Kostka.Normal
open OMA.S_mo_496091 Finset MvPolynomial Kostka.Metric LinearMap
noncomputable section
variable {n m : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)
    {L E : W n}

lemma power_join (b : Index n m) :
    Finsupp.mapDomain incl (join b.2.2.1 b.2.2.2) = powers b := by
  ext (p|⟨c,q⟩)
  · exact Finsupp.mapDomain_apply incl_inj _ (.inl p)
  cases c
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨(p|p),h⟩ <;> simp [incl] at h
  · exact Finsupp.mapDomain_apply incl_inj _ (.inr q)

lemma atom_scalar (b : Index n m) (hb : letters e b = ∅) :
    atom e b = empty I (embed (monomial (join b.2.2.1 b.2.2.2) 1)) := by
  funext s
  simp [atom,hb,empty,embed,rename_monomial,power_join,eq_comm]

lemma scalar_block (s : Small n) (h : Kernel.fits (L,E,(m : ℤ)) s) (hl : ∀ i, 0 ≤ L i) :
    empty I (embed (monomial s 1)) ∈ range (encode e L E m 0) := by
  classical
  obtain ⟨a,z,rfl,ha,hz,hw⟩ := unpack s h hl
  let b : Index n m := (∅,∅,a,z)
  have hmem : b ∈ block L E m 0 := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨?_, mem_filter.mpr ⟨mem_univ _,hz⟩⟩⟩⟩,?_⟩
    · exact mem_finsuppAntidiag.mpr ⟨ha, subset_univ _⟩
    · simp [b,Kostka.weight,hw,parity]
  have he : letters e b = ∅ := by simp [letters,b]
  let u : ↥(block L E m 0) := ⟨b,hmem⟩
  refine ⟨fun v ↦ if u = v then 1 else 0,?_⟩
  rw [enc_apply]
  simp only [ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,if_true]
  exact atom_scalar e b he

def smallSpace (L E : W n) (m : ℕ) : Submodule ℚ (Kernel.Poly n) :=
  restrictSupport ℚ {s | Kernel.fits (L,E,(m : ℤ)) s}

def constantPart (L E : W n) (m : ℕ) : Submodule ℚ (Poly n) :=
  (smallSpace L E m).map embed.toLinearMap

lemma atom_grade (b : ↥(block L E m 0)) : atom e b.val ∅ ∈ constantPart L E m := by
  by_cases hb : letters e b.val = ∅
  · rw [atom_scalar e b.val hb,empty_at]
    have u (c : Bool) (p : PositiveRoot n) : e.symm (c,p) ∉ letters e b.val := by simp [hb]
    have x : b.val.1 = ∅ := eq_empty_iff_forall_notMem.mpr fun p ↦ by simpa [letters] using u false p
    have y : b.val.2.1 = ∅ := eq_empty_iff_forall_notMem.mpr fun p ↦ by simpa [letters] using u true p
    obtain ⟨hm,hw,_⟩ := mem_filter.mp b.property
    simp only [Kostka.weight,x,y,sum_empty,add_zero,zero_add] at hw
    have hz := (mem_filter.mp (mem_product.mp (mem_product.mp (mem_product.mp hm).2).2).2).2
    refine ⟨monomial (join b.val.2.2.1 b.val.2.2.2) 1,?_,rfl⟩
    rw [SetLike.mem_coe,smallSpace,mem_restrictSupport_iff]
    intro s hs
    have eq := mem_support_iff.mp hs
    rw [coeff_monomial] at eq
    split at eq
    · rename_i h
      subst s
      exact small_fits _ _ hw hz
    · contradiction
  · simp [atom,hb]

theorem scalar_grade (hl : ∀ i, 0 ≤ L i) (x : V I (Var n))
    (hx : ∀ s : Finset I, s.Nonempty → x s = 0) :
    x ∈ range (encode e L E m 0) ↔ ∃ y : Kernel.Poly n,
      (∀ u ∈ y.support, Kernel.fits (L,E,(m : ℤ)) u) ∧ empty I (embed y) = x := by
  constructor
  · intro he
    have hg : x ∅ ∈ constantPart L E m := by
      obtain ⟨v,rfl⟩ := he
      rw [enc_apply,Finset.sum_apply]
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (atom_grade e b)
    obtain ⟨y,hy,hy'⟩ := hg
    change embed y = x ∅ at hy'
    rw [SetLike.mem_coe,smallSpace, mem_restrictSupport_iff] at hy
    exact ⟨y, hy, by rw [hy',empty_of _ hx]⟩
  · rintro ⟨y,hy,rfl⟩
    rw [y.as_sum,map_sum,map_sum]
    apply Submodule.sum_mem
    intro s hs
    rw [show monomial s (coeff s y) = coeff s y • (monomial s 1 : Kernel.Poly n) by
      simp [smul_monomial],map_smul,map_smul]
    exact Submodule.smul_mem _ _ (scalar_block e s (hy s hs) hl)

end
end Kostka.Normal

/- Final -/
/-! # Reduction to monomial eigenvalues and block preservation. -/
namespace Kostka.Normal
open OMA.S_mo_496091 Root Module LinearMap Kostka.Metric Finset
noncomputable section
variable {n m : ℕ} {I : Type} [Fintype I] [LinearOrder I] {e : I ≃ Copies n}
    {L E : W n}

def value (L E : W n) (a : Copies n) : ℚ :=
  let f := if a.1 then E else L
  (f (lo a) : ℚ) - f (hi a)

lemma value_nn (hl : Antitone L) (he : Antitone E) (a : Copies n) : 0 ≤ value L E a := by
  have h : Antitone (if a.1 then E else L) := by split <;> assumption
  exact sub_nonneg.mpr (Int.cast_le.mpr (h (ord a).le))

structure AtomLaws (h : Brackets e) (L E : W n) (m : ℕ) : Prop where
  eigen : ∀ p (b : ↥(block L E m p)) a, H e a (atom e b.val) = value L E (e a) • atom e b.val
  step : ∀ p (b : ↥(block L E m p)),
    (data e h).ops.Q (atom e b.val) ∈ range (encode e L E m (1-p))

theorem blocks {h : Brackets e} (law : AtomLaws h L E m)
    (hl : Antitone L) (he : Antitone E) (pl : ∀ i, 0 ≤ L i) : Blocks h L E m where
  dom p x a := by
    refine ⟨value L E (e a),value_nn hl he _,?_⟩
    change H e a _ = _
    rw [enc_apply,map_sum,Finset.smul_sum]
    exact sum_congr rfl fun b _ ↦ by rw [map_smul,law.eigen,smul_comm]
  stable p x := by
    rw [enc_apply,map_sum]
    apply Submodule.sum_mem
    intro b _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (law.step p b)
  scalarGrade := scalar_grade e pl

theorem conditional
    (br : ∀ n, 0 < n → Brackets (labels n))
    (law : ∀ n, ∀ hn : 0 < n, ∀ L E : W n, Antitone L → Antitone E →
      (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ E i) → ∀ m, AtomLaws (br n hn) L E m) :
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d :=
  remaining br (fun n hn L E hl he pl pe m ↦ blocks (law n hn L E hl he pl pe m) hl he pl)

end
end Kostka.Normal

/- Evaluation -/
namespace Kostka.Normal
open OMA.S_mo_496091 Root Module Finset
noncomputable section
variable {n m : ℕ} {I : Type} [Fintype I] (e : I ≃ Copies n)

def ev (a : Copies n) : Pair n →+ ℚ where
  toFun x := value x.1 x.2 a
  map_zero' := by simp [value]
  map_add' x y := by
    simp only [value, Prod.fst_add, Prod.snd_add]
    split <;> simp <;> ring

lemma ev_row (a : Copies n) (j : Fin n) : ev a (row j) = coord (false,j) a := by
  rcases a with ⟨_|_,p⟩ <;> simp [ev,row,value,coord,unitW,eq_comm (a := j)]

lemma ev_col (a : Copies n) (j : Fin n) : ev a (col j) = coord (true,j) a := by
  rcases a with ⟨_|_,p⟩ <;> simp [ev,col,value,coord,unitW,eq_comm (a := j)]

lemma dot (a b : Copies n) :
    weight coord a b = coord (b.1, lo b) a - coord (b.1, hi b) a := by
  unfold weight
  conv_lhs =>
    enter [2,j,2]
    unfold coord
  simp only [mul_sub,mul_ite,mul_zero,mul_one,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]

lemma z_as_diff (u : ZP n m) :
    zWt u = ∑ p, (u p).val • diff col p := by
  ext j <;> simp [zWt,flow,diff,col,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,unitW,
    rootCoord,nsmul_eq_mul,mul_sub,sum_sub_distrib]

lemma mat_value (a : Copies n) (p : Fin n × Fin n) :
    ev a (row p.1 + col p.2) = eigen a (.inl p) := by
  rw [map_add,ev_row,ev_col]
  rcases a with ⟨_|_,q⟩ <;> simp [eigen,coord]

lemma poly_value (a : Copies n) (b : Index n m) :
    ev a (matrixWt b.2.2.1 + zWt b.2.2.2) =
    ∑ x, (powers b x : ℚ) * eigen a x := by
  rw [map_add, matrixWt,z_as_diff,map_sum,map_sum,Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro p _
    rw [map_nsmul,mat_value,nsmul_eq_mul]
    rfl
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,show ∀ p, powers b (.inr (false,p)) = 0 from fun _ ↦ rfl, Nat.cast_zero,zero_mul,sum_const_zero,add_zero]
    apply sum_congr rfl
    intro p _
    rw [map_nsmul,nsmul_eq_mul,diff,map_sub,ev_col,ev_col,eigen,dot,neg_sub]
    rfl

lemma wedge_value (a : Copies n) (b : Index n m) :
    ev a ((∑ r ∈ b.1, diff row r) + ∑ r ∈ b.2.1, diff col r) =
      -∑ j ∈ letters e b, weight (v e) (e.symm a) j := by
  rw [map_add,map_sum,map_sum,letters,sum_filter, ← Equiv.sum_comp e.symm]
  have h (j : Copies n) : weight (v e) (e.symm a) (e.symm j) =
      coord (j.1,lo j) a - coord (j.1,hi j) a := by
    change weight coord (e (e.symm a)) (e (e.symm j)) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,dot]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [h,diff,ev_row,ev_col,lo,hi]

end
end Kostka.Normal

/- Diagonal -/
namespace Kostka.Normal
open OMA.S_mo_496091 Root Module Finset MvPolynomial Completion Ext Kostka.Metric
noncomputable section
variable {n m : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

lemma theta_diag (w : I → ℚ) (x : V I (Var n)) (s : Finset I) :
    act (c (I := I) (V := Poly n)) i (fun k l ↦ if k = l then w k else 0) x s = (∑ j ∈ s, w j) • x s := by
  simp [act,ite_smul,LinearMap.sum_apply,Finset.sum_apply,ci,smul_ite,sum_smul]

omit [Fintype I] [LinearOrder I] in
lemma poly_diag (a : Copies n) (b : Index n m) :
    (∑ j, ∑ k, B a j k • (X j * pderiv k (monomial (powers b) (1 : ℚ)))) =
    ev a (matrixWt b.2.2.1 + zWt b.2.2.2) • monomial (powers b) (1 : ℚ) := by
  rw [poly_value, sum_smul]
  simp only [B,ite_smul,zero_smul,sum_ite_eq,mem_univ,if_true,X_mul_pderiv_monomial]
  apply sum_congr rfl
  intro x _
  rw [mul_comm,mul_smul,Nat.cast_smul_eq_nsmul]

lemma eigen_atom (a : I) (b : Index n m) :
    H e a (atom e b) = ev (e a) (Kostka.weight b) • atom e b := by
  funext s
  rw [H,total,LinearMap.sub_apply,Pi.sub_apply,theta_diag,rho_at,Pi.smul_apply]
  by_cases hs : letters e b = s
  · subst s
    have he := wedge_value e (e a) b
    rw [Equiv.symm_apply_apply] at he
    rw [Kostka.weight,add_assoc,map_add, he,add_comm,← sub_eq_add_neg,sub_smul]
    simp only [atom,if_true,poly_diag]
  · simp only [atom,if_neg hs,map_zero,mul_zero,smul_zero,sum_const_zero,sub_zero]

lemma block_eigen {L E : W n} (p : ℕ) (b : ↥(block L E m p)) (a : I) :
    H e a (atom e b.val) = value L E (e a) • atom e b.val := by
  rw [eigen_atom,(mem_filter.mp b.property).2.1]
  rfl

end
end Kostka.Normal

/- Lift -/
namespace Kostka.Lift
open Module Finset Completion Ext Kostka.Metric
noncomputable section

variable {I σ W : Type} [Fintype I] [Fintype σ] [LinearOrder I] [DecidableEq σ]
  [AddCommGroup W] [Module ℚ W]
  (f g : I → End ℚ W)

def liftM : Matrix I I ℚ →ₗ[ℚ] End ℚ W where
  toFun M := act f g M
  map_add' M N := by simp [act,add_smul,sum_add_distrib]
  map_smul' k M := by simp [act,Finset.smul_sum,smul_smul]

omit [LinearOrder I] in
theorem lift_bracket (L M : Matrix I I ℚ)
    (hf : ∀ b, act f g L * f b - f b * act f g L = ∑ k, L k b • f k)
    (hg : ∀ b, act f g L * g b - g b * act f g L = -∑ k, L b k • g k) :
    liftM f g L * liftM f g M - liftM f g M * liftM f g L = liftM f g (L*M-M*L) := by
  have key (x y : I) : act f g L * (f x * g y) - (f x * g y) * act f g L =
      (∑ k, L k x • f k) * g y - f x * (∑ k, L y k • g k) := by
    conv_rhs => rw [← hf, sub_eq_add_neg _ (f x * _), ← mul_neg, ← hg]
    simp only [sub_mul,mul_sub,mul_assoc]
    abel
  change act f g L * act f g M - act f g M * act f g L = act f g (L*M-M*L)
  conv_lhs => simp only [show act f g M = ∑ x, ∑ y, M x y • (f x * g y) from rfl,
    mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,← sum_sub_distrib,← smul_sub,key]
  simp only [act, Matrix.sub_apply, Matrix.mul_apply, sub_smul,sum_sub_distrib,
    Finset.smul_sum, Finset.sum_smul, smul_sub,smul_smul]
  congr 1
  · conv_lhs =>
      enter [2,x]
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [mul_comm]
  · exact sum_congr rfl fun x _ ↦ sum_comm

theorem wedge (L M : Matrix I I ℚ) :
    liftM (c (V := W)) i L * liftM c i M - liftM c i M * liftM c i L =
    liftM c i (L*M-M*L) :=
  lift_bracket _ _ _ _ (act_ins _ _ car creates _) (act_del _ _ car deletes _)

omit [Fintype σ] [DecidableEq σ] in
lemma partial_comm (j k : σ) (x : Fischer.P σ) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv k x) =
    MvPolynomial.pderiv k (MvPolynomial.pderiv j x) := by
  classical
  induction x using MvPolynomial.induction_on with
  | C => simp
  | add x y hx hy => simp [hx,hy]
  | mul_X x a hx =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,hx,MvPolynomial.pderiv_X,Pi.single_apply]
    split_ifs <;> simp [add_comm,add_left_comm]

omit [Fintype I] [LinearOrder I] [Fintype σ] in
lemma move (j k a : σ) :
    create (I := I) j * destroy k * create a - create a * (create j * destroy k) =
      if a = k then create j else 0 := by
  have h : create (I := I) j * create a = create a * create j := by
    apply LinearMap.ext
    intro x
    funext s
    simp [create_apply,mul_left_comm]
  rw [mul_assoc,canonical,mul_add,← mul_assoc,h,mul_assoc,add_sub_cancel_left]
  simp [mul_ite,eq_comm]

omit [Fintype I] [LinearOrder I] [Fintype σ] in
lemma pull (j k a : σ) :
    create (I := I) j * destroy k * destroy a - destroy a * (create j * destroy k) =
      -(if j = a then destroy k else 0) := by
  have h : destroy (I := I) k * destroy a = destroy a * destroy k :=
    LinearMap.ext fun x ↦ funext fun s ↦ partial_comm k a (x s)
  rw [← mul_assoc (destroy a), canonical, add_mul,mul_assoc,h,mul_assoc,sub_add_cancel_left]
  simp [ite_mul,eq_comm]

omit [LinearOrder I] in
lemma from_units [DecidableEq I] (L M : Matrix I I ℚ)
    (p : ∀ j k a, f j * g k * f a - f a * (f j * g k) = if a = k then f j else 0)
    (q : ∀ j k a, f j * g k * g a - g a * (f j * g k) = -(if j = a then g k else 0)) :
    liftM f g L * liftM f g M - liftM f g M * liftM f g L = liftM f g (L*M-M*L) := by
  apply lift_bracket
  · intro b
    simp only [act,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,← sum_sub_distrib,
      ← smul_sub,p,smul_ite,smul_zero,sum_ite_eq,mem_univ,if_true]
  · intro b
    simp only [act,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,← sum_sub_distrib,
      ← smul_sub,q,smul_neg,smul_ite,smul_zero,sum_neg_distrib,← ite_sum_zero,
      sum_ite_eq',mem_univ,if_true]

omit [Fintype I] [LinearOrder I] in
theorem polynomial (L M : Matrix σ σ ℚ) :
    liftM (create (I := I)) destroy L * liftM create destroy M -
    liftM create destroy M * liftM create destroy L =
    liftM create destroy (L*M-M*L) :=
  from_units _ _ L M move pull

end
end Kostka.Lift

/- Joint -/
namespace Kostka.Lift
open Module Finset Completion Ext Kostka.Metric
noncomputable section
variable {I σ : Type} [Fintype I] [LinearOrder I] [Fintype σ] [DecidableEq σ]
abbrev PairMat (I σ : Type) := Matrix σ σ ℚ × Matrix I I ℚ

def both : PairMat I σ →ₗ[ℚ] End ℚ (V I σ) :=
  (liftM create destroy).comp (LinearMap.fst _ _ _) +
  (liftM (c (I := I) (V := Fischer.P σ)) i).comp (LinearMap.snd _ _ _)

omit [DecidableEq σ] in
lemma comm (L : Matrix σ σ ℚ) (M : Matrix I I ℚ) :
    liftM create destroy L * liftM (c (I := I) (V := Fischer.P σ)) i M = liftM (c (I := I) (V := Fischer.P σ)) i M * liftM create destroy L := by
  have he (a b : I) : Normal.rho (fun x y ↦ L x y) * ((c (I := I) (V := Fischer.P σ)) a * i b) = (c (I := I) (V := Fischer.P σ)) a * i b * Normal.rho (fun x y ↦ L x y) := by
    rw [← mul_assoc,Normal.rho_c, mul_assoc,Normal.rho_i, mul_assoc]
  change Normal.rho (fun x y ↦ L x y) * act (c (I := I) (V := Fischer.P σ)) i M = act (c (I := I) (V := Fischer.P σ)) i M * Normal.rho (fun x y ↦ L x y)
  unfold act
  simp only [mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,he]

theorem bracket (L M : PairMat I σ) :
    both L * both M - both M * both L = both (L*M-M*L) := by
  change (liftM create destroy L.1 + liftM (c (I := I) (V := Fischer.P σ)) i L.2) *
    (liftM create destroy M.1 + liftM (c (I := I) (V := Fischer.P σ)) i M.2) -
    (liftM create destroy M.1 + liftM (c (I := I) (V := Fischer.P σ)) i M.2) *
    (liftM create destroy L.1 + liftM (c (I := I) (V := Fischer.P σ)) i L.2) =
    liftM create destroy (L.1*M.1-M.1*L.1) + liftM (c (I := I) (V := Fischer.P σ)) i (L.2*M.2-M.2*L.2)
  rw [← polynomial,← wedge]
  simp only [add_mul,mul_add,comm]
  abel

omit [LinearOrder I] in
lemma unit_apply {W : Type} [AddCommGroup W] [Module ℚ W] [DecidableEq I]
    (f g : I → End ℚ W) (a b : I) :
    liftM f g (Matrix.single a b 1) = f a * g b := by
  change act f g _ = _
  simp [act, Matrix.single_apply,ite_smul,ite_and]

def unitPair (z : I ↪ σ) (a b : I) : PairMat I σ :=
  (Matrix.single (z a) (z b) 1, Matrix.single a b 1)

lemma both_unit (z : I ↪ σ) (a b : I) :
    both (unitPair z a b) = Normal.C z a * Normal.P z b + (c (I := I) (V := Fischer.P σ)) a * i b := by
  exact congrArg₂ (· + ·) (unit_apply create destroy (z a) (z b))
    (unit_apply (c (I := I) (V := Fischer.P σ)) i a b)

def correction (z : I ↪ σ) (N : I → I → I → ℚ) (w : I → I → ℚ) (a b : I) :
    PairMat I σ :=
  w a b • unitPair z a b + ∑ r, ∑ k, ∑ l, (N r k a * N r l b) • unitPair z k l

lemma correct (z : I ↪ σ) (N : I → I → I → ℚ) (w : I → I → ℚ) (a b : I) :
    both (correction z N w a b) =
      extra N w (Normal.C z) (Normal.P z) a b + extra N w (c (I := I) (V := Fischer.P σ)) i a b := by
  simp only [correction,map_add,map_sum,map_smul,both_unit,smul_add,sum_add_distrib,extra]
  abel

end
end Kostka.Lift

/- Matrices -/
namespace Kostka.Normal
open Root Lift Module Finset Completion Ext
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

def upperM (a : I) : PairMat I (Var n) :=
  (Matrix.of (M (e a)), -Matrix.of (coeff e a))

def lowerM (a : I) : PairMat I (Var n) :=
  (Matrix.of (fun x y ↦ M (e a) y x), -Matrix.of (fun x y ↦ coeff e a y x))

def diagM (a : I) : PairMat I (Var n) :=
  (Matrix.of (B (e a)), -Matrix.of (fun k l ↦ if k = l then weight (v e) a k else 0))

lemma both_sub {σ : Type} [Fintype σ] (L : σ → σ → ℚ) (K : I → I → ℚ) :
    both (Matrix.of L,-Matrix.of K) =
    rho L - act (c (I := I) (V := Fischer.P σ)) i K := by
  change liftM Metric.create Metric.destroy (Matrix.of L) +
    liftM (c (I := I) (V := Fischer.P σ)) i (-Matrix.of K) = _
  rw [map_neg,sub_eq_add_neg]
  rfl

lemma upper_lift (a : I) : both (upperM e a) = A e a := both_sub _ _
lemma lower_lift (a : I) : both (lowerM e a) = U e a := both_sub _ _
lemma diag_lift (a : I) : both (diagM e a) = H e a := both_sub _ _

/-- Only matrices on the individual generators occur in these identities. -/
structure MatrixLaws : Prop where
  upper : ∀ a b, upperM e b * upperM e a - upperM e a * upperM e b =
    -∑ l, coeff e a b l • upperM e l
  mixed : ∀ a b, upperM e b * lowerM e a - lowerM e a * upperM e b =
    (if a = b then diagM e a else 0) + (∑ r, coeff e r b a • lowerM e r) +
    correction (embedding e) (coeff e) (weight (v e)) a b -
    ∑ l, coeff e a l b • upperM e l

theorem brackets (h : MatrixLaws e) : Brackets e where
  upper a b := by
    rw [← upper_lift,← upper_lift, Lift.bracket, h.upper]
    simp only [map_neg,map_sum,map_smul,upper_lift]
  cross a b := by
    rw [← upper_lift,← lower_lift, Lift.bracket,h.mixed]
    simp only [map_sub,map_add,map_sum,map_smul,apply_ite both,map_zero,diag_lift,upper_lift,
      lower_lift,correct,D,add_assoc]

end
end Kostka.Normal

/- EndToEnd -/
/-! Reduction to the matrix relations and the action on a single monomial. -/
namespace Kostka.Normal
open OMA.S_mo_496091 Completion Module LinearMap Ext
noncomputable section

variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

/-- Defined independently of any bracket or block hypotheses. -/
def Q0 :=
  delta (c (I := I) (V := Poly n)) i (Root.coeff e) (Root.t ∘ e) (T e) +
  adj (Root.t ∘ e) (U e) i

def Step : Prop :=
  ∀ L E : W n, Antitone L → Antitone E → (∀ i, 0 ≤ L i) → (∀ i, 0 ≤ E i) →
  ∀ m p : ℕ, ∀ b : ↥(block L E m p),
    Q0 e (atom e b.val) ∈ range (encode e L E m (1-p))

theorem dimension (mat : MatrixLaws e) (step : Step e) : DimensionFormula n := by
  apply dimension_of_splittings
  intro L E hl he pl pe m
  have h := brackets e mat
  have law : AtomLaws h L E m := ⟨block_eigen e, step L E hl he pl pe m⟩
  exact ⟨(coordinates (blocks law hl he pl)).splitBlock (rows e h)⟩

theorem uniform (mat : MatrixLaws e) (step : Step e)
    (lam mu : Fin n → ℕ) (hl : Antitone lam) (he : Antitone mu)
    (r : ℕ) (k : ℤ) (hs : ∑ i, lam i = r * n) (N d : ℕ) :
    sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N+1) d :=
  stretch_of_dimension (dimension e mat step) lam mu hl he r k hs N d

theorem registered_if
    (mat : ∀ n, 0 < n → MatrixLaws (labels n))
    (step : ∀ n, 0 < n → Step (labels n)) :
    ∀ (n : ℕ), 0 < n → ∀ (lam mu : Fin n → ℕ), Antitone lam → Antitone mu →
      ∀ (r : ℕ) (k : ℤ), (∑ i, lam i) = r * n →
      (∑ i, (lam i : ℤ)) - (∑ i, (mu i : ℤ)) = k * n →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ d : ℕ,
        sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N + 1) d := by
  intro n hn lam mu hl he r k hs _
  exact ⟨1,le_rfl,fun N _ d ↦ uniform _ (mat n hn) (step n hn) lam mu hl he r k hs N d⟩

end
end Kostka.Normal

/- Units -/
namespace Kostka.Units
open Root Kostka.Normal Finset
noncomputable section
variable {n : ℕ}

abbrev Mat (n : ℕ) := Bool → Matrix (Fin n) (Fin n) ℚ

def E (a : Copies n) : Mat n := fun d ↦
  Matrix.of fun i j ↦ if d = a.1 ∧ i = lo a ∧ j = hi a then 1 else 0
def F (a : Copies n) : Mat n := fun d ↦ (E a d).transpose
def H (a : Copies n) : Mat n := fun d ↦ Matrix.diagonal fun i ↦ coord (d,i) a

def get (d : Bool) (i j : Fin n) : Mat n →ₗ[ℚ] ℚ where
  toFun A := A d i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def up (a : Copies n) := get a.1 (lo a) (hi a)
def dn (a : Copies n) := get a.1 (hi a) (lo a)
def dg (j : Diag n) := get j.1 j.2 j.2

lemma ext3 {A B : Mat n} (u : ∀ k, up k A = up k B) (l : ∀ k, dn k A = dn k B)
    (d : ∀ j, dg j A = dg j B) : A = B := by
  funext b
  ext i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact u (b,⟨(i,j),h⟩)
  · exact d (b,i)
  · exact l (b,⟨(j,i),h⟩)

@[simp] lemma upE (a b : Copies n) : up a (E b) = if a = b then 1 else 0 := by
  change (if a.1 = b.1 ∧ lo a = lo b ∧ hi a = hi b then (1:ℚ) else 0) = _
  split_ifs <;> grind [unique]
@[simp] lemma dnF (a b : Copies n) : dn a (F b) = if a = b then 1 else 0 := upE a b
@[simp] lemma dnE (a b : Copies n) : dn a (E b) = 0 := by
  change (if a.1 = b.1 ∧ hi a = lo b ∧ lo a = hi b then (1:ℚ) else 0) = _
  exact if_neg fun h ↦ (ord a).asymm (by rw [h.2.1,h.2.2]; exact ord b)
@[simp] lemma upF (a b : Copies n) : up a (F b) = 0 := dnE a b
@[simp] lemma dgE (d : Diag n) (a : Copies n) : dg d (E a) = 0 := by
  change (if d.1 = a.1 ∧ d.2 = lo a ∧ d.2 = hi a then (1:ℚ) else 0) = _
  exact if_neg fun h ↦ (ord a).ne (h.2.1.symm.trans h.2.2)
@[simp] lemma dgF (d : Diag n) (a : Copies n) : dg d (F a) = 0 := dgE d a
@[simp] lemma dgH (d : Diag n) (a : Copies n) : dg d (H a) = coord d a := Matrix.diagonal_apply_eq _ _
@[simp] lemma upH (a b : Copies n) : up a (H b) = 0 :=
  Matrix.diagonal_apply_ne _ (ord a).ne
@[simp] lemma dnH (a b : Copies n) : dn a (H b) = 0 :=
  Matrix.diagonal_apply_ne _ (ord a).ne'

def br (x y : Mat n) := x*y-y*x

lemma prod (d : Bool) (i j : Fin n) (a b : Copies n) :
    (E a * E b) d i j = if d = a.1 ∧ d = b.1 ∧ i = lo a ∧ hi a = lo b ∧ j = hi b
      then 1 else 0 := by
  simp only [Pi.mul_apply, Matrix.mul_apply, E, Matrix.of_apply]
  rw [sum_eq_single_of_mem (hi a) (mem_univ _)]
  · split_ifs <;> grind
  · intro k _ h
    simp [h]

lemma ef (d : Bool) (i j : Fin n) (b a : Copies n) :
    (E b * F a) d i j = if d = b.1 ∧ d = a.1 ∧ i = lo b ∧ hi b = hi a ∧ j = lo a
      then 1 else 0 := by
  simp only [Pi.mul_apply, Matrix.mul_apply, F, E, Matrix.of_apply, Matrix.transpose_apply]
  rw [sum_eq_single_of_mem (hi b) (mem_univ _)]
  · split_ifs <;> grind
  · intro k _ h
    simp [h]

lemma fe (d : Bool) (i j : Fin n) (a b : Copies n) :
    (F a * E b) d i j = if d = a.1 ∧ d = b.1 ∧ i = hi a ∧ lo a = lo b ∧ j = hi b
      then 1 else 0 := by
  simp only [Pi.mul_apply, Matrix.mul_apply, F, E, Matrix.of_apply, Matrix.transpose_apply]
  rw [sum_eq_single_of_mem (lo a) (mem_univ _)]
  · split_ifs <;> grind
  · intro k _ h
    simp [h]
end
end Kostka.Units

/- Relations -/
namespace Kostka.Units
open Root Kostka.Normal Finset
noncomputable section
variable {n : ℕ}

lemma ee (a b : Copies n) : br (E a) (E b) = ∑ r, N a b r • E r := by
  apply ext3
  · intro k
    simp only [map_sum,map_smul,smul_eq_mul,upE,mul_ite,mul_one,mul_zero,
      sum_ite_eq,mem_univ,if_true]
    change (E a * E b) k.1 (lo k) (hi k) - (E b * E a) k.1 (lo k) (hi k) = _
    rw [prod,prod,N]
    unfold joins
    congr 1 <;> split_ifs <;> grind
  · intro k
    simp only [map_sum,map_smul,dnE,smul_zero,sum_const_zero]
    change (E a * E b) k.1 (hi k) (lo k) - (E b * E a) k.1 (hi k) (lo k) = _
    rw [prod,prod]
    have ha := ord a
    have hb := ord b
    have hk := ord k
    split_ifs <;> grind
  · intro j
    simp only [map_sum,map_smul,dgE,smul_zero,sum_const_zero]
    change (E a * E b) j.1 j.2 j.2 - (E b * E a) j.1 j.2 j.2 = _
    rw [prod,prod]
    have ha := ord a
    have hb := ord b
    split_ifs <;> grind

lemma mix (b a : Copies n) :
    br (E b) (F a) = (if a = b then H a else 0) +
      (∑ r, N r b a • F r) - ∑ r, N a r b • E r := by
  apply ext3
  · intro k
    simp only [map_sub,map_add,map_sum,map_smul,apply_ite (up k),upH,map_zero,
      upF,sum_const_zero,ite_self,zero_add,upE,smul_eq_mul,mul_ite,
      mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
    change (E b * F a) k.1 (lo k) (hi k) - (F a * E b) k.1 (lo k) (hi k) = _
    rw [ef,fe,N]
    unfold joins
    split_ifs <;> grind
  · intro k
    simp only [map_sub,map_add,map_sum,map_smul,apply_ite (dn k),dnH,map_zero,
      dnE,sum_const_zero,ite_self,zero_add,sub_zero,dnF,smul_eq_mul,mul_ite,
      mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
    change (E b * F a) k.1 (hi k) (lo k) - (F a * E b) k.1 (hi k) (lo k) = _
    rw [ef,fe,N]
    unfold joins
    split_ifs <;> grind
  · intro j
    simp only [map_sub,map_add,map_sum,map_smul,apply_ite (dg j),dgH,map_zero,
      dgE,dgF,smul_zero,sum_const_zero,add_zero,sub_zero]
    change (E b * F a) j.1 j.2 j.2 - (F a * E b) j.1 j.2 j.2 = _
    rw [ef,fe,coord]
    simp only [Prod.ext_iff]
    split_ifs <;> grind [unique]

def tr : Mat n →ₗ[ℚ] Mat n where
  toFun A d := (A d).transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ff (a b : Copies n) : br (F a) (F b) = -∑ r, N a b r • F r := by
  have h := congrArg tr (ee a b)
  rw [show tr (br (E a) (E b)) = -br (F a) (F b) by
    funext d
    change ((E a d * E b d) - E b d * E a d).transpose = -(F a d * F b d - F b d * F a d)
    simp [F,Matrix.transpose_mul],map_sum] at h
  simp only [map_smul,show ∀ k : Copies n, tr (E k) = F k from fun _ ↦ rfl] at h
  exact neg_eq_iff_eq_neg.mp h

lemma hf (a b : Copies n) :
    br (H a) (F b) = -(Normal.weight coord a b) • F b := by
  funext d
  ext i j
  simp only [br, Pi.sub_apply, Pi.mul_apply, H, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Pi.smul_apply, Matrix.smul_apply,smul_eq_mul,F,E,
    Matrix.transpose_apply,Matrix.of_apply,dot]
  split
  · next h => rw [h.1,h.2.1,h.2.2]; ring
  · ring

end
end Kostka.Units

/- Jacobi -/
namespace Kostka.Units
open Root Kostka.Normal Finset
noncomputable section
variable {n : ℕ}

lemma jac (x y z : Mat n) : br x (br y z) - br y (br x z) = br (br x y) z := by
  simp only [br,mul_sub,sub_mul,mul_assoc]
  abel
lemma opp (x y : Mat n) : br x y = -br y x := by simp [br]

def right (x : Mat n) : Mat n →ₗ[ℚ] Mat n where
  toFun y := br x y
  map_add' u v := by simp only [br,mul_add,add_mul]; abel
  map_smul' u v := by simp [br,smul_sub]

def left (y : Mat n) : Mat n →ₗ[ℚ] Mat n where
  toFun x := br x y
  map_add' u v := by simp only [br,mul_add,add_mul]; abel
  map_smul' u v := by simp [br,smul_sub]

lemma evalEE (a b k : Copies n) : up k (br (E a) (E b)) = N a b k := by
  rw [ee]
  simp [mul_ite]
lemma evalFF (a b k : Copies n) : dn k (br (F a) (F b)) = -N a b k := by
  rw [ff]
  simp [mul_ite]
lemma evalEF (a b k : Copies n) : dn k (br (E a) (F b)) = -N a k b := by
  rw [mix,skew a]
  simp [apply_ite (dn k),mul_ite]

lemma rightSum {J : Type} [Fintype J] (x : Mat n) (c : J → ℚ) (y : J → Mat n) :
    br x (∑ j, c j • y j) = ∑ j, c j • br x (y j) := by
  change right x _ = _
  rw [map_sum]
  simp only [map_smul]
  rfl

lemma leftSum {J : Type} [Fintype J] (c : J → ℚ) (x : J → Mat n) (y : Mat n) :
    br (∑ j, c j • x j) y = ∑ j, c j • br (x j) y := by
  change left y _ = _
  rw [map_sum]
  simp only [map_smul]
  rfl

lemma n_upper (a b k l : Copies n) :
    (∑ j, (-N b k j) * (-N a j l)) - (∑ j, (-N a k j) * (-N b j l)) =
      -∑ j, N a b j * (-N j k l) := by
  have h := congrArg (up l) (jac (E a) (E b) (E k))
  rw [ee b k,ee a k,ee a b,rightSum,rightSum,leftSum] at h
  simp only [map_sub,map_sum,map_smul,evalEE,smul_eq_mul] at h
  simp only [neg_mul_neg]
  simpa only [mul_neg,sum_neg_distrib,neg_neg] using h

lemma leftmix (b a l k : Copies n) :
    dn k (br (br (E b) (F a)) (F l)) =
      (if a = b then (if k = l then -Normal.weight coord a k else 0) else 0) +
      (∑ j, N j b a * (-N j l k)) - ∑ j, N a j b * (-N j k l) := by
  rw [mix]
  change dn k (left (F l) _) = _
  rw [map_sub,map_add, apply_ite (left (F l)),map_zero]
  change dn k ((if a = b then br (H a) (F l) else 0) + br _ (F l) - br _ (F l)) = _
  rw [leftSum,leftSum,hf]
  simp only [map_sub,map_add,map_sum,map_smul,evalFF,evalEF,smul_eq_mul,
    apply_ite (dn k),dnF,map_zero,mul_ite,mul_one,mul_zero]
  by_cases he : k = l <;> simp [he]

lemma w_symm (a b : Copies n) : Normal.weight coord a b = Normal.weight coord b a :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

def err (a b k l : Copies n) := (if a = k ∧ b = l then Normal.weight coord a b else 0) +
  ∑ j, N j k a * N j l b

lemma n_mixed (a b k l : Copies n) :
    (∑ j, (-N b k j) * (-N a l j)) - (∑ j, (-N a j k) * (-N b j l)) =
    (if a = b then (if k = l then -Normal.weight coord a k else 0) else 0) +
      (∑ j, N j b a * (-N j l k)) + err a b k l - ∑ j, N a j b * (-N j k l) := by
  have h := congrArg (dn k) (jac (E b) (F a) (F l))
  rw [opp (F a) (br _ _), sub_neg_eq_add,ff, show ∀ z, br (E b) (-z) = -br (E b) z from
    fun z ↦ map_neg (right (E b)) z, rightSum,map_add,map_neg,leftmix,leftmix] at h
  simp only [map_sum,map_smul,smul_eq_mul,evalEF, mul_neg, sum_neg_distrib, neg_neg] at h
  have p : (if l = b then (if k = a then -Normal.weight coord l k else 0) else 0) =
      -(if a = k ∧ b = l then Normal.weight coord a b else 0) := by
    split_ifs <;> grind [w_symm]
  rw [p] at h
  have s₁ : (∑ j, N j b l * N j a k) = ∑ j, N a j k * N b j l :=
    sum_congr rfl fun j _ ↦ by rw [skew j b,skew j a,neg_mul_neg,mul_comm]
  have s₂ : (∑ j, N l j b * N j k a) = -∑ j, N j k a * N j l b := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [skew l j, neg_mul,mul_comm]
  rw [s₁,s₂] at h
  simp only [neg_mul_neg]
  simp only [err,mul_neg,sum_neg_distrib]
  conv_lhs => lhs; enter [2,j]; rw [mul_comm]
  linear_combination h

end
end Kostka.Units

/- Tensor -/
namespace Kostka.Units
open Root Kostka.Normal Matrix
open scoped Kronecker
noncomputable section
variable {n : ℕ}

abbrev Grid (n : ℕ) := Fin n × Fin n
abbrev XMat (n : ℕ) := Matrix (Grid n) (Grid n) ℚ
abbrev RMat (n : ℕ) := Matrix (Copies n) (Copies n) ℚ

def grid : Mat n →ₗ[ℚ] XMat n where
  toFun A := (A false) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℚ) +
    (1 : Matrix (Fin n) (Fin n) ℚ) ⊗ₖ (A true)
  map_add' A B := by simp only [Pi.add_apply,add_kronecker,kronecker_add]; abel
  map_smul' k A := by simp only [Pi.smul_apply, smul_kronecker,kronecker_smul,
    smul_add,RingHom.id_apply]

lemma grid_br (A B : Mat n) : grid (br A B) = grid A * grid B - grid B * grid A := by
  rw [br,map_sub]
  simp only [grid, LinearMap.coe_mk, AddHom.coe_mk,Pi.mul_apply,mul_add,add_mul,
    ← mul_kronecker_mul,mul_one,one_mul]
  abel

lemma grid_val (A : Mat n) (i j k l : Fin n) : grid A (i,j) (k,l) =
    A false i k * (if j = l then 1 else 0) + (if i = k then 1 else 0) * A true j l := by
  change _ * (1 : Matrix (Fin n) (Fin n) ℚ) j l + (1 : Matrix (Fin n) (Fin n) ℚ) i k * _ = _
  rw [Matrix.one_apply,Matrix.one_apply]

lemma grid_E (a : Copies n) (x y : Grid n) : grid (E a) x y = M a (.inl x) (.inl y) := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  rw [grid_val]
  rcases a with ⟨_|_,r⟩ <;> simp [E,M] <;> split_ifs <;> grind

lemma grid_F (a : Copies n) (x y : Grid n) : grid (F a) x y = M a (.inl y) (.inl x) := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  rw [← grid_E,grid_val,grid_val]
  simp [F,eq_comm (a := i),eq_comm (a := j)]

lemma grid_H (a : Copies n) (x y : Grid n) : grid (H a) x y = B a (.inl x) (.inl y) := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  rw [grid_val]
  rcases a with ⟨_|_,r⟩ <;> by_cases u : i = k <;> by_cases v : j = l <;>
    simp [H,B,eigen,coord,u,v]

def R (a : Copies n) : RMat n := Matrix.of fun k l ↦ -N a k l
def S (a : Copies n) : RMat n := (R a).transpose
def D (a : Copies n) : RMat n :=
  Matrix.of fun k l ↦ if k = l then -Normal.weight coord a k else 0
def remM (a b : Copies n) : RMat n := Matrix.of (err a b)

lemma R_br (a b : Copies n) :
    R b * R a - R a * R b = -∑ j, N a b j • R j := by
  ext k l
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.neg_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,R,Matrix.of_apply]
  exact n_upper a b k l

lemma RS_br (a b : Copies n) :
    R b * S a - S a * R b =
    (if a = b then D a else 0) + (∑ j, N j b a • S j) +
    remM a b - ∑ j, N a j b • R j := by
  ext k l
  simp only [Matrix.sub_apply,Matrix.add_apply, Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,S,R,Matrix.transpose_apply,Matrix.of_apply,remM]
  by_cases h : a = b <;> simpa only [h,if_true,if_false,Matrix.zero_apply,D,
    Matrix.of_apply] using n_mixed a b k l

end
end Kostka.Units

/- Frame -/
namespace Kostka.Units
open Root Kostka.Normal Lift Matrix Finset
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

abbrev Joint (n : ℕ) := Mat n × RMat n

def frame : Joint n →ₗ[ℚ] PairMat I (Var n) where
  toFun A := (fromBlocks (grid A.1) 0 0 A.2, A.2.submatrix e e)
  map_add' A B := by
    apply Prod.ext
    · simp [fromBlocks_add]
    · rfl
  map_smul' k A := by
    apply Prod.ext
    · simp [fromBlocks_smul]
    · rfl

omit [LinearOrder I] in
lemma frame_br (A B : Joint n) :
    frame e (A*B-B*A) = frame e A * frame e B - frame e B * frame e A := by
  apply Prod.ext
  · change fromBlocks (grid (br A.1 B.1)) 0 0 (A.2*B.2-B.2*A.2) =
      fromBlocks (grid A.1) 0 0 A.2 * fromBlocks (grid B.1) 0 0 B.2 -
      fromBlocks (grid B.1) 0 0 B.2 * fromBlocks (grid A.1) 0 0 A.2
    rw [grid_br,fromBlocks_multiply,fromBlocks_multiply]
    simp [sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]
  · change (A.2*B.2-B.2*A.2).submatrix e e = A.2.submatrix e e * B.2.submatrix e e -
      B.2.submatrix e e * A.2.submatrix e e
    rw [submatrix_mul_equiv,submatrix_mul_equiv]
    rfl

def u (a : Copies n) : Joint n := (E a,R a)
def f (a : Copies n) : Joint n := (F a,S a)
def d (a : Copies n) : Joint n := (H a,D a)

omit [Fintype I] [LinearOrder I] in
lemma frame_u (a : I) : frame e (u (e a)) = upperM e a := by
  apply Prod.ext
  · change fromBlocks (grid (E (e a))) 0 0 (R (e a)) = Matrix.of (M (e a))
    ext (x|x) (y|y)
    · exact grid_E _ _ _
    all_goals rfl
  · rfl

omit [Fintype I] [LinearOrder I] in
lemma frame_f (a : I) : frame e (f (e a)) = lowerM e a := by
  apply Prod.ext
  · change fromBlocks (grid (F (e a))) 0 0 (S (e a)) = Matrix.of (fun x y ↦ M (e a) y x)
    ext (x|x) (y|y)
    · exact grid_F _ _ _
    all_goals rfl
  · rfl

omit [Fintype I] in
lemma frame_d (a : I) : frame e (d (e a)) = diagM e a := by
  apply Prod.ext
  · change fromBlocks (grid (H (e a))) 0 0 (D (e a)) = Matrix.of (B (e a))
    ext (x|x) (y|y)
    · exact grid_H _ _ _
    all_goals simp [fromBlocks,B,D,eigen]
  · ext k l
    change (if e k = e l then -Normal.weight coord (e a) (e k) else 0) =
      -(if k = l then Normal.weight (v e) a k else 0)
    simp only [e.injective.eq_iff]
    split <;> simp [v,Normal.weight]

def basisZ (a b : Copies n) : Joint n := (0, Matrix.single a b 1)
omit [Fintype I] in
lemma frame_unit (a b : I) :
    frame e (basisZ (e a) (e b)) = unitPair (embedding e) a b := by
  apply Prod.ext
  · change fromBlocks (grid (0 : Mat n)) 0 0 (Matrix.single (e a) (e b) 1) =
      Matrix.single (.inr (e a)) (.inr (e b)) 1
    rw [map_zero]
    ext (x|x) (y|y) <;> simp [fromBlocks,Matrix.single_apply]
  · change (Matrix.single (e a) (e b) (1:ℚ)).submatrix e e = Matrix.single a b 1
    ext k l
    simp [Matrix.single_apply]

lemma expansion (a b : Copies n) : ((0,remM a b) : Joint n) =
    Normal.weight coord a b • basisZ a b +
      ∑ r, ∑ k, ∑ l, (N r k a * N r l b) • basisZ k l := by
  apply Prod.ext
  · simp [Prod.fst_sum,basisZ]
  · ext k l
    simp [Prod.snd_sum,basisZ,Matrix.sum_apply,Matrix.single_apply,remM,err,ite_and]

lemma frame_err (a b : I) : frame e (0,remM (e a) (e b)) =
    correction (embedding e) (coeff e) (Normal.weight (v e)) a b := by
  rw [expansion,← Equiv.sum_comp e]
  simp only [map_add,map_sum,map_smul,frame_unit,correction]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro k _
  rw [← Equiv.sum_comp e]
  simp only [frame_unit,coeff]

end
end Kostka.Units

/- MatrixProof -/
namespace Kostka.Units
open Root Kostka.Normal Finset
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

lemma joint_upper (a b : Copies n) :
    u b * u a - u a * u b = -∑ j, N a b j • u j := by
  apply Prod.ext
  · change br (E b) (E a) = _
    rw [opp,ee]
    simp [Prod.fst_sum,u]
  · change R b * R a - R a * R b = _
    rw [R_br]
    simp [Prod.snd_sum,u]

lemma joint_mixed (a b : Copies n) :
    u b * f a - f a * u b =
      (if a = b then d a else 0) + (∑ j, N j b a • f j) +
      (0,remM a b) - ∑ j, N a j b • u j := by
  apply Prod.ext
  · change br (E b) (F a) = _
    rw [mix]
    by_cases h : a = b <;> simp [h,Prod.fst_sum,f,u,d]
  · change R b * S a - S a * R b = _
    rw [RS_br]
    by_cases h : a = b <;> simp [h,Prod.snd_sum,f,u,d]

theorem matrix_laws : MatrixLaws e where
  upper a b := by
    have h := congrArg (frame e) (joint_upper (e a) (e b))
    rw [frame_br,← Equiv.sum_comp e] at h
    simpa only [coeff,frame_u,map_neg,map_sum,map_smul] using h
  mixed a b := by
    have h := congrArg (frame e) (joint_mixed (e a) (e b))
    rw [frame_br,← Equiv.sum_comp e,← Equiv.sum_comp e (fun j ↦ N (e a) j (e b) • u j)] at h
    simpa only [coeff,frame_u,frame_f,map_sub,map_add,map_sum,map_smul,frame_err,
      apply_ite (frame e),frame_d,map_zero,e.injective.eq_iff] using h

end
end Kostka.Units

/- Grading -/
namespace Kostka.Grading
open scoped Pointwise
open OMA.S_mo_496091 Kostka.Normal Root Ext Kostka.Metric MvPolynomial Module Finset
noncomputable section
variable {n : ℕ} {I : Type} (e : I ≃ Copies n)

abbrev G (n : ℕ) := Pair n × ℤ × ℤ × ℤ × ZMod 2
abbrev Pow (n : ℕ) := Var n →₀ ℕ
def flipG : G n := (0,0,0,0,1)
def rootWt (a : Copies n) : Pair n := diff (if a.1 then col else row) a.2
def rt (a : Copies n) : G n := (rootWt a,0,0,0,0)
def theta (a : Copies n) : G n := rt a + flipG

def variableWt : Var n → G n
  | .inl (i,j) => (row i + col j,1,0,0,0)
  | .inr a => (rootWt a,0,if a.1 then 0 else 1,if a.1 then 1 else 0,0)

def degree (u : Pow n) : G n := ∑ j, u j • variableWt j
def wedge (s : Finset I) : G n := ∑ j ∈ s, theta (e j)

lemma degree_succ (u : Pow n) (j : Var n) :
    degree (u + Finsupp.single j 1) = degree u + variableWt j := by
  simp [degree,add_smul,sum_add_distrib,Finsupp.single_apply,ite_smul]

def layer (h : G n) : Submodule ℚ (V I (Var n)) where
  carrier := {x | ∀ s u, degree u + wedge e s ≠ h → coeff u (x s) = 0}
  add_mem' := by
    intro x y hx hy s u hu
    simp [hx s u hu, hy s u hu]
  zero_mem' := by intro s u _; simp
  smul_mem' := by
    intro k x hx s u hu
    simp [coeff_smul,hx s u hu]

lemma layer_iff (x : V I (Var n)) (h : G n) :
    x ∈ layer e h ↔ ∀ s, ∀ u ∈ (x s).support, degree u + wedge e s = h := by
  constructor
  · intro hx s u hu
    exact by_contra fun ne ↦ MvPolynomial.mem_support_iff.mp hu (hx s u ne)
  · intro hx s u ne
    exact notMem_support_iff.mp fun hu ↦ ne (hx s u hu)

def Shift (h : G n) (A : End ℚ (V I (Var n))) : Prop :=
  ∀ g, ∀ x ∈ layer e g, A x ∈ layer e (g+h)

namespace Shift
variable {e} {h k : G n} {A B : End ℚ (V I (Var n))}

lemma add (a : Shift e h A) (b : Shift e h B) : Shift e h (A+B) :=
  fun g x hx ↦ Submodule.add_mem _ (a g x hx) (b g x hx)
lemma sub (a : Shift e h A) (b : Shift e h B) : Shift e h (A-B) :=
  fun g x hx ↦ Submodule.sub_mem _ (a g x hx) (b g x hx)
lemma smul (r : ℚ) (a : Shift e h A) : Shift e h (r • A) :=
  fun g x hx ↦ Submodule.smul_mem _ _ (a g x hx)
lemma when_ne {r : ℚ} (a : r ≠ 0 → Shift e h A) : Shift e h (r • A) := by
  by_cases hr : r = 0
  · intro g x _
    simp [hr]
  exact smul r (a hr)
lemma mul (a : Shift e h A) (b : Shift e k B) : Shift e (h+k) (A * B) := by
  intro g x hx
  rw [add_comm h, ← add_assoc]
  exact a _ _ (b g x hx)

lemma comp {l : G n} (a : Shift e h A) (b : Shift e k B) (eq : h+k = l) :
    Shift e l (A * B) := eq ▸ mul a b

lemma sum {J : Type} [Fintype J] {f : J → End ℚ (V I (Var n))}
    (a : ∀ j, Shift e h (f j)) : Shift e h (∑ j, f j) := by
  intro g x hx
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ ↦ a j g x hx
end Shift

lemma make (j : Var n) : Shift e (variableWt j) (create j) := by
  intro g x hx
  rw [layer_iff] at hx ⊢
  intro s u hu
  rw [create_apply, mul_comm] at hu
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp (support_mul _ _ hu)
  rw [support_X,mem_singleton] at hw
  rw [hw,degree_succ,← hx s v hv,add_right_comm]

lemma drop (j : Var n) : Shift e (-variableWt j) (destroy j) := by
  intro g x hx
  rw [layer_iff] at hx ⊢
  intro s u hu
  rw [destroy_apply,MvPolynomial.mem_support_iff,coeff_pderiv] at hu
  have hv : u + Finsupp.single j 1 ∈ (x s).support := by
    rw [MvPolynomial.mem_support_iff]
    intro he
    simp [he] at hu
  rw [← hx _ _ hv,degree_succ]
  abel

variable [LinearOrder I]
lemma ins (a : I) : Shift e (theta (e a)) (c a) := by
  intro g x hx
  rw [layer_iff] at hx ⊢
  intro s u hu
  by_cases ha : a ∈ s
  · have hn : u ∈ (x (s.erase a)).support := by
      rw [c_apply,if_pos ha,MvPolynomial.mem_support_iff,coeff_smul] at hu
      exact MvPolynomial.mem_support_iff.mpr (fun h ↦ hu (by rw [h,smul_zero]))
    rw [← hx _ _ hn,add_assoc, wedge, wedge, sum_erase_add _ _ ha]
  · simp [c_apply,ha] at hu

lemma del (a : I) : Shift e (-theta (e a)) (i a) := by
  intro g x hx
  rw [layer_iff] at hx ⊢
  intro s u hu
  by_cases ha : a ∈ s
  · simp [i_apply,ha] at hu
  have hn : u ∈ (x (insert a s)).support := by
    rw [i_apply,if_neg ha,MvPolynomial.mem_support_iff,coeff_smul] at hu
    exact MvPolynomial.mem_support_iff.mpr (fun h ↦ hu (by rw [h,smul_zero]))
  rw [← hx _ _ hn,wedge,wedge,sum_insert ha]
  abel

end
end Kostka.Grading

/- Changes -/
namespace Kostka.Grading
open Root Kostka.Normal Ext Kostka.Metric Completion Module
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

lemma join_rt {r b a : Copies n} (h : joins r b a) :
    a.1 = r.1 ∧ a.1 = b.1 ∧ rt a = rt r + rt b := by
  obtain ⟨u,v,x,y,z⟩ := h
  refine ⟨u.symm,v.symm,?_⟩
  unfold rt rootWt
  rw [u,v]
  apply Prod.ext
  · let w := if a.1 then col (n := n) else row (n := n)
    change w (hi a) - w (lo a) = w (hi r) - w (lo r) + (w (hi b) - w (lo b))
    rw [x,y,z]
    abel
  · simp

lemma splits {r b a : Copies n} (h : N r b a ≠ 0) :
    a.1 = b.1 ∧ rt a = rt r + rt b := by
  by_cases h₁ : joins r b a
  · exact (join_rt h₁).2
  by_cases h₂ : joins b r a
  · have j := join_rt h₂
    exact ⟨j.1,j.2.2.trans (add_comm _ _)⟩
  simp [N,h₁,h₂] at h

lemma changeM (r : Copies n) (x y : Var n) (h : M r x y ≠ 0) :
    variableWt x + rt r = variableWt y := by
  rcases x with ⟨i,j⟩|b <;> rcases y with ⟨k,l⟩|a
  · cases hr : r.1
    · simp [M,hr] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      apply Prod.ext
      · change row (lo r) + col _ + rootWt r = row (hi r) + col _
        rw [show rootWt r = row (hi r) - row (lo r) by simp [rootWt,diff,hr,hi,lo]]
        abel
      · simp [variableWt,rt]
    · simp [M,hr] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      apply Prod.ext
      · change row _ + col (lo r) + rootWt r = row _ + col (hi r)
        rw [show rootWt r = col (hi r) - col (lo r) by simp [rootWt,diff,hr,hi,lo]]
        abel
      · simp [variableWt,rt]
  · simp [M] at h
  · simp [M] at h
  · simp [M] at h
    obtain ⟨he,ha⟩ := splits h
    have hw : rootWt a = rootWt r + rootWt b := congrArg Prod.fst ha
    simp [variableWt,rt,hw,he,add_comm (rootWt b)]

omit [Fintype I] [LinearOrder I] in
lemma T_shift (r : I) : Shift e (-rt (e r)) (T e r) := by
  unfold T rho act
  apply Shift.sum
  intro x
  apply Shift.sum
  intro y
  apply Shift.when_ne
  intro h
  apply (make e x).comp (drop e y)
  rw [← changeM _ _ _ h]
  abel

omit [Fintype I] [LinearOrder I] in
lemma F_shift (r : I) : Shift e (rt (e r)) (F e r) := by
  unfold F rho act
  apply Shift.sum
  intro x
  apply Shift.sum
  intro y
  apply Shift.when_ne
  intro h
  apply (make e x).comp (drop e y)
  rw [← changeM _ _ _ h]
  abel


lemma dual_shift (r : I) :
    Shift e (-rt (e r)) (dual (Root.coeff e) (t ∘ e) (T e) (c (V := Poly n) (I := I)) i r) := by
  unfold dual
  apply (T_shift e r).sub
  apply Shift.sum
  intro b
  apply Shift.sum
  intro a
  apply Shift.when_ne
  intro h
  have hs := (splits (r := e r) (b := e b) (a := e a)
    (right_ne_zero_of_mul h)).2
  apply (ins e b).comp (del e a)
  rw [theta,theta,hs]
  abel

lemma U_shift (r : I) : Shift e (rt (e r)) (U e r) := by
  unfold U down act
  apply (F_shift e r).sub
  apply Shift.sum
  intro a
  apply Shift.sum
  intro b
  apply Shift.when_ne
  intro h
  have hs := (splits (r := e r) (b := e b) (a := e a) h).2
  apply (ins e a).comp (del e b)
  rw [theta,theta,hs]
  abel

lemma neg_flip : -(flipG (n := n)) = flipG := by
  have he : -(1 : ZMod 2) = 1 := by decide
  simp [flipG,he]

theorem shift_Q : Shift e flipG (Q0 e) := by
  unfold Q0 delta adj
  apply Shift.add
  · apply Shift.sum
    intro r
    apply (ins e r).comp (dual_shift e r)
    rw [theta]
    abel
  · apply Shift.sum
    intro r
    apply Shift.smul
    apply (U_shift e r).comp (del e r)
    rw [theta,neg_add,neg_flip]
    abel

end
end Kostka.Grading

/- Layers -/
namespace Kostka.Grading
open OMA.S_mo_496091 Kostka.Normal Finset
noncomputable section
variable {n m : ℕ} {I : Type} [Fintype I] (e : I ≃ Copies n)

def dx (u : Pow n) := ∑ x : Fin n × Fin n, u (.inl x)
def dz (u : Pow n) (d : Bool) := ∑ p, u (.inr (d,p))

lemma degrees (u : Pow n) : (degree u).2 =
    ((dx u : ℤ),(dz u false : ℤ),(dz u true : ℤ),(0 : ZMod 2)) := by
  simp [Prod.ext_iff,degree,Prod.snd_sum,variableWt,Fintype.sum_prod_type,
    dx,dz,Prod.fst_sum,nsmul_eq_mul]

lemma power_weight (b : Index n m) :
    (degree (powers b)).1 = matrixWt b.2.2.1 + zWt b.2.2.2 := by
  rw [degree, Fintype.sum_sum_type, Prod.fst_add,Prod.fst_sum,Prod.fst_sum,
    Fintype.sum_prod_type (α₁ := Bool),Fintype.sum_bool, z_as_diff, matrixWt]
  simp only [show ∀ p, powers b (.inr (false,p)) = 0 from fun _ ↦ rfl,
    zero_smul,Prod.fst_zero,sum_const_zero,add_zero]
  rfl

lemma wedge_letters (b : Index n m) :
    wedge e (letters e b) =
    ((∑ r ∈ b.1, diff row r) + ∑ r ∈ b.2.1, diff col r,
      0,0,0,((b.1.card + b.2.1.card : ℕ) : ZMod 2)) := by
  rw [wedge,letters,sum_filter,← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Equiv.apply_symm_apply,Bool.false_eq_true,if_false,if_true]
  rw [← sum_filter, ← sum_filter]
  apply Prod.ext <;> simp [theta,rt,flipG,rootWt,Prod.fst_sum,Prod.snd_sum,add_comm]

omit [Fintype I] in
lemma wedge_counts (s : Finset I) :
    (wedge e s).2 = (0,0,0,(s.card : ZMod 2)) := by
  simp [wedge,theta,rt,flipG,Prod.snd_sum]

def target (L E : W n) (m p : ℕ) : G n := ((L,E),boxes L,0,m,p)

lemma index_grade (b : Index n m) :
    degree (powers b) + wedge e (letters e b) =
    (Kostka.weight b, ((∑ j, b.2.2.1 j : ℕ) : ℤ),0,((∑ j, (b.2.2.2 j).val : ℕ) : ℤ),
      (parity b : ZMod 2)) := by
  rw [wedge_letters]
  apply Prod.ext
  · rw [Prod.fst_add, power_weight,Kostka.weight]
    dsimp only
    abel
  · have h : dz (powers b) false = 0 := by
      exact sum_eq_zero fun _ _ ↦ rfl
    have hp : ((parity b : ℕ) : ZMod 2) = ↑(b.1.card + b.2.1.card : ℕ) := by
      apply ZMod.val_injective
      rw [ZMod.val_natCast,ZMod.val_natCast,parity,Nat.mod_mod]
    rw [Prod.snd_add,degrees,h,hp]
    simp only [Prod.mk_add_mk, Nat.cast_zero, add_zero,zero_add]
    rfl

lemma in_block {L E : W n} {p : ℕ} (b : ↥(block L E m p)) :
    degree (powers b.val) + wedge e (letters e b.val) = target L E m p := by
  obtain ⟨hm,hw,hp⟩ := mem_filter.mp b.property
  have hd := (mem_product.mp (mem_product.mp (mem_product.mp hm).2).2)
  have ha := (mem_finsuppAntidiag.mp hd.1).1
  have hz := (mem_filter.mp hd.2).2
  rw [index_grade,ha,hz,hw,hp]
  rfl

end
end Kostka.Grading

/- Decode -/
namespace Kostka.Grading
open OMA.S_mo_496091 Kostka.Normal Finset
noncomputable section
variable {n m p : ℕ} {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ Copies n)
  {L E : W n}

def part (s : Finset I) (d : Bool) : Exterior n :=
  univ.filter fun a ↦ e.symm (d,a) ∈ s

lemma letters_part (s : Finset I) (x : MatP n) (z : ZP n m) :
    letters e (part e s false,part e s true,x,z) = s := by
  ext j
  obtain ⟨⟨d,a⟩, rfl⟩ := e.symm.surjective j
  cases d <;> simp [letters,part]

lemma decode (hp : p < 2) (s : Finset I) (u : Pow n)
    (h : degree u + wedge e s = target L E m p) :
    ∃ b : ↥(block L E m p), letters e b.val = s ∧ powers b.val = u := by
  have hd := congrArg Prod.snd h
  rw [Prod.snd_add,degrees,wedge_counts] at hd
  simp only [target, Prod.mk_add_mk,add_zero,zero_add,Prod.mk.injEq,
    Int.natCast_inj, Nat.cast_eq_zero] at hd
  obtain ⟨hx,hr,hz,_⟩ := hd
  have noRow (r : PositiveRoot n) : u (.inr (false,r)) = 0 := by
    have hh : u (.inr (false,r)) ≤ dz u false :=
      single_le_sum (f := fun a ↦ u (.inr (false,a))) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
    omega
  let x : MatP n := Finsupp.equivFunOnFinite.symm fun t ↦ u (.inl t)
  have lim (r : PositiveRoot n) : u (.inr (true,r)) < m+1 := by
    have hh : u (.inr (true,r)) ≤ dz u true :=
      single_le_sum (f := fun a ↦ u (.inr (true,a))) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
    omega
  let z : ZP n m := fun r ↦ ⟨_,lim r⟩
  let b : Index n m := (part e s false,part e s true,x,z)
  have hb : letters e b = s := letters_part e s x z
  have hu : powers b = u := by
    ext (t|⟨d,r⟩)
    · rfl
    cases d
    · exact (noRow r).symm
    · rfl
  have hg := index_grade e b
  rw [hb,hu,h] at hg
  have hw : Kostka.weight b = (L,E) := congrArg (fun v : G n ↦ v.1) hg.symm
  have ht : (parity b : ZMod 2) = (p : ZMod 2) :=
    congrArg (fun v : G n ↦ v.2.2.2.2) hg.symm
  have he : parity b = p := by
    have hh := congrArg ZMod.val ht
    rwa [ZMod.val_natCast_of_lt (show parity b < 2 by unfold parity; omega),
      ZMod.val_natCast_of_lt hp] at hh
  refine ⟨⟨b, mem_filter.mpr ⟨?_, hw,he⟩⟩,hb,hu⟩
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_finsuppAntidiag.mpr ⟨hx,subset_univ _⟩, mem_filter.mpr ⟨mem_univ _,hz⟩⟩⟩⟩

open MvPolynomial
lemma atom_layer (b : ↥(block L E m p)) : atom e b.val ∈ layer e (target L E m p) := by
  rw [layer_iff]
  intro s u hu
  rw [atom] at hu
  split at hu
  · rename_i hs
    rw [mem_support_iff,coeff_monomial] at hu
    split at hu
    · rename_i ht
      rw [← hs, ← ht]
      exact in_block e b
    · contradiction
  · simp at hu

lemma enc_layer (x : BlockVec L E m p) :
    encode e L E m p x ∈ layer e (target L E m p) := by
  rw [enc_apply]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (atom_layer e b)

theorem range_encode (L E : W n) (m p : ℕ) (hp : p < 2) :
    LinearMap.range (encode e L E m p) = layer e (target L E m p) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact enc_layer e x
  intro y hy
  let x : BlockVec L E m p := fun b ↦ coeff (powers b.val) (y (letters e b.val))
  refine ⟨x, ?_⟩
  funext s
  apply MvPolynomial.ext
  intro u
  by_cases h : degree u + wedge e s = target L E m p
  · obtain ⟨b,rfl,rfl⟩ := decode e hp s u h
    exact read_enc e x b
  · rw [enc_layer e x s u h,hy s u h]

end
end Kostka.Grading

/- StepProof -/
namespace Kostka.Grading
open OMA.S_mo_496091 Kostka.Normal Finset
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [LinearOrder I] (e : I ≃ Copies n)

lemma target_flip (L E : W n) (m p : ℕ) (hp : p < 2) :
    target L E m p + flipG = target L E m (1-p) := by
  have h : (p : ZMod 2) + 1 = ((1-p : ℕ) : ZMod 2) := by
    interval_cases p <;> decide
  simp [target,flipG,h]

theorem step : Step e := by
  intro L E _ _ _ _ m p b
  have hp : p < 2 := by
    have hb := (mem_filter.mp b.property).2.2
    unfold parity at hb
    omega
  rw [range_encode e _ _ _ _ (by omega), ← target_flip _ _ _ _ hp]
  exact shift_Q e _ _ (atom_layer e b)

theorem dimension_all (n : ℕ) : DimensionFormula n :=
  dimension (labels n) (Units.matrix_laws _) (step _)

theorem every_stretch (lam mu : Fin n → ℕ) (hl : Antitone lam) (he : Antitone mu)
    (r : ℕ) (k : ℤ) (hs : ∑ i, lam i = r * n) (N d : ℕ) :
    sphericalCoeff lam mu r k N d ≤ sphericalCoeff lam mu r k (N+1) d :=
  stretch_of_dimension (dimension_all n) lam mu hl he r k hs N d

end
end Kostka.Grading

theorem OMA.solution : type_of% @OMA.S_mo_496091.main := by
  exact Kostka.Normal.registered_if (fun _ _ ↦ Kostka.Units.matrix_laws _)
    (fun _ _ ↦ Kostka.Grading.step _)
