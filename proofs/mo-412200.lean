import OMAStatements.S_mo_412200

-- Problem: Polynomial invariants of infinite reflection groups
-- Upstream: formal-conjectures statements/mo-412200.lean:0 (declaration OMA.S_mo_412200.main)
-- Credit: @bdilouya

/- A counterexample in dimension 21. The two reflections for each i
   change y_i to -y_i or 2 z_i - y_i respectively. The second also
   adds (z_i - y_i) b_i to x, where the nine b_i are on three lines.

   Historical context. A. E. Veles'ko, Dokl. Akad. Nauk BSSR 30
   (1986), 105-107, gave larger reflection examples. See V. F.
   Ignatenko (1989), pp. 194-196, equation (22) and Lemma 13,
   https://www.mathnet.ru/rus/intg182. The construction below uses
   rational directions on a triangle and proves discreteness directly.
   No claim of historical priority is intended.

   The degree argument is in the tradition of Nagata's examples for
   Hilbert's fourteenth problem. For background on directional degree
   conditions see Sturmfels and Xu, Sagbi bases of Cox-Nagata rings.
   We prove everything here, including the group action, the degree
   bounds and the existence of forms with unbounded degree imbalance.

   Restrict an invariant to y = 0. Every nonzero term of x-degree d
   and z-multidegree k has sum k >= 6d. Equality forces k to be
   constant along each side of the triangle. A finite generating set
   would bound the difference k_01 - k_00 by a fixed multiple of
   sum k - 6d. Interpolation gives invariants violating every such
   bound already when sum k - 6d = 3.
-/

section
namespace Refute
open MvPolynomial
noncomputable section

abbrev A := Fin 3
abbrev J := Fin 3 × Fin 3
abbrev V := Fin 21
abbrev P := MvPolynomial V ℂ
abbrev Form := MvPolynomial A ℂ

def coords : (A ⊕ (J ⊕ J)) ≃ V := Fintype.equivFinOfCardEq (by decide)
def tuple (x : A → ℂ) (y z : J → ℂ) (v : V) : ℂ := Sum.elim x (Sum.elim y z) (coords.symm v)
def value (f : P) (x : A → ℂ) (y z : J → ℂ) := MvPolynomial.eval (tuple x y z) f

def Stable (b : J → A → ℂ) (f : P) : Prop := ∀ (x : A → ℂ) (y z : J → ℂ) (i : J),
  (value f x (Function.update y i (- y i)) z = value f x y z) ∧
  (value f (fun j => x j + (z i - y i) * b i j)
    (Function.update y i (2 * z i - y i)) z = value f x y z)

def Valid (b : J → A → ℂ) (k : J → ℕ) (F : Form) : Prop :=
  ∀ i : J, ∀ x : A → ℂ, (MvPolynomial.aeval
    (fun a => Polynomial.C (x a) + Polynomial.C (b i a) * Polynomial.X) F).natDegree ≤ k i

def rays (i : J) (j : A) : ℂ :=
  if j = i.1 then 0 else if j = i.1 + 1 then 1 else (i.2.val : ℂ) + 2

end
end Refute
end

section
namespace Refute
namespace Reflections

open OMA.S_mo_412200
open Matrix MvPolynomial
noncomputable section

private theorem rankOne_square {n : ℕ} (u t : Fin n → ℂ) (h : t ⬝ᵥ u = -2) :
    (1 + vecMulVec u t) * (1 + vecMulVec u t) = 1 := by
  rw [add_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec, h]
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem rankOne_rank {n : ℕ} (u t : Fin n → ℂ) (i : Fin n) (h : u i * t i ≠ 0) :
    (vecMulVec u t).rank = 1 := by
  refine le_antisymm (rank_vecMulVec_le _ _) ?_
  rw [Nat.succ_le_iff, Matrix.rank, Module.finrank_pos_iff_exists_ne_zero]
  let M := vecMulVec u t
  let x : Fin n → ℂ := Pi.single i 1
  refine ⟨⟨M *ᵥ x, ⟨x, rfl⟩⟩, ?_⟩
  intro he
  have hx : (M *ᵥ Pi.single i 1) i = 0 := congrFun (congrArg Subtype.val he) i
  rw [mulVec_single_one] at hx
  exact h hx

private theorem eval_linSubst {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval v (linSubst n M f) = MvPolynomial.eval (M *ᵥ v) f := by
  change (aeval v : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) (linSubst n M f) =
    (aeval (M *ᵥ v) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) f
  rw [linSubst, comp_aeval_apply]
  congr 2
  funext i
  simp [Matrix.mulVec, dotProduct]

private theorem inv_eval_iff {n : ℕ} (W : Subgroup (GL (Fin n) ℂ))
    (f : MvPolynomial (Fin n) ℂ) :
    f ∈ invariants n W ↔ ∀ g : W, ∀ v : Fin n → ℂ,
      MvPolynomial.eval ((g.val : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) f = MvPolynomial.eval v f := by
  simp only [invariants, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply,
    MvPolynomial.funext_iff, eval_linSubst]

private theorem integer_isolated (k : ℤ) (h : ‖(k : ℂ)‖ < 1) : k = 0 := by
  rw [Complex.norm_intCast] at h
  have : |k| < 1 := by exact_mod_cast h
  obtain ⟨_, _⟩ := abs_lt.mp this
  omega


private abbrev Mat := Matrix V V ℂ
private abbrev Lin := GL V ℂ
private def cy (i : J) := coords (.inr (.inl i))
private def cz (i : J) := coords (.inr (.inr i))

private theorem tuple_y (x : A → ℂ) (y z : J → ℂ) (i : J) :
    tuple x y z (cy i) = y i := by simp [cy, tuple]

private theorem tuple_z (x : A → ℂ) (y z : J → ℂ) (i : J) :
    tuple x y z (cz i) = z i := by simp [cz, tuple]

private theorem as_tuple (v : V → ℂ) :
    ∃ (x : A → ℂ) (y z : J → ℂ), v = tuple x y z := by
  refine ⟨fun j => v (coords (.inl j)), fun i => v (cy i), fun i => v (cz i), ?_⟩
  funext k
  obtain ⟨a, rfl⟩ := coords.surjective k
  rcases a with j | i | i <;> simp [tuple, cy, cz]

private def root (b : J → A → ℂ) (i : J) (d : ℤ) : V → ℂ :=
  tuple (fun j => (d : ℂ) * b i j) (Pi.single i 2) 0

private def covector (i : J) (d : ℤ) : V → ℂ :=
  Pi.single (cz i) (d : ℂ) - Pi.single (cy i) 1

private theorem covector_tuple (i : J) (d : ℤ) (x : A → ℂ) (y z : J → ℂ) :
    covector i d ⬝ᵥ tuple x y z = (d : ℂ) * z i - y i := by
  rw [covector, sub_dotProduct, single_dotProduct, single_dotProduct, tuple_y, tuple_z, one_mul]

private theorem reflection_square (b : J → A → ℂ) (i : J) (d : ℤ) :
    (1 + vecMulVec (root b i d) (covector i d)) *
      (1 + vecMulVec (root b i d) (covector i d)) = 1 := by
  apply rankOne_square
  rw [root, covector_tuple]
  simp

private def reflection (b : J → A → ℂ) (i : J) (d : ℤ) : Lin :=
  ⟨1 + vecMulVec (root b i d) (covector i d), 1 + vecMulVec (root b i d) (covector i d),
   reflection_square b i d, reflection_square b i d⟩

private theorem reflection_pseudo (b : J → A → ℂ) (i : J) (d : ℤ) :
    IsPseudoReflection (reflection b i d) := by
  constructor
  · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ?_⟩
    rw [pow_two]
    exact Units.ext (reflection_square b i d)
  · change (1 + vecMulVec (root b i d) (covector i d) - 1).rank = 1
    rw [add_sub_cancel_left]
    apply rankOne_rank _ _ (cy i)
    have h : cy i ≠ cz i := by simp [cy, cz]
    simp [root, tuple_y, covector, h]

private theorem reflection_apply (b : J → A → ℂ) (i : J) (d : ℤ)
    (x : A → ℂ) (y z : J → ℂ) :
    (reflection b i d : Mat) *ᵥ tuple x y z =
      tuple (fun j => x j + (d : ℂ) * ((d : ℂ) * z i - y i) * b i j)
        (Function.update y i (2 * (d : ℂ) * z i - y i)) z := by
  change (1 + vecMulVec (root b i d) (covector i d)) *ᵥ tuple x y z = _
  rw [add_mulVec, one_mulVec, vecMulVec_mulVec, covector_tuple]
  funext k
  rw [Pi.add_apply, Pi.smul_apply, op_smul_eq_mul]
  obtain ⟨a, rfl⟩ := coords.surjective k
  simp only [root, tuple, Equiv.symm_apply_apply]
  rcases a with j | l | l
  · change x j + ((d : ℂ) * b i j) * ((d : ℂ) * z i - y i) =
      x j + (d : ℂ) * ((d : ℂ) * z i - y i) * b i j
    ring
  · change y l + (Pi.single i 2 : J → ℂ) l * ((d : ℂ) * z i - y i) =
      Function.update y i (2 * (d : ℂ) * z i - y i) l
    by_cases hl : l = i
    · subst l
      simp
      ring
    · rw [Pi.single_eq_of_ne hl, Function.update_of_ne hl, zero_mul, add_zero]
  · change z l + 0 * ((d : ℂ) * z i - y i) = z l
    rw [zero_mul, add_zero]

private def bit (a : Bool) : ℤ := if a then 1 else 0

private def generators (b : J → A → ℂ) : Set Lin :=
  Set.range fun p : J × Bool => reflection b p.1 (bit p.2)

private def group (b : J → A → ℂ) : Subgroup Lin :=
  Subgroup.closure (generators b)

private theorem generated (b : J → A → ℂ) :
    ∃ S : Finset Lin, (∀ s ∈ S, IsPseudoReflection s) ∧
      group b = Subgroup.closure (S : Set Lin) := by
  classical
  have ht : (generators b).Finite := Set.finite_range _
  refine ⟨ht.toFinset, ?_, by rw [Set.Finite.coe_toFinset]; rfl⟩
  intro s hs
  rw [Set.Finite.mem_toFinset] at hs
  obtain ⟨⟨i, a⟩, rfl⟩ := hs
  exact reflection_pseudo _ _ _

private theorem group_induction (b : J → A → ℂ) {R : Lin → Prop} (ho : R 1)
    (hs : ∀ (i : J) (a : Bool) (g : Lin), R g → R (reflection b i (bit a) * g))
    {g : Lin} (hg : g ∈ group b) : R g := by
  change g ∈ Subgroup.closure (generators b) at hg
  refine Subgroup.closure_induction_left (p := fun g _ => R g) ho ?_ ?_ hg
  · rintro _ ⟨⟨i, a⟩, rfl⟩ h _ ih
    exact hs i a h ih
  · rintro _ ⟨⟨i, a⟩, rfl⟩ h _ ih
    have hh : (reflection b i (bit a))⁻¹ = reflection b i (bit a) := Units.ext rfl
    change R ((reflection b i (bit a))⁻¹ * h)
    rw [hh]
    exact hs i a h ih

/- Each generator changes only one pair of parameters. Its effect on that
coordinate is (e, k) ↦ (-e, d-k). The quadratic correction to x therefore
telescopes along any word. -/
private def yAct (e k : J → ℤ) (y z : J → ℂ) (i : J) : ℂ :=
  (e i : ℂ) * y i + 2 * (k i : ℂ) * z i

private def shift (b : J → A → ℂ) (e k : J → ℤ) (y z : J → ℂ) (j : A) (i : J) : ℂ :=
  (k i : ℂ) * ((e i : ℂ) * y i + (k i : ℂ) * z i) * b i j

private def xAct (b : J → A → ℂ) (e k : J → ℤ) (x : A → ℂ) (y z : J → ℂ) (j : A) : ℂ :=
  x j + ∑ i, shift b e k y z j i

private theorem yAct_step (e k : J → ℤ) (y z : J → ℂ) (i : J) (d : ℤ) :
    Function.update (yAct e k y z) i (2 * (d : ℂ) * z i - yAct e k y z i) =
    yAct (Function.update e i (-e i)) (Function.update k i (d - k i)) y z := by
  funext l
  by_cases h : l = i
  · subst l
    simp [yAct]
    ring
  · simp [yAct, h]

private theorem xAct_step (b : J → A → ℂ) (e k : J → ℤ) (x : A → ℂ) (y z : J → ℂ)
    (i : J) (d : ℤ) :
    (fun j => xAct b e k x y z j + (d : ℂ) * ((d : ℂ) * z i - yAct e k y z i) * b i j) =
    xAct b (Function.update e i (-e i)) (Function.update k i (d - k i)) x y z := by
  funext j
  let e' := Function.update e i (-e i)
  let k' := Function.update k i (d - k i)
  have hsum : (∑ l ∈ Finset.univ.erase i, shift b e' k' y z j l) =
      ∑ l ∈ Finset.univ.erase i, shift b e k y z j l := by
    refine Finset.sum_congr rfl ?_
    intro l hl
    have h := (Finset.mem_erase.mp hl).1
    simp [shift, e', k', h]
  have hshift : shift b e' k' y z j i =
      shift b e k y z j i + (d : ℂ) * ((d : ℂ) * z i - yAct e k y z i) * b i j := by
    simp [shift, e', k', yAct]
    ring
  change x j + (∑ l, shift b e k y z j l) + _ = x j + (∑ l, shift b e' k' y z j l)
  rw [← Finset.add_sum_erase _ (shift b e k y z j) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (shift b e' k' y z j) (Finset.mem_univ i), hsum, hshift]
  ring

private theorem id_action (b : J → A → ℂ) (x : A → ℂ) (y z : J → ℂ) :
    tuple (xAct b 1 0 x y z) (yAct 1 0 y z) z = tuple x y z := by
  have hx : xAct b 1 0 x y z = x := by funext j; simp [xAct, shift]
  have hy : yAct 1 0 y z = y := by funext i; simp [yAct]
  rw [hx, hy]

private theorem normal (b : J → A → ℂ) (g : Lin) (hg : g ∈ group b) :
    ∃ e k : J → ℤ, ∀ (x : A → ℂ) (y z : J → ℂ),
      (g : Mat) *ᵥ tuple x y z = tuple (xAct b e k x y z) (yAct e k y z) z := by
  refine group_induction b (R := fun g => ∃ e k : J → ℤ, ∀ (x : A → ℂ) (y z : J → ℂ),
    (g : Mat) *ᵥ tuple x y z = tuple (xAct b e k x y z) (yAct e k y z) z) ?_ ?_ hg
  · refine ⟨1, 0, ?_⟩
    intro x y z
    simp [id_action]
  · intro i a g ih
    obtain ⟨e, k, h⟩ := ih
    refine ⟨Function.update e i (-e i), Function.update k i (bit a - k i), ?_⟩
    intro x y z
    rw [Units.val_mul, ← mulVec_mulVec, h, reflection_apply, xAct_step, yAct_step]

private theorem discrete (b : J → A → ℂ) : DiscreteTopology (group b) := by
  let T : group b → Mat := fun g => g.val.val
  have hc : Continuous T := Units.continuous_val.comp continuous_subtype_val
  let f : (V → ℂ) → J → group b → ℂ := fun v i g => (T g *ᵥ v) (cy i)
  have hf (v : V → ℂ) (i : J) : Continuous (f v i) :=
    (continuous_apply (cy i)).comp (hc.matrix_mulVec (continuous_const (y := v)))
  let U : J → Set (group b) := fun i =>
    {g | ‖f (tuple 0 1 0) i g - 1‖ < 1} ∩ {g | ‖f (tuple 0 0 1) i g‖ < 1}
  have hu (i : J) : IsOpen (U i) :=
    (isOpen_lt (((hf _ i).sub continuous_const).norm) continuous_const).inter
      (isOpen_lt (hf _ i).norm continuous_const)
  have hu1 : (⋂ i, U i) = {1} := by
    ext g
    rw [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨e, k, hact⟩ := normal b g.val g.property
      have he : e = 1 := by
        funext i
        have h1 := (h i).1
        change ‖((g.val : Mat) *ᵥ tuple 0 1 0) (cy i) - 1‖ < 1 at h1
        rw [hact, tuple_y] at h1
        have h0 : e i - 1 = 0 := integer_isolated _ (by simpa [yAct] using h1)
        exact sub_eq_zero.mp h0
      have hk : k = 0 := by
        funext i
        have h1 := (h i).2
        change ‖((g.val : Mat) *ᵥ tuple 0 0 1) (cy i)‖ < 1 at h1
        rw [hact, tuple_y] at h1
        have h0 : 2 * k i = 0 := integer_isolated _ (by simpa [yAct] using h1)
        exact (mul_eq_zero.mp h0).resolve_left (by decide)
      subst e k
      apply Subtype.ext
      apply Units.ext
      apply Matrix.mulVec_injective
      funext v
      obtain ⟨x, y, z, rfl⟩ := as_tuple v
      change (g.val : Mat) *ᵥ tuple x y z = (1 : Mat) *ᵥ tuple x y z
      rw [hact, one_mulVec, id_action]
    · rintro rfl i
      change ‖((1 : Mat) *ᵥ tuple 0 1 0) (cy i) - 1‖ < 1 ∧
        ‖((1 : Mat) *ᵥ tuple 0 0 1) (cy i)‖ < 1
      simp [tuple_y]
  apply discreteTopology_of_isOpen_singleton_one
  rw [← hu1]
  exact isOpen_iInter_of_finite hu

private theorem stable_iff (b : J → A → ℂ) (f : P) :
    f ∈ invariants 21 (group b) ↔ Stable b f := by
  rw [inv_eval_iff]
  constructor
  · intro hf x y z i
    have hg (a : Bool) : reflection b i (bit a) ∈ group b :=
      Subgroup.subset_closure (k := generators b) (show reflection b i (bit a) ∈ generators b from
        ⟨(i, a), rfl⟩)
    have hh (a : Bool) :
        MvPolynomial.eval ((reflection b i (bit a) : Mat) *ᵥ tuple x y z) f =
        MvPolynomial.eval (tuple x y z) f :=
      hf ⟨_, hg a⟩ _
    constructor
    · simpa [reflection_apply, bit, value] using hh false
    · simpa [reflection_apply, bit, value] using hh true
  · intro hf g
    have hstep (i : J) (a : Bool) (v : V → ℂ) :
        MvPolynomial.eval ((reflection b i (bit a) : Mat) *ᵥ v) f = MvPolynomial.eval v f := by
      obtain ⟨x, y, z, rfl⟩ := as_tuple v
      cases a
      · simpa [reflection_apply, bit, value] using (hf x y z i).1
      · simpa [reflection_apply, bit, value] using (hf x y z i).2
    refine group_induction b
      (R := fun g => ∀ v : V → ℂ, MvPolynomial.eval ((g : Mat) *ᵥ v) f = MvPolynomial.eval v f)
      ?_ ?_ g.property
    · intro v
      simp
    · intro i a h ih v
      rw [Units.val_mul, ← mulVec_mulVec, hstep, ih]

end
end Reflections

open OMA.S_mo_412200

/-- The reflected generators act by integral sign changes and shears on the
last eighteen coordinates. These determine the correction to the first three. -/
theorem witness (b : J → A → ℂ) :
    ∃ W : Subgroup (GL (Fin 21) ℂ), DiscreteTopology W ∧
      (∃ S : Finset (GL (Fin 21) ℂ), (∀ s ∈ S, IsPseudoReflection s) ∧
        W = Subgroup.closure (S : Set (GL (Fin 21) ℂ))) ∧
      ∀ f : P, f ∈ invariants 21 W ↔ Stable b f :=
  ⟨Reflections.group b, Reflections.discrete b, Reflections.generated b, Reflections.stable_iff b⟩

end Refute
end

section
namespace Refute
open MvPolynomial
noncomputable section

/-- Along one coordinate pair, the product of the two reflections is
    translation by 1 in a polynomial family. -/
def shiftX (b : J → A → ℂ) (i : J) (x : A → ℂ) (y z : J → ℂ) (t : ℂ) : A → ℂ :=
  fun a => x a + (t * y i + t ^ 2 * z i) * b i a

def shiftY (i : J) (y z : J → ℂ) (t : ℂ) : J → ℂ :=
  Function.update y i (y i + 2 * t * z i)

theorem Stable.nat_shift {b : J → A → ℂ} {f : P} (h : Stable b f)
    (i : J) (x : A → ℂ) (y z : J → ℂ) (n : ℕ) :
    value f (shiftX b i x y z n) (shiftY i y z n) z = value f x y z := by
  induction n with
  | zero => unfold shiftX shiftY; simp
  | succ n ih =>
    let u := shiftX b i x y z n
    let v := shiftY i y z n
    have e := (h u (Function.update v i (-v i)) z i).2.trans ((h u v z i).1.trans ih)
    rw [Function.update_self, Function.update_idem] at e
    refine Eq.trans ?_ e
    congr 1
    · funext a
      simp [u, v, shiftX, shiftY]
      ring
    · simp only [v, shiftY, Function.update_self, Function.update_idem, Nat.cast_succ]
      congr 1
      ring

def orbitPolys (b : J → A → ℂ) (i : J) (x : A → ℂ) (y z : J → ℂ)
    (v : V) : Polynomial ℂ :=
  let c := Polynomial.C (R := ℂ)
  let t := Polynomial.X (R := ℂ)
  Sum.elim (fun a => c (x a) + (t * c (y i) + t ^ 2 * c (z i)) * c (b i a))
    (Sum.elim (fun j => if j = i then c (y i) + 2 * t * c (z i) else c (y j))
              (fun j => c (z j))) (coords.symm v)

theorem eval_orbit (b : J → A → ℂ) (i : J) (x : A → ℂ) (y z : J → ℂ) (t : ℂ) (f : P) :
    Polynomial.eval t (aeval (orbitPolys b i x y z) f) =
      value f (shiftX b i x y z t) (shiftY i y z t) z := by
  have e : (Polynomial.evalRingHom t).comp (aeval (R := ℂ) (orbitPolys b i x y z)).toRingHom =
      MvPolynomial.eval (tuple (shiftX b i x y z t) (shiftY i y z t) z) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_X, eval_X, Polynomial.coe_evalRingHom, orbitPolys, tuple]
      rcases coords.symm v with a | (j | j)
      · simp [shiftX]; left; ring
      · by_cases hj : j = i
        · subst j
          simp only [Sum.elim_inl, Sum.elim_inr, ↓reduceIte, shiftY, Function.update_self,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_ofNat]
        · simp only [Sum.elim_inl, Sum.elim_inr, if_neg hj, shiftY, Function.update_of_ne hj,
            Polynomial.eval_C]
      · simp
  exact DFunLike.congr_fun e f

/-- The action of every complex parameter follows from the discrete generators. -/
theorem Stable.shift {b : J → A → ℂ} {f : P} (h : Stable b f)
    (i : J) (x : A → ℂ) (y z : J → ℂ) (t : ℂ) :
    value f (shiftX b i x y z t) (shiftY i y z t) z = value f x y z := by
  have e : aeval (R := ℂ) (orbitPolys b i x y z) f = Polynomial.C (value f x y z) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    exact (eval_orbit b i x y z n f).trans ((h.nat_shift i x y z n).trans
      (Polynomial.eval_C.symm))
  rw [← eval_orbit, e, Polynomial.eval_C]

theorem Stable.on_axis {b : J → A → ℂ} {f : P} (h : Stable b f)
    (i : J) (x : A → ℂ) (z : J → ℂ) (t : ℂ) :
    value f x (Function.update 0 i (2*t*z i)) z =
      value f (fun a => x a - t^2*z i*b i a) 0 z := by
  have e := h.shift i (fun a => x a - t^2*z i*b i a) 0 z t
  unfold shiftX shiftY at e
  simpa using e

end
end Refute
end

section
namespace Refute
open MvPolynomial
noncomputable section

abbrev E := Option J →₀ ℕ

def slice : P →+* MvPolynomial (Option J) Form :=
  eval₂Hom (C.comp C)
    (fun v => Sum.elim (fun a => C (X a) * X none)
      (Sum.elim (fun _ => 0) (fun j => X (some j))) (coords.symm v))

theorem eval_slice (f : P) (x : A → ℂ) (u : Option J → ℂ) :
    eval u (MvPolynomial.map (eval x) (slice f)) =
      value f (fun a => u none * x a) 0 (fun j => u (some j)) := by
  have h : (eval u).comp ((MvPolynomial.map (eval x)).comp slice) =
      eval (tuple (fun a => u none * x a) 0 (fun j => u (some j))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [slice]
    · intro v
      simp only [RingHom.comp_apply, slice, eval₂Hom_X', eval_X, tuple]
      rcases coords.symm v with a | (j | j) <;> simp [mul_comm]
  exact DFunLike.congr_fun h f

theorem hom_slice (f : P) (e : E) :
    (coeff e (slice f)).IsHomogeneous (e none) := by
  induction f using MvPolynomial.induction_on generalizing e with
  | C r =>
    rw [slice, eval₂Hom_C, RingHom.comp_apply, coeff_C]
    split
    · subst e
      exact isHomogeneous_C _ _
    · exact isHomogeneous_zero _ _ _
  | add p q hp hq =>
    rw [map_add, coeff_add]
    exact (hp e).add (hq e)
  | mul_X p v hp =>
    have hv : slice (X v) = Sum.elim (fun a => C (X a) * X none)
        (Sum.elim (fun _ => 0) (fun j => X (some j))) (coords.symm v) := by
      rw [slice, eval₂Hom_X']
    rw [map_mul, hv]
    rcases coords.symm v with a | (j | j)
    · rw [Sum.elim_inl, ← mul_assoc, coeff_mul_X']
      split
      · rename_i hn
        rw [mul_comm (slice p), coeff_C_mul]
        have h := (isHomogeneous_X ℂ a).mul (hp (e - Finsupp.single none 1))
        have he : 1 + (e - Finsupp.single none 1 : E) none = e none := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          have := Finsupp.mem_support_iff.mp hn
          omega
        rw [he] at h
        exact h
      · exact isHomogeneous_zero _ _ _
    · rw [Sum.elim_inr, Sum.elim_inl, mul_zero, coeff_zero]
      exact isHomogeneous_zero _ _ _
    · rw [Sum.elim_inr, Sum.elim_inr, coeff_mul_X']
      split
      · have h := hp (e - Finsupp.single (some j) 1)
        have he : (e - Finsupp.single (some j) 1 : E) none = e none := by
          rw [Finsupp.tsub_apply]
          simp
        rw [he] at h
        exact h
      · exact isHomogeneous_zero _ _ _

private lemma form_scale {F : Form} {d : ℕ} (hd : F.IsHomogeneous d)
    (c : ℂ) (x : A → ℂ) :
    eval (fun a => c * x a) F = c^d * eval x F := by
  rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial, eval_monomial, hd.degree_eq_sum_deg_support hm]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem get_slice (f : P) (F : Form) (d : ℕ) (k : J → ℕ) (hd : F.IsHomogeneous d)
    (hn : F ≠ 0) (he : ∀ (x : A → ℂ) (z : J → ℂ),
      value f x 0 z = (∏ i, z i ^ k i) * eval x F) :
    ∃ e : E, e ∈ (slice f).support ∧ e none = d ∧ ∀ j, e (some j) = k j := by
  let e : E := Finsupp.equivFunOnFinite.symm (fun o => o.elim d k)
  have en : e none = d := by simp [e]
  have es (j : J) : e (some j) = k j := by simp [e]
  have h : slice f = monomial e F := by
    apply MvPolynomial.ext
    intro m
    apply MvPolynomial.funext
    intro x
    rw [← coeff_map, ← coeff_map]
    apply congrArg (coeff m)
    apply MvPolynomial.funext
    intro u
    rw [eval_slice, he, form_scale hd (u none) x, map_monomial, eval_monomial,
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_option]
    simp only [en, es]
    ring
  refine ⟨e, ?_, en, es⟩
  rw [h, mem_support_iff, coeff_monomial, if_pos rfl]
  exact hn

end
end Refute
end

section
namespace Refute
open MvPolynomial
noncomputable section

abbrev ProbeRing := MvPolynomial (Option J) (Polynomial ℂ)

/-- Introduce the same weight for y and the parameter of motion along a single axis. -/
def probe (i : J) (x : A → ℂ) : P →+* ProbeRing :=
  eval₂Hom (C.comp Polynomial.C) (fun v => Sum.elim
    (fun a => C (Polynomial.C (x a)) * X none ^ 2)
    (Sum.elim (fun j => if j = i then C (2 * Polynomial.X) * X none * X (some i) else 0)
      (fun j => X (some j) ^ 2)) (coords.symm v))

def Tame (i : J) (p : ProbeRing) : Prop :=
  ∀ e : E, (coeff e p).natDegree ≤ e (some i)

lemma Tame.inc {i : J} {p : ProbeRing} (h : Tame i p) (j : Option J) :
    Tame i (p * X j) := by
  intro e
  rw [coeff_mul_X']
  split
  · refine (h _).trans ?_
    rw [Finsupp.tsub_apply]
    exact Nat.sub_le _ _
  · simp

lemma Tame.scale {i : J} {p : ProbeRing} (h : Tame i p) (c : ℂ) :
    Tame i (C (Polynomial.C c) * p) := by
  intro e
  rw [coeff_C_mul]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (h e)

lemma Tame.raise {i : J} {p : ProbeRing} (h : Tame i p) :
    Tame i (C (2 * Polynomial.X) * (p * X (some i))) := by
  intro e
  rw [coeff_C_mul, coeff_mul_X']
  split
  · rename_i hm
    apply Polynomial.natDegree_mul_le.trans
    have d : (2 * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have q := h (e - Finsupp.single (some i) 1)
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at q
    rw [Finsupp.mem_support_iff] at hm
    omega
  · simp

theorem probe_bound (i : J) (x : A → ℂ) (f : P) : Tame i (probe i x f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro e
    rw [probe, eval₂Hom_C, RingHom.comp_apply, coeff_C]
    split <;> simp
  | add p q hp hq =>
    intro e
    rw [map_add, coeff_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (hp e) (hq e))
  | mul_X p v hp =>
    rw [map_mul]
    conv =>
      arg 2
      rhs
      unfold probe
      rw [eval₂Hom_X']
    rcases coords.symm v with a | (j | j)
    · simp only [Sum.elim_inl, pow_two]
      rw [mul_left_comm, ← mul_assoc (probe i x p)]
      exact ((hp.inc none).inc none).scale _
    · simp only [Sum.elim_inl, Sum.elim_inr]
      split
      · rw [mul_left_comm, mul_right_comm]
        exact hp.raise.inc none
      · intro e
        simp
    · simp only [Sum.elim_inr, pow_two]
      rw [← mul_assoc]
      exact (hp.inc _).inc _

lemma eval_probe (i : J) (x : A → ℂ) (f : P) (t : ℂ) (u : Option J → ℂ) :
    eval u (map (Polynomial.evalRingHom t) (probe i x f)) =
    value f (fun a => u none ^ 2 * x a) (Function.update 0 i (2 * t * u none * u (some i)))
      (fun j => u (some j) ^ 2) := by
  have e : (eval u).comp ((map (Polynomial.evalRingHom t)).comp (probe i x)) =
      eval (tuple (fun a => u none ^ 2 * x a) (Function.update 0 i (2 * t * u none * u (some i)))
        (fun j => u (some j) ^ 2)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [probe, Polynomial.coe_evalRingHom]
    · intro v
      simp only [RingHom.comp_apply, probe, eval₂Hom_X', eval_X, tuple]
      rcases coords.symm v with a | (j | j)
      · simp only [Sum.elim_inl, map_mul, map_C, map_X, map_pow, eval_C, eval_X,
          Polynomial.coe_evalRingHom, Polynomial.eval_C]
        exact mul_comm _ _
      · by_cases hj : j = i
        · subst j
          simp only [Sum.elim_inr, Sum.elim_inl, ↓reduceIte, map_mul, map_C, map_X,
            eval_C, eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_ofNat,
            Polynomial.eval_X, Function.update_self]
        · simp only [Sum.elim_inr, Sum.elim_inl, if_neg hj, map_zero, Function.update_of_ne hj,
            Pi.zero_apply]
      · simp only [Sum.elim_inr, map_pow, map_X, eval_X]
  exact DFunLike.congr_fun e f

end
end Refute
end

section
namespace Refute
open MvPolynomial
noncomputable section

/-- Rescale the coordinates. A shift on the i-th axis then becomes a
    quadratic change of the argument of the restricted form. -/
theorem Stable.probe_eq {b : J → A → ℂ} {f : P} (h : Stable b f)
    (i : J) (x : A → ℂ) (t : ℂ) :
    map (Polynomial.evalRingHom t) (probe i x f) =
    expand 2 (map (eval (fun a => x a - t^2 * b i a)) (slice f)) := by
  apply MvPolynomial.funext_set (fun _ => (Set.univ : Set ℂ) \ {0})
    (fun _ => Set.infinite_univ.sdiff (Set.finite_singleton 0))
  intro u hu
  have hn : u (some i) ≠ 0 := (hu (some i) (Set.mem_univ _)).2
  rw [eval_probe, eval_expand, eval_slice]
  let k := t * u none / u (some i)
  have hs : 2 * t * u none * u (some i) = 2*k*u (some i)^2 := by
    unfold k
    field_simp
  have hx : (fun a => u none ^ 2 * x a - k ^ 2 * u (some i) ^ 2 * b i a) =
      fun a => (u ^ 2) none * (x a - t ^ 2 * b i a) := by
    funext a
    rw [Pi.pow_apply]
    unfold k
    field_simp
  rw [hs, ← hx]
  exact h.on_axis i _ (fun j => u (some j)^2) k

theorem Stable.valid {b : J → A → ℂ} {f : P} (h : Stable b f)
    (e : E) : Valid b (fun j => e (some j)) (coeff e (slice f)) := by
  intro i x
  let q := aeval (R := ℂ) (fun a => Polynomial.C (x a) + Polynomial.C (b i a) *
    Polynomial.X) (coeff e (slice f))
  have hf : coeff (2 • e) (probe i x f) = q.comp (-Polynomial.X ^ 2) := by
    apply Polynomial.funext
    intro t
    have c := congrArg (coeff (2 • e)) (h.probe_eq i x t)
    rw [coeff_map, coeff_expand_smul 2 (by decide), coeff_map] at c
    rw [Polynomial.eval_comp]
    change (Polynomial.evalRingHom t) _ = _
    rw [c]
    let r : ℂ := Polynomial.eval t (-Polynomial.X ^ 2)
    have eq : (Polynomial.evalRingHom r).comp (aeval (R := ℂ)
        (fun a => Polynomial.C (x a) + Polynomial.C (b i a) * Polynomial.X)).toRingHom =
        eval (fun a => x a - t^2*b i a) := by
      apply MvPolynomial.ringHom_ext
      · intro d
        simp [Polynomial.algebraMap_eq, Polynomial.coe_evalRingHom]
      · intro a
        simp [Polynomial.coe_evalRingHom, r]
        ring
    exact (DFunLike.congr_fun eq (coeff e (slice f))).symm
  have bound := probe_bound i x f (2 • e)
  rw [hf, Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow,
    Finsupp.smul_apply, smul_eq_mul] at bound
  change q.natDegree ≤ e (some i)
  omega

end
end Refute
end

section
noncomputable section
namespace Refute
namespace Bound

open MvPolynomial

variable {F : Form} {k : J → ℕ} {d : ℕ}

/-- A symbolic initial point permits cancellation before specializing. -/
def generic (b : A → ℂ) : Form →+* Polynomial Form :=
  eval₂Hom (Polynomial.C.comp C) fun a =>
    Polynomial.C (X a) + Polynomial.C (C (b a)) * Polynomial.X

def line (x b : A → ℂ) : Form →ₐ[ℂ] Polynomial ℂ :=
  aeval fun a => Polynomial.C (x a) + Polynomial.C (b a) * Polynomial.X

lemma specialize (x b : A → ℂ) (F : Form) :
    Polynomial.map (eval x) (generic b F) = line x b F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [generic, line, Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, hp, map_mul]
    simp [generic, line]

lemma valid_iff : Valid rays k F ↔ ∀ i, (generic (rays i) F).natDegree ≤ k i := by
  constructor
  · intro hv i
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← Polynomial.coeff_map, specialize]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hv i x) hm)
  · intro hv i x
    change (line x (rays i) F).natDegree ≤ _
    rw [← specialize]
    exact Polynomial.natDegree_map_le.trans (hv i)

lemma generic_ne_zero (b : A → ℂ) (hn : F ≠ 0) : generic b F ≠ 0 := by
  have e : Polynomial.eval 0 (generic b F) = F := by
    clear hn
    induction F using MvPolynomial.induction_on with
    | C a => simp [generic]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp]
      simp [generic]
  intro h
  exact hn (by rw [← e, h, Polynomial.eval_zero])

def cost (r : A) (i : J) : ℕ := if r = i.1 then 0 else 1

lemma ray_ne (r : A) (i : J) (h : r ≠ i.1) : rays i r ≠ 0 := by
  simp only [rays, h, if_false]
  split
  · exact one_ne_zero
  · exact_mod_cast (show i.2.val + 2 ≠ 0 by omega)

lemma generic_deg_X (r : A) (i : J) : (generic (rays i) (X r)).natDegree = cost r i := by
  simp only [generic, eval₂Hom_X', Polynomial.natDegree_C_add, cost]
  split
  · rename_i h
    simp [rays, h]
  · rename_i h
    exact Polynomial.natDegree_C_mul_X _ (C_ne_zero.mpr (ray_ne r i h))

lemma peel (r : A) (hn : F ≠ 0) (hv : Valid rays k (X r * F)) :
    (∀ i, cost r i ≤ k i) ∧ Valid rays (fun i => k i - cost r i) F := by
  rw [valid_iff] at hv
  rw [valid_iff]
  have h (i : J) : cost r i + (generic (rays i) F).natDegree ≤ k i := by
    specialize hv i
    rw [map_mul, Polynomial.natDegree_mul (generic_ne_zero _ (X_ne_zero r))
      (generic_ne_zero _ hn), generic_deg_X] at hv
    exact hv
  constructor <;> intro i <;> specialize h i <;> omega

lemma peel_hom (r : A) (hd : (X r * F).IsHomogeneous (d + 1)) :
    F.IsHomogeneous d := by
  intro m hm
  have h := hd (show coeff (Finsupp.single r 1 + m) (X r * F) ≠ 0 by rwa [coeff_X_mul])
  rw [map_add, Finsupp.weight_single] at h
  simp at h
  omega

lemma eval_line (x b : A → ℂ) (F : Form) (t : ℂ) :
    (line x b F).eval t = eval (fun a => x a + b a * t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [line, Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp [line]

lemma scale (hd : F.IsHomogeneous d) (x : A → ℂ) (c : ℂ) :
    eval (fun a => c * x a) F = c ^ d * eval x F := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hd.degree_eq_sum_deg_support hm]
  ring

lemma line_deg (hd : F.IsHomogeneous d) (x b : A → ℂ) :
    (line x b F).natDegree ≤ d := by
  unfold line
  rw [aeval_eq_eval₂Hom]
  change Polynomial.natDegree (R := ℂ) (eval₂ _ _ F) ≤ _
  rw [eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [hd.degree_eq_sum_deg_support hm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_C_add]
  exact (Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans
    Polynomial.natDegree_X_le)).trans (by simp)

lemma flip_line (hd : F.IsHomogeneous d) (x b : A → ℂ) :
    Polynomial.reflect d (line x b F) = line b x F := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℂ))
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X]
  by_cases ht : t = 0
  · simp [ht]
  congr 1
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have e := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ d (line x b F)
    (line_deg hd _ _)
  rw [Polynomial.eval₂_id, Polynomial.eval₂_id, invOf_eq_inv, inv_inv, eval_line] at e
  apply mul_right_cancel₀ (pow_ne_zero d (inv_ne_zero ht))
  rw [e, eval_line, mul_comm _ ((t⁻¹)^d), ← scale hd]
  congr 2
  funext i
  field_simp
  ring

def e (a : A) (b : A) : ℂ := if b = a then 1 else 0

def edge (a : A) (F : Form) := line (e (a+1)) (e (a+2)) F

def root (j : A) : ℂ := j.val + 2

lemma ray_eq (a j i : A) :
    rays (a,j) i = e (a+1) i + e (a+2) i * root j := by
  have h : (i = a ∧ i ≠ a+1 ∧ i ≠ a+2) ∨
           (i ≠ a ∧ i = a+1 ∧ i ≠ a+2) ∨ (i ≠ a ∧ i ≠ a+1 ∧ i = a+2) := by
    revert i a
    decide
  unfold rays e
  dsimp only
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · rw [if_pos h1, if_neg h2, if_neg h3, zero_mul, zero_add]
  · rw [if_neg h1, if_pos h2, if_pos h2, if_neg h3, zero_mul, add_zero]
  · rw [if_neg h1, if_neg h2, if_neg h2, if_pos h3, one_mul, zero_add, root]

lemma shift (a j : A) (F : Form) :
    (edge a F).comp (Polynomial.X + Polynomial.C (root j)) =
    line (rays (a,j)) (e (a+2)) F := by
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    edge, eval_line, eval_line]
  congr 2
  funext i
  rw [ray_eq]
  ring

lemma root_pow (hd : F.IsHomogeneous d) (hv : Valid rays k F) (a j : A) :
    (Polynomial.X - Polynomial.C (root j)) ^ (d - k (a,j)) ∣ edge a F := by
  rw [Polynomial.X_sub_C_pow_dvd_iff, shift, ← flip_line hd, Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hv (a,j) (e (a+2))).trans_lt (by omega))

lemma dvd_if_vanish (r : A) (h : ∀ x : A → ℂ, x r = 0 → eval x F = 0) : X r ∣ F := by
  let mask : Form →ₐ[ℂ] Form := aeval fun i => if i = r then 0 else X i
  have hv : mask F = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← h (fun i => if i = r then 0 else x i) (by simp)]
    clear h
    induction F using MvPolynomial.induction_on with
    | C a => simp [mask]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, map_mul]
      by_cases hi : i = r <;> simp [mask, hi]
  suffices X r ∣ F - mask F by simpa [hv] using this
  clear h hv
  induction F using MvPolynomial.induction_on with
  | C a => simp [mask]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul]
    by_cases hi : i = r
    · simp [mask, hi]
    · have hx : mask (X i) = X i := by simp [mask, hi]
      rw [hx, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

lemma edge_dvd (hd : F.IsHomogeneous d) (r : A) (h : edge r F = 0) : X r ∣ F := by
  apply dvd_if_vanish
  intro x hx
  have eq : ∀ i : A, x i = x (r+1) * e (r+1) i + x (r+2) * e (r+2) i := by
    intro i
    have h' : (i = r ∧ i ≠ r+1 ∧ i ≠ r+2) ∨
              (i = r+1 ∧ i ≠ r+2) ∨ (i ≠ r+1 ∧ i = r+2) := by
      revert i
      exact (by decide : ∀ r i : A, (i = r ∧ i ≠ r+1 ∧ i ≠ r+2) ∨
        (i = r+1 ∧ i ≠ r+2) ∨ (i ≠ r+1 ∧ i = r+2)) r
    unfold e
    rcases h' with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [if_neg h2, if_neg h3, h1, hx, mul_zero, mul_zero, zero_add]
    · rw [if_pos h1, if_neg h2, h1, mul_one, mul_zero, add_zero]
    · rw [if_neg h1, if_pos h2, h2, mul_one, mul_zero, zero_add]
  by_cases hx1 : x (r+1) = 0
  · have hz : line (e (r+2)) (e (r+1)) F = 0 := by
      rw [← flip_line hd, ← edge, h, Polynomial.reflect_zero]
    have he : eval (e (r+2)) F = 0 := by
      simpa [eval_line] using congrArg (Polynomial.eval 0) hz
    have hx' : x = fun i => x (r+2) * e (r+2) i := by
      funext i
      exact (eq i).trans (by rw [hx1, zero_mul, zero_add])
    conv_lhs => arg 1; rw [hx']
    rw [scale hd, he, mul_zero]
  · let t := x (r+2) / x (r+1)
    have hx' : x = fun i => x (r+1) * (e (r+1) i + e (r+2) i * t) := by
      funext i
      refine (eq i).trans ?_
      unfold t
      field_simp
    conv_lhs => arg 1; rw [hx']
    rw [scale hd, ← eval_line, ← edge, h, Polynomial.eval_zero, mul_zero]

lemma root_inj : Function.Injective root := by
  intro i j h
  apply Fin.ext
  unfold root at h
  exact_mod_cast add_right_cancel h

def factors (m : A → ℕ) : Polynomial ℂ :=
  ∏ j, (Polynomial.X - Polynomial.C (root j)) ^ m j

lemma factors_deg (m : A → ℕ) : (factors m).natDegree = ∑ j, m j := by
  unfold factors
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ =>
    (Polynomial.monic_X_sub_C (root j)).pow _)]
  simp

lemma factors_monic (m : A → ℕ) : (factors m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => (Polynomial.monic_X_sub_C (root j)).pow _

lemma factors_norm (m : A → ℕ) (hm : 0 < ∑ j, m j) :
    1 < ‖(factors m).eval 0‖ := by
  have hr (j : A) : 2 ≤ ‖root j‖ := by
    rw [show root j = ((j.val+2 : ℕ) : ℂ) by simp [root], Complex.norm_natCast]
    simp
  unfold factors
  rw [Polynomial.eval_prod, norm_prod]
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    zero_sub, norm_pow, norm_neg]
  refine lt_of_lt_of_le (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hm.ne') ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun j _ => by positivity)
    fun j _ => pow_le_pow_left₀ (by norm_num) (hr j) _

def loss (d : ℕ) (k : J → ℕ) (a j : A) := d - k (a,j)

/-- A nonzero side restriction has degree at least the sum of the three
forced multiplicities. Saturation forces a strict drop in vertex norms. -/
lemma edge_bound (hd : F.IsHomogeneous d) (hp : 0 < d) (hv : Valid rays k F)
    (a : A) (hn : edge a F ≠ 0) :
    (∑ j, loss d k a j) ≤ d ∧
    ((∑ j, loss d k a j) = d → ‖eval (e (a+2)) F‖ < ‖eval (e (a+1)) F‖) := by
  let m := loss d k a
  have hdvd : factors m ∣ edge a F := by
    unfold factors
    refine Fintype.prod_dvd_of_coprime ?_ (root_pow hd hv a)
    intro i j hij
    exact (Polynomial.pairwise_coprime_X_sub_C root_inj hij).pow
  have hdeg : (edge a F).natDegree ≤ d := line_deg hd _ _
  have hle := Polynomial.natDegree_le_of_dvd hdvd hn
  rw [factors_deg] at hle
  refine ⟨hle.trans hdeg, ?_⟩
  intro hs
  change (∑ j, m j) = d at hs
  have heq := le_antisymm hdeg (hs ▸ hle)
  have hlead : (edge a F).leadingCoeff = eval (e (a+2)) F := by
    rw [Polynomial.leadingCoeff, heq, ← Polynomial.revAt_zero d,
      ← Polynomial.coeff_reflect, edge, flip_line hd, Polynomial.coeff_zero_eq_eval_zero,
      eval_line]
    simp
  obtain ⟨p,hp'⟩ := hdvd
  have hp0 : p ≠ 0 := by
    intro h0
    exact hn (by rw [hp', h0, mul_zero])
  have hdeg0 : p.natDegree = 0 := by
    rw [hp', Polynomial.natDegree_mul (factors_monic m).ne_zero hp0, factors_deg, hs] at heq
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp'
  rw [hp', Polynomial.leadingCoeff_mul, (factors_monic m).leadingCoeff,
    Polynomial.leadingCoeff_C, one_mul] at hlead
  rw [hlead] at hp'
  have hne : eval (e (a+2)) F ≠ 0 := by
    intro h0
    exact hn (by rw [hp', h0, map_zero, mul_zero])
  have heval : eval (e (a+1)) F = (factors m).eval 0 * eval (e (a+2)) F := by
    have hh := congrArg (Polynomial.eval 0) hp'
    rw [Polynomial.eval_mul, Polynomial.eval_C, edge, eval_line] at hh
    simpa using hh
  rw [heval, norm_mul]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr hne) (factors_norm m (hs.symm ▸ hp))

lemma some_edge (hd : F.IsHomogeneous d) (hp : 0 < d) (hv : Valid rays k F)
    (he : (∑ i, k i) ≤ 6*d) : ∃ a : A, edge a F = 0 := by
  by_contra! hn
  have hs : 3*d ≤ ∑ a, ∑ j, loss d k a j := by
    have h : ∑ _i : J, d ≤ (∑ i : J, loss d k i.1 i.2) + ∑ i, k i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      simp only [loss, Prod.mk.eta]
      omega
    rw [Fintype.sum_prod_type (fun i : J => loss d k i.1 i.2)] at h
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
      Fintype.card_fin] at h
    have hh : 9*d ≤ (∑ a, ∑ j, loss d k a j) + ∑ i, k i := h
    omega
  rw [Fin.sum_univ_three] at hs
  obtain ⟨h0,g0⟩ := edge_bound hd hp hv 0 (hn 0)
  obtain ⟨h1,g1⟩ := edge_bound hd hp hv 1 (hn 1)
  obtain ⟨h2,g2⟩ := edge_bound hd hp hv 2 (hn 2)
  specialize g0 (by omega)
  specialize g1 (by omega)
  specialize g2 (by omega)
  change ‖eval (e 2) F‖ < ‖eval (e 1) F‖ at g0
  change ‖eval (e 0) F‖ < ‖eval (e 2) F‖ at g1
  change ‖eval (e 1) F‖ < ‖eval (e 0) F‖ at g2
  exact lt_irrefl _ (g0.trans (g2.trans g1))

lemma sum_cost (r : A) : ∑ i, cost r i = 6 := by
  revert r
  decide

end Bound

open Refute.Bound

theorem weight (F : Form) (d : ℕ) (k : J → ℕ) (hd : F.IsHomogeneous d)
    (hn : F ≠ 0) (hv : Valid rays k F) :
    6*d ≤ ∑ i, k i ∧ ((∑ i, k i) = 6*d → k (0,0) = k (0,1)) := by
  induction d generalizing F k with
  | zero =>
    refine ⟨by simp, fun he => ?_⟩
    simp only [mul_zero, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (k i))] at he
    rw [he (0,0) (Finset.mem_univ _), he (0,1) (Finset.mem_univ _)]
  | succ d ih =>
    by_cases hs : (∑ i, k i) ≤ 6 * (d+1)
    · obtain ⟨r,hr⟩ := some_edge hd (by omega) hv hs
      obtain ⟨G,rfl⟩ := edge_dvd hd r hr
      have hg : G ≠ 0 := right_ne_zero_of_mul hn
      obtain ⟨hc,hv'⟩ := peel r hg hv
      obtain ⟨h1,h2⟩ := ih G _ (peel_hom r hd) hg hv'
      have hsum : (∑ i, (k i - cost r i)) + 6 = ∑ i, k i := by
        rw [← sum_cost r, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hc i)
      refine ⟨by omega, fun he => ?_⟩
      specialize h2 (by omega)
      have h0 := hc (0,0)
      have h1 := hc (0,1)
      have heq : cost r (0,0) = cost r (0,1) := rfl
      omega
    · omega

end Refute
end
end

section
namespace Refute
open MvPolynomial
noncomputable section

/-! At a ray, change coordinates to make the ray a coordinate vector.
For a form of degree d, vanishing of all terms with pivot exponent
greater than k imposes at most (d-k+1 choose 2) linear conditions. -/

private def dimExp {n : ℕ} (s : Sym A n) : A →₀ ℕ :=
  (Sym.equivNatSum A n s).1

private lemma dimExp_injective {n : ℕ} : Function.Injective (@dimExp n) := by
  intro s t h
  exact (Sym.equivNatSum A n).injective (Subtype.ext h)

private def dimForm (n : ℕ) : (Sym A n → ℂ) →ₗ[ℂ] Form :=
  ∑ s : Sym A n, (monomial (dimExp s)).comp (LinearMap.proj s)

private lemma dimForm_sum {n : ℕ} (c : Sym A n → ℂ) :
    dimForm n c = ∑ s : Sym A n, monomial (dimExp s) (c s) := by
  simp [dimForm, LinearMap.sum_apply]

private lemma dimForm_hom {n : ℕ} (c : Sym A n → ℂ) :
    (dimForm n c).IsHomogeneous n := by
  rw [dimForm_sum]
  apply IsHomogeneous.sum
  intro s _
  exact isHomogeneous_monomial _ (Sym.equivNatSum A n s).2

private lemma dimForm_ne {n : ℕ} {c : Sym A n → ℂ} (hc : c ≠ 0) :
    dimForm n c ≠ 0 := by
  intro h
  apply hc
  funext s
  have he := congrArg (coeff (dimExp s)) h
  simpa [dimForm_sum, coeff_sum, dimExp_injective.eq_iff] using he

private def dimCoord (b : A → ℂ) (p a : A) : Form :=
  if a = p then X p else X a + C (b a) * X p

private lemma dimCoord_hom {F : Form} {d : ℕ} (hF : F.IsHomogeneous d)
    (b : A → ℂ) (p : A) : (aeval (dimCoord b p) F).IsHomogeneous d := by
  have hh : ∀ a, (dimCoord b p a).IsHomogeneous 1 := by
    intro a
    unfold dimCoord
    split
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
  simpa only [one_mul] using hF.aeval (dimCoord b p) hh

private def dimLine (b x : A → ℂ) (p a : A) : Polynomial ℂ :=
  if a = p then Polynomial.C (x p) + Polynomial.X
  else Polynomial.C (x a - b a * x p)

private lemma dimLine_comp (b x : A → ℂ) (p : A) (hp : b p = 1) :
    (aeval (fun a => Polynomial.C (x a) + Polynomial.C (b a) * Polynomial.X) :
      Form →ₐ[ℂ] Polynomial ℂ) =
      (aeval (dimLine b x p)).comp (aeval (dimCoord b p)) := by
  ext a : 1
  by_cases h : a = p
  · subst a
    simp [dimCoord, dimLine, hp]
  · simp [dimCoord, dimLine, h, Polynomial.algebraMap_eq]
    ring

private lemma dimLine_bound (b x : A → ℂ) (p : A) (m : A →₀ ℕ) (r : ℂ) :
    (aeval (dimLine b x p) (monomial m r)).natDegree ≤ m p := by
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ m.support, if a = p then m p else 0 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases h : a = p
      · subst a
        refine Polynomial.natDegree_pow_le.trans ?_
        simp [dimLine]
      · simp [dimLine, h, -map_sub]
    _ ≤ m p := by
      rw [Finset.sum_ite_eq']
      split <;> simp

private lemma dimBound {G : Form} {d q k : ℕ} (hG : G.IsHomogeneous d)
    (p : A) (hd : q + (k + 1) = d)
    (hz : ∀ s : Sym A q, coeff (dimExp s + Finsupp.single p (k+1)) G = 0)
    {m : A →₀ ℕ} (hm : m ∈ G.support) : m p ≤ k := by
  by_contra! hl
  have ht : Finsupp.single p (k+1) ≤ m := by
    intro a
    by_cases h : a = p
    · subst a
      simpa using hl
    · simp [h]
  have hdeg : m.degree = d := by
    by_contra hh
    exact (mem_support_iff.mp hm) (hG.coeff_eq_zero hh)
  have hq : (m - Finsupp.single p (k+1)).degree = q := by
    have hh := congrArg Finsupp.degree (tsub_add_cancel_of_le ht)
    rw [map_add, Finsupp.degree_single, hdeg] at hh
    omega
  obtain ⟨s, hs⟩ := (Sym.equivNatSum A q).surjective ⟨_, hq⟩
  have he : dimExp s = m - Finsupp.single p (k+1) := congrArg Subtype.val hs
  have h := hz s
  rw [he, tsub_add_cancel_of_le ht] at h
  exact (mem_support_iff.mp hm) h

private def dimJets (d : ℕ) (k q : J → ℕ) :
    (Sym A d → ℂ) →ₗ[ℂ] ((Σ i : J, Sym A (q i)) → ℂ) :=
  LinearMap.pi fun u =>
    (lcoeff ℂ (dimExp u.2 + Finsupp.single (u.1.1 + 1) (k u.1 + 1))).comp
      ((aeval (dimCoord (rays u.1) (u.1.1 + 1))).toLinearMap.comp (dimForm d))

private lemma dimValid {d : ℕ} {k q : J → ℕ} {c : Sym A d → ℂ}
    (hd : ∀ i, q i + (k i + 1) = d) (hc : dimJets d k q c = 0) :
    Valid rays k (dimForm d c) := by
  intro i x
  let p : A := i.1 + 1
  have hp : rays i p = 1 := by
    have hne : p ≠ i.1 := by
      change i.1 + 1 ≠ i.1
      exact (show ∀ j : Fin 3, j + 1 ≠ j by decide) i.1
    simp [rays, hne, show i.1 + 1 = p from rfl]
  let G := aeval (dimCoord (rays i) p) (dimForm d c)
  have hz : ∀ s : Sym A (q i), coeff (dimExp s + Finsupp.single p (k i+1)) G = 0 :=
    fun s => congrFun hc ⟨i,s⟩
  rw [dimLine_comp (rays i) x p hp, AlgHom.comp_apply]
  change (aeval (dimLine (rays i) x p) G).natDegree ≤ k i
  rw [G.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  exact (dimLine_bound _ _ _ _ _).trans
    (dimBound (dimCoord_hom (dimForm_hom c) _ _) p (hd i) hz hm)

private lemma dimCount (n : ℕ) :
    Fintype.card (Sym A n) * 2 = (n + 2) * (n + 1) := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + n - 1 = n + 2 by omega,
    Nat.choose_symm_add, Nat.choose_succ_right_eq (n+2) 1, Nat.choose_one_right]
  simp

private def dimQ (l : ℕ) (i : J) : ℕ :=
  if i = (0,0) then l^2 + 2*l else if i = (0,1) then l^2 else l^2 + l

private def dimK (l : ℕ) (i : J) : ℕ :=
  if i = (0,0) then 2*l^2 + l + 3
  else if i = (0,1) then 2*l^2 + 3*l + 3 else 2*l^2 + 2*l + 3

private def dimD (l : ℕ) := 3*l^2 + 3*l + 4

private lemma dimLess (l : ℕ) :
    Fintype.card (Σ i : J, Sym A (dimQ l i)) < Fintype.card (Sym A (dimD l)) := by
  rw [Fintype.card_sigma]
  apply (Nat.mul_lt_mul_right (by decide : 0 < 2)).mp
  rw [Finset.sum_mul]
  simp only [dimCount]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, dimQ, dimD, show (2 : Fin 3) ≠ 1 by decide]
  ring_nf
  omega

theorem many (ℓ : ℕ) : ∃ (d : ℕ) (k : J → ℕ) (F : Form),
    F.IsHomogeneous d ∧ F ≠ 0 ∧ Valid rays k F ∧
    (∑ i, k i) = 6*d+3 ∧ k (0,0)+ℓ ≤ k (0,1) := by
  have hker : LinearMap.ker (dimJets (dimD ℓ) (dimK ℓ) (dimQ ℓ)) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi]
    exact dimLess ℓ
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨dimD ℓ, dimK ℓ, dimForm (dimD ℓ) c,
    dimForm_hom c, dimForm_ne hc0, dimValid ?_ (LinearMap.mem_ker.mp hc), ?_, ?_⟩
  · intro i
    unfold dimQ dimK dimD
    split_ifs <;> ring
  · norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, dimK, dimD, show (2 : Fin 3) ≠ 1 by decide]
    ring
  · norm_num [dimK]
    omega

end
end Refute
end

section
namespace Refute
namespace LiftProof

open MvPolynomial
noncomputable section

/- Each new direction is interpolated at the integer nodes from 0 through k.
The product defining a basis polynomial has precisely k factors, so multiplying
each factor by z clears the denominator at that coordinate. -/
private def node (n : ℕ) : ℂ := n

private def along (F : Form) (x u : A → ℂ) : Polynomial ℂ :=
  aeval (fun a => Polynomial.C (x a) + Polynomial.C (u a) * Polynomial.X) F

private theorem eval_along (F : Form) (x u : A → ℂ) (t : ℂ) :
    Polynomial.eval t (along F x u) =
      eval (fun a => x a + u a * t) F := by
  change (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] ℂ) (along F x u) =
    (aeval (fun a => x a + u a * t) : Form →ₐ[ℂ] ℂ) F
  rw [along, comp_aeval_apply]
  congr 2
  funext a
  simp

private theorem interpolate (F : Form) (x u : A → ℂ) (d : ℕ)
    (h : (along F x u).natDegree ≤ d) (t : ℂ) :
    eval (fun a => x a + u a * t) F =
      ∑ m ∈ Finset.range (d + 1), eval (fun a => x a + u a * node m) F *
        Polynomial.eval t (Lagrange.basis (Finset.range (d + 1)) node m) := by
  have hi : Function.Injective node := by
    intro i j hij
    exact_mod_cast (show (i : ℂ) = (j : ℂ) from hij)
  have hd : (along F x u).degree < ((Finset.range (d + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    apply Polynomial.degree_le_natDegree.trans_lt
    exact_mod_cast Nat.lt_succ_of_le h
  have he := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hi.injOn hd)
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, eval_along] using he

private def arg (y z : ℂ) : ℂ := (-(4 : ℂ)⁻¹ * y ^ 2) / z

private def basis (d m : ℕ) (i : J) : P :=
  ∏ n ∈ (Finset.range (d + 1)).erase m,
    C (node m - node n)⁻¹ *
      (C (-(4 : ℂ)⁻¹) * X (coords (.inr (.inl i))) ^ 2 -
        C (node n) * X (coords (.inr (.inr i))))

private theorem basis_eval (d m : ℕ) (hm : m ∈ Finset.range (d + 1)) (i : J)
    (x : A → ℂ) (y z : J → ℂ) (hz : z i ≠ 0) :
    value (basis d m i) x y z =
      z i ^ d * Polynomial.eval (arg (y i) (z i))
        (Lagrange.basis (Finset.range (d + 1)) node m) := by
  have hp : z i ^ d = ∏ _n ∈ (Finset.range (d + 1)).erase m, z i := by
    rw [Finset.prod_const, Finset.card_erase_of_mem hm, Finset.card_range, Nat.add_sub_cancel]
  rw [hp, Lagrange.basis, Polynomial.eval_prod, ← Finset.prod_mul_distrib, value, basis, map_prod]
  refine Finset.prod_congr rfl ?_
  intro n _
  simp only [map_mul, map_sub, map_pow, eval_C, eval_X, tuple, Equiv.symm_apply_apply,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X]
  change (node m - node n)⁻¹ * (-(4 : ℂ)⁻¹ * y i ^ 2 - node n * z i) =
    z i * ((node m - node n)⁻¹ * (arg (y i) (z i) - node n))
  rw [arg]
  have hz' : z i * (-(4 : ℂ)⁻¹ * y i ^ 2 / z i) = -(4 : ℂ)⁻¹ * y i ^ 2 :=
    mul_div_cancel₀ _ hz
  linear_combination -(node m - node n)⁻¹ * hz'

private def moved (b : J → A → ℂ) (s : Finset J) (x t : A → ℂ) (y z : J → ℂ)
    (a : A) : ℂ :=
  x a + t a + ∑ i ∈ s, b i a * arg (y i) (z i)

private theorem partial_lift (b : J → A → ℂ) (k : J → ℕ) (F : Form) (hv : Valid b k F)
    (s : Finset J) (t : A → ℂ) :
    ∃ f : P, ∀ (x : A → ℂ) (y z : J → ℂ), (∀ i, z i ≠ 0) →
      value f x y z = (∏ i ∈ s, z i ^ k i) * eval (moved b s x t y z) F := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    refine ⟨aeval (fun a => X (coords (.inl a)) + C (t a)) F, ?_⟩
    intro x y z _
    rw [Finset.prod_empty, one_mul]
    change (aeval (tuple x y z) : P →ₐ[ℂ] ℂ)
      (aeval (fun a => X (coords (.inl a)) + C (t a)) F) =
      (aeval (moved b ∅ x t y z) : Form →ₐ[ℂ] ℂ) F
    rw [comp_aeval_apply]
    congr 2
    funext a
    simp [moved, tuple]
  | @insert i s his ih =>
    choose f hf using ih
    let offset : ℕ → A → ℂ := fun m a => t a + b i a * node m
    refine ⟨∑ m ∈ Finset.range (k i + 1), f (offset m) * basis (k i) m i, ?_⟩
    intro x y z hz
    let p := moved b s x t y z
    have hmove : moved b (insert i s) x t y z =
        fun a => p a + b i a * arg (y i) (z i) := by
      funext a
      simp only [p, moved, Finset.sum_insert his]
      ring
    have hoff (m : ℕ) : moved b s x (offset m) y z = fun a => p a + b i a * node m := by
      funext a
      simp only [p, moved, offset]
      ring
    rw [hmove, Finset.prod_insert his, interpolate F p (b i) (k i) (hv i p), Finset.mul_sum]
    rw [value, map_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [map_mul]
    change value (f (offset m)) x y z * value (basis (k i) m i) x y z = _
    rw [hf _ _ _ _ hz, basis_eval _ _ hm _ _ _ _ (hz i), hoff]
    ring

private theorem moved_sign (b : J → A → ℂ) (x : A → ℂ) (y z : J → ℂ) (i : J) :
    moved b Finset.univ x 0 (Function.update y i (-y i)) z =
      moved b Finset.univ x 0 y z := by
  funext a
  simp only [moved]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  by_cases hl : l = i
  · subst l
    simp [arg]
  · rw [Function.update_of_ne hl]

private theorem moved_reflect (b : J → A → ℂ) (x : A → ℂ) (y z : J → ℂ) (i : J)
    (hz : z i ≠ 0) :
    moved b Finset.univ (fun a => x a + (z i - y i) * b i a) 0
      (Function.update y i (2 * z i - y i)) z = moved b Finset.univ x 0 y z := by
  have hi : arg (2 * z i - y i) (z i) = arg (y i) (z i) - (z i - y i) := by
    unfold arg
    field_simp
    ring
  funext a
  let y' := Function.update y i (2 * z i - y i)
  let term (w : J → ℂ) (l : J) := b l a * arg (w l) (z l)
  have ho : (∑ l ∈ Finset.univ.erase i, term y' l) =
      ∑ l ∈ Finset.univ.erase i, term y l := by
    refine Finset.sum_congr rfl ?_
    intro l hl
    simp [term, y', (Finset.mem_erase.mp hl).1]
  have ht : term y' i = b i a * (arg (y i) (z i) - (z i - y i)) := by
    simp [term, y', hi]
  change x a + (z i - y i) * b i a + 0 + (∑ l, term y' l) = x a + 0 + (∑ l, term y l)
  rw [← Finset.add_sum_erase _ (term y') (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (term y) (Finset.mem_univ i), ho, ht]
  change _ = x a + 0 + (b i a * arg (y i) (z i) + _)
  ring

private theorem continuous_value (f : P) (x : (J → ℂ) → A → ℂ) (y : (J → ℂ) → J → ℂ)
    (hx : ∀ a, Continuous fun z => x z a) (hy : ∀ i, Continuous fun z => y z i) :
    Continuous fun z => value f (x z) (y z) z := by
  have hc : Continuous fun z => tuple (x z) (y z) z := by
    apply continuous_pi
    intro v
    obtain ⟨a, rfl⟩ := coords.surjective v
    simp only [tuple, Equiv.symm_apply_apply]
    rcases a with j | i | i
    · exact hx j
    · exact hy i
    · exact (continuous_apply i : Continuous fun z : J → ℂ => z i)
  exact (MvPolynomial.continuous_eval f).comp hc

private theorem extend (f g : (J → ℂ) → ℂ) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ z, (∀ i, z i ≠ 0) → f z = g z) (z : J → ℂ) : f z = g z := by
  have hd : Dense (Set.pi Set.univ (fun _ : J => ({0} : Set ℂ)ᶜ)) :=
    dense_pi _ (fun _ _ => dense_compl_singleton 0)
  exact congrFun (Continuous.ext_on hd hf hg (fun w hw => he w (fun i => hw i trivial))) z

private theorem lifted (b : J → A → ℂ) (k : J → ℕ) (F : Form) (hv : Valid b k F) :
    ∃ f : P, Stable b f ∧ ∀ (x : A → ℂ) (z : J → ℂ),
      value f x 0 z = (∏ i, z i ^ k i) * eval x F := by
  obtain ⟨f, hf⟩ := partial_lift b k F hv Finset.univ 0
  have hc (x : A → ℂ) (y : J → ℂ) : Continuous fun z => value f x y z :=
    continuous_value f (fun _ => x) (fun _ => y)
      (fun _ => continuous_const) (fun _ => continuous_const)
  refine ⟨f, ?_, ?_⟩
  · intro x y z i
    constructor
    · refine extend _ _ (hc x (Function.update y i (-y i))) (hc x y) ?_ z
      intro w hw
      rw [hf _ _ _ hw, hf _ _ _ hw, moved_sign]
    · let u : (J → ℂ) → A → ℂ := fun w a => x a + (w i - y i) * b i a
      let v : (J → ℂ) → J → ℂ := fun w => Function.update y i (2 * w i - y i)
      have hu (a : A) : Continuous fun w => u w a := by unfold u; fun_prop
      have hv' (l : J) : Continuous fun w => v w l := by
        by_cases hl : l = i
        · subst l
          simp only [v, Function.update_self]
          fun_prop
        · simp only [v, Function.update_of_ne hl]
          exact continuous_const
      refine extend _ _ (continuous_value f u v hu hv') (hc x y) ?_ z
      intro w hw
      rw [hf _ _ _ hw, hf _ _ _ hw]
      rw [show moved b Finset.univ (u w) 0 (v w) w = moved b Finset.univ x 0 y w from
        moved_reflect b x y w i (hw i)]
  · intro x z
    have hp : Continuous fun w : J → ℂ => (∏ i, w i ^ k i) * eval x F := by fun_prop
    refine extend _ _ (hc x 0) hp ?_ z
    intro w hw
    have hm : moved b Finset.univ x 0 0 w = x := by
      funext a
      simp [moved, arg]
    rw [hf _ _ _ hw, hm]

end
end LiftProof

open MvPolynomial

/-- Clear the nine denominators of the invariant expression by interpolating
one direction at a time using its prescribed degree bound. -/
theorem lift (b : J → A → ℂ) (k : J → ℕ) (F : Form) (hv : Valid b k F) :
    ∃ f : P, Stable b f ∧ ∀ (x : A → ℂ) (z : J → ℂ),
      value f x 0 z = (∏ i, z i ^ k i) * eval x F :=
  LiftProof.lifted b k F hv

end Refute
end

section
namespace Refute
open MvPolynomial
noncomputable section

/-- Linear bounds on supports persist under algebra generation. -/
def Fits (m : ℕ) (e : E) : Prop :=
  e (some (0,1)) + m * (6 * e none) ≤ e (some (0,0)) + m * (∑ j : J, e (some j))

def BoundedSlice (m : ℕ) (f : P) : Prop :=
  ∀ e ∈ (slice f).support, Fits m e

lemma Fits.add {m : ℕ} {e e' : E} (h : Fits m e) (h' : Fits m e') :
    Fits m (e+e') := by
  unfold Fits at *
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, mul_add]
  omega

lemma BoundedSlice.adjoin {m : ℕ} {s : Set P} (h : ∀ f ∈ s, BoundedSlice m f)
    (g : P) (hg : g ∈ Algebra.adjoin ℂ s) : BoundedSlice m g := by
  induction hg using Algebra.adjoin_induction with
  | mem f hf => exact h f hf
  | algebraMap r =>
    intro e he
    rw [algebraMap_eq, slice, eval₂Hom_C, RingHom.comp_apply, mem_support_iff, coeff_C] at he
    split at he
    · subst e
      simp [Fits]
    · exact (he rfl).elim
  | add f g _ _ hf hg =>
    intro e he
    rw [map_add] at he
    exact (Finset.mem_union.mp (support_add he)).elim (hf e) (hg e)
  | mul f g _ _ hf hg =>
    intro e he
    rw [map_mul] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
    exact (hf a ha).add (hg b hb)

lemma finite_bound (S : Subalgebra ℂ P) (hs : ∀ f : P, f ∈ S ↔ Stable rays f)
    (hfg : S.FG) : ∃ m, ∀ f ∈ S, BoundedSlice m f := by
  classical
  obtain ⟨s, rfl⟩ := hfg
  let U := s.biUnion fun f => (slice f).support
  let m := U.sup (fun e => e (some (0,1)))
  refine ⟨m, fun f hf => BoundedSlice.adjoin ?_ f hf⟩
  intro g hg e he
  have hb := (hs g).mp (Algebra.subset_adjoin hg)
  obtain ⟨hw, hr⟩ := weight _ _ _ (hom_slice g e) (mem_support_iff.mp he) (hb.valid e)
  change 6 * e none ≤ ∑ j : J, e (some j) at hw
  unfold Fits
  rcases hw.eq_or_lt with heq | hlt
  · have he' : e (some (0,0)) = e (some (0,1)) := hr heq.symm
    rw [heq, he']
  · have hem : e (some (0,1)) ≤ m := Finset.le_sup
      (f := fun u : E => u (some (0,1))) (show e ∈ U from Finset.mem_biUnion.mpr ⟨g, hg, he⟩)
    have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hh
    omega

theorem impossible (S : Subalgebra ℂ P) (hs : ∀ f : P, f ∈ S ↔ Stable rays f) : ¬ S.FG := by
  intro hfg
  obtain ⟨m, hm⟩ := finite_bound S hs hfg
  obtain ⟨d,k,F,hd,hn,hv,hw,hgap⟩ := many (m*3+1)
  obtain ⟨f,hf,he⟩ := lift rays k F hv
  obtain ⟨e,hmem,en,es⟩ := get_slice f F d k hd hn he
  have hb := hm f ((hs f).mpr hf) e hmem
  unfold Fits at hb
  simp only [en, es, hw, mul_add] at hb
  omega

end
end Refute
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412200.main) := by
  intro h
  obtain ⟨W,hd,hg,hs⟩ := Refute.witness Refute.rays
  exact Refute.impossible _ hs (h 21 W hd hg)
