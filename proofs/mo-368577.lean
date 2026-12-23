import OMAStatements.S_mo_368577

/-!
# A Cantor family in a single ordinary reduction class
Source: https://mathoverflow.net/questions/368577/uncountably-many-non-isomorphic-tate-modules
Credit: @Cameron-Lyons

The answer to both questions is yes for every prime. In fact the
rational Tate modules can be chosen with only scalar endomorphisms
and no nonzero intertwiners between different members.

Use the filtered Frobenius realization criterion described in
the statement (Volkov, arXiv:2301.05564, §1, Theorem 1.2). The
external inputs are this dictionary and the crystalline comparison
theorems it incorporates. Everything below takes place in that
model over the p-adic field, including at p = 2.

Take the roots u,v of X²-X+p, u the unit. In the ordered Frobenius
eigenbasis u,-u,v,-v use the filtration plane
    (a+b, a+t*b, a, b)      with parameter t in Q_p.
The projection onto the last two coordinates is injective on the
plane. In any stable subspace, its target can be restricted to the
slope-one axes actually present. Their number is precisely the
valuation of the determinant on that subspace, giving admissibility.

The filtration is isotropic by symmetry of its defining matrix.
Its three entries 1 force any intertwiner to have equal diagonal
entries. The remaining entry recovers t from any nonzero map.
No dimension estimate on an orbit space is needed.
-/

namespace OMA.S_mo_368577

open Function Set Module
open scoped Classical BigOperators

noncomputable section

/-! ## The unit Frobenius eigenvalue -/

section

variable {p : ℕ} [hp : Fact p.Prime]

open Polynomial

/-- Lift the simple root 1 mod p. No quadratic formula is needed at 2. -/
lemma unit_root (p : ℕ) [Fact p.Prime] :
    ∃ u : ℚ_[p], u ^ 2 - u + (p : ℚ_[p]) = 0 ∧ ‖u‖ = 1 := by
  let Q : Polynomial ℤ_[p] := X ^ 2 - X + C (p : ℤ_[p])
  have hd : aeval (1 : ℤ_[p]) (derivative Q) = 1 := by
    simp [Q]
  have hi : ‖aeval (1 : ℤ_[p]) Q‖ < ‖aeval (1 : ℤ_[p]) (derivative Q)‖ ^ 2 := by
    rw [hd]
    simpa [Q] using (Padic.norm_p_lt_one (p := p))
  obtain ⟨z, hz, hz1, _⟩ := hensels_lemma hi
  have hz' : z ^ 2 - z + (p : ℤ_[p]) = 0 := by simpa [Q] using hz
  rw [hd] at hz1
  refine ⟨z, ?_, ?_⟩
  · simpa only [PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_pow,
      PadicInt.coe_natCast, PadicInt.coe_zero] using congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz'
  · have h : ‖(z : ℚ_[p]) - 1‖ < ‖(1 : ℚ_[p])‖ := hz1
    exact (Padic.norm_eq_of_norm_sub_lt_right h).trans (norm_one)

lemma val_congr_norm {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖x‖ = ‖y‖) :
    x.valuation = y.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy] at h
  have hh : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  exact neg_injective ((zpow_right_strictMono₀ hh).injective h)

end

/-! ## The four distinct roots and their valuations -/

lemma spectrum_exists (p : ℕ) [hp : Fact p.Prime] : ∃ w : Space p, Spectrum w := by
  obtain ⟨u, hu, hu1⟩ := unit_root p
  let v := 1 - u
  have hmul : u * v = (p : ℚ_[p]) := by
    dsimp [v]
    linear_combination -hu
  have hn : u * v ≠ 0 := by rw [hmul]; exact_mod_cast hp.out.ne_zero
  have un := left_ne_zero_of_mul hn
  have vn := right_ne_zero_of_mul hn
  have vu : u.valuation = 0 :=
    (val_congr_norm un one_ne_zero (hu1.trans norm_one.symm)).trans Padic.valuation_one
  have vv := congrArg Padic.valuation hmul
  rw [Padic.valuation_mul un vn, vu, zero_add, Padic.valuation_p] at vv
  have nd : (-u).valuation = 0 := (val_congr_norm (neg_ne_zero.mpr un) un (norm_neg u)).trans vu
  have nv : (-v).valuation = 1 := (val_congr_norm (neg_ne_zero.mpr vn) vn (norm_neg v)).trans vv
  let w : Space p := ![u, -u, v, -v]
  have hval : ∀ i, (w i).valuation = if 2 ≤ i.val then 1 else 0 := by
    intro i
    fin_cases i
    · exact vu
    · exact nd
    · exact vv
    · exact nv
  refine ⟨w, ?_, ?_, rfl, rfl, add_sub_cancel _ _, hmul, hval⟩
  · intro i j hij
    have h := congrArg Padic.valuation hij
    rw [hval, hval] at h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h (by decide)
      | exact absurd hij (neg_ne_self.mpr un)
      | exact absurd hij (neg_ne_self.mpr vn)
      | exact absurd hij (neg_ne_self.mpr un).symm
      | exact absurd hij (neg_ne_self.mpr vn).symm
  · intro i
    fin_cases i
    · exact un
    · exact neg_ne_zero.mpr un
    · exact vn
    · exact neg_ne_zero.mpr vn

/-! ## The varying Lagrangian plane -/

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- Graph of the symmetric matrix with rows (1,1) and (1,t). -/
def hodge (t : ℚ_[p]) : Plane p where
  carrier := {x | x 0 = x 2 + x 3 ∧ x 1 = x 2 + t * x 3}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x 0 = _ ∧ x 1 = _ at hx
    change y 0 = _ ∧ y 1 = _ at hy
    simp only [mem_ofPred_eq, Pi.add_apply, hx.1, hx.2, hy.1, hy.2]
    constructor <;> ring
  smul_mem' := by
    intro a x hx
    change x 0 = _ ∧ x 1 = _ at hx
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, hx.1, hx.2]
    constructor <;> ring

lemma mem_hodge {x : Space p} {t : ℚ_[p]} :
    x ∈ hodge t ↔ x 0 = x 2 + x 3 ∧ x 1 = x 2 + t * x 3 := Iff.rfl

def planeEquiv (t : ℚ_[p]) : hodge t ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]) where
  toFun x := ![x.val 2, x.val 3]
  invFun z := ⟨![z 0 + z 1, z 0 + t * z 1, z 0, z 1], by exact ⟨rfl, rfl⟩⟩
  left_inv x := by
    have h := mem_hodge.mp x.property
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h.1.symm
    · exact h.2.symm
    · rfl
    · rfl
  right_inv z := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

lemma hodge_dim (t : ℚ_[p]) : finrank ℚ_[p] (hodge t) = 2 :=
  (planeEquiv t).finrank_eq.trans (finrank_fin_fun _)

lemma isotropic (t : ℚ_[p]) : ∀ x ∈ hodge t, ∀ y ∈ hodge t, symp x y = 0 := by
  intro x hx y hy
  rw [mem_hodge] at hx hy
  unfold symp
  rw [hx.1, hx.2, hy.1, hy.2]
  ring

end

/-! ## Splitting every invariant subspace into axes -/

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- In a Frobenius-stable subspace one can kill any specified set of
other coordinates while retaining a nonzero i-th coordinate. -/
lemma isolate {w : Space p} (hw : Injective w) (W : Plane p)
    (hW : ∀ x ∈ W, frob w x ∈ W) (i : Fin 4)
    {x : Space p} (hx : x ∈ W) (hne : x i ≠ 0)
    (S : Finset (Fin 4)) (hi : i ∉ S) :
    ∃ y ∈ W, y i ≠ 0 ∧ ∀ j ∈ S, y j = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, hx, hne, by simp⟩
  | @insert k S _ ih =>
    simp only [Finset.mem_insert, not_or] at hi
    obtain ⟨y, hy, hiy, hsy⟩ := ih hi.2
    refine ⟨frob w y - w k • y, W.sub_mem (hW y hy) (W.smul_mem _ hy), ?_, ?_⟩
    · change w i * y i - w k * y i ≠ 0
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (hw.ne hi.1)) hiy
    · intro j hj
      change w j * y j - w k * y j = 0
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact sub_self _
      · rw [hsy j hj, mul_zero, mul_zero, sub_zero]

/-- A coordinate axis belongs to W as soon as it occurs in any vector of W. -/
lemma axis_mem {w : Space p} (hw : Injective w) (W : Plane p)
    (hW : ∀ x ∈ W, frob w x ∈ W) (i : Fin 4) {x : Space p}
    (hx : x ∈ W) (hne : x i ≠ 0) : Pi.single i (1 : ℚ_[p]) ∈ W := by
  obtain ⟨y, hy, hi, hs⟩ := isolate hw W hW i hx hne
    (Finset.univ.erase i) (Finset.notMem_erase _ _)
  have e : Pi.single i (1 : ℚ_[p]) = (y i)⁻¹ • y := by
    funext j
    by_cases h : j = i
    · subst j
      exact (Pi.single_eq_same _ _).trans (inv_mul_cancel₀ hi).symm
    · rw [Pi.single_eq_of_ne h, Pi.smul_apply, hs j (by simp [h]), smul_zero]
  rw [e]
  exact W.smul_mem _ hy

end

/-! ## Coordinates on an invariant subspace -/

section

variable {p : ℕ} [hp : Fact p.Prime]

variable {w : Space p} (hw : Spectrum w) (W : Plane p) (hW : ∀ x ∈ W, frob w x ∈ W)

abbrev Axes (W : Plane p) := {i : Fin 4 // Pi.single i (1 : ℚ_[p]) ∈ W}

def readAxes (W : Plane p) : W →ₗ[ℚ_[p]] (Axes W → ℚ_[p]) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hw hW in
lemma axes_bijective : Bijective (readAxes W) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    by_cases hi : Pi.single i (1 : ℚ_[p]) ∈ W
    · exact congrFun h ⟨i, hi⟩
    · have hx := not_not.mp (mt (axis_mem hw.1 W hW i x.property) hi)
      have hy := not_not.mp (mt (axis_mem hw.1 W hW i y.property) hi)
      exact hx.trans hy.symm
  · intro z
    let v : Axes W → Space p := fun i => z i • Pi.single i.val (1 : ℚ_[p])
    have h : ∑ i, v i ∈ W := W.sum_mem fun i _ => W.smul_mem (z i) i.property
    refine ⟨⟨_, h⟩, ?_⟩
    funext j
    change (∑ i, v i) j.val = z j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [v]
    · intro i _ hij
      have hji : j.val ≠ i.val := fun e => hij (Subtype.ext e.symm)
      simp [v, Pi.single_eq_of_ne hji]
    · simp

def axesEquiv {w : Space p} (hw : Spectrum w) (W : Plane p)
    (hW : ∀ x ∈ W, frob w x ∈ W) : W ≃ₗ[ℚ_[p]] (Axes W → ℚ_[p]) :=
  LinearEquiv.ofBijective (readAxes W) (axes_bijective hw W hW)

lemma axesEquiv_apply {w : Space p} (hw : Spectrum w) (W : Plane p)
    (hW : ∀ x ∈ W, frob w x ∈ W) (x : W) (i : Axes W) :
    axesEquiv hw W hW x i = x.val i.val := rfl

end

/-! ## Computing the determinant of the restriction -/

section

variable {p : ℕ} [hp : Fact p.Prime]

variable {w : Space p} (hw : Spectrum w) (W : Plane p) (hW : ∀ x ∈ W, frob w x ∈ W)

include hw hW in
lemma stable_det : LinearMap.det ((frob w).restrict hW) = ∏ i : Axes W, w i.val := by
  let e := axesEquiv hw W hW
  let T := e.toLinearMap ∘ₗ (frob w).restrict hW ∘ₗ e.symm.toLinearMap
  have h : LinearMap.toMatrix' T = Matrix.diagonal (fun i : Axes W => w i.val) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    let z : Axes W → ℚ_[p] := (Pi.single j (1 : ℚ_[p]))
    change w i.val * (e (e.symm z)) i = _
    rw [e.apply_symm_apply]
    by_cases he : i = j
    · subst j
      simp [z]
    · simp [z, he]
  rw [← LinearMap.det_conj _ e, ← LinearMap.det_toMatrix', h, Matrix.det_diagonal]

lemma total_det (w : Space p) : LinearMap.det (frob w) = ∏ i, w i := by
  have h : LinearMap.toMatrix' (frob w) = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change w i * (Pi.single j 1 : Space p) i = _
    by_cases he : i = j
    · subst j
      simp
    · simp [he]
  rw [← LinearMap.det_toMatrix', h, Matrix.det_diagonal]

lemma prod_val {ι : Type*} (s : Finset ι) (g : ι → ℚ_[p]) (h : ∀ i, g i ≠ 0) :
    (∏ i ∈ s, g i).valuation = ∑ i ∈ s, (g i).valuation := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Padic.valuation_mul (h i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => h j), ih]

end

/-! ## The Newton number counts slope-one axes -/

section

variable {p : ℕ} [hp : Fact p.Prime]

variable {w : Space p} (hw : Spectrum w) (W : Plane p) (hW : ∀ x ∈ W, frob w x ∈ W)

abbrev High (W : Plane p) := {i : Axes W // 2 ≤ i.val.val}

include hw hW in
lemma stable_newton :
    (LinearMap.det ((frob w).restrict hW)).valuation = Fintype.card (High W) := by
  rw [stable_det hw W hW, prod_val Finset.univ (fun i : Axes W => w i.val)
    (fun i => hw.2.1 _)]
  have hv := hw.2.2.2.2.2.2
  simp only [hv]
  rw [Finset.sum_boole]
  exact congrArg Nat.cast (Fintype.card_subtype (fun i : Axes W => 2 ≤ i.val.val)).symm

include hw in
lemma total_newton : (LinearMap.det (frob w)).valuation = 2 := by
  rw [total_det, prod_val _ w hw.2.1, Fin.sum_univ_four]
  simp only [hw.2.2.2.2.2.2]
  decide

end

/-! ## The Hodge bound on all stable subspaces -/

section

variable {p : ℕ} [hp : Fact p.Prime]

variable {w : Space p} (hw : Spectrum w) (W : Plane p) (hW : ∀ x ∈ W, frob w x ∈ W)

/-- On the filtered part, reading only slope-one coordinates is injective. -/
def slopeProjection (W : Plane p) (t : ℚ_[p]) :
    ↥(W ⊓ hodge t) →ₗ[ℚ_[p]] (High W → ℚ_[p]) where
  toFun x i := x.val i.val.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hw hW in
lemma slopeProjection_inj (t : ℚ_[p]) : Injective (slopeProjection W t) := by
  intro x y he
  have hh (i : Fin 4) (hi : 2 ≤ i.val) : x.val i = y.val i := by
    by_cases hz : Pi.single i (1 : ℚ_[p]) ∈ W
    · exact congrFun he ⟨⟨i, hz⟩, hi⟩
    · have hx := not_not.mp (mt (axis_mem hw.1 W hW i x.property.1) hz)
      have hy := not_not.mp (mt (axis_mem hw.1 W hW i y.property.1) hz)
      exact hx.trans hy.symm
  have hx := mem_hodge.mp x.property.2
  have hy := mem_hodge.mp y.property.2
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  apply Subtype.ext
  funext i
  fin_cases i
  · exact hx.1.trans ((congrArg₂ (· + ·) h₂ h₃).trans hy.1.symm)
  · exact hx.2.trans ((congrArg₂ (· + ·) h₂ (congrArg (t * ·) h₃)).trans hy.2.symm)
  · exact h₂
  · exact h₃

include hw in
lemma admissibility (t : ℚ_[p]) : Admissible w (hodge t) := by
  constructor
  · rw [hodge_dim, total_newton hw]
    norm_num
  · intro S hS
    have h := LinearMap.finrank_le_finrank_of_injective (slopeProjection_inj hw S hS t)
    rw [Module.finrank_pi] at h
    rw [stable_newton hw S hS]
    exact_mod_cast h

end

/-! ## The symplectic multiplier -/

section

variable {p : ℕ} [hp : Fact p.Prime]

lemma surface_data {w : Space p} (hw : Spectrum w) (t : ℚ_[p]) :
    SurfaceData w (hodge t) := by
  refine ⟨hodge_dim t, admissibility hw t, ?_, isotropic t⟩
  intro x y
  change w 0 * x 0 * (w 2 * y 2) + w 1 * x 1 * (w 3 * y 3) -
    w 2 * x 2 * (w 0 * y 0) - w 3 * x 3 * (w 1 * y 1) = _
  rw [hw.2.2.1, hw.2.2.2.1, ← hw.2.2.2.2.2.1, symp]
  ring

end

/-! ## Commuting maps are diagonal -/

section

variable {p : ℕ} [hp : Fact p.Prime]

lemma commutant {w : Space p} (hw : Spectrum w) (f : Space p →ₗ[ℚ_[p]] Space p)
    (hf : ∀ x, f (frob w x) = frob w (f x)) :
    ∃ d : Space p, ∀ x i, f x i = d i * x i := by
  let e : Fin 4 → Space p := fun j => Pi.single j 1
  have he (j : Fin 4) : frob w (e j) = w j • e j := by
    funext i
    change w i * e j i = w j * e j i
    by_cases hij : i = j
    · rw [hij]
    · simp [e, hij]
  have off (i j : Fin 4) (h : j ≠ i) : f (e j) i = 0 := by
    have h0 := hf (e j)
    rw [he j, map_smul] at h0
    have h1 : w j * f (e j) i = w i * f (e j) i := congrFun h0 i
    have h2 := sub_eq_zero.mpr h1
    rw [← sub_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hw.1.ne h))
  refine ⟨fun i => f (e i) i, ?_⟩
  intro x i
  have decomp : ∑ j, x j • e j = x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [e]
    · intro j _ hj
      simp [e, Ne.symm hj]
    · simp
  calc
    f x i = f (∑ j, x j • e j) i := by rw [decomp]
    _ = f (e i) i * x i := by
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      · intro j _ h
        rw [map_smul, Pi.smul_apply, off i j h, smul_zero]
      · simp

end

/-! ## Orthogonality of different parameters -/

section

variable {p : ℕ} [hp : Fact p.Prime]

/-- The three entries 1 force the four diagonal entries to agree.
The fourth entry of the graph matrix then separates parameters. -/
lemma rigidity {w : Space p} (hw : Spectrum w) {s t : ℚ_[p]}
    {f : Space p →ₗ[ℚ_[p]] Space p} (hf : Morphism w (hodge s) (hodge t) f) :
    (s ≠ t → f = 0) ∧ ∃ c : ℚ_[p], ∀ x, f x = c • x := by
  obtain ⟨d, hd⟩ := commutant hw f hf.1
  have hv : (![1, 1, 1, 0] : Space p) ∈ hodge s := by simp [mem_hodge]
  have hz : (![1, s, 0, 1] : Space p) ∈ hodge s := by simp [mem_hodge]
  have a := mem_hodge.mp (hf.2 _ hv)
  have b := mem_hodge.mp (hf.2 _ hz)
  simp [hd] at a b
  have hc (i : Fin 4) : d i = d 0 := by
    fin_cases i
    · rfl
    · exact a.2.trans a.1.symm
    · exact a.1.symm
    · exact b.1.symm
  have he (x : Space p) : f x = d 0 • x := by
    funext i
    rw [hd, hc, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, d 0, he⟩
  intro hst
  have h := b.2
  rw [hc 1, hc 3, mul_comm t, ← sub_eq_zero, ← mul_sub] at h
  have h0 := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hst)
  exact LinearMap.ext fun x => by rw [he, h0, zero_smul, LinearMap.zero_apply]

end

end

end OMA.S_mo_368577

open OMA.S_mo_368577

theorem OMA.solution : type_of% @OMA.S_mo_368577.main := by
  intro p hp
  obtain ⟨w, hw⟩ := spectrum_exists p
  obtain ⟨z, _, _, hz⟩ :=
    (PerfectSpace.univ_perfect ℚ_[p]).exists_nat_bool_injection Set.univ_nonempty
  refine ⟨w, fun i => hodge (z i), hw, fun i => surface_data hw _, ?_⟩
  intro i j f hf
  obtain ⟨hzero, hscalar⟩ := rigidity hw hf
  exact ⟨fun hij => hzero (hz.ne hij), hscalar⟩
