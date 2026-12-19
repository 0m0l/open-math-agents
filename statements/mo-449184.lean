import Mathlib

/-!
# Relative position of Borel subgroups and symplectic flags in $\mathrm{Sp}_4$

Source: https://mathoverflow.net/questions/449184
Title: Relative position of Borel subgroups for the symplectic group

Let $G = \mathrm{Sp}_4(k)$ act on $k^4$ with ordered symplectic basis
$(b_0, b_1, b_2, b_3) = (e_1, e_2, e_2', e_1')$, so the symplectic form is
$\omega(x, y) = x_0 y_3 - x_3 y_0 + x_1 y_2 - x_2 y_1$.
The standard upper-triangular Borel subgroup $B^+ \le G$ stabilizes the standard symplectic flag
$V^+ : \langle e_1 \rangle \subset \langle e_1, e_2 \rangle \subset \langle e_1, e_2, e_2' \rangle$.
Any symplectic full flag $V : V_1 \subset V_2 \subset V_3$ (with $V_2$ Lagrangian and
$V_3 = V_1^\perp$) has stabilizer $B_V = \mathrm{Stab}_G(V)$.

For any Weyl group element $w \in W(\mathrm{Sp}_4)$ (viewed as a permutation of
$\{0, 1, 2, 3\}$ commuting with $i \mapsto 3 - i$, lifted to a signed permutation matrix
$\dot{w} \in \mathrm{Sp}_4(k)$), we prove that $(B^+, B_V)$ is in relative position $w$
(i.e. $B_V = g \dot{w} B^+ \dot{w}^{-1} g^{-1}$ for some $g \in B^+$) if and only if
$\dim(V_i^+ \cap V_j) = |\{b_0, \dots, b_{i-1}\} \cap \{b_{w(0)}, \dots, b_{w(j-1)}\}|$
for all $0 \le i, j \le 4$ (in particular, for the opposite Weyl element $w_0(i) = 3 - i$
sending $V^+$ to $\langle e_1' \rangle \subset \langle e_1', e_2' \rangle \subset \langle e_1', e_2', e_2 \rangle$).
-/

namespace OMA.S_mo_449184

/-- Standard symplectic alternating bilinear form on `Fin 4 → k` in the ordered basis
`(e₁, e₂, e₂', e₁')`. -/
def omega (k : Type) [Field k] (x y : Fin 4 → k) : k :=
  x 0 * y 3 - x 3 * y 0 + x 1 * y 2 - x 2 * y 1

/-- The symplectic group `Sp₄(k)` realized as linear automorphisms of `Fin 4 → k`
preserving `omega`. -/
def Sp4 (k : Type) [Field k] : Subgroup ((Fin 4 → k) ≃ₗ[k] (Fin 4 → k)) where
  carrier := {g | ∀ x y, omega k (g x) (g y) = omega k x y}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb x y := (ha (b x) (b y)).trans (hb x y)
  inv_mem' {a} ha x y := by
    have h := ha (a⁻¹ x) (a⁻¹ y)
    have hx : a (a⁻¹ x) = x := a.apply_symm_apply x
    have hy : a (a⁻¹ y) = y := a.apply_symm_apply y
    rw [hx, hy] at h
    exact h.symm

/-- A full symplectic (isotropic) flag `0 ⊂ V₁ ⊂ V₂ ⊂ V₃ ⊂ k⁴` (`dim Vᵢ = i`, `V₂` totally
isotropic, `V₃ ⊆ V₁⊥`). -/
structure SympFlag (k : Type) [Field k] where
  v1 : Submodule k (Fin 4 → k)
  v2 : Submodule k (Fin 4 → k)
  v3 : Submodule k (Fin 4 → k)
  h12 : v1 ≤ v2
  h23 : v2 ≤ v3
  dim1 : Module.finrank k v1 = 1
  dim2 : Module.finrank k v2 = 2
  dim3 : Module.finrank k v3 = 3
  iso2 : ∀ x ∈ v2, ∀ y ∈ v2, omega k x y = 0
  orth13 : ∀ x ∈ v1, ∀ y ∈ v3, omega k x y = 0

/-- The `i`-th subspace (`0 ≤ i ≤ 4`) of a full symplectic flag. -/
def flagLevel {k : Type} [Field k] (V : SympFlag k) (i : Fin 5) : Submodule k (Fin 4 → k) :=
  match i with
  | ⟨0, _⟩ => ⊥
  | ⟨1, _⟩ => V.v1
  | ⟨2, _⟩ => V.v2
  | ⟨3, _⟩ => V.v3
  | ⟨4, _⟩ => ⊤

/-- The action of `Sp₄(k)` on full symplectic flags. -/
def mapFlag {k : Type} [Field k] (g : Sp4 k) (V : SympFlag k) : SympFlag k where
  v1 := V.v1.map g.1.toLinearMap
  v2 := V.v2.map g.1.toLinearMap
  v3 := V.v3.map g.1.toLinearMap
  h12 := Submodule.map_mono V.h12
  h23 := Submodule.map_mono V.h23
  dim1 := by simpa only [LinearEquiv.finrank_map_eq] using V.dim1
  dim2 := by simpa only [LinearEquiv.finrank_map_eq] using V.dim2
  dim3 := by simpa only [LinearEquiv.finrank_map_eq] using V.dim3
  iso2 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change omega k (g.1 x) (g.1 y) = 0
    rw [g.2 x y]
    exact V.iso2 x hx y hy
  orth13 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change omega k (g.1 x) (g.1 y) = 0
    rw [g.2 x y]
    exact V.orth13 x hx y hy

/-- The standard symplectic flag `⟨e₁⟩ ⊂ ⟨e₁, e₂⟩ ⊂ ⟨e₁, e₂, e₂'⟩`. -/
def stdFlag (k : Type) [Field k] : SympFlag k where
  v1 := Submodule.span k {Pi.single 0 1}
  v2 := Submodule.span k {Pi.single 0 1, Pi.single 1 1}
  v3 := Submodule.span k {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1}
  h12 := Submodule.span_mono (by intro x hx; rcases hx with rfl; simp)
  h23 := Submodule.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
  dim1 := by
    have hne : (Pi.single 0 (1 : k) : Fin 4 → k) ≠ 0 := by
      intro h; exact one_ne_zero (congrFun h 0)
    simpa using finrank_span_singleton hne
  dim2 := by
    have hli : LinearIndependent k ![Pi.single (M := fun _ : Fin 4 => k) 0 1,
        Pi.single (M := fun _ : Fin 4 => k) 1 1] := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Pi.zero_apply, Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero,
        add_zero, zero_add] at h0 h1
      fin_cases i
      · exact h0
      · exact h1
    have hspan : Set.range ![Pi.single (M := fun _ : Fin 4 => k) 0 1,
        Pi.single (M := fun _ : Fin 4 => k) 1 1] =
        {Pi.single 0 1, Pi.single 1 1} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hspan]
    simpa using finrank_span_eq_card hli
  dim3 := by
    have hli : LinearIndependent k ![Pi.single (M := fun _ : Fin 4 => k) 0 1,
        Pi.single (M := fun _ : Fin 4 => k) 1 1,
        Pi.single (M := fun _ : Fin 4 => k) 2 1] := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, Pi.zero_apply, Fin.reduceEq, ite_true, ite_false, mul_one,
        mul_zero, add_zero, zero_add] at h0 h1 h2
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hspan : Set.range ![Pi.single (M := fun _ : Fin 4 => k) 0 1,
        Pi.single (M := fun _ : Fin 4 => k) 1 1,
        Pi.single (M := fun _ : Fin 4 => k) 2 1] =
        {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [← hspan]
    simpa using finrank_span_eq_card hli
  iso2 := by
    intro x hx y hy
    rw [Submodule.mem_span_pair] at hx hy
    rcases hx with ⟨a₁, a₂, rfl⟩
    rcases hy with ⟨b₁, b₂, rfl⟩
    simp [omega]
  orth13 := by
    intro x hx y hy
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨a, rfl⟩
    rw [Submodule.mem_span_insert] at hy
    rcases hy with ⟨b₀, z, hz, rfl⟩
    rw [Submodule.mem_span_pair] at hz
    rcases hz with ⟨b₁, b₂, rfl⟩
    simp [omega]

/-- The Borel subgroup `B_V` stabilizing a symplectic flag `V`. -/
def borelOfFlag {k : Type} [Field k] (V : SympFlag k) : Subgroup (Sp4 k) where
  carrier := {g | mapFlag g V = V}
  one_mem' := by
    change mapFlag 1 V = V
    cases V
    simp [mapFlag]
  mul_mem' {a b} ha hb := by
    change mapFlag (a * b) V = V
    have h1 : V.v1.map b.1.toLinearMap = V.v1 := congrArg SympFlag.v1 hb
    have h2 : V.v2.map b.1.toLinearMap = V.v2 := congrArg SympFlag.v2 hb
    have h3 : V.v3.map b.1.toLinearMap = V.v3 := congrArg SympFlag.v3 hb
    have h1' : V.v1.map a.1.toLinearMap = V.v1 := congrArg SympFlag.v1 ha
    have h2' : V.v2.map a.1.toLinearMap = V.v2 := congrArg SympFlag.v2 ha
    have h3' : V.v3.map a.1.toLinearMap = V.v3 := congrArg SympFlag.v3 ha
    have m1 : V.v1.map (a * b).1.toLinearMap = V.v1 := by
      change V.v1.map (a.1.toLinearMap ∘ₗ b.1.toLinearMap) = V.v1
      rw [Submodule.map_comp, h1, h1']
    have m2 : V.v2.map (a * b).1.toLinearMap = V.v2 := by
      change V.v2.map (a.1.toLinearMap ∘ₗ b.1.toLinearMap) = V.v2
      rw [Submodule.map_comp, h2, h2']
    have m3 : V.v3.map (a * b).1.toLinearMap = V.v3 := by
      change V.v3.map (a.1.toLinearMap ∘ₗ b.1.toLinearMap) = V.v3
      rw [Submodule.map_comp, h3, h3']
    rcases V with ⟨v1, v2, v3, _, _, _, _, _, _, _⟩
    dsimp [mapFlag] at m1 m2 m3 ⊢
    congr
  inv_mem' {a} ha := by
    change mapFlag a⁻¹ V = V
    have h1 : V.v1.map a.1.toLinearMap = V.v1 := congrArg SympFlag.v1 ha
    have h2 : V.v2.map a.1.toLinearMap = V.v2 := congrArg SympFlag.v2 ha
    have h3 : V.v3.map a.1.toLinearMap = V.v3 := congrArg SympFlag.v3 ha
    have ha_comp : (a⁻¹ : Sp4 k).1.toLinearMap ∘ₗ a.1.toLinearMap = LinearMap.id := by
      ext x; simp
    have hi1 : V.v1.map (a⁻¹ : Sp4 k).1.toLinearMap = V.v1 := by
      nth_rw 1 [← h1]
      rw [← Submodule.map_comp, ha_comp, Submodule.map_id]
    have hi2 : V.v2.map (a⁻¹ : Sp4 k).1.toLinearMap = V.v2 := by
      nth_rw 1 [← h2]
      rw [← Submodule.map_comp, ha_comp, Submodule.map_id]
    have hi3 : V.v3.map (a⁻¹ : Sp4 k).1.toLinearMap = V.v3 := by
      nth_rw 1 [← h3]
      rw [← Submodule.map_comp, ha_comp, Submodule.map_id]
    rcases V with ⟨v1, v2, v3, _, _, _, _, _, _, _⟩
    dsimp [mapFlag] at hi1 hi2 hi3 ⊢
    congr

/-- The standard upper-triangular Borel subgroup `B⁺` of `Sp₄(k)`. -/
def BPlus (k : Type) [Field k] : Subgroup (Sp4 k) :=
  borelOfFlag (stdFlag k)

/-- The Weyl group `W(Sp₄)`, realized as permutations of `Fin 4` commuting with `Fin.rev`. -/
abbrev WeylSp4 : Type :=
  {w : Equiv.Perm (Fin 4) // ∀ i : Fin 4, w (Fin.rev i) = Fin.rev (w i)}

/-- Sign choice on each basis vector `i : Fin 4` so the signed permutation matrix for `w` lies
in `Sp₄(k)`. -/
def weylSign (k : Type) [Field k] (w : WeylSp4) (i : Fin 4) : k :=
  if (i : ℕ) ≤ 1 then 1 else if (w.1 (Fin.rev i) : ℕ) ≤ 1 then 1 else -1

/-- Standard symplectic matrix representative `ẇ ∈ Sp₄(k)` of a Weyl group element `w`. -/
def weylRep (k : Type) [Field k] (w : WeylSp4) : Sp4 k where
  val :=
    { toFun := fun x j => weylSign k w (w.1.symm j) * x (w.1.symm j)
      map_add' := fun x y => by ext j; simp [mul_add]
      map_smul' := fun c x => by ext j; simp [mul_left_comm]
      invFun := fun y i => weylSign k w i * y (w.1 i)
      left_inv := fun x => by
        ext i
        have hs : weylSign k w i * weylSign k w i = 1 := by
          simp only [weylSign]; split_ifs <;> ring
        dsimp
        simp only [Equiv.symm_apply_apply]
        change weylSign k w i * (weylSign k w i * x i) = x i
        rw [← mul_assoc, hs, one_mul]
      right_inv := fun y => by
        ext j
        have hs : weylSign k w (w.1.symm j) * weylSign k w (w.1.symm j) = 1 := by
          simp only [weylSign]; split_ifs <;> ring
        change weylSign k w (w.1.symm j) * (weylSign k w (w.1.symm j) * y (w.1 (w.1.symm j))) = y j
        rw [← mul_assoc, hs, one_mul, Equiv.apply_symm_apply] }
  property := by
    intro x y
    let s : Fin 4 → k := fun i => if (i : ℕ) ≤ 1 then 1 else -1
    have homega : ∀ u v : Fin 4 → k,
        omega k u v = ∑ i : Fin 4, s i * u i * v (Fin.rev i) := by
      intro u v
      simp only [Fin.sum_univ_four, s, omega, Fin.isValue]
      rw [show Fin.rev (0 : Fin 4) = 3 from rfl,
          show Fin.rev (1 : Fin 4) = 2 from rfl,
          show Fin.rev (2 : Fin 4) = 1 from rfl,
          show Fin.rev (3 : Fin 4) = 0 from rfl]
      norm_num
      ring
    rw [homega, homega]
    change ∑ i : Fin 4,
        s i * (weylSign k w (w.1.symm i) * x (w.1.symm i)) *
          (weylSign k w (w.1.symm (Fin.rev i)) * y (w.1.symm (Fin.rev i))) =
      ∑ i : Fin 4, s i * x i * y (Fin.rev i)
    rw [← Equiv.sum_comp w.1 (fun j => s j * (weylSign k w (w.1.symm j) * x (w.1.symm j)) *
      (weylSign k w (w.1.symm (Fin.rev j)) * y (w.1.symm (Fin.rev j))))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrev : w.1.symm (Fin.rev (w.1 i)) = Fin.rev i := by
      rw [← w.2 i, Equiv.symm_apply_apply]
    simp only [Equiv.symm_apply_apply, hrev]
    have hs_eq : s (w.1 i) * weylSign k w i * weylSign k w (Fin.rev i) = s i := by
      have hrev_le : ∀ a : Fin 4, (Fin.rev a : ℕ) ≤ 1 ↔ ¬ ((a : ℕ) ≤ 1) := by
        intro a; fin_cases a <;> decide
      simp only [s, weylSign]
      by_cases hi : (i : ℕ) ≤ 1
      · have hri : ¬ ((Fin.rev i : ℕ) ≤ 1) := mt (hrev_le i).mp (not_not.mpr hi)
        have hrr : w.1 (Fin.rev (Fin.rev i)) = w.1 i := by rw [Fin.rev_rev]
        rw [if_pos hi, if_pos hi, if_neg hri, hrr]
        by_cases hw : (w.1 i : ℕ) ≤ 1 <;> simp [hw]
      · have hri : (Fin.rev i : ℕ) ≤ 1 := (hrev_le i).mpr hi
        have hwi : (w.1 (Fin.rev i) : ℕ) ≤ 1 ↔ ¬ ((w.1 i : ℕ) ≤ 1) := by
          rw [w.2 i, hrev_le]
        rw [if_neg hi, if_neg hi, if_pos hri]
        by_cases hw : (w.1 i : ℕ) ≤ 1
        · have hwi' : ¬ ((w.1 (Fin.rev i) : ℕ) ≤ 1) := mt hwi.mp (not_not.mpr hw)
          simp [hw, hwi']
        · have hwi' : (w.1 (Fin.rev i) : ℕ) ≤ 1 := hwi.mpr hw
          simp [hw, hwi']
    calc
      s (w.1 i) * (weylSign k w i * x i) * (weylSign k w (Fin.rev i) * y (Fin.rev i))
          = (s (w.1 i) * weylSign k w i * weylSign k w (Fin.rev i)) * x i * y (Fin.rev i) := by
            ring
      _ = s i * x i * y (Fin.rev i) := by rw [hs_eq]

/-- Relative position `B⁺ ──w──▶ B_V` of Borel subgroups (`B_V = g ẇ B⁺ ẇ⁻¹ g⁻¹` for some `g ∈ B⁺`). -/
def BorelRelPos (k : Type) [Field k] (w : WeylSp4) (V : SympFlag k) : Prop :=
  ∃ g ∈ BPlus k,
    borelOfFlag V = Subgroup.map (MulAut.conj (g * weylRep k w)).toMonoidHom (BPlus k)

/-- Flag relative position `V⁺ ──w──▶ V` via intersection dimensions
`dim (V⁺ᵢ ∩ Vⱼ) = |{b₀,...,bᵢ₋₁} ∩ {b_{w(0)},...,b_{w(j-1)}}|`. -/
def FlagRelPos (k : Type) [Field k] (w : WeylSp4) (V : SympFlag k) : Prop :=
  ∀ i j : Fin 5,
    Module.finrank k (↥(flagLevel (stdFlag k) i ⊓ flagLevel V j)) =
      ((Finset.univ.filter fun l : Fin 4 => (l : ℕ) < i) ∩
        (Finset.univ.filter fun l : Fin 4 => (l : ℕ) < j).image w.1).card

/-- The opposite Weyl element `w₀` mapping `(e₁, e₂, e₂', e₁') ↦ (e₁', e₂', e₂, e₁)`, sending
`V⁺` to `⟨e₁'⟩ ⊂ ⟨e₁', e₂'⟩ ⊂ ⟨e₁', e₂', e₂⟩`. -/
def wOpp : WeylSp4 :=
  ⟨⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩, fun _ => rfl⟩

/-- In `Sp₄(k)`, `B⁺` is precisely the subgroup of upper-triangular symplectic matrices, and for
every Weyl element `w` (in particular the opposite element `wOpp`) and every symplectic full flag
`V`, `(B⁺, B_V)` has relative position `w` if and only if `V⁺` and `V` satisfy the flag
intersection dimension condition `FlagRelPos k w V`. -/
theorem main :
    ∀ (k : Type) [Field k],
      (∀ g : Sp4 k, g ∈ BPlus k ↔ ∀ i j : Fin 4, j < i → g.1 (Pi.single j 1) i = 0) ∧
      (∀ (w : WeylSp4) (V : SympFlag k), BorelRelPos k w V ↔ FlagRelPos k w V) := by
  sorry

end OMA.S_mo_449184
