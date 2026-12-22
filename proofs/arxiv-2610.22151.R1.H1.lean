import OMAReductions.R_arxiv_2610_22151_R1
import Mathlib

/-!
# Pivot-edge spectral sandwich for the hook shape

For any partition `σ` dominating the hook `τ = (2, 1^{n-2})` and any nonnegative edge weights `w`,
let `(p₀, q₀)` with `p₀ < q₀` minimize the pivot cost `D(p, q)`.
* Upper bound `2 * minEigenvalue σ w ≤ D(p₀, q₀)`: symmetrizing a polytabloid with `p₀, q₀` in the
  first row produces a nonzero `swap p₀ q₀`-invariant vector in `specht σ` whose normalized edge
  energies are at most `0`, `3 / 2`, and `2` on the pivot, incident, and disjoint edges.
* Lower bound `D(p₀, q₀) ≤ 3 * minEigenvalue τ w`: every nonzero `x ∈ specht τ` is represented by
  a zero-sum vector `a : Fin n → ℝ` with normalized edge energies `2 - (a i - a j)^2 / ∑ a^2`.
  Averaging `D(p, q)` over the product distribution `(a p^2 / A) * (a q^2 / B)` on
  `{a > 0} × {a < 0}` bounds `D(p₀, q₀)` by `3 * energy w x / ∑ x^2`.
-/

open scoped BigOperators
open OMA.S_arxiv_2610_22151
open private Rows Boxes Tabloid isPartition dominates polytabloid specht energy minEigenvalue from
  OMAStatements.S_arxiv_2610_22151

private noncomputable def sgnR {n : ℕ} (g : Equiv.Perm (Fin n)) : ℝ :=
  (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)

private theorem sgnR_mul {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    sgnR (g * h) = sgnR g * sgnR h := by
  simp [sgnR, map_mul, Units.val_mul]

private theorem sgnR_sq {n : ℕ} (g : Equiv.Perm (Fin n)) :
    sgnR g * sgnR g = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [sgnR, h]

private theorem sgnR_symm {n : ℕ} (g : Equiv.Perm (Fin n)) :
    sgnR g.symm = sgnR g := by
  have h1 : g * g.symm = 1 := by ext i; simp
  have h2 := congrArg sgnR h1
  rw [sgnR_mul] at h2
  have h3 : sgnR (1 : Equiv.Perm (Fin n)) = 1 := by simp [sgnR]
  rw [h3] at h2
  calc
    sgnR g.symm = (sgnR g * sgnR g) * sgnR g.symm := by rw [sgnR_sq, one_mul]
    _ = sgnR g * (sgnR g * sgnR g.symm) := by ring
    _ = sgnR g := by rw [h2, mul_one]

private theorem sgnR_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    sgnR (Equiv.swap i j) = -1 := by
  simp [sgnR, Equiv.Perm.sign_swap hij]

private noncomputable def boxEquivFin {n : ℕ} {s : Rows n} (hs : isPartition s) :
    Boxes s ≃ Fin n := by
  classical
  have bound (i : Fin n) : s i ≤ n :=
    hs.2 ▸ Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let b : Boxes s ≃ (Σ i : Fin n, Fin (s i)) :=
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2.val, z.property⟩⟩
      invFun := fun z => ⟨(z.1, ⟨z.2.val, lt_of_lt_of_le z.2.isLt (bound _)⟩), z.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact b.trans (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_sigma, Fintype.card_fin] using hs.2))

private theorem polytabloid_self_eq_one {n : ℕ} {s : Rows n} (T : Boxes s ≃ Fin n) :
    polytabloid T (fun i => (T.symm i).val.1) = 1 := by
  classical
  let row := fun i : Fin n => (T.symm i).val.1
  let col := fun i : Fin n => (T.symm i).val.2
  change (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ k, col (g k) = col k),
    if row = (fun k => row (g.symm k)) then (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) else 0) = 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have h : row = (fun k => row ((1 : Equiv.Perm (Fin n)).symm k)) := by funext k; rfl
    rw [if_pos h]
    simp
  · intro g hg hg1
    apply if_neg
    intro hr
    apply hg1
    apply Equiv.ext
    intro k
    change g k = k
    apply T.symm.injective
    apply Subtype.ext
    apply Prod.ext
    · simpa only [g.symm_apply_apply] using congrFun hr (g k)
    · exact (Finset.mem_filter.mp hg).2 k
  · simp

private theorem polytabloid_comp {n : ℕ} {shape : Rows n}
    (T : Boxes shape ≃ Fin n) (s : Equiv.Perm (Fin n)) (tab : Tabloid n) :
    polytabloid (T.trans s) tab = polytabloid T (tab ∘ s) := by
  classical
  let row := fun i : Fin n => (T.symm i).val.1
  let col := fun i : Fin n => (T.symm i).val.2
  change (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun g => ∀ i, col (s.symm (g i)) = col (s.symm i)),
      if tab = (fun i => row (s.symm (g.symm i))) then sgnR g else 0) =
    ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ i, col (g i) = col i),
      if tab ∘ s = (fun i => row (g.symm i)) then sgnR g else 0
  rw [Finset.sum_filter, Finset.sum_filter]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => s.symm * g * s
      invFun := fun g => s * g * s.symm
      left_inv := fun g => by ext i; simp
      right_inv := fun g => by ext i; simp }
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro g _
  have hcol : (∀ i, col (s.symm (g i)) = col (s.symm i)) ↔ ∀ i, col ((e g) i) = col i := by
    constructor
    · intro h i
      simpa [e] using h (s i)
    · intro h i
      simpa [e] using h (s.symm i)
  have htab : (tab = fun i => row (s.symm (g.symm i))) ↔
      (tab ∘ s = fun i => row ((e g).symm i)) := by
    have hesymm : ∀ i, (e g).symm i = s.symm (g.symm (s i)) := by
      intro i
      apply (e g).injective
      simp [e]
    constructor
    · intro h
      funext i
      rw [Function.comp_apply, h, hesymm]
    · intro h
      funext i
      have hi := congrFun h (s.symm i)
      simpa [hesymm] using hi
  have hsgn : sgnR (e g) = sgnR g := by
    change sgnR (s.symm * g * s) = sgnR g
    rw [sgnR_mul, sgnR_mul, sgnR_symm]
    calc
      sgnR s * sgnR g * sgnR s = (sgnR s * sgnR s) * sgnR g := by ring
      _ = sgnR g := by rw [sgnR_sq, one_mul]
  by_cases hc : ∀ i, col (s.symm (g i)) = col (s.symm i)
  · rw [if_pos hc, if_pos (hcol.mp hc)]
    by_cases ht : tab = fun i => row (s.symm (g.symm i))
    · rw [if_pos ht, if_pos (htab.mp ht), hsgn]
    · rw [if_neg ht, if_neg (mt htab.mpr ht)]
  · rw [if_neg hc, if_neg (mt hcol.mpr hc)]

private theorem polytabloid_col_stab {n : ℕ} {shape : Rows n}
    (T : Boxes shape ≃ Fin n) (h : Equiv.Perm (Fin n))
    (hh : ∀ i, (T.symm (h i)).val.2 = (T.symm i).val.2) (tab : Tabloid n) :
    polytabloid (T.trans h) tab = sgnR h * polytabloid T tab := by
  classical
  rw [polytabloid_comp]
  let row := fun i : Fin n => (T.symm i).val.1
  let col := fun i : Fin n => (T.symm i).val.2
  change (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ i, col (g i) = col i),
      if tab ∘ h = (fun i => row (g.symm i)) then sgnR g else 0) =
    sgnR h * ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun g => ∀ i, col (g i) = col i),
      if tab = (fun i => row (g.symm i)) then sgnR g else 0
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => h * g
      invFun := fun g => h.symm * g
      left_inv := fun g => by ext i; simp
      right_inv := fun g => by ext i; simp }
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro g _
  have hcol : (∀ i, col (g i) = col i) ↔ ∀ i, col ((e g) i) = col i := by
    constructor
    · intro hg i
      change col (h (g i)) = col i
      dsimp [col]
      rw [hh (g i)]
      exact hg i
    · intro hg i
      have h1 := hg i
      change col (h (g i)) = col i at h1
      dsimp [col] at h1 ⊢
      rw [hh (g i)] at h1
      exact h1
  have htab : (tab ∘ h = fun i => row (g.symm i)) ↔
      (tab = fun i => row ((e g).symm i)) := by
    have hesymm : ∀ i, (e g).symm i = g.symm (h.symm i) := by
      intro i
      apply (e g).injective
      simp [e]
    constructor
    · intro ht
      funext i
      have hi := congrFun ht (h.symm i)
      simpa [hesymm] using hi
    · intro ht
      funext i
      rw [Function.comp_apply, ht]
      dsimp only
      rw [hesymm]
      simp
  have hsgn : sgnR g = sgnR h * sgnR (e g) := by
    change sgnR g = sgnR h * sgnR (h * g)
    rw [sgnR_mul]
    calc
      sgnR g = (sgnR h * sgnR h) * sgnR g := by rw [sgnR_sq, one_mul]
      _ = sgnR h * (sgnR h * sgnR g) := by ring
  by_cases hc : ∀ i, col (g i) = col i
  · rw [if_pos hc, if_pos (hcol.mp hc)]
    by_cases ht : tab ∘ h = fun i => row (g.symm i)
    · rw [if_pos ht, if_pos (htab.mp ht), hsgn]
    · rw [if_neg ht, if_neg (mt htab.mpr ht), mul_zero]
  · rw [if_neg hc, if_neg (mt hcol.mpr hc), mul_zero]

private theorem mass_pos_local {n : ℕ} {x : Tabloid n → ℝ} (hx : x ≠ 0) :
    0 < ∑ t, (x t) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

private theorem edge_energy_bounds {n : ℕ} (i j : Fin n) (x : Tabloid n → ℝ) :
    let Q := ∑ t, x t * (x t - x (t ∘ Equiv.swap i j))
    0 ≤ Q ∧ Q ≤ 2 * ∑ t, (x t) ^ 2 := by
  classical
  let s : Equiv.Perm (Tabloid n) :=
    { toFun := fun t => t ∘ Equiv.swap i j
      invFun := fun t => t ∘ Equiv.swap i j
      left_inv := fun t => by funext u; simp
      right_inv := fun t => by funext u; simp }
  let y := fun t => x (s t)
  have hy : ∑ t, y t ^ 2 = ∑ t, x t ^ 2 := Equiv.sum_comp s (fun t => x t ^ 2)
  have h1 : 0 ≤ ∑ t, (x t + y t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ t, (x t - y t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hadd (t) : (x t + y t) ^ 2 = x t ^ 2 + y t ^ 2 + 2 * (x t * y t) := by ring
  have hsub (t) : (x t - y t) ^ 2 = x t ^ 2 + y t ^ 2 - 2 * (x t * y t) := by ring
  simp only [hadd, hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hy] at h1 h2
  change 0 ≤ ∑ t, x t * (x t - y t) ∧ (∑ t, x t * (x t - y t)) ≤ _
  simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
  constructor <;> linarith

private theorem energy_nonneg_local {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hw : ∀ i j, i < j → 0 ≤ w i j) (x : Tabloid n → ℝ) :
    0 ≤ energy w x := by
  unfold energy
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
  exact mul_nonneg (hw i j (Finset.mem_filter.mp hj).2) (edge_energy_bounds i j x).1

private theorem swap_inv_triple {n : ℕ} {p q j : Fin n} (hpq : p ≠ q) (hjp : j ≠ p) (hjq : j ≠ q)
    (y : Tabloid n → ℝ) (hy : ∀ t, y (t ∘ Equiv.swap p q) = y t) :
    2 * ∑ t, y t * (y t - y (t ∘ Equiv.swap p j)) ≤ 3 * ∑ t, (y t) ^ 2 := by
  classical
  let s : Equiv.Perm (Fin n) := Equiv.swap p q
  let u : Equiv.Perm (Fin n) := Equiv.swap p j
  let v : Equiv.Perm (Fin n) := Equiv.swap q j
  let y1 := fun t : Tabloid n => y (t ∘ u)
  let y2 := fun t : Tabloid n => y (t ∘ v)
  let compPerm (g : Equiv.Perm (Fin n)) : Equiv.Perm (Tabloid n) :=
    { toFun := fun t => t ∘ g
      invFun := fun t => t ∘ g.symm
      left_inv := fun t => by funext k; simp
      right_inv := fun t => by funext k; simp }
  have hN1 : ∑ t, y1 t ^ 2 = ∑ t, y t ^ 2 := Equiv.sum_comp (compPerm u) (fun t => y t ^ 2)
  have hN2 : ∑ t, y2 t ^ 2 = ∑ t, y t ^ 2 := Equiv.sum_comp (compPerm v) (fun t => y t ^ 2)
  have hsuv : ∀ k : Fin n, s (v k) = u (s k) := by
    intro k
    dsimp [s, u, v]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have huvs : ∀ k : Fin n, u (v k) = v (s k) := by
    intro k
    dsimp [s, u, v]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have hc02 : ∑ t, y t * y2 t = ∑ t, y t * y1 t := by
    rw [← Equiv.sum_comp (compPerm s) (fun t => y t * y2 t)]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [compPerm, y1, y2]
    rw [hy t]
    have hcomp : (t ∘ s) ∘ v = (t ∘ u) ∘ s := by
      funext k
      simp [hsuv k]
    rw [hcomp, hy (t ∘ u)]
  have hc12 : ∑ t, y1 t * y2 t = ∑ t, y t * y1 t := by
    rw [← Equiv.sum_comp (compPerm u) (fun t => y1 t * y2 t)]
    have hstep : ∑ t, y1 (compPerm u t) * y2 (compPerm u t) = ∑ t, y t * y2 t := by
      apply Finset.sum_congr rfl
      intro t _
      dsimp [compPerm, y1, y2]
      have h1 : (t ∘ u) ∘ u = t := by funext k; simp [u]
      have h2 : (t ∘ u) ∘ v = (t ∘ v) ∘ s := by
        funext k
        simp [huvs k]
      rw [h1, h2, hy (t ∘ v)]
    rw [hstep, hc02]
  have hsq : 0 ≤ ∑ t, (y t + y1 t + y2 t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp (t : Tabloid n) :
      (y t + y1 t + y2 t) ^ 2 =
        y t ^ 2 + y1 t ^ 2 + y2 t ^ 2 + 2 * (y t * y1 t) + 2 * (y t * y2 t) + 2 * (y1 t * y2 t) := by
    ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hN1, hN2, hc02, hc12] at hsq
  change 2 * ∑ t, y t * (y t - y1 t) ≤ 3 * ∑ t, y t ^ 2
  simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
  linarith

private noncomputable def cost (p q i j : Fin n) : ℝ :=
  if (i = p ∧ j = q) ∨ (i = q ∧ j = p) then (0 : ℝ)
  else if i = p ∨ i = q ∨ j = p ∨ j = q then 3 else 4

private theorem cost_comm {n : ℕ} (p q i j : Fin n) :
    cost p q i j = cost q p i j := by
  unfold cost
  split_ifs <;> tauto

private noncomputable def pivotD {n : ℕ} (w : Fin n → Fin n → ℝ) (p q : Fin n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * cost p q i j

private theorem pivotD_comm {n : ℕ} (w : Fin n → Fin n → ℝ) (p q : Fin n) :
    pivotD w p q = pivotD w q p := by
  unfold pivotD
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cost_comm]

private theorem two_mul_minEigenvalue_le_pivotD {n : ℕ} {σ : Rows n}
    (hs : isPartition σ) (hn : 2 ≤ n) (hs0 : 2 ≤ σ ⟨0, by omega⟩)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {p q : Fin n} (hpq : p < q) :
    2 * minEigenvalue σ w ≤ pivotD w p q := by
  classical
  let T0 : Boxes σ ≃ Fin n := boxEquivFin hs
  let b0 : Boxes σ := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by dsimp; omega⟩
  let b1 : Boxes σ := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by dsimp; omega⟩
  have hbne : b0 ≠ b1 := by
    intro h
    have := congrArg (fun z : Boxes σ => z.val.2.val) h
    simp [b0, b1] at this
  let u0 := T0 b0
  let u1 := T0 b1
  have hune : u0 ≠ u1 := fun h => hbne (T0.injective h)
  let π1 : Equiv.Perm (Fin n) := Equiv.swap u0 p
  let u1' := π1 u1
  have hu1' : u1' ≠ p := by
    intro h
    have h2 : π1 u1 = π1 u0 := by simp [u1', π1, h]
    exact hune (π1.injective h2).symm
  let π2 : Equiv.Perm (Fin n) := Equiv.swap u1' q
  let T : Boxes σ ≃ Fin n := (T0.trans π1).trans π2
  have hTp : T b0 = p := by
    change π2 (π1 u0) = p
    have h1 : π1 u0 = p := by simp [π1]
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hu1'.symm hpq.ne
  have hTq : T b1 = q := by
    change π2 u1' = q
    simp [π2]
  let s : Equiv.Perm (Fin n) := Equiv.swap p q
  let y : Tabloid n → ℝ := polytabloid T + polytabloid (T.trans s)
  have hy_mem : y ∈ specht σ :=
    Submodule.add_mem _ (Submodule.subset_span ⟨T, rfl⟩) (Submodule.subset_span ⟨T.trans s, rfl⟩)
  let tab0 : Tabloid n := fun i => (T.symm i).val.1
  have h1p : T.symm p = b0 := T.symm_apply_eq.mpr hTp.symm
  have h2q : T.symm q = b1 := T.symm_apply_eq.mpr hTq.symm
  have htab0_swap : tab0 ∘ s = tab0 := by
    funext i
    dsimp [tab0, s]
    by_cases hip : i = p
    · rw [hip, Equiv.swap_apply_left, h1p, h2q]
    · by_cases hiq : i = q
      · rw [hiq, Equiv.swap_apply_right, h1p, h2q]
      · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
  have hy_ne : y ≠ 0 := by
    intro h0
    have hval := congrFun h0 tab0
    simp only [y, Pi.add_apply, Pi.zero_apply, polytabloid_comp, htab0_swap] at hval
    have hone := polytabloid_self_eq_one T
    linarith
  have hy_swap : ∀ t : Tabloid n, y (t ∘ s) = y t := by
    intro t
    simp only [y, Pi.add_apply, polytabloid_comp]
    have hss : (t ∘ s) ∘ s = t := by funext k; simp [s]
    rw [hss, add_comm]
  have hN : 0 < ∑ t, (y t) ^ 2 := mass_pos_local hy_ne
  have hbdd : BddBelow {r | ∃ x ∈ specht σ, x ≠ 0 ∧ r = energy w x / ∑ t, (x t) ^ 2} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, hxn, rfl⟩
    exact div_nonneg (energy_nonneg_local w hw x) (mass_pos_local hxn).le
  have hle_ray : minEigenvalue σ w ≤ energy w y / ∑ t, (y t) ^ 2 :=
    csInf_le hbdd ⟨y, hy_mem, hy_ne, rfl⟩
  have henergy_le : 2 * energy w y ≤ pivotD w p q * ∑ t, (y t) ^ 2 := by
    unfold energy pivotD
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hwij : 0 ≤ w i j := hw i j hij
    have hpair : 2 * ∑ t, y t * (y t - y (t ∘ Equiv.swap i j)) ≤ cost p q i j * ∑ t, (y t) ^ 2 := by
      unfold cost
      split_ifs with h1 h2
      · have hsw : Equiv.swap i j = s := by
          rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
          · rw [h1a, h1b]
          · rw [h1a, h1b]; exact Equiv.swap_comm q p
        have hzero : ∑ t, y t * (y t - y (t ∘ Equiv.swap i j)) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          rw [hsw, hy_swap t, sub_self, mul_zero]
        rw [hzero]
        ring_nf
        exact le_rfl
      · rcases h2 with h2a | h2b | h2c | h2d
        · have hjq : j ≠ q := fun h => h1 (Or.inl ⟨h2a, h⟩)
          rw [h2a]
          exact swap_inv_triple hpq.ne (h2a ▸ hij.ne.symm) hjq y hy_swap
        · have hjp : j ≠ p := fun h => h1 (Or.inr ⟨h2b, h⟩)
          have hy_swap' : ∀ t, y (t ∘ Equiv.swap q p) = y t := by
            intro t
            simpa [Equiv.swap_comm] using hy_swap t
          rw [h2b]
          exact swap_inv_triple hpq.ne.symm (h2b ▸ hij.ne.symm) hjp y hy_swap'
        · have hiq : i ≠ q := fun h => h1 (Or.inr ⟨h, h2c⟩)
          rw [h2c, Equiv.swap_comm]
          exact swap_inv_triple hpq.ne (h2c ▸ hij.ne) hiq y hy_swap
        · have hip : i ≠ p := fun h => h1 (Or.inl ⟨h, h2d⟩)
          have hy_swap' : ∀ t, y (t ∘ Equiv.swap q p) = y t := by
            intro t
            simpa [Equiv.swap_comm] using hy_swap t
          rw [h2d, Equiv.swap_comm]
          exact swap_inv_triple hpq.ne.symm (h2d ▸ hij.ne) hip y hy_swap'
      · have hbd := (edge_energy_bounds i j y).2
        linarith
    have hmul := mul_le_mul_of_nonneg_left hpair hwij
    linarith
  have hdiv : 2 * (energy w y / ∑ t, (y t) ^ 2) ≤ pivotD w p q := by
    rw [show 2 * (energy w y / ∑ t, (y t) ^ 2) = (2 * energy w y) / ∑ t, (y t) ^ 2 by ring]
    exact (div_le_iff₀ hN).mpr henergy_le
  linarith

private theorem hook_structure {n : ℕ} {τ : Rows n} (ht : isPartition τ)
    {r : Fin n} (hr : τ r = 2) (hthin : ∀ k ≠ r, τ k ≤ 1) :
    2 ≤ n ∧ τ ⟨0, by
      have : 0 < n := by
        by_contra h
        exact Fin.elim0 (r.cast (by omega))
      exact this⟩ = 2 ∧
      ∀ k : Fin n, k.val ≠ 0 → τ k ≤ 1 := by
  have hn_pos : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    exact Fin.elim0 (r.cast this)
  let z0 : Fin n := ⟨0, hn_pos⟩
  have hr0 : r = z0 := by
    by_contra hne
    have hle : z0 ≤ r := Nat.zero_le r.val
    have h2 : 2 ≤ τ z0 := hr ▸ ht.1 hle
    have h1 : τ z0 ≤ 1 := hthin z0 (Ne.symm hne)
    omega
  subst hr0
  have hn2 : 2 ≤ n := by
    have hle : τ z0 ≤ ∑ i : Fin n, τ i :=
      Finset.single_le_sum (f := τ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
    rw [ht.2, hr] at hle
    exact hle
  refine ⟨hn2, hr, ?_⟩
  intro k hk
  exact hthin k (fun h => hk (by simp [h, z0]))

private theorem cost_decomp {n : ℕ} {p q i j : Fin n} (hpq : p ≠ q) (hij : i ≠ j) :
    cost p q i j =
      4 - (if p = i then (1 : ℝ) else 0) - (if q = i then 1 else 0)
        - (if p = j then 1 else 0) - (if q = j then 1 else 0)
        - (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then 2 else 0) := by
  unfold cost
  have hp1 : (p = i) ↔ (i = p) := eq_comm
  have hq1 : (q = i) ↔ (i = q) := eq_comm
  have hp2 : (p = j) ↔ (j = p) := eq_comm
  have hq2 : (q = j) ↔ (j = q) := eq_comm
  simp only [hp1, hq1, hp2, hq2]
  by_cases h1 : i = p <;> by_cases h2 : i = q <;> by_cases h3 : j = p <;> by_cases h4 : j = q <;>
    simp_all <;> norm_num

private theorem edge_avg_le {n : ℕ} (a : Fin n → ℝ)
    (P N : Finset (Fin n)) (hP : P = Finset.univ.filter (fun v => 0 < a v))
    (hN : N = Finset.univ.filter (fun v => a v < 0))
    (A B S : ℝ) (hA_def : A = ∑ v ∈ P, (a v) ^ 2) (hB_def : B = ∑ v ∈ N, (a v) ^ 2)
    (hA : 0 < A) (hB : 0 < B) (hS : S = A + B)
    {i j : Fin n} (hij : i ≠ j) :
    S * (∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * cost p q i j) ≤
      6 * S - 3 * (a i - a j) ^ 2 := by
  classical
  let uP (v : Fin n) : ℝ := if v ∈ P then (a v) ^ 2 / A else 0
  let uN (v : Fin n) : ℝ := if v ∈ N then (a v) ^ 2 / B else 0
  have hsumP : ∑ p ∈ P, (a p) ^ 2 / A = 1 := by
    rw [← Finset.sum_div, ← hA_def, div_self hA.ne']
  have hsumN : ∑ q ∈ N, (a q) ^ 2 / B = 1 := by
    rw [← Finset.sum_div, ← hB_def, div_self hB.ne']
  have hE : ∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * cost p q i j =
      4 - uP i - uN i - uP j - uN j - 2 * (uP i * uN j + uP j * uN i) := by
    have hterm : ∀ p ∈ P, ∀ q ∈ N,
        ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * cost p q i j =
          4 * (((a p) ^ 2 / A) * ((a q) ^ 2 / B))
          - (if p = i then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
          - (if q = i then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
          - (if p = j then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
          - (if q = j then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
          - 2 * (if p = i ∧ q = j then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
          - 2 * (if p = j ∧ q = i then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0) := by
      intro p hp q hq
      have hap : 0 < a p := by rw [hP, Finset.mem_filter] at hp; exact hp.2
      have haq : a q < 0 := by rw [hN, Finset.mem_filter] at hq; exact hq.2
      have hpq : p ≠ q := fun h => by subst h; linarith
      have hpair : (if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (2 : ℝ) else 0) =
          2 * (if p = i ∧ q = j then (1 : ℝ) else 0) + 2 * (if p = j ∧ q = i then (1 : ℝ) else 0) := by
        by_cases h1 : p = i ∧ q = j
        · have h2 : ¬ (p = j ∧ q = i) := fun h => hij (h1.1.symm.trans h.1)
          rw [if_pos (Or.inl h1), if_pos h1, if_neg h2]; ring
        · by_cases h2 : p = j ∧ q = i
          · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2]; ring
          · rw [if_neg (not_or.mpr ⟨h1, h2⟩), if_neg h1, if_neg h2]; ring
      have hmul_ite (Q : Prop) [Decidable Q] :
          ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (if Q then (1 : ℝ) else 0) =
            if Q then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0 := by
        split_ifs <;> ring
      rw [cost_decomp hpq hij, hpair]
      calc
        ((a p) ^ 2 / A) * ((a q) ^ 2 / B) *
            (4 - (if p = i then (1 : ℝ) else 0) - (if q = i then 1 else 0)
              - (if p = j then 1 else 0) - (if q = j then 1 else 0)
              - (2 * (if p = i ∧ q = j then 1 else 0) + 2 * (if p = j ∧ q = i then 1 else 0)))
            = 4 * (((a p) ^ 2 / A) * ((a q) ^ 2 / B))
              - (((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (if p = i then 1 else 0))
              - (((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (if q = i then 1 else 0))
              - (((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (if p = j then 1 else 0))
              - (((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (if q = j then 1 else 0))
              - 2 * (((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (if p = i ∧ q = j then 1 else 0))
              - 2 * (((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (if p = j ∧ q = i then 1 else 0)) := by ring
        _ = _ := by simp only [hmul_ite]
    have hP1 (v : Fin n) :
        ∑ p ∈ P, ∑ q ∈ N, (if p = v then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0) = uP v := by
      have hinner (p : Fin n) :
          ∑ q ∈ N, (if p = v then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0) =
            if p = v then (a p) ^ 2 / A else 0 := by
        split_ifs
        · rw [← Finset.mul_sum, hsumN, mul_one]
        · simp
      simp_rw [hinner, Finset.sum_ite_eq', uP]
    have hN1 (v : Fin n) :
        ∑ p ∈ P, ∑ q ∈ N, (if q = v then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0) = uN v := by
      have hinner (p : Fin n) :
          ∑ q ∈ N, (if q = v then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0) =
            ((a p) ^ 2 / A) * uN v := by
        rw [Finset.sum_ite_eq']
        dsimp [uN]
        split_ifs <;> ring
      simp_rw [hinner, ← Finset.sum_mul, hsumP, one_mul]
    have hPN (v1 v2 : Fin n) :
        ∑ p ∈ P, ∑ q ∈ N, (if p = v1 ∧ q = v2 then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0) =
          uP v1 * uN v2 := by
      have hinner (p : Fin n) :
          ∑ q ∈ N, (if p = v1 ∧ q = v2 then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0) =
            if p = v1 then ((a p) ^ 2 / A) * uN v2 else 0 := by
        by_cases hp : p = v1
        · simp only [hp, true_and, Finset.sum_ite_eq', uN]
          split_ifs <;> ring
        · simp [hp]
      simp_rw [hinner, Finset.sum_ite_eq', uP]
      split_ifs <;> ring
    calc
      ∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * cost p q i j
          = ∑ p ∈ P, ∑ q ∈ N,
              (4 * (((a p) ^ 2 / A) * ((a q) ^ 2 / B))
              - (if p = i then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
              - (if q = i then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
              - (if p = j then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
              - (if q = j then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
              - 2 * (if p = i ∧ q = j then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)
              - 2 * (if p = j ∧ q = i then ((a p) ^ 2 / A) * ((a q) ^ 2 / B) else 0)) := by
            apply Finset.sum_congr rfl; intro p hp
            apply Finset.sum_congr rfl; intro q hq
            exact hterm p hp q hq
      _ = 4 - uP i - uN i - uP j - uN j - 2 * (uP i * uN j) - 2 * (uP j * uN i) := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hP1, hN1, hPN, hsumN, hsumP, mul_one]
      _ = 4 - uP i - uN i - uP j - uN j - 2 * (uP i * uN j + uP j * uN i) := by ring
  rw [hE]
  have huP_le (v : Fin n) : uP v ≤ 1 := by
    dsimp [uP]
    split_ifs with hv
    · rw [div_le_one hA, hA_def]
      exact Finset.single_le_sum (f := fun t => (a t) ^ 2) (fun _ _ => sq_nonneg _) hv
    · norm_num
  have huN_le (v : Fin n) : uN v ≤ 1 := by
    dsimp [uN]
    split_ifs with hv
    · rw [div_le_one hB, hB_def]
      exact Finset.single_le_sum (f := fun t => (a t) ^ 2) (fun _ _ => sq_nonneg _) hv
    · norm_num
  have hpairP (hi : i ∈ P) (hj : j ∈ P) : uP i + uP j ≤ 1 := by
    simp only [uP, if_pos hi, if_pos hj, ← add_div]
    rw [div_le_one hA, hA_def]
    have hsub : ({i, j} : Finset (Fin n)) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (a t) ^ 2) hsub
      (fun t _ _ => sq_nonneg (a t))
    rwa [Finset.sum_pair hij] at hsum
  have hpairN (hi : i ∈ N) (hj : j ∈ N) : uN i + uN j ≤ 1 := by
    simp only [uN, if_pos hi, if_pos hj, ← add_div]
    rw [div_le_one hB, hB_def]
    have hsub : ({i, j} : Finset (Fin n)) ⊆ N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (a t) ^ 2) hsub
      (fun t _ _ => sq_nonneg (a t))
    rwa [Finset.sum_pair hij] at hsum
  have hS_pos : 0 < S := by linarith
  rcases lt_trichotomy (a i) 0 with hiN | hi0 | hiP <;>
    rcases lt_trichotomy (a j) 0 with hjN | hj0 | hjP
  · have hiN' : i ∈ N := hN ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiN⟩
    have hjN' : j ∈ N := hN ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjN⟩
    have hiP' : i ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hjP' : j ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hsum1 := hpairN hiN' hjN'
    have h1 : uN i * B = (a i) ^ 2 := by simp [uN, hiN', div_mul_cancel₀ _ hB.ne']
    have h2 : uN j * B = (a j) ^ 2 := by simp [uN, hjN', div_mul_cancel₀ _ hB.ne']
    have huP0 : uP i = 0 ∧ uP j = 0 := ⟨if_neg hiP', if_neg hjP'⟩
    have hnn : 0 ≤ uN i + uN j := by
      have : 0 ≤ uN i := by simp [uN, hiN']; exact div_nonneg (sq_nonneg _) hB.le
      have : 0 ≤ uN j := by simp [uN, hjN']; exact div_nonneg (sq_nonneg _) hB.le
      linarith
    have hprod : 0 ≤ a i * a j := mul_nonneg_of_nonpos_of_nonpos hiN.le hjN.le
    rw [huP0.1, huP0.2]
    nlinarith
  · have hiN' : i ∈ N := hN ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiN⟩
    have hiP' : i ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hjP' : j ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hjN' : j ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have h1 : uN i * B = (a i) ^ 2 := by simp [uN, hiN', div_mul_cancel₀ _ hB.ne']
    have hu1 : uN i ≤ 1 := huN_le i
    have hu0 : 0 ≤ uN i := by simp [uN, hiN']; exact div_nonneg (sq_nonneg _) hB.le
    simp only [if_neg hiP', if_neg hjP', if_neg hjN', uP, uN] at *
    rw [hj0]
    nlinarith
  · have hiN' : i ∈ N := hN ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiN⟩
    have hjP' : j ∈ P := hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩
    have hiP' : i ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hjN' : j ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have h1 : uN i * B = (a i) ^ 2 := by simp [uN, hiN', div_mul_cancel₀ _ hB.ne']
    have h2 : uP j * A = (a j) ^ 2 := by simp [uP, hjP', div_mul_cancel₀ _ hA.ne']
    have hu1 : uN i ≤ 1 := huN_le i
    have hv1 : uP j ≤ 1 := huP_le j
    have hcs : (a i - a j) ^ 2 ≤ S * (uN i + uP j) := by
      have hsq : 0 ≤ (A * a i + B * a j) ^ 2 := sq_nonneg _
      have hAB : 0 < A * B := mul_pos hA hB
      have hmul : A * B * (a i - a j) ^ 2 ≤ A * B * (S * (uN i + uP j)) := by
        have hR : A * B * (S * (uN i + uP j)) = S * (A * (uN i * B) + B * (uP j * A)) := by ring
        rw [hR, h1, h2, hS]
        nlinarith
      nlinarith
    have hz : uP i = 0 ∧ uN j = 0 := ⟨if_neg hiP', if_neg hjN'⟩
    rw [hz.1, hz.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)]
  · have hjN' : j ∈ N := hN ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjN⟩
    have hiP' : i ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hiN' : i ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hjP' : j ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have h1 : uN j * B = (a j) ^ 2 := by simp [uN, hjN', div_mul_cancel₀ _ hB.ne']
    have hu1 : uN j ≤ 1 := huN_le j
    have hu0 : 0 ≤ uN j := by simp [uN, hjN']; exact div_nonneg (sq_nonneg _) hB.le
    have hz : uP i = 0 ∧ uN i = 0 ∧ uP j = 0 := ⟨if_neg hiP', if_neg hiN', if_neg hjP'⟩
    rw [hz.1, hz.2.1, hz.2.2, hi0]
    nlinarith
  · have hiP' : i ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hiN' : i ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hjP' : j ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hjN' : j ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hz : uP i = 0 ∧ uN i = 0 ∧ uP j = 0 ∧ uN j = 0 :=
      ⟨if_neg hiP', if_neg hiN', if_neg hjP', if_neg hjN'⟩
    rw [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hi0, hj0]
    nlinarith
  · have hjP' : j ∈ P := hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩
    have hiP' : i ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hiN' : i ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hjN' : j ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have h1 : uP j * A = (a j) ^ 2 := by simp [uP, hjP', div_mul_cancel₀ _ hA.ne']
    have hu1 : uP j ≤ 1 := huP_le j
    have hu0 : 0 ≤ uP j := by simp [uP, hjP']; exact div_nonneg (sq_nonneg _) hA.le
    have hz : uP i = 0 ∧ uN i = 0 ∧ uN j = 0 := ⟨if_neg hiP', if_neg hiN', if_neg hjN'⟩
    rw [hz.1, hz.2.1, hz.2.2, hi0]
    nlinarith
  · have hiP' : i ∈ P := hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP⟩
    have hjN' : j ∈ N := hN ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjN⟩
    have hiN' : i ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hjP' : j ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have h1 : uP i * A = (a i) ^ 2 := by simp [uP, hiP', div_mul_cancel₀ _ hA.ne']
    have h2 : uN j * B = (a j) ^ 2 := by simp [uN, hjN', div_mul_cancel₀ _ hB.ne']
    have hu1 : uP i ≤ 1 := huP_le i
    have hv1 : uN j ≤ 1 := huN_le j
    have hcs : (a i - a j) ^ 2 ≤ S * (uP i + uN j) := by
      have hsq : 0 ≤ (B * a i + A * a j) ^ 2 := sq_nonneg _
      have hAB : 0 < A * B := mul_pos hA hB
      have hmul : A * B * (a i - a j) ^ 2 ≤ A * B * (S * (uP i + uN j)) := by
        have hR : A * B * (S * (uP i + uN j)) = S * (B * (uP i * A) + A * (uN j * B)) := by ring
        rw [hR, h1, h2, hS]
        nlinarith
      nlinarith
    have hz : uN i = 0 ∧ uP j = 0 := ⟨if_neg hiN', if_neg hjP'⟩
    rw [hz.1, hz.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (sub_nonneg.mpr hv1)]
  · have hiP' : i ∈ P := hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP⟩
    have hiN' : i ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hjP' : j ∉ P := fun h => by linarith [(Finset.mem_filter.mp (hP ▸ h)).2]
    have hjN' : j ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have h1 : uP i * A = (a i) ^ 2 := by simp [uP, hiP', div_mul_cancel₀ _ hA.ne']
    have hu1 : uP i ≤ 1 := huP_le i
    have hu0 : 0 ≤ uP i := by simp [uP, hiP']; exact div_nonneg (sq_nonneg _) hA.le
    have hz : uN i = 0 ∧ uP j = 0 ∧ uN j = 0 := ⟨if_neg hiN', if_neg hjP', if_neg hjN'⟩
    rw [hz.1, hz.2.1, hz.2.2, hj0]
    nlinarith
  · have hiP' : i ∈ P := hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP⟩
    have hjP' : j ∈ P := hP ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩
    have hiN' : i ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hjN' : j ∉ N := fun h => by linarith [(Finset.mem_filter.mp (hN ▸ h)).2]
    have hsum1 := hpairP hiP' hjP'
    have h1 : uP i * A = (a i) ^ 2 := by simp [uP, hiP', div_mul_cancel₀ _ hA.ne']
    have h2 : uP j * A = (a j) ^ 2 := by simp [uP, hjP', div_mul_cancel₀ _ hA.ne']
    have hz : uN i = 0 ∧ uN j = 0 := ⟨if_neg hiN', if_neg hjN'⟩
    have hnn : 0 ≤ uP i + uP j := by
      have : 0 ≤ uP i := by simp [uP, hiP']; exact div_nonneg (sq_nonneg _) hA.le
      have : 0 ≤ uP j := by simp [uP, hjP']; exact div_nonneg (sq_nonneg _) hA.le
      linarith
    have hprod : 0 ≤ a i * a j := mul_nonneg hiP.le hjP.le
    rw [hz.1, hz.2]
    nlinarith

private theorem hook_rayleigh_bound {n : ℕ} {τ : Rows n} (ht : isPartition τ)
    (hn : 2 ≤ n) (ht0 : τ ⟨0, by omega⟩ = 2) (ht1 : ∀ k : Fin n, k.val ≠ 0 → τ k ≤ 1)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {p0 q0 : Fin n} (hmin : ∀ p q : Fin n, p ≠ q → pivotD w p0 q0 ≤ pivotD w p q) :
    pivotD w p0 q0 ≤ 3 * minEigenvalue τ w := by
  classical
  let T0 : Boxes τ ≃ Fin n := boxEquivFin ht
  let b0 : Boxes τ := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by dsimp; omega⟩
  let b1 : Boxes τ := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by dsimp; omega⟩
  have hbne : b0 ≠ b1 := by
    intro h
    have := congrArg (fun z : Boxes τ => z.val.2.val) h
    simp [b0, b1] at this
  have hcol_unique : ∀ b : Boxes τ, b.val.2.val = 1 ↔ b = b1 := by
    intro b
    constructor
    · intro h1
      have hrow0 : b.val.1.val = 0 := by
        by_contra hnz
        have hle := ht1 b.val.1 hnz
        have hlt := b.property
        omega
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext hrow0
      · exact Fin.ext h1
    · rintro rfl
      rfl
  have hcol_zero : ∀ b : Boxes τ, b ≠ b1 → b.val.2.val = 0 := by
    intro b hne
    have hnot1 : b.val.2.val ≠ 1 := fun h => hne ((hcol_unique b).mp h)
    by_cases hr0 : b.val.1.val = 0
    · have hlt := b.property
      have hrow : b.val.1 = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hrow, ht0] at hlt
      omega
    · have hle := ht1 b.val.1 hr0
      have hlt := b.property
      omega
  let u0 : Fin n := T0 b0
  let v0 : Fin n := T0 b1
  have huv0 : u0 ≠ v0 := fun h => hbne (T0.injective h)
  have hcol_stab_iff : ∀ h : Equiv.Perm (Fin n),
      (∀ i, (T0.symm (h i)).val.2 = (T0.symm i).val.2) ↔ h v0 = v0 := by
    intro h
    constructor
    · intro hc
      have h1 := congrArg Fin.val (hc v0)
      have hv0 : T0.symm v0 = b1 := T0.symm_apply_apply b1
      rw [hv0] at h1
      have h2 : T0.symm (h v0) = b1 := (hcol_unique _).mp h1
      exact T0.symm.injective (h2.trans hv0.symm)
    · intro hv i
      apply Fin.ext
      by_cases hi : i = v0
      · subst hi
        rw [hv]
      · have hhi : h i ≠ v0 := fun eq => hi (h.injective (eq.trans hv.symm))
        have hb1 : T0.symm i ≠ b1 := fun eq => hi (T0.symm.injective (eq.trans (T0.symm_apply_apply b1).symm))
        have hb2 : T0.symm (h i) ≠ b1 := fun eq => hhi (T0.symm.injective (eq.trans (T0.symm_apply_apply b1).symm))
        rw [hcol_zero _ hb1, hcol_zero _ hb2]
  let e (v : Fin n) : Tabloid n → ℝ :=
    sgnR (Equiv.swap v0 v) • polytabloid (T0.trans (Equiv.swap v0 v))
  have hpoly_eq : ∀ σ : Equiv.Perm (Fin n),
      polytabloid (T0.trans σ) = sgnR σ • e (σ v0) := by
    intro σ
    funext tab
    let sw := Equiv.swap v0 (σ v0)
    let h := sw * σ
    have hfix : h v0 = v0 := by simp [h, sw]
    have hcomp : tab ∘ σ = (tab ∘ sw) ∘ h := by
      funext i
      simp [h, sw]
    have h1 : polytabloid (T0.trans σ) tab = polytabloid (T0.trans h) (tab ∘ sw) := by
      rw [polytabloid_comp, polytabloid_comp, hcomp]
    rw [h1, polytabloid_col_stab T0 h ((hcol_stab_iff h).mpr hfix) (tab ∘ sw), ← polytabloid_comp]
    simp only [e, Pi.smul_apply, smul_eq_mul, sw, h, sgnR_mul]
    ring
  have he_action : ∀ (v : Fin n) (σ : Equiv.Perm (Fin n)) (tab : Tabloid n),
      e v (tab ∘ σ) = sgnR σ * e (σ v) tab := by
    intro v σ tab
    let sw := Equiv.swap v0 v
    have h1 : e v (tab ∘ σ) = sgnR sw * polytabloid (T0.trans (σ * sw)) tab := by
      simp only [e, Pi.smul_apply, smul_eq_mul, polytabloid_comp]
      rfl
    rw [h1, hpoly_eq (σ * sw)]
    simp only [Pi.smul_apply, smul_eq_mul, sgnR_mul]
    have h2 : (σ * sw) v0 = σ v := by simp [sw]
    rw [h2]
    calc
      sgnR sw * (sgnR σ * sgnR sw * e (σ v) tab) = (sgnR sw * sgnR sw) * (sgnR σ * e (σ v) tab) := by ring
      _ = sgnR σ * e (σ v) tab := by rw [sgnR_sq, one_mul]
  have hsum_e : ∀ tab : Tabloid n, ∑ v : Fin n, e v tab = 0 := by
    intro tab
    let row := fun i : Fin n => (T0.symm i).val.1
    let col := fun i : Fin n => (T0.symm i).val.2
    have hterm : ∀ v : Fin n,
        e v tab = ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => g v0 = v0),
          if tab = (fun i => row ((Equiv.swap v0 v * g).symm i))
          then sgnR (Equiv.swap v0 v * g) else 0 := by
      intro v
      let sw := Equiv.swap v0 v
      simp only [e, Pi.smul_apply, smul_eq_mul, polytabloid_comp]
      change sgnR sw * (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun g => ∀ i, col (g i) = col i),
          if tab ∘ sw = (fun i => row (g.symm i)) then sgnR g else 0) = _
      have hfilt : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => ∀ i, col (g i) = col i) =
          (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => g v0 = v0) := by
        ext g
        simpa [col] using hcol_stab_iff g
      rw [hfilt, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      have hiff : (tab ∘ sw = fun i => row (g.symm i)) ↔
          (tab = fun i => row ((sw * g).symm i)) := by
        have hsymm : ∀ i, (sw * g).symm i = g.symm (sw i) := by
          intro i
          apply (sw * g).injective
          simp [sw]
        constructor
        · intro ht
          funext i
          have hi := congrFun ht (sw i)
          simpa [hsymm, sw] using hi
        · intro ht
          funext i
          rw [Function.comp_apply, ht]
          dsimp only
          rw [hsymm]
          simp [sw]
      by_cases ht : tab ∘ sw = fun i => row (g.symm i)
      · rw [if_pos ht, if_pos (hiff.mp ht), sgnR_mul]
      · rw [if_neg ht, if_neg (mt hiff.mpr ht), mul_zero]
    simp_rw [hterm]
    let f (π : Equiv.Perm (Fin n)) : ℝ :=
      if tab = (fun i => row (π.symm i)) then sgnR π else 0
    have hsplit : (∑ v : Fin n, ∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun g => g v0 = v0), f (Equiv.swap v0 v * g)) = ∑ π : Equiv.Perm (Fin n), f π := by
      have h1 : ∀ v : Fin n,
          (∑ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun g => g v0 = v0),
            f (Equiv.swap v0 v * g)) =
          ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => π v0 = v), f π := by
        intro v
        let sw := Equiv.swap v0 v
        rw [Finset.sum_filter, Finset.sum_filter]
        let mulSw : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
          { toFun := fun g => sw * g
            invFun := fun π => sw * π
            left_inv := fun g => by ext i; simp [sw]
            right_inv := fun π => by ext i; simp [sw] }
        conv_rhs => rw [← Equiv.sum_comp mulSw]
        apply Finset.sum_congr rfl
        intro g _
        have hiff : g v0 = v0 ↔ (mulSw g) v0 = v := by
          change g v0 = v0 ↔ (sw * g) v0 = v
          constructor
          · intro h; simp [sw, h]
          · intro h
            have h' : sw (g v0) = sw v0 := by simpa [sw] using h
            exact sw.injective h'
        by_cases hg : g v0 = v0
        · rw [if_pos hg, if_pos (hiff.mp hg)]
          rfl
        · rw [if_neg hg, if_neg (mt hiff.mpr hg)]
      simp_rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) => π v0)
        (fun _ _ => Finset.mem_univ _)]
    rw [hsplit]
    let flip : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun π => π * Equiv.swap u0 v0
        invFun := fun π => π * Equiv.swap u0 v0
        left_inv := fun π => by ext i; simp
        right_inv := fun π => by ext i; simp }
    have hrow_swap : ∀ i : Fin n, row (Equiv.swap u0 v0 i) = row i := by
      intro i
      dsimp [row]
      by_cases hi1 : i = u0
      · subst hi1
        simp [u0, v0, b0, b1]
      · by_cases hi2 : i = v0
        · subst hi2
          simp [u0, v0, b0, b1]
        · simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
    have hneg : ∑ π : Equiv.Perm (Fin n), f π = - ∑ π : Equiv.Perm (Fin n), f π := by
      conv_lhs => rw [← Equiv.sum_comp flip]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro π _
      dsimp [flip, f]
      have hreq : (fun i => row ((π * Equiv.swap u0 v0).symm i)) = fun i => row (π.symm i) := by
        funext i
        have h1 : (π * Equiv.swap u0 v0).symm i = Equiv.swap u0 v0 (π.symm i) := by
          apply (π * Equiv.swap u0 v0).injective
          simp
        rw [h1, hrow_swap]
      rw [hreq, sgnR_mul, sgnR_swap huv0]
      split_ifs <;> ring
    linarith
  let G (u v : Fin n) : ℝ := ∑ tab : Tabloid n, e u tab * e v tab
  have hG_inv : ∀ (σ : Equiv.Perm (Fin n)) (u v : Fin n), G (σ u) (σ v) = G u v := by
    intro σ u v
    let compPerm : Equiv.Perm (Tabloid n) :=
      { toFun := fun t => t ∘ σ
        invFun := fun t => t ∘ σ.symm
        left_inv := fun t => by funext k; simp
        right_inv := fun t => by funext k; simp }
    dsimp [G]
    symm
    rw [← Equiv.sum_comp compPerm]
    apply Finset.sum_congr rfl
    intro tab _
    dsimp [compPerm]
    rw [he_action u σ tab, he_action v σ tab]
    calc
      sgnR σ * e (σ u) tab * (sgnR σ * e (σ v) tab) = (sgnR σ * sgnR σ) * (e (σ u) tab * e (σ v) tab) := by ring
      _ = e (σ u) tab * e (σ v) tab := by rw [sgnR_sq, one_mul]
  let α : ℝ := G v0 v0
  let β : ℝ := G v0 u0
  have hα_pos : 0 < α := by
    have hev0 : e v0 ≠ 0 := by
      intro h0
      have h1 := congrFun h0 (fun i => (T0.symm i).val.1)
      have hsw : Equiv.swap v0 v0 = 1 := Equiv.swap_self v0
      have hT : T0.trans (1 : Equiv.Perm (Fin n)) = T0 := by ext x; rfl
      simp only [e, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hsw, hT] at h1
      have h2 : sgnR (1 : Equiv.Perm (Fin n)) = 1 := by simp [sgnR]
      rw [h2, one_mul, polytabloid_self_eq_one T0] at h1
      norm_num at h1
    have hmp := mass_pos_local hev0
    simpa [α, G, sq] using hmp
  have hG_diag : ∀ u : Fin n, G u u = α := by
    intro u
    have := hG_inv (Equiv.swap v0 u) v0 v0
    simpa [α] using this
  have hG_off : ∀ u v : Fin n, u ≠ v → G u v = β := by
    intro u v huv
    let σ1 := Equiv.swap v0 u
    let u0' := σ1 u0
    have hu0' : u0' ≠ u := by
      intro h
      have h2 : σ1 u0 = σ1 v0 := by simp [u0', σ1, h]
      exact huv0 (σ1.injective h2)
    let σ2 := Equiv.swap u0' v
    let σ := σ2 * σ1
    have h1 : σ v0 = u := by
      change σ2 (σ1 v0) = u
      have : σ1 v0 = u := by simp [σ1]
      rw [this]
      exact Equiv.swap_apply_of_ne_of_ne hu0'.symm huv
    have h2 : σ u0 = v := by
      change σ2 u0' = v
      simp [σ2]
    have := hG_inv σ v0 u0
    rwa [h1, h2] at this
  have hαβ : α + ((n : ℝ) - 1) * β = 0 := by
    have hzero : ∑ v : Fin n, G v0 v = 0 := by
      dsimp [G]
      rw [← Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro tab _
      rw [← Finset.mul_sum, hsum_e tab, mul_zero]
    have hsplit : ∑ v : Fin n, G v0 v = G v0 v0 + ∑ v ∈ Finset.univ.erase v0, G v0 v := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
    have hoff : ∑ v ∈ Finset.univ.erase v0, G v0 v = ((n : ℝ) - 1) * β := by
      have hcongr : ∑ v ∈ Finset.univ.erase v0, G v0 v = ∑ _v ∈ Finset.univ.erase v0, β := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hG_off v0 v (Finset.ne_of_mem_erase hv).symm
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v0),
        Finset.card_univ, Fintype.card_fin]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
      rw [hcast]
    rw [hsplit, hoff] at hzero
    exact hzero
  have hinner : ∀ (a b : Fin n → ℝ), (∑ v, b v = 0) →
      (∑ tab : Tabloid n, (∑ u, a u * e u tab) * (∑ v, b v * e v tab)) =
        (α - β) * ∑ u, a u * b u := by
    intro a b hb0
    calc
      ∑ tab : Tabloid n, (∑ u, a u * e u tab) * (∑ v, b v * e v tab)
          = ∑ tab : Tabloid n, ∑ u, ∑ v, a u * b v * (e u tab * e v tab) := by
            apply Finset.sum_congr rfl; intro tab _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            ring
      _ = ∑ u, ∑ v, a u * b v * G u v := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro v _
            rw [← Finset.mul_sum]
      _ = ∑ u, a u * ((α - β) * b u) := by
            apply Finset.sum_congr rfl; intro u _
            have hsplit : ∑ v : Fin n, a u * b v * G u v =
                a u * b u * G u u + ∑ v ∈ Finset.univ.erase u, a u * b v * G u v := by
              rw [Finset.add_sum_erase Finset.univ (fun v => a u * b v * G u v) (Finset.mem_univ u)]
            rw [hsplit, hG_diag u]
            have hoff : ∑ v ∈ Finset.univ.erase u, a u * b v * G u v =
                a u * β * ∑ v ∈ Finset.univ.erase u, b v := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro v hv
              rw [hG_off u v (Finset.ne_of_mem_erase hv).symm]
              ring
            have hrem : ∑ v ∈ Finset.univ.erase u, b v = - b u := by
              have h1 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ u)
              linarith
            rw [hoff, hrem]
            ring
      _ = (α - β) * ∑ u, a u * b u := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            ring
  have hαβ_pos : 0 < α - β := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hβ_neg : β < 0 := by nlinarith
    linarith
  have hne : {r | ∃ x ∈ specht τ, x ≠ 0 ∧ r = energy w x / ∑ t, (x t) ^ 2}.Nonempty := by
    refine ⟨energy w (polytabloid T0) / ∑ t, (polytabloid T0 t) ^ 2,
      polytabloid T0, Submodule.subset_span ⟨T0, rfl⟩, ?_, rfl⟩
    intro h0
    have := congrFun h0 (fun i => (T0.symm i).val.1)
    rw [polytabloid_self_eq_one T0] at this
    norm_num at this
  have hspan_le : specht τ ≤ Submodule.span ℝ (Set.range e) := by
    rw [specht, Submodule.span_le]
    rintro _ ⟨T, rfl⟩
    have hT : T = T0.trans (T0.symm.trans T) := by ext x; simp
    dsimp only
    rw [hT, hpoly_eq (T0.symm.trans T)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hgoal_div : pivotD w p0 q0 / 3 ≤ minEigenvalue τ w := by
    unfold minEigenvalue
    apply le_csInf hne
    rintro _ ⟨x, hx, hxn, rfl⟩
    have hx' : x ∈ Submodule.span ℝ (Set.range e) := hspan_le hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨a0, ha0⟩ := hx'
    let μ : ℝ := (∑ u : Fin n, a0 u) / (n : ℝ)
    let a : Fin n → ℝ := fun u => a0 u - μ
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have ha_sum : ∑ u : Fin n, a u = 0 := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, μ]
      field_simp
      ring
    have hx_eq : ∀ tab : Tabloid n, x tab = ∑ u : Fin n, a u * e u tab := by
      intro tab
      have h1 : x tab = (∑ u : Fin n, a0 u • e u) tab := congrFun ha0.symm tab
      rw [h1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_e tab, mul_zero, sub_zero]
    let S : ℝ := ∑ u : Fin n, (a u) ^ 2
    have hmass : ∑ tab : Tabloid n, (x tab) ^ 2 = (α - β) * S := by
      have h1 := hinner a a ha_sum
      simp_rw [← hx_eq, ← sq] at h1
      exact h1
    have hS_pos : 0 < S := by
      have hm := mass_pos_local hxn
      rw [hmass] at hm
      nlinarith
    have hedge : ∀ i j : Fin n, i < j →
        ∑ tab : Tabloid n, x tab * (x tab - x (tab ∘ Equiv.swap i j)) =
          (α - β) * (2 * S - (a i - a j) ^ 2) := by
      intro i j hij
      let s := Equiv.swap i j
      let b : Fin n → ℝ := fun u => a u + a (s u)
      have hb_sum : ∑ u : Fin n, b u = 0 := by
        simp only [b, Finset.sum_add_distrib, Equiv.sum_comp s a, ha_sum, add_zero]
      have hdiff : ∀ tab : Tabloid n, x tab - x (tab ∘ s) = ∑ u : Fin n, b u * e u tab := by
        intro tab
        rw [hx_eq tab, hx_eq (tab ∘ s)]
        have hcomp : ∑ u : Fin n, a u * e u (tab ∘ s) = - ∑ u : Fin n, a (s u) * e u tab := by
          have h1 : ∑ u : Fin n, a u * e u (tab ∘ s) =
              ∑ u : Fin n, a u * (- e (s u) tab) := by
            apply Finset.sum_congr rfl; intro u _
            rw [he_action u s tab, sgnR_swap hij.ne]
            ring
          rw [h1]
          simp_rw [mul_neg, Finset.sum_neg_distrib]
          congr 1
          rw [← Equiv.sum_comp s (fun u => a (s u) * e u tab)]
          apply Finset.sum_congr rfl; intro u _
          simp [s]
        rw [hcomp, sub_neg_eq_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        dsimp [b]
        ring
      have h2 := hinner a b hb_sum
      simp_rw [← hx_eq, ← hdiff] at h2
      rw [h2]
      congr 1
      have hsum_ab : ∑ u : Fin n, a u * b u = 2 * S - (a i - a j) ^ 2 := by
        have hsplit : ∑ u : Fin n, a u * (a u - a (s u)) = (a i - a j) ^ 2 := by
          have hzero : ∀ u : Fin n, u ≠ i → u ≠ j → a u * (a u - a (s u)) = 0 := by
            intro u hui huj
            simp [s, Equiv.swap_apply_of_ne_of_ne hui huj]
          rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hij.ne]
            simp [s]
            ring
          · intro u _ hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            exact hzero u hu.1 hu.2
        have hsum_add : ∑ u : Fin n, a u * b u + ∑ u : Fin n, a u * (a u - a (s u)) = 2 * S := by
          rw [← Finset.sum_add_distrib]
          dsimp [b, S]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro u _
          ring
        linarith
      exact hsum_ab
    have henergy_eq : 3 * energy w x = (α - β) * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        w i j * (6 * S - 3 * (a i - a j) ^ 2) := by
      unfold energy
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [hedge i j (Finset.mem_filter.mp hj).2]
      ring
    let P : Finset (Fin n) := Finset.univ.filter (fun v => 0 < a v)
    let N : Finset (Fin n) := Finset.univ.filter (fun v => a v < 0)
    let A : ℝ := ∑ v ∈ P, (a v) ^ 2
    let B : ℝ := ∑ v ∈ N, (a v) ^ 2
    have hS_AB : S = A + B := by
      dsimp [S, A, B]
      rw [← Finset.sum_add_sum_compl P (fun v => (a v) ^ 2)]
      congr 1
      symm
      apply Finset.sum_subset
      · intro v hv
        rw [Finset.mem_compl]
        intro hvP
        have h1 := (Finset.mem_filter.mp hv).2
        have h2 := (Finset.mem_filter.mp hvP).2
        linarith
      · intro v hv hvN
        have hnotP : ¬ 0 < a v := fun h => (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hnotN : ¬ a v < 0 := fun h => hvN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : a v = 0 := by linarith
        simp [h0]
    have hP_ne : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hle : ∀ v : Fin n, 0 ≤ - a v := by
        intro v
        have hv : v ∉ P := by simp [h]
        have hnot : ¬ 0 < a v := fun hp => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        linarith
      have hsum0 : ∑ v : Fin n, (- a v) = 0 := by simp [Finset.sum_neg_distrib, ha_sum]
      have hall0 : ∀ v ∈ (Finset.univ : Finset (Fin n)), - a v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hle v)).mp hsum0
      have hS0 : S = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        have : a v = 0 := by linarith [hall0 v (Finset.mem_univ v)]
        simp [this]
      linarith
    have hN_ne : N.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hle : ∀ v : Fin n, 0 ≤ a v := by
        intro v
        have hv : v ∉ N := by simp [h]
        have hnot : ¬ a v < 0 := fun hn => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
        linarith
      have hall0 : ∀ v ∈ (Finset.univ : Finset (Fin n)), a v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hle v)).mp ha_sum
      have hS0 : S = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        simp [hall0 v (Finset.mem_univ v)]
      linarith
    have hA_pos : 0 < A := by
      apply Finset.sum_pos _ hP_ne
      intro v hv
      exact sq_pos_of_pos (Finset.mem_filter.mp hv).2
    have hB_pos : 0 < B := by
      apply Finset.sum_pos _ hN_ne
      intro v hv
      exact sq_pos_of_neg (Finset.mem_filter.mp hv).2
    have hsumP : ∑ p ∈ P, (a p) ^ 2 / A = 1 := by
      rw [← Finset.sum_div]; exact div_self hA_pos.ne'
    have hsumN : ∑ q ∈ N, (a q) ^ 2 / B = 1 := by
      rw [← Finset.sum_div]; exact div_self hB_pos.ne'
    have hD_le_avg : pivotD w p0 q0 ≤
        ∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * pivotD w p q := by
      have h1 : pivotD w p0 q0 =
          ∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * pivotD w p0 q0 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hsumN, mul_one, hsumP, one_mul]
      rw [h1]
      apply Finset.sum_le_sum; intro p hp
      apply Finset.sum_le_sum; intro q hq
      have hpq : p ≠ q := by
        intro h; subst h
        linarith [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2]
      have hwt : 0 ≤ ((a p) ^ 2 / A) * ((a q) ^ 2 / B) :=
        mul_nonneg (div_nonneg (sq_nonneg _) hA_pos.le) (div_nonneg (sq_nonneg _) hB_pos.le)
      exact mul_le_mul_of_nonneg_left (hmin p q hpq) hwt
    have havg_eq : (∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * pivotD w p q) =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * (∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * cost p q i j) := by
      dsimp only [pivotD]
      calc
        ∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) *
            ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), w i j * cost p q i j
            = ∑ p ∈ P, ∑ i : Fin n, ∑ q ∈ N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (w i j * cost p q i j) := by
              apply Finset.sum_congr rfl; intro p _
              trans ∑ q ∈ N, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
                  ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (w i j * cost p q i j)
              · apply Finset.sum_congr rfl; intro q _
                simp_rw [Finset.mul_sum]
              · exact Finset.sum_comm
        _ = ∑ i : Fin n, ∑ p ∈ P, ∑ j ∈ Finset.univ.filter (fun j => i < j), ∑ q ∈ N,
              ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * (w i j * cost p q i j) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              apply Finset.sum_congr rfl; intro p _
              exact Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              w i j * (∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * cost p q i j) := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro q _
              ring
    have hS_D : S * pivotD w p0 q0 ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          w i j * (6 * S - 3 * (a i - a j) ^ 2) := by
      calc
        S * pivotD w p0 q0
            ≤ S * (∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * pivotD w p q) :=
              mul_le_mul_of_nonneg_left hD_le_avg hS_pos.le
        _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              w i j * (S * (∑ p ∈ P, ∑ q ∈ N, ((a p) ^ 2 / A) * ((a q) ^ 2 / B) * cost p q i j)) := by
              rw [havg_eq, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _
              ring
        _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              w i j * (6 * S - 3 * (a i - a j) ^ 2) := by
              apply Finset.sum_le_sum; intro i _
              apply Finset.sum_le_sum; intro j hj
              exact mul_le_mul_of_nonneg_left
                (edge_avg_le a P N rfl rfl A B S rfl rfl hA_pos hB_pos hS_AB
                  (Finset.mem_filter.mp hj).2.ne)
                (hw i j (Finset.mem_filter.mp hj).2)
    have hfin : pivotD w p0 q0 * (∑ tab : Tabloid n, (x tab) ^ 2) ≤ 3 * energy w x := by
      rw [hmass, henergy_eq]
      have := mul_le_mul_of_nonneg_left hS_D hαβ_pos.le
      linarith
    have hm_pos : 0 < ∑ tab : Tabloid n, (x tab) ^ 2 := mass_pos_local hxn
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hm_pos]
    linarith
  linarith

theorem OMA.solution : OMA.R_arxiv_2610_22151_R1.H1 := by
  intro n σ τ hs ht hdom r hr hthin w hw
  obtain ⟨hn, ht0, ht1⟩ := hook_structure ht hr hthin
  have hσ0 : 2 ≤ σ ⟨0, by omega⟩ := by
    have hd := hdom 1
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < 1) = {⟨0, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, ht0] at hd
    exact hd
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun pq => pq.1 < pq.2)
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Fin.mk_lt_mk.mpr (by omega)
  obtain ⟨⟨p0, q0⟩, hpq0_mem, hpq0_min⟩ :=
    Finset.exists_min_image pairs (fun pq => pivotD w pq.1 pq.2) hpairs_ne
  have hpq0 : p0 < q0 := (Finset.mem_filter.mp hpq0_mem).2
  refine ⟨p0, q0, hpq0, ?_, ?_⟩
  · exact two_mul_minEigenvalue_le_pivotD hs hn hσ0 w hw hpq0
  · apply hook_rayleigh_bound ht hn ht0 ht1 w hw
    intro p q hpq
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact hpq0_min (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · rw [pivotD_comm w p q]
      exact hpq0_min (q, p) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
