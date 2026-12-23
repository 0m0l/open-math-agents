import OMAStatements.S_mo_88698

open OMA.S_mo_88698
open Set
open scoped BigOperators

namespace OMA.P_mo_88698

lemma extreme_criterion {J V : Type*} [AddCommGroup V] [Module ℝ V]
    (row : J → V →ₗ[ℝ] ℝ) (bound : J → ℝ) (u : V)
    (hu : u ∈ feasible row bound) :
    u ∈ extremePoints ℝ (feasible row bound) ↔
      ∀ w : V, (∀ j, |row j w| ≤ bound j - row j u) → w = 0 := by
  constructor
  · intro he w hw
    have hplus : u + w ∈ feasible row bound := by
      intro j
      have h := (abs_le.mp (hw j)).2
      change row j (u + w) ≤ bound j
      rw [map_add]
      linarith
    have hminus : u - w ∈ feasible row bound := by
      intro j
      have h := (abs_le.mp (hw j)).1
      change row j (u - w) ≤ bound j
      rw [map_sub]
      linarith
    have h := he.2 hplus hminus (mem_openSegment_add_sub (𝕜 := ℝ) u w)
    exact add_left_cancel (h.trans (add_zero u).symm)
  · intro hw
    refine ⟨hu, ?_⟩
    intro v hv z hz hs
    obtain ⟨a,b,ha,hb,hab,e⟩ := hs
    let w := (a*b) • (v-z)
    have hzero : w = 0 := hw w (by
      intro j
      have h_v : row j v ≤ bound j := hv j
      have h_z : row j z ≤ bound j := hz j
      have he := congrArg (row j) e
      simp only [map_add, map_smul, smul_eq_mul] at he
      have h1 : 0 ≤ a + a*b := by positivity
      have h2 : 0 ≤ b - a*b := by nlinarith [mul_nonneg hb.le (show 0 ≤ 1-a by linarith)]
      have h3 : 0 ≤ a - a*b := by nlinarith [mul_nonneg ha.le (show 0 ≤ 1-b by linarith)]
      have h4 : 0 ≤ b + a*b := by positivity
      change |row j ((a*b) • (v-z))| ≤ _
      rw [map_smul, map_sub, smul_eq_mul, abs_le]
      have habb : (a+b) * bound j = bound j := by rw [hab, one_mul]
      constructor
      · nlinarith only [he, habb, mul_nonneg h3 (sub_nonneg.mpr h_v), mul_nonneg h4 (sub_nonneg.mpr h_z)]
      · nlinarith only [he, habb, mul_nonneg h1 (sub_nonneg.mpr h_v), mul_nonneg h2 (sub_nonneg.mpr h_z)])
    have hvz : v = z := by
      change (a*b) • (v-z) = 0 at hzero
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (mul_pos ha hb).ne')
    subst z
    rw [← add_smul, hab, one_smul] at e
    exact e

lemma coeff_formula {n : ℕ} (f : Record n →L[ℝ] ℝ) (p : Record n) :
    f p = (∑ i : Fin n, p.1 i * f (Pi.single i 1, 0)) + p.2 * f (0,1) := by
  classical
  let g : Coordinates n →ₗ[ℝ] ℝ := f.toLinearMap.comp (LinearMap.inl ℝ (Coordinates n) ℝ)
  have hg : g p.1 = ∑ i : Fin n, p.1 i * f (Pi.single i 1, 0) := by
    calc
      g p.1 = g (∑ i : Fin n, Pi.single i (p.1 i)) := by rw [Finset.univ_sum_single]
      _ = ∑ i : Fin n, p.1 i * f (Pi.single i 1, 0) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have h : Pi.single i (p.1 i) = p.1 i • (Pi.single i 1 : Coordinates n) := by
          rw [← Pi.single_smul]
          simp
        rw [h, map_smul]
        rfl
  have hp : (p.1,0) + p.2 • (0,1) = p := by ext <;> simp
  calc
    f p = f ((p.1,0) + p.2 • (0,1)) := congrArg f hp.symm
    _ = g p.1 + p.2 * f (0,1) := by rw [map_add, map_smul]; rfl
    _ = _ := by rw [hg]

lemma closure_nonneg {n : ℕ} {s : Set (Record n)} (f : Record n →ₗ[ℝ] ℝ)
    (hf : ∀ p ∈ s, 0 ≤ f p) {p : Record n}
    (hp : p ∈ closure (PointedCone.hull ℝ s : Set (Record n))) : 0 ≤ f p := by
  let C := (PointedCone.positive ℝ ℝ).comap f
  have hsub : PointedCone.hull ℝ s ≤ C := Submodule.span_le.mpr hf
  have hclosed : IsClosed {p : Record n | 0 ≤ f p} :=
    isClosed_le continuous_const f.continuous_of_finiteDimensional
  exact (closure_minimal (fun p hp => hsub hp) hclosed) hp

end OMA.P_mo_88698

open OMA.P_mo_88698

theorem OMA.solution : type_of% @OMA.S_mo_88698.main := by
  classical
  intro d m Ω ho h0 a b u row bound hu
  rw [extreme_criterion row bound u hu]
  constructor
  · intro he x n tests
    by_contra h
    let s := records row (fun j => bound j - row j u) tests
    let C : ProperCone ℝ (Record n) :=
      ⟨(PointedCone.hull ℝ s).closure, isClosed_closure⟩
    let p : Record n := ((fun i => evaluate x (tests i)), 0)
    obtain ⟨f, hf, hneg⟩ := C.hyperplane_separation_point (x₀ := p) h
    have hs : ∀ q ∈ s, 0 ≤ f q := fun q hq =>
      hf q (subset_closure (PointedCone.subset_hull hq))
    let c := f (0,1)
    have hc : 0 ≤ c := hs _ (Set.mem_insert _ _)
    let w : Normalized Ω := ∑ i : Fin n, f (Pi.single i 1, 0) • tests i
    have hw : ∀ j, |row j w| ≤ c * (bound j - row j u) := by
      intro j
      have hp := hs ((fun i => row j (tests i)), bound j - row j u)
        (Set.mem_insert_of_mem _ ⟨j, Or.inl rfl⟩)
      have hm := hs ((fun i => -row j (tests i)), bound j - row j u)
        (Set.mem_insert_of_mem _ ⟨j, Or.inr rfl⟩)
      rw [coeff_formula] at hp hm
      simp only at hp hm
      have heq : row j w = ∑ i : Fin n, row j (tests i) * f (Pi.single i 1,0) := by
        simp [w, map_sum, mul_comm]
      have hn : (∑ i : Fin n, -row j (tests i) * f (Pi.single i 1,0)) = -row j w := by
        rw [heq, ← Finset.sum_neg_distrib]
        simp
      rw [hn] at hm
      rw [abs_le]
      constructor <;> dsimp [c] <;> linarith
    have hw0 : (1+c)⁻¹ • w = 0 := he _ (by
      intro j
      have hsl : 0 ≤ bound j - row j u := sub_nonneg.mpr (hu j)
      have hc1 : 0 < 1+c := by linarith
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc1)]
      rw [inv_mul_le_iff₀ hc1]
      exact (hw j).trans (by nlinarith))
    have hz : w = 0 := (smul_eq_zero.mp hw0).resolve_left (inv_ne_zero (by linarith))
    have ev : evaluate x w = ∑ i : Fin n, evaluate x (tests i) * f (Pi.single i 1,0) := by
      simp [w, map_sum, mul_comm]
    rw [hz, map_zero] at ev
    rw [coeff_formula] at hneg
    simp [p, ← ev] at hneg
  · intro h w hw
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ Ω
    · let x : Ω := ⟨y,hy⟩
      have hp := h x 1 (fun _ => w)
      let f : Record 1 →ₗ[ℝ] ℝ :=
        LinearMap.snd ℝ (Coordinates 1) ℝ -
          (LinearMap.proj (R := ℝ) (0 : Fin 1)).comp (LinearMap.fst ℝ (Coordinates 1) ℝ)
      let g : Record 1 →ₗ[ℝ] ℝ :=
        LinearMap.snd ℝ (Coordinates 1) ℝ +
          (LinearMap.proj (R := ℝ) (0 : Fin 1)).comp (LinearMap.fst ℝ (Coordinates 1) ℝ)
      have hf : ∀ p ∈ records row (fun j => bound j - row j u) (fun _ : Fin 1 => w), 0 ≤ f p := by
        rintro p (rfl | ⟨j, rfl | rfl⟩)
        · simp [f]
        · simpa [f, sub_nonneg] using (abs_le.mp (hw j)).2
        · simp [f]; linarith [(abs_le.mp (hw j)).1]
      have hg : ∀ p ∈ records row (fun j => bound j - row j u) (fun _ : Fin 1 => w), 0 ≤ g p := by
        rintro p (rfl | ⟨j, rfl | rfl⟩)
        · simp [g]
        · simp [g]; linarith [(abs_le.mp (hw j)).1]
        · simpa [g, sub_eq_add_neg, add_comm, sub_nonneg] using
            sub_nonneg.mpr (abs_le.mp (hw j)).2
      have hF := closure_nonneg f hf hp
      have hG := closure_nonneg g hg hp
      change 0 ≤ 0 - evaluate x w at hF
      change 0 ≤ 0 + evaluate x w at hG
      change w.val y = 0
      change 0 ≤ 0 - w.val y at hF
      change 0 ≤ 0 + w.val y at hG
      linarith
    · exact w.property.2.1 y hy
