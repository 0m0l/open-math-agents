import OMAStatements.S_mo_142275
import Mathlib

open OMA.S_mo_142275

section
variable {K : Type} [Field K] {A B : Type}

def OMA.mo142275_tens (x : A → K) (y : B → K) : A × B → K := fun ab => x ab.1 * y ab.2

theorem OMA.mo142275_tens_ne {x : A → K} {y : B → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    OMA.mo142275_tens x y ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hy
  intro h
  have := congrFun h (a, b)
  simp [OMA.mo142275_tens] at this
  rcases this with h1 | h1
  · exact ha h1
  · exact hb h1

noncomputable def OMA.mo142275_segre : Proj K A × Proj K B → Proj K (A × B) := fun p =>
  Projectivization.lift (fun x : {v : A → K // v ≠ 0} =>
    Projectivization.lift (fun y : {v : B → K // v ≠ 0} =>
      Projectivization.mk K (OMA.mo142275_tens x.1 y.1) (OMA.mo142275_tens_ne x.2 y.2))
      (by
        intro a b t h
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨t, ?_⟩
        funext ab
        simp only [OMA.mo142275_tens, Pi.smul_apply, smul_eq_mul]
        rw [h]; simp only [Pi.smul_apply, smul_eq_mul]; ring) p.2)
    (by
      intro a b t h
      induction p.2 using Projectivization.ind with
      | h y hy =>
        rw [Projectivization.lift_mk, Projectivization.lift_mk, Projectivization.mk_eq_mk_iff']
        refine ⟨t, ?_⟩
        funext ab
        simp only [OMA.mo142275_tens, Pi.smul_apply, smul_eq_mul]
        rw [h]; simp only [Pi.smul_apply, smul_eq_mul]; ring) p.1

theorem OMA.mo142275_segre_mk (x : A → K) (hx : x ≠ 0) (y : B → K) (hy : y ≠ 0) :
    OMA.mo142275_segre (Projectivization.mk K x hx, Projectivization.mk K y hy) =
      Projectivization.mk K (OMA.mo142275_tens x y) (OMA.mo142275_tens_ne hx hy) := by
  simp [OMA.mo142275_segre, Projectivization.lift_mk]

theorem OMA.mo142275_chart_mk (i : A) (x : A → K) (hx : x ≠ 0) :
    chartDomain i (Projectivization.mk K x hx) ↔ x i ≠ 0 := by
  simp [chartDomain, Projectivization.lift_mk]

theorem OMA.mo142275_coord_mk (i : A) (x : A → K) (hx : x ≠ 0) :
    coord i (Projectivization.mk K x hx) = fun a : {b : A // b ≠ i} => x a / x i := by
  simp [coord, Projectivization.lift_mk]

theorem OMA.mo142275_inj : Function.Injective (OMA.mo142275_segre (K := K) (A := A) (B := B)) := by
  rintro ⟨P, Q⟩ ⟨P', Q'⟩ h
  induction P using Projectivization.ind with | h x hx =>
  induction Q using Projectivization.ind with | h y hy =>
  induction P' using Projectivization.ind with | h x' hx' =>
  induction Q' using Projectivization.ind with | h y' hy' =>
  rw [OMA.mo142275_segre_mk, OMA.mo142275_segre_mk, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hcab : ∀ a b, c * (x' a * y' b) = x a * y b := by
    intro a b; have := congrFun hc (a, b); simpa [OMA.mo142275_tens] using this
  obtain ⟨a0, ha0⟩ := Function.ne_iff.mp hx
  obtain ⟨b0, hb0⟩ := Function.ne_iff.mp hy
  replace ha0 : x a0 ≠ 0 := by simpa using ha0
  replace hb0 : y b0 ≠ 0 := by simpa using hb0
  have hne : x a0 * y b0 ≠ 0 := mul_ne_zero ha0 hb0
  have hy'0 : y' b0 ≠ 0 := by
    intro h0; apply hne; rw [← hcab a0 b0, h0]; ring
  have hx'0 : x' a0 ≠ 0 := by
    intro h0; apply hne; rw [← hcab a0 b0, h0]; ring
  refine Prod.ext ?_ ?_
  · show Projectivization.mk K x hx = Projectivization.mk K x' hx'
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨c * y' b0 / y b0, ?_⟩
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    have := hcab a b0
    field_simp
    linear_combination this
  · show Projectivization.mk K y hy = Projectivization.mk K y' hy'
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨c * x' a0 / x a0, ?_⟩
    funext b
    simp only [Pi.smul_apply, smul_eq_mul]
    have := hcab a0 b
    field_simp
    linear_combination this

end

noncomputable def OMA.mo142275_ext {K : Type} [Field K] {A : Type} [DecidableEq A] (i : A)
    (u : Aff K A i) : A → K :=
  fun a => if h : a = i then 1 else u ⟨a, h⟩

theorem OMA.mo142275_ext_smooth {K : Type} [NontriviallyNormedField K] {A : Type} [Fintype A]
    [DecidableEq A] (i a : A) :
    ContDiff K ⊤ (fun u : Aff K A i => OMA.mo142275_ext i u a) := by
  unfold OMA.mo142275_ext
  by_cases h : a = i
  · simp only [h, dif_pos]; exact contDiff_const
  · simp only [h, dif_neg, not_false_eq_true]
    exact contDiff_apply K K (⟨a, h⟩ : {b : A // b ≠ i})

theorem OMA.mo142275_main (K : Type) [NontriviallyNormedField K] (n m : ℕ) : HasSegreBound K n m := by
  unfold HasSegreBound
  refine ⟨OMA.mo142275_segre, OMA.mo142275_inj, fun i j => ?_⟩
  let g : Aff K (Fin (n+1)) i × Aff K (Fin (m+1)) j → Aff K (Fin (n+1) × Fin (m+1)) (i, j) :=
    fun uw ab => OMA.mo142275_ext i uw.1 ab.1.1 * OMA.mo142275_ext j uw.2 ab.1.2
  let r : Aff K (Fin (n+1) × Fin (m+1)) (i, j) → Aff K (Fin (n+1)) i × Aff K (Fin (m+1)) j :=
    fun z => (fun a => z ⟨(a.1, j), fun h => a.2 (congrArg Prod.fst h)⟩,
      fun b => z ⟨(i, b.1), fun h => b.2 (congrArg Prod.snd h)⟩)
  refine ⟨g, r, ?_, ?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro ab
    exact ((OMA.mo142275_ext_smooth i ab.1.1).comp contDiff_fst).mul
      ((OMA.mo142275_ext_smooth j ab.1.2).comp contDiff_snd)
  · apply ContDiff.prodMk
    · apply contDiff_pi.mpr; intro a; exact contDiff_apply K K _
    · apply contDiff_pi.mpr; intro b; exact contDiff_apply K K _
  · rintro ⟨u, w⟩
    refine Prod.ext ?_ ?_
    · funext a; simp [r, g, OMA.mo142275_ext, a.2]
    · funext b; simp [r, g, OMA.mo142275_ext, b.2]
  · rintro ⟨P, Q⟩
    induction P using Projectivization.ind with | h x hx =>
    induction Q using Projectivization.ind with | h y hy =>
    rw [OMA.mo142275_segre_mk, OMA.mo142275_chart_mk, OMA.mo142275_chart_mk, OMA.mo142275_chart_mk]
    refine ⟨by simp [OMA.mo142275_tens], fun hxi hyj => ?_⟩
    rw [OMA.mo142275_coord_mk, OMA.mo142275_coord_mk, OMA.mo142275_coord_mk]
    funext ab
    simp only [g, OMA.mo142275_ext, OMA.mo142275_tens]
    by_cases ha : ab.1.1 = i <;> by_cases hb : ab.1.2 = j
    all_goals simp [ha, hb]
    all_goals (try field_simp)
    all_goals (try exact ⟨hxi, hyj⟩)

theorem OMA.solution : type_of% @OMA.S_mo_142275.main := by
  intro n m
  exact ⟨OMA.mo142275_main ℝ n m, OMA.mo142275_main ℂ n m⟩
