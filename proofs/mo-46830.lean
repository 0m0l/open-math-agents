import OMAStatements.S_mo_46830
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open OMA.S_mo_46830

namespace OMA.P_mo_46830

variable {E : Type} [AddCommGroup E] [Module ℝ E]

@[simp] lemma pair_zero_left (b : MetricForm E) (x : E) : b.pair 0 x = 0 := by
  simpa using b.scale 0 (0 : E) x

@[simp] lemma pair_zero_right (b : MetricForm E) (x : E) : b.pair x 0 = 0 := by
  rw [b.sym, pair_zero_left]

def sumMetric {F G J : Type} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [AddCommGroup J] [Module ℝ J]
    (b : MetricForm F) (c : MetricForm G) (e : MetricForm J)
    (A : E →ₗ[ℝ] F) (B : E →ₗ[ℝ] G) (H : E →ₗ[ℝ] J)
    (sep : ∀ x, A x = 0 → B x = 0 → H x = 0 → x = 0) : MetricForm E where
  pair x y := b.pair (A x) (A y) + c.pair (B x) (B y) + e.pair (H x) (H y)
  sym x y := by rw [b.sym (A x), c.sym (B x), e.sym (H x)]
  add x y z := by
    simp only [map_add, b.add, c.add, e.add]
    ring
  scale r x y := by
    simp only [map_smul, b.scale, c.scale, e.scale]
    ring
  nn x := add_nonneg (add_nonneg (b.nn _) (c.nn _)) (e.nn _)
  definite x hx := by
    have hb := b.nn (A x)
    have hc := c.nn (B x)
    have he := e.nn (H x)
    exact sep x (b.definite _ (by linarith)) (c.definite _ (by linarith))
      (e.definite _ (by linarith))

end OMA.P_mo_46830

open OMA.P_mo_46830

theorem OMA.solution : type_of% @OMA.S_mo_46830.main := by
  classical
  intro C _ _ d dd b
  choose U hU using fun i => (LinearMap.ker (d i)).exists_isCompl
  let p := fun i => (LinearMap.ker (d i)).projection (U i) (hU i)
  let q := fun i => (U i).projection (LinearMap.ker (d i)) (hU i).symm
  have hp : ∀ i x, d i (p i x) = 0 := fun i x =>
    LinearMap.mem_ker.mp ((LinearMap.ker (d i)).projection_apply_mem (hU i) x)
  have pq : ∀ i x, p i x + q i x = x := fun i x =>
    (LinearMap.ker (d i)).projection_add_projection_eq_self (hU i) x
  have hdq : ∀ i x, d i (q i x) = d i x := by
    intro i x
    have h := congrArg (d i) (pq i x)
    simpa only [map_add, hp, zero_add] using h
  let f := fun i => (d i).comp (U i).subtype
  have hf : ∀ i, LinearMap.ker (f i) = ⊥ := by
    intro i
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have hm : (u : C i) ∈ LinearMap.ker (d i) := LinearMap.mem_ker.mpr hu
    apply Subtype.ext
    have h₁ : p i u = u := Submodule.projection_apply_of_mem_left (hU i) hm
    have h₂ : p i u = 0 := Submodule.projection_apply_of_mem_right (hU i) u.property
    exact h₁.symm.trans h₂
  let s := fun i => (U i).subtype.comp ((f i).leftInverse.comp (p (i+1)))
  have hsMem : ∀ i x, s i x ∈ U i := fun i x =>
    ((f i).leftInverse (p (i+1) x)).property
  have hss : ∀ i x, s i (s (i+1) x) = 0 := by
    intro i x
    have hz : p (i+1) (s (i+1) x) = 0 :=
      Submodule.projection_apply_of_mem_right (hU (i+1)) (hsMem _ _)
    simp only [s, LinearMap.comp_apply] at hz ⊢
    rw [hz, map_zero, map_zero]
  have hsd : ∀ i x, s i (d i x) = q i x := by
    intro i x
    have hfix : p (i+1) (d i x) = d i x :=
      Submodule.projection_apply_of_mem_left (hU (i+1)) (LinearMap.mem_ker.mpr (dd i x))
    let u : U i := (U i).projectionOnto _ (hU i).symm x
    have hfu : f i u = d i x := hdq i x
    change ((f i).leftInverse (p (i+1) (d i x)) : C i) = q i x
    rw [hfix, ← hfu, LinearMap.leftInverse_apply_of_inj (hf i)]
    rfl
  have hdsd : ∀ i x, d i (s i (d i x)) = d i x := fun i x => by rw [hsd, hdq]
  have hsds : ∀ i x, s i (d i (s i x)) = s i x := fun i x =>
    (hsd i _).trans (Submodule.projection_apply_of_mem_left (hU i).symm (hsMem i x))
  let A := fun i => (d i).comp (s i)
  let B := fun i => d (i+1)
  let H := fun i => LinearMap.id - A i - (s (i+1)).comp (B i)
  have hH : ∀ i x, H i x = x - d i (s i x) - s (i+1) (d (i+1) x) := fun _ _ => rfl
  let g := fun i => sumMetric (b (i+1)) (b (i+2)) (b (i+1)) (A i) (B i) (H i)
    (fun x ha hb hh => by
      change d i (s i x) = 0 at ha
      change d (i+1) x = 0 at hb
      simpa only [hH, ha, hb, map_zero, sub_zero] using hh)
  refine ⟨s, g, hss, ?_, ?_⟩
  · intro i x y
    have ha : A (i+1) (d (i+1) x) = d (i+1) x := hdsd _ _
    have hb : B (i+1) (d (i+1) x) = 0 := dd _ _
    have ha' : A i (s (i+1) y) = 0 := by
      change d i (s i (s (i+1) y)) = 0
      rw [hss, map_zero]
    have hh : H (i+1) (d (i+1) x) = 0 := by rw [hH, hdsd, dd, map_zero, sub_self, sub_zero]
    have hh' : H i (s (i+1) y) = 0 := by rw [hH, hss, map_zero, sub_zero, hsds, sub_self]
    simp only [g, sumMetric, ha, hb, ha', hh, hh', pair_zero_left, pair_zero_right,
      zero_add, add_zero]
    rfl
  · intro i
    have hk : ∀ x, d i (s i x) + s (i+1) (d (i+1) x) = 0 ↔
        d (i+1) x = 0 ∧ s i x = 0 := by
      intro x
      constructor
      · intro hx
        have hd : d (i+1) x = 0 := by
          simpa only [map_add, dd, hdsd, zero_add, map_zero] using congrArg (d (i+1)) hx
        have hs : d i (s i x) = 0 := by simpa only [hd, map_zero, add_zero] using hx
        exact ⟨hd, (hsds i x).symm.trans (by rw [hs, map_zero])⟩
      · rintro ⟨hd, hs⟩
        simp [hd, hs]
    refine ⟨hk, ?_⟩
    intro x hx
    let h := x - d i (s i x)
    refine ⟨h, ⟨(hk h).2 ?_, s i x, ?_⟩, ?_⟩
    · simp [h, hx, dd, hsds]
    · dsimp [h]
      abel
    · rintro z ⟨hz, y, hy⟩
      have hs := (hk z).1 hz |>.2
      have hsx : s i x = s i (d i y) := by
        simpa only [map_sub, hs, sub_zero] using congrArg (s i) hy
      have hy' : x - z = d i (s i x) := by rw [hsx, hdsd]; exact hy
      calc
        z = x - (x - z) := by abel
        _ = h := by rw [hy']
