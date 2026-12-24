import OMAStatements.S_mo_441758
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X441758

open OMA.S_mo_441758

theorem ord_at_zero {A : Type} [CommRing A] :
    ∀ (n : ℕ) (H : A → A), orderLE n H → H 0 = 0
  | 0, H, h => by simpa using h 0 0
  | n+1, H, h => by
      have := ord_at_zero n _ (h 0)
      simpa using this

theorem ord_kill {A : Type} [CommRing A] :
    ∀ (n : ℕ) (H : A → A), orderLE n H → ∀ a x : A, a * x = 0 → a ^ (n+1) * H x = 0
  | 0, H, h, a, x, hax => by
      have h1 := h a x
      rw [hax, ord_at_zero 0 H h] at h1
      rw [pow_one]; exact h1.symm
  | n+1, H, h, a, x, hax => by
      have h1 := ord_kill n _ (h a) a x hax
      simp only [hax, ord_at_zero (n+1) H h] at h1
      linear_combination -h1

variable {K : Type} [Field K]

noncomputable def ext1 (f : K[X]) : node K := ⟨(f, C (f.coeff 0)), by show Polynomial.coeff _ 0 = Polynomial.coeff _ 0; simp⟩
noncomputable def ext2 (g : K[X]) : node K := ⟨(C (g.coeff 0), g), by show Polynomial.coeff _ 0 = Polynomial.coeff _ 0; simp⟩

theorem fst_zero (n : ℕ) (H : node K → node K) (hH : orderLE n H) (x : node K)
    (hx : x.val.1 = 0) : (H x).val.1 = 0 := by
  let a : node K := ⟨((X : K[X]), 0), by show Polynomial.coeff _ 0 = Polynomial.coeff _ 0; simp⟩
  have hax : a * x = 0 := by
    apply Subtype.ext; apply Prod.ext
    · simp [a, hx]
    · simp [a]
  have h := ord_kill n H hH a x hax
  have h2 := congrArg (fun z : node K => z.val.1) h
  simpa [a] using h2

theorem snd_zero (n : ℕ) (H : node K → node K) (hH : orderLE n H) (x : node K)
    (hx : x.val.2 = 0) : (H x).val.2 = 0 := by
  let a : node K := ⟨(0, (X : K[X])), by show Polynomial.coeff _ 0 = Polynomial.coeff _ 0; simp⟩
  have hax : a * x = 0 := by
    apply Subtype.ext; apply Prod.ext
    · simp [a]
    · simp [a, hx]
  have h := ord_kill n H hH a x hax
  have h2 := congrArg (fun z : node K => z.val.2) h
  simpa [a] using h2

def Dep1 (H : node K → node K) : Prop :=
  ∀ x y : node K, x.val.1 = y.val.1 → (H x).val.1 = (H y).val.1
def Dep2 (H : node K → node K) : Prop :=
  ∀ x y : node K, x.val.2 = y.val.2 → (H x).val.2 = (H y).val.2

theorem dep1_lin (n : ℕ) (D : node K →ₗ[K] node K) (hD : orderLE n D) : Dep1 (D : node K → node K) := by
  intro x y hxy
  have h := fst_zero n D hD (x - y) (by simp [hxy])
  rw [map_sub] at h
  simpa [sub_eq_zero] using h

theorem dep2_lin (n : ℕ) (D : node K →ₗ[K] node K) (hD : orderLE n D) : Dep2 (D : node K → node K) := by
  intro x y hxy
  have h := snd_zero n D hD (x - y) (by simp [hxy])
  rw [map_sub] at h
  simpa [sub_eq_zero] using h

theorem ord_left : ∀ (n : ℕ) (H : node K → node K), orderLE n H → Dep1 H →
    orderLE n (fun f => (H (ext1 f)).val.1)
  | 0, H, h, hP => by
      intro a f
      have e := hP (ext1 (a * f)) (ext1 a * ext1 f) (by simp [ext1])
      simp only at e ⊢
      rw [e, h]
      simp [ext1]
  | n+1, H, h, hP => by
      intro a
      have hP' : Dep1 (fun y => H (ext1 a * y) - ext1 a * H y) := by
        intro x y hxy
        have e1 := hP (ext1 a * x) (ext1 a * y) (by simp [hxy])
        have e2 := hP x y hxy
        simp [e1, e2]
      have key := ord_left n _ (h (ext1 a)) hP'
      convert key using 1
      funext f
      have e := hP (ext1 (a * f)) (ext1 a * ext1 f) (by simp [ext1])
      simp [e, ext1]

theorem ord_right : ∀ (n : ℕ) (H : node K → node K), orderLE n H → Dep2 H →
    orderLE n (fun f => (H (ext2 f)).val.2)
  | 0, H, h, hP => by
      intro a f
      have e := hP (ext2 (a * f)) (ext2 a * ext2 f) (by simp [ext2])
      simp only at e ⊢
      rw [e, h]
      simp [ext2]
  | n+1, H, h, hP => by
      intro a
      have hP' : Dep2 (fun y => H (ext2 a * y) - ext2 a * H y) := by
        intro x y hxy
        have e1 := hP (ext2 a * x) (ext2 a * y) (by simp [hxy])
        have e2 := hP x y hxy
        simp [e1, e2]
      have key := ord_right n _ (h (ext2 a)) hP'
      convert key using 1
      funext f
      have e := hP (ext2 (a * f)) (ext2 a * ext2 f) (by simp [ext2])
      simp [e, ext2]

theorem ord_pair : ∀ (n : ℕ) (F G : K[X] → K[X]) (H : node K → node K),
    orderLE n F → orderLE n G →
    (∀ x, (H x).val.1 = F x.val.1 ∧ (H x).val.2 = G x.val.2) → orderLE n H
  | 0, F, G, H, hF, hG, hH => by
      intro a x
      apply Subtype.ext; apply Prod.ext
      · simp only [Subalgebra.coe_mul, Prod.fst_mul, (hH _).1, (hH x).1]; exact hF _ _
      · simp only [Subalgebra.coe_mul, Prod.snd_mul, (hH _).2, (hH x).2]; exact hG _ _
  | n+1, F, G, H, hF, hG, hH => by
      intro a
      refine ord_pair n (fun y => F (a.val.1 * y) - a.val.1 * F y)
        (fun y => G (a.val.2 * y) - a.val.2 * G y) _ (hF _) (hG _) ?_
      intro x
      simp [(hH _).1, (hH x).1, (hH _).2, (hH x).2]

theorem solve441758 :
    ∀ (K : Type) [Field K] (n : Nat),
    (∀ D : node K →ₗ[K] node K, orderLE n D →
      ∃ L R : K[X] →ₗ[K] K[X], acts K D L R ∧ orderLE n L ∧ orderLE n R ∧
        (∀ x y : K[X], x.coeff 0 = y.coeff 0 → (L x).coeff 0 = (R y).coeff 0)) ∧
    (∀ L R : K[X] →ₗ[K] K[X], orderLE n L → orderLE n R →
      (∀ x y : K[X], x.coeff 0 = y.coeff 0 → (L x).coeff 0 = (R y).coeff 0) →
      ∃! D : node K →ₗ[K] node K, acts K D L R ∧ orderLE n D) := by
  intro K _ n
  refine ⟨?_, ?_⟩
  · intro D hD
    have P1 := dep1_lin n D hD
    have P2 := dep2_lin n D hD
    have e1a : ∀ f g : K[X], ext1 (f + g) = ext1 f + ext1 g := by
      intro f g; apply Subtype.ext; apply Prod.ext <;> simp [ext1]
    have e1s : ∀ (c : K) (f : K[X]), ext1 (c • f) = c • ext1 f := by
      intro c f; apply Subtype.ext; apply Prod.ext <;> simp [ext1, Polynomial.smul_C]
    have e2a : ∀ f g : K[X], ext2 (f + g) = ext2 f + ext2 g := by
      intro f g; apply Subtype.ext; apply Prod.ext <;> simp [ext2]
    have e2s : ∀ (c : K) (f : K[X]), ext2 (c • f) = c • ext2 f := by
      intro c f; apply Subtype.ext; apply Prod.ext <;> simp [ext2, Polynomial.smul_C]
    let L : K[X] →ₗ[K] K[X] :=
      { toFun := fun f => (D (ext1 f)).val.1
        map_add' := by intro f g; simp [e1a]
        map_smul' := by intro c f; simp [e1s] }
    let R : K[X] →ₗ[K] K[X] :=
      { toFun := fun f => (D (ext2 f)).val.2
        map_add' := by intro f g; simp [e2a]
        map_smul' := by intro c f; simp [e2s] }
    refine ⟨L, R, ?_, ?_, ?_, ?_⟩
    · intro x
      exact ⟨P1 x (ext1 x.val.1) (by simp [ext1]), P2 x (ext2 x.val.2) (by simp [ext2])⟩
    · exact ord_left n D hD P1
    · exact ord_right n D hD P2
    · intro x y hxy
      let z : node K := ⟨(x, y), hxy⟩
      have h1 : L x = (D z).val.1 := (P1 z (ext1 x) (by simp [ext1, z])).symm
      have h2 : R y = (D z).val.2 := (P2 z (ext2 y) (by simp [ext2, z])).symm
      rw [h1, h2]
      exact (D z).prop
  · intro L R hL hR hc
    let D : node K →ₗ[K] node K :=
      { toFun := fun z => ⟨(L z.val.1, R z.val.2), hc _ _ z.prop⟩
        map_add' := by intro f g; apply Subtype.ext; apply Prod.ext <;> simp
        map_smul' := by intro c f; apply Subtype.ext; apply Prod.ext <;> simp }
    refine ⟨D, ⟨fun x => ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · exact ord_pair n L R D hL hR (fun x => ⟨rfl, rfl⟩)
    · rintro D' ⟨hD', -⟩
      apply LinearMap.ext; intro x
      apply Subtype.ext; apply Prod.ext
      · exact (hD' x).1
      · exact (hD' x).2

end OMA.X441758

theorem OMA.solution : type_of% @OMA.S_mo_441758.main := OMA.X441758.solve441758
