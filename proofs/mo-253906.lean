import OMAStatements.S_mo_253906
import Mathlib

namespace OMA.W3006.H253906
open OMA.S_mo_253906
open scoped TensorProduct

universe u
variable {k : Type u} [Field k]

def idealOf {A : CommAlgCat.{u} k} (H : PointSubfunctor A) : Ideal A :=
  ⨅ (B : CommAlgCat.{u} k) (h : Point A B) (_ : h ∈ H.points B), RingHom.ker h

theorem mem_idealOf {A : CommAlgCat.{u} k} (H : PointSubfunctor A) (a : A) :
    a ∈ idealOf H ↔ ∀ (B : CommAlgCat.{u} k) (h : Point A B), h ∈ H.points B → h a = 0 := by
  simp only [idealOf, Submodule.mem_iInf, RingHom.mem_ker]

theorem closedPoints_iff {A : CommAlgCat.{u} k} (I : Ideal A) (B : CommAlgCat.{u} k)
    (g : Point A B) : g ∈ ClosedPoints I B ↔ ∀ a ∈ I, g a = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ a ha
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · intro h
    refine ⟨Ideal.Quotient.liftₐ I g h, ?_⟩
    ext a
    rfl

theorem closedPoints_comp {A : CommAlgCat.{u} k} (I : Ideal A) {B C : CommAlgCat.{u} k}
    (f : Point B C) (g : Point A B) (hg : g ∈ ClosedPoints I B) :
    f.comp g ∈ ClosedPoints I C := by
  rw [closedPoints_iff] at hg ⊢
  intro a ha
  simp [hg a ha]

abbrev tens (R B : CommAlgCat.{u} k) : CommAlgCat.{u} k := CommAlgCat.of k (R ⊗[k] B)

theorem key {A : CommAlgCat.{u} k} (H : PointSubfunctor A) (R : CommAlgCat.{u} k)
    (t : R ⊗[k] A)
    (ht : ∀ (B : CommAlgCat.{u} k) (y : Point A B), y ∈ H.points B →
      Algebra.TensorProduct.map (AlgHom.id k R) y t = 0)
    (z : Point A R) (hz : ∀ a ∈ idealOf H, z a = 0) :
    Algebra.TensorProduct.lift (AlgHom.id k R) z (fun _ _ => Commute.all _ _) t = 0 := by
  classical
  let ℬ := Module.Basis.ofVectorSpace k R
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left ℬ t
  have hc : ∀ i, c i ∈ idealOf H := by
    intro i
    rw [mem_idealOf]
    intro B y hy
    have h1 := ht B y hy
    rw [map_finsuppSum] at h1
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at h1
    have h2 : (c.mapRange y (map_zero y)).sum (fun i n => ℬ i ⊗ₜ[k] n) = 0 := by
      rw [Finsupp.sum_mapRange_index (by simp)]
      exact h1
    have h3 := TensorProduct.sum_tmul_basis_left_eq_zero ℬ _ h2
    have h4 := congrArg (fun f => f i) h3
    simpa using h4
  rw [map_finsuppSum]
  apply Finset.sum_eq_zero
  intro i _
  simp [Algebra.TensorProduct.lift_tmul, hz _ (hc i)]

theorem comp_inv {A : CommAlgCat.{u} k} (G : PointGroup A) {B C : CommAlgCat.{u} k}
    (f : Point B C) (x : Point A B) :
    @Inv.inv _ (G.group C).toInv (f.comp x) = f.comp (@Inv.inv _ (G.group B).toInv x) := by
  let _ := G.group B
  let _ := G.group C
  let φ : Point A B →* Point A C := MonoidHom.mk' (fun x => f.comp x) (G.map_mul f)
  exact (φ.map_inv x).symm

theorem inv_eq {A : CommAlgCat.{u} k} (G : PointGroup A) {B : CommAlgCat.{u} k}
    (x : Point A B) :
    @Inv.inv _ (G.group B).toInv x = x.comp (@Inv.inv _ (G.group A).toInv (AlgHom.id k A)) := by
  rw [← comp_inv G x (AlgHom.id k A), AlgHom.comp_id]

theorem mul_eq {A : CommAlgCat.{u} k} (G : PointGroup A) {B : CommAlgCat.{u} k}
    (x y : Point A B) :
    @HMul.hMul _ _ _ (@instHMul _ (G.group B).toMul) x y =
      (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)).comp
        (@HMul.hMul _ _ _ (@instHMul _ (G.group (tens A A)).toMul)
          (Algebra.TensorProduct.includeLeft : Point A (tens A A))
          (Algebra.TensorProduct.includeRight : Point A (tens A A))) := by
  have h := G.map_mul (B := tens A A) (C := B)
    (Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _))
    (Algebra.TensorProduct.includeLeft : Point A (tens A A))
    (Algebra.TensorProduct.includeRight : Point A (tens A A))
  rw [Algebra.TensorProduct.lift_comp_includeLeft,
    Algebra.TensorProduct.lift_comp_includeRight'] at h
  exact h.symm

end OMA.W3006.H253906

open OMA.S_mo_253906 OMA.W3006.H253906 in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_253906.main := by
  intro k _ A H
  refine ⟨idealOf H, ?_, ?_, ?_, ?_⟩
  · intro B g hg
    rw [closedPoints_iff]
    intro a ha
    exact (mem_idealOf H a).1 ha B g hg
  · intro J hJ B g hg
    rw [closedPoints_iff] at hg ⊢
    intro a ha
    apply hg
    rw [mem_idealOf]
    intro B' h hh
    exact (closedPoints_iff _ _ _).1 (hJ B' hh) a ha
  · intro R g
    rw [closedPoints_iff]
    constructor
    · intro hg s hs
      have e1 := s.natural (B := tens R A) (C := R)
        (Algebra.TensorProduct.lift (AlgHom.id k R) g (fun _ _ => Commute.all _ _) :
          Point (tens R A) R)
        (Algebra.TensorProduct.includeLeft : Point R (tens R A))
        (Algebra.TensorProduct.includeRight : Point A (tens R A))
      rw [Algebra.TensorProduct.lift_comp_includeLeft,
        Algebra.TensorProduct.lift_comp_includeRight'] at e1
      rw [e1]
      apply key H R _ _ g hg
      intro B y hy
      have e2 := s.natural (B := tens R A) (C := tens R B)
        (Algebra.TensorProduct.map (AlgHom.id k R) y : Point (tens R A) (tens R B))
        (Algebra.TensorProduct.includeLeft : Point R (tens R A))
        (Algebra.TensorProduct.includeRight : Point A (tens R A))
      rw [Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight, AlgHom.comp_id] at e2
      rw [← e2]
      exact hs _ _ _ (H.map_mem _ hy)
    · intro h a ha
      let s : SliceFunction A R := ⟨fun B r x => x a, fun f r x => rfl⟩
      exact h s (fun B r x hx => (mem_idealOf H a).1 ha B x hx)
  · intro G hG
    have hH : ∀ B : CommAlgCat k,
        (@OfNat.ofNat _ 1 (@One.toOfNat1 _ (G.group B).toOne) ∈ H.points B) ∧
        (∀ x y, x ∈ H.points B → y ∈ H.points B →
          @HMul.hMul _ _ _ (@instHMul _ (G.group B).toMul) x y ∈ H.points B) ∧
        (∀ x, x ∈ H.points B → @Inv.inv _ (G.group B).toInv x ∈ H.points B) := by
      intro B
      let _ := G.group B
      obtain ⟨K, hK⟩ := hG B
      rw [← hK]
      exact ⟨K.one_mem, fun x y hx hy => K.mul_mem hx hy, fun x hx => K.inv_mem hx⟩
    have stage1 : ∀ (B : CommAlgCat k) (h z : Point A B), h ∈ H.points B →
        z ∈ ClosedPoints (idealOf H) B →
        @HMul.hMul _ _ _ (@instHMul _ (G.group B).toMul) h z ∈ ClosedPoints (idealOf H) B := by
      intro B h z hh hz
      rw [closedPoints_iff] at hz ⊢
      intro a ha
      rw [mul_eq G h z, AlgHom.comp_apply]
      have e : Algebra.TensorProduct.lift h z (fun _ _ => Commute.all _ _) =
          (Algebra.TensorProduct.lift (AlgHom.id k B) z (fun _ _ => Commute.all _ _)).comp
            (Algebra.TensorProduct.map h (AlgHom.id k A)) := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp
      rw [e, AlgHom.comp_apply]
      apply key H B _ _ z hz
      intro B' y hy
      have e2 : (Algebra.TensorProduct.map (AlgHom.id k B) y).comp
            (Algebra.TensorProduct.map h (AlgHom.id k A)) =
          Algebra.TensorProduct.lift
            ((Algebra.TensorProduct.includeLeft : Point B (tens B B')).comp h)
            ((Algebra.TensorProduct.includeRight : Point B' (tens B B')).comp y)
            (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp
      have hmul := mul_eq G (B := tens B B')
        ((Algebra.TensorProduct.includeLeft : Point B (tens B B')).comp h)
        ((Algebra.TensorProduct.includeRight : Point B' (tens B B')).comp y)
      have hin := (hH (tens B B')).2.1 _ _
        (H.map_mem (Algebra.TensorProduct.includeLeft : Point B (tens B B')) hh)
        (H.map_mem (Algebra.TensorProduct.includeRight : Point B' (tens B B')) hy)
      have h0 := (mem_idealOf H a).1 ha _ _ hin
      rw [hmul, AlgHom.comp_apply, ← e2] at h0
      exact h0
    have stage2 : ∀ (B : CommAlgCat k) (x z : Point A B),
        x ∈ ClosedPoints (idealOf H) B → z ∈ ClosedPoints (idealOf H) B →
        @HMul.hMul _ _ _ (@instHMul _ (G.group B).toMul) x z ∈ ClosedPoints (idealOf H) B := by
      intro B x z hx hz
      have hz' := hz
      rw [closedPoints_iff] at hx hz ⊢
      intro a ha
      rw [mul_eq G x z, AlgHom.comp_apply]
      let ψ : (A ⊗[k] A) →ₐ[k] (B ⊗[k] A) := Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A)
        ((Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] A).comp z)
        (fun _ _ => Commute.all _ _)
      have e : Algebra.TensorProduct.lift x z (fun _ _ => Commute.all _ _) =
          (Algebra.TensorProduct.lift (AlgHom.id k B) x (fun _ _ => Commute.all _ _)).comp ψ := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp [ψ, mul_comm]
      rw [e, AlgHom.comp_apply]
      apply key H B _ _ x hx
      intro B' y hy
      have e2 : (Algebra.TensorProduct.map (AlgHom.id k B) y).comp ψ =
          Algebra.TensorProduct.lift
            ((Algebra.TensorProduct.includeRight : Point B' (tens B B')).comp y)
            ((Algebra.TensorProduct.includeLeft : Point B (tens B B')).comp z)
            (fun _ _ => Commute.all _ _) := by
        apply Algebra.TensorProduct.ext'
        intro a b
        simp [ψ]
      have hmul := mul_eq G (B := tens B B')
        ((Algebra.TensorProduct.includeRight : Point B' (tens B B')).comp y)
        ((Algebra.TensorProduct.includeLeft : Point B (tens B B')).comp z)
      have hin := stage1 (tens B B') _ _
        (H.map_mem (Algebra.TensorProduct.includeRight : Point B' (tens B B')) hy)
        (closedPoints_comp _ (Algebra.TensorProduct.includeLeft : Point B (tens B B')) _ hz')
      have h0 := (closedPoints_iff _ _ _).1 hin a ha
      rw [hmul, AlgHom.comp_apply, ← e2] at h0
      exact h0
    have hinv : ∀ (B : CommAlgCat k) (x : Point A B),
        x ∈ ClosedPoints (idealOf H) B →
        @Inv.inv _ (G.group B).toInv x ∈ ClosedPoints (idealOf H) B := by
      intro B x hx
      rw [closedPoints_iff] at hx ⊢
      intro a ha
      rw [inv_eq G x, AlgHom.comp_apply]
      apply hx
      rw [mem_idealOf]
      intro B' h hh
      have h0 := (mem_idealOf H a).1 ha B' _ ((hH B').2.2 h hh)
      rw [inv_eq G h, AlgHom.comp_apply] at h0
      exact h0
    intro B
    let _ := G.group B
    refine ⟨{ carrier := ClosedPoints (idealOf H) B
              mul_mem' := fun hx hz => stage2 B _ _ hx hz
              one_mem' := (OMA.W3006.H253906.closedPoints_iff _ _ _).2 (fun a ha =>
                (mem_idealOf H a).1 ha B _ (hH B).1)
              inv_mem' := fun hx => hinv B _ hx }, rfl⟩
