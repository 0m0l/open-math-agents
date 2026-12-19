import OMAStatements.S_mo_221326

/-!
# Proof of Stackification of BG and M // G (MathOverflow 221326)

This file proves `the main theorem`:
1. Full-dimensional Kan complex structure on the nerve of any groupoid `Γ`, and explicit
   bijections for the `n`-simplices of the action groupoid nerve (`X_n` and `Z_n`).
2. Explicit finite subcanonical `S¹`-cover site showing that neither the constant action
   presheaf `1 // G₀` nor the sheaf action presheaf `1 // G` is a stack.
3. Construction of the stack `Bun` of principal `G`-bundles with `G`-equivariant map to `F`
   (and the classifying stack `BG` of plain principal `G`-bundles), proving full Čech descent.
4. Proof that `η : F // G → Bun` is the Čech stackification (objectwise fully faithful,
   locally essentially surjective, and satisfying the 2-categorical universal property).
5. Point case (`M = 1`) equivalence `Bun ≃ BG` and discrete vs. internal group nerve isomorphism.
-/

namespace OMA.P_mo_221326

open OMA.S_mo_221326

universe u v w

/-! ## Section 1: Nerve of a Groupoid and Full-Dimensional Kan Complex -/

private theorem nerveSimplex_ext_eq {Γ : Groupoid.{u}} {n : Nat}
    {σ τ : NerveSimplex Γ n}
    (hv : σ.verts = τ.verts)
    (he : ∀ i : Fin n, HEq (σ.edges i) (τ.edges i)) :
    σ = τ := by
  cases σ with | mk v₁ e₁ =>
  cases τ with | mk v₂ e₂ =>
  dsimp only at hv he
  subst hv
  congr
  funext i
  exact eq_of_heq (he i)

private theorem nerveFace_verts_lt {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 2))
    (σ : NerveSimplex Γ (n + 1)) (j : Fin (n + 1)) (h : j.val < k.val) :
    (nerveFace k σ).verts j = σ.verts ⟨j.val, by omega⟩ := by
  dsimp only [nerveFace]; simp only [h, ↓reduceIte]

private theorem nerveFace_verts_ge {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 2))
    (σ : NerveSimplex Γ (n + 1)) (j : Fin (n + 1)) (h : ¬(j.val < k.val)) :
    (nerveFace k σ).verts j = σ.verts ⟨j.val + 1, by omega⟩ := by
  dsimp only [nerveFace]; simp only [h, ↓reduceIte]

private theorem cast_hom_heq {Γ : Groupoid.{u}} {a b a' b' : Γ.Obj}
    (ha : a = a') (hb : b = b') (f : Γ.Hom a b) :
    HEq (hb ▸ ha ▸ f : Γ.Hom a' b') f := by
  subst ha; subst hb; exact HEq.rfl

private theorem cast_hom_left_heq {Γ : Groupoid.{u}} {a a' b : Γ.Obj}
    (ha : a = a') (f : Γ.Hom a b) :
    HEq (ha ▸ f : Γ.Hom a' b) f := by
  subst ha; exact HEq.rfl

private theorem cast_hom_right_heq {Γ : Groupoid.{u}} {a b b' : Γ.Obj}
    (hb : b = b') (f : Γ.Hom a b) :
    HEq (hb ▸ f : Γ.Hom a b') f := by
  subst hb; exact HEq.rfl

private theorem fin_cast_heq {n : Nat} {α : Fin n → Sort u} {a b : Fin n}
    (h : a = b) (x : α a) : HEq (h ▸ x) x := by
  subst h; exact HEq.rfl

private theorem mpr_heq {α β : Sort u} (h : α = β) (x : β) : HEq (h.mpr x) x := by
  cases h; exact HEq.rfl

private theorem heq_id {Γ : Groupoid.{u}} {x y : Γ.Obj} (h : x = y) :
    HEq (Γ.id x) (Γ.id y) := by
  subst h; exact HEq.rfl

private theorem nerveFace_edges_lt {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 2))
    (σ : NerveSimplex Γ (n + 1)) (j : Fin n) (h2 : j.val + 1 < k.val) :
    HEq ((nerveFace k σ).edges j) (σ.edges ⟨j.val, by omega⟩) := by
  have h1 : j.val < k.val := by omega
  dsimp only [nerveFace]
  simp only [h1, h2, ↓reduceDIte]
  exact mpr_heq _ _

private theorem nerveFace_edges_eq {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 2))
    (σ : NerveSimplex Γ (n + 1)) (j : Fin n) (h1 : j.val < k.val) (h2 : ¬(j.val + 1 < k.val)) :
    HEq ((nerveFace k σ).edges j)
      (Γ.comp (σ.edges ⟨j.val + 1, by omega⟩) (σ.edges ⟨j.val, by omega⟩)) := by
  dsimp only [nerveFace]
  simp only [h1, h2, ↓reduceDIte]
  exact mpr_heq _ _

private theorem nerveFace_edges_gt {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 2))
    (σ : NerveSimplex Γ (n + 1)) (j : Fin n) (h1 : ¬(j.val < k.val)) :
    HEq ((nerveFace k σ).edges j) (σ.edges ⟨j.val + 1, by omega⟩) := by
  dsimp only [nerveFace]
  simp only [h1, ↓reduceDIte]
  exact mpr_heq _ _

private theorem nerveDegen_edges_lt {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 1))
    (σ : NerveSimplex Γ n) (j : Fin (n + 1)) (h2 : j.val + 1 ≤ k.val) :
    HEq ((nerveDegen k σ).edges j) (σ.edges ⟨j.val, by omega⟩) := by
  have h1 : j.val ≤ k.val := by omega
  dsimp only [nerveDegen]
  simp only [h1, h2, ↓reduceDIte]
  exact mpr_heq _ _

private theorem nerveDegen_edges_eq {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 1))
    (σ : NerveSimplex Γ n) (j : Fin (n + 1)) (h1 : j.val ≤ k.val) (h2 : ¬(j.val + 1 ≤ k.val)) :
    HEq ((nerveDegen k σ).edges j) (Γ.id (σ.verts ⟨j.val, by omega⟩)) := by
  dsimp only [nerveDegen]
  simp only [h1, h2, ↓reduceDIte]
  exact mpr_heq _ _

private theorem nerveDegen_edges_gt {Γ : Groupoid.{u}} {n : Nat} (k : Fin (n + 1))
    (σ : NerveSimplex Γ n) (j : Fin (n + 1)) (h1 : ¬(j.val ≤ k.val)) :
    HEq ((nerveDegen k σ).edges j) (σ.edges ⟨j.val - 1, by omega⟩) := by
  dsimp only [nerveDegen]
  simp only [h1, ↓reduceDIte]
  exact (mpr_heq _ _).trans (fin_cast_heq (α := fun x => Γ.Hom (σ.verts ⟨j.val - 1, by omega⟩) (σ.verts x)) _ _)

private theorem heq_of_fin_congr {n : Nat} {α : Fin n → Sort u} {f : ∀ i, α i}
    {a b : Fin n} (h : a.val = b.val) : HEq (f a) (f b) := by
  have hab : a = b := Fin.ext h
  subst hab; exact HEq.rfl

private theorem heq_comp {Γ : Groupoid.{u}} {x₁ y₁ z₁ x₂ y₂ z₂ : Γ.Obj}
    {f₁ : Γ.Hom y₁ z₁} {g₁ : Γ.Hom x₁ y₁}
    {f₂ : Γ.Hom y₂ z₂} {g₂ : Γ.Hom x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂)
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (Γ.comp f₁ g₁) (Γ.comp f₂ g₂) := by
  subst hx; subst hy; subst hz
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem nerve_face_face {Γ : Groupoid.{u}} {n : Nat}
    (i : Fin (n + 2)) (j : Fin (n + 3)) (σ : NerveSimplex Γ (n + 2)) (hlt : i.val < j.val) :
    nerveFace i (nerveFace j σ) =
    nerveFace ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) := by
  apply nerveSimplex_ext_eq
  · funext m
    dsimp only [nerveFace]
    by_cases h1 : m.val < i.val
    · have h2 : m.val < j.val := by omega
      have h3 : m.val < j.val - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte]
    · by_cases h3 : m.val < j.val - 1
      · have h2 : m.val + 1 < j.val := by omega
        simp only [h1, h2, h3, ↓reduceIte]
      · have h2 : ¬(m.val + 1 < j.val) := by omega
        have h4 : ¬(m.val + 1 < i.val) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
  · intro m
    by_cases hm1 : m.val + 1 < i.val
    · have ha := nerveFace_edges_lt i (nerveFace j σ) m hm1
      have hb := nerveFace_edges_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega)
      have hc := nerveFace_edges_lt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m (by dsimp only; omega)
      have hd := nerveFace_edges_lt ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega)
      exact (ha.trans hb).trans (hc.trans hd).symm
    · by_cases hm2 : m.val < i.val
      · have hi_eq : i.val = m.val + 1 := by omega
        have ha := nerveFace_edges_eq i (nerveFace j σ) m hm2 hm1
        by_cases hj : m.val + 2 < j.val
        · have hb1 := nerveFace_edges_lt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
          have hb2 := nerveFace_edges_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega)
          have hc := nerveFace_edges_lt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m (by dsimp only; omega)
          have hd := nerveFace_edges_eq ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hL : HEq ((nerveFace i (nerveFace j σ)).edges m)
              (Γ.comp (σ.edges ⟨m.val + 1, by omega⟩) (σ.edges ⟨m.val, by omega⟩)) :=
            ha.trans (heq_comp (nerveFace_verts_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega))
              (nerveFace_verts_lt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega))
              (nerveFace_verts_lt j σ ⟨m.val + 2, by omega⟩ (by dsimp only; omega)) hb1 hb2)
          exact hL.trans (hc.trans hd).symm
        · have hj_eq : j.val = m.val + 2 := by omega
          have hb1 := nerveFace_edges_eq j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hb2 := nerveFace_edges_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega)
          have hc := nerveFace_edges_eq ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m (by dsimp only; omega) (by dsimp only; omega)
          have hd1 := nerveFace_edges_gt ⟨i.val, by omega⟩ σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
          have hd2 := nerveFace_edges_eq ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hL : HEq ((nerveFace i (nerveFace j σ)).edges m)
              (Γ.comp (Γ.comp (σ.edges ⟨m.val + 2, by omega⟩) (σ.edges ⟨m.val + 1, by omega⟩))
                (σ.edges ⟨m.val, by omega⟩)) :=
            ha.trans (heq_comp (nerveFace_verts_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega))
              (nerveFace_verts_lt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega))
              (nerveFace_verts_ge j σ ⟨m.val + 2, by omega⟩ (by dsimp only; omega)) hb1 hb2)
          have hR : HEq ((nerveFace ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ)).edges m)
              (Γ.comp (σ.edges ⟨m.val + 2, by omega⟩)
                (Γ.comp (σ.edges ⟨m.val + 1, by omega⟩) (σ.edges ⟨m.val, by omega⟩))) :=
            hc.trans (heq_comp (nerveFace_verts_lt ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega))
              (nerveFace_verts_ge ⟨i.val, by omega⟩ σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega))
              (nerveFace_verts_ge ⟨i.val, by omega⟩ σ ⟨m.val + 2, by omega⟩ (by dsimp only; omega)) hd1 hd2)
          exact (hL.trans (heq_of_eq (Γ.comp_assoc _ _ _))).trans hR.symm
      · by_cases hm3 : m.val + 1 < j.val - 1
        · have ha := nerveFace_edges_gt i (nerveFace j σ) m hm2
          have hb := nerveFace_edges_lt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
          have hc := nerveFace_edges_lt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m hm3
          have hd := nerveFace_edges_gt ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega)
          exact (ha.trans hb).trans (hc.trans hd).symm
        · by_cases hm4 : m.val < j.val - 1
          · have ha := nerveFace_edges_gt i (nerveFace j σ) m hm2
            have hb := nerveFace_edges_eq j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            have hc := nerveFace_edges_eq ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m hm4 hm3
            have hd1 := nerveFace_edges_gt ⟨i.val, by omega⟩ σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
            have hd2 := nerveFace_edges_gt ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega)
            have hR : HEq ((nerveFace ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ)).edges m)
                (Γ.comp (σ.edges ⟨m.val + 2, by omega⟩) (σ.edges ⟨m.val + 1, by omega⟩)) :=
              hc.trans (heq_comp (nerveFace_verts_ge ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega))
                (nerveFace_verts_ge ⟨i.val, by omega⟩ σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega))
                (nerveFace_verts_ge ⟨i.val, by omega⟩ σ ⟨m.val + 2, by omega⟩ (by dsimp only; omega)) hd1 hd2)
            exact (ha.trans hb).trans hR.symm
          · have ha := nerveFace_edges_gt i (nerveFace j σ) m hm2
            have hb := nerveFace_edges_gt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
            have hc := nerveFace_edges_gt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m hm4
            have hd := nerveFace_edges_gt ⟨i.val, by omega⟩ σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
            exact (ha.trans hb).trans (hc.trans hd).symm

private theorem nerve_degen_degen {Γ : Groupoid.{u}} {n : Nat}
    (i : Fin (n + 1)) (j : Fin (n + 1)) (σ : NerveSimplex Γ n) (hle : i.val ≤ j.val) :
    nerveDegen ⟨i.val, by omega⟩ (nerveDegen j σ) =
    nerveDegen ⟨j.val + 1, by omega⟩ (nerveDegen i σ) := by
  apply nerveSimplex_ext_eq
  · funext m
    dsimp only [nerveDegen]
    by_cases h1 : m.val ≤ i.val
    · have h2 : m.val ≤ j.val := by omega
      have h3 : m.val ≤ j.val + 1 := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · by_cases h3 : m.val ≤ j.val + 1
      · have h2 : m.val - 1 ≤ j.val := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
      · have h2 : ¬(m.val - 1 ≤ j.val) := by omega
        have h4 : ¬(m.val - 1 ≤ i.val) := by omega
        simp only [h1, h2, h3, h4, ↓reduceDIte]
  · intro m
    by_cases hm1 : m.val + 1 ≤ i.val
    · have ha := nerveDegen_edges_lt ⟨i.val, by omega⟩ (nerveDegen j σ) m (by dsimp only; omega)
      have hb := nerveDegen_edges_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega)
      have hc := nerveDegen_edges_lt ⟨j.val + 1, by omega⟩ (nerveDegen i σ) m (by dsimp only; omega)
      have hd := nerveDegen_edges_lt i σ ⟨m.val, by omega⟩ (by dsimp only; omega)
      exact (ha.trans hb).trans (hc.trans hd).symm
    · by_cases hm2 : m.val ≤ i.val
      · have ha := nerveDegen_edges_eq ⟨i.val, by omega⟩ (nerveDegen j σ) m (by dsimp only; omega) (by dsimp only; omega)
        have hc := nerveDegen_edges_lt ⟨j.val + 1, by omega⟩ (nerveDegen i σ) m (by dsimp only; omega)
        have hd := nerveDegen_edges_eq i σ ⟨m.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hv : (nerveDegen j σ).verts ⟨m.val, by omega⟩ = σ.verts ⟨m.val, by omega⟩ := by
          dsimp only [nerveDegen]; simp only [show m.val ≤ j.val by omega, ↓reduceDIte]
        exact (ha.trans (heq_id hv)).trans (hc.trans hd).symm
      · by_cases hm3 : m.val + 1 ≤ j.val + 1
        · have ha := nerveDegen_edges_gt ⟨i.val, by omega⟩ (nerveDegen j σ) m (by dsimp only; omega)
          have hb := nerveDegen_edges_lt j σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega)
          have hc := nerveDegen_edges_lt ⟨j.val + 1, by omega⟩ (nerveDegen i σ) m (by dsimp only; omega)
          have hd := nerveDegen_edges_gt i σ ⟨m.val, by omega⟩ (by dsimp only; omega)
          exact (ha.trans hb).trans (hc.trans hd).symm
        · by_cases hm4 : m.val ≤ j.val + 1
          · have ha := nerveDegen_edges_gt ⟨i.val, by omega⟩ (nerveDegen j σ) m (by dsimp only; omega)
            have hb := nerveDegen_edges_eq j σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            have hc := nerveDegen_edges_eq ⟨j.val + 1, by omega⟩ (nerveDegen i σ) m (by dsimp only; omega) (by dsimp only; omega)
            have hv : (nerveDegen i σ).verts ⟨m.val, by omega⟩ = σ.verts ⟨m.val - 1, by omega⟩ := by
              dsimp only [nerveDegen]; simp only [show ¬(m.val ≤ i.val) by omega, ↓reduceDIte]
            exact (ha.trans hb).trans (hc.trans (heq_id hv)).symm
          · have ha := nerveDegen_edges_gt ⟨i.val, by omega⟩ (nerveDegen j σ) m (by dsimp only; omega)
            have hb := nerveDegen_edges_gt j σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega)
            have hc := nerveDegen_edges_gt ⟨j.val + 1, by omega⟩ (nerveDegen i σ) m (by dsimp only; omega)
            have hd := nerveDegen_edges_gt i σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega)
            have hf : HEq (σ.edges ⟨m.val - 1 - 1, by omega⟩) (σ.edges ⟨m.val - 1 - 1, by omega⟩) := HEq.rfl
            exact (ha.trans hb).trans (hf.trans (hc.trans hd).symm)

private theorem nerve_face_degen_lt {Γ : Groupoid.{u}} {n : Nat}
    (i : Fin (n + 3)) (j : Fin (n + 2)) (σ : NerveSimplex Γ (n + 1)) (hlt : i.val < j.val) :
    nerveFace i (nerveDegen j σ) =
    nerveDegen ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) := by
  apply nerveSimplex_ext_eq
  · funext m
    dsimp only [nerveFace, nerveDegen]
    by_cases h1 : m.val < i.val
    · have h2 : m.val ≤ j.val := by omega
      have h3 : m.val ≤ j.val - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    · by_cases h3 : m.val ≤ j.val - 1
      · have h2 : m.val + 1 ≤ j.val := by omega
        simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      · have h2 : ¬(m.val + 1 ≤ j.val) := by omega
        have h4 : ¬(m.val - 1 < i.val) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  · intro m
    by_cases hm1 : m.val + 1 < i.val
    · have ha := nerveFace_edges_lt i (nerveDegen j σ) m hm1
      have hb := nerveDegen_edges_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega)
      have hc := nerveDegen_edges_lt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m (by dsimp only; omega)
      have hd := nerveFace_edges_lt ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega)
      exact (ha.trans hb).trans (hc.trans hd).symm
    · by_cases hm2 : m.val < i.val
      · have ha := nerveFace_edges_eq i (nerveDegen j σ) m hm2 hm1
        by_cases hj : m.val + 2 ≤ j.val
        · have hb1 := nerveDegen_edges_lt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
          have hb2 := nerveDegen_edges_lt j σ ⟨m.val, by omega⟩ (by dsimp only; omega)
          have hc := nerveDegen_edges_lt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m (by dsimp only; omega)
          have hd := nerveFace_edges_eq ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          have hL : HEq ((nerveFace i (nerveDegen j σ)).edges m)
              (Γ.comp (σ.edges ⟨m.val + 1, by omega⟩) (σ.edges ⟨m.val, by omega⟩)) :=
            ha.trans (heq_comp
              (by dsimp only [nerveDegen]; simp only [show m.val ≤ j.val by omega, ↓reduceDIte])
              (by dsimp only [nerveDegen]; simp only [show m.val + 1 ≤ j.val by omega, ↓reduceDIte])
              (by dsimp only [nerveDegen]; simp only [show m.val + 2 ≤ j.val by omega, ↓reduceDIte])
              hb1 hb2)
          exact hL.trans (hc.trans hd).symm
        · have hj_eq : j.val = m.val + 1 := by omega
          omega
      · by_cases hm3 : m.val + 1 ≤ j.val - 1
        · have ha := nerveFace_edges_gt i (nerveDegen j σ) m hm2
          have hb := nerveDegen_edges_lt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
          have hc := nerveDegen_edges_lt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m hm3
          have hd := nerveFace_edges_gt ⟨i.val, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega)
          exact (ha.trans hb).trans (hc.trans hd).symm
        · by_cases hm4 : m.val ≤ j.val - 1
          · have ha := nerveFace_edges_gt i (nerveDegen j σ) m hm2
            have hb := nerveDegen_edges_eq j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            have hc := nerveDegen_edges_eq ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m hm4 hm3
            have hv : (nerveFace ⟨i.val, by omega⟩ σ).verts ⟨m.val, by omega⟩ = σ.verts ⟨m.val + 1, by omega⟩ := by
              dsimp only [nerveFace]; simp only [show ¬(m.val < i.val) by omega, ↓reduceIte]
            exact (ha.trans hb).trans (hc.trans (heq_id hv)).symm
          · have ha := nerveFace_edges_gt i (nerveDegen j σ) m hm2
            have hb := nerveDegen_edges_gt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
            have hc := nerveDegen_edges_gt ⟨j.val - 1, by omega⟩ (nerveFace ⟨i.val, by omega⟩ σ) m hm4
            have hd := nerveFace_edges_gt ⟨i.val, by omega⟩ σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega)
            have hf : HEq (σ.edges ⟨m.val + 1 - 1, by omega⟩) (σ.edges ⟨m.val - 1 + 1, by omega⟩) :=
              heq_of_fin_congr (f := σ.edges) (by dsimp only; omega)
            exact (ha.trans hb).trans (hf.trans (hc.trans hd).symm)

private theorem nerve_face_degen_eq {Γ : Groupoid.{u}} {n : Nat}
    (i : Fin (n + 1)) (σ : NerveSimplex Γ n) :
    nerveFace ⟨i.val, by omega⟩ (nerveDegen i σ) = σ := by
  apply nerveSimplex_ext_eq
  · funext m
    dsimp only [nerveFace, nerveDegen]
    by_cases h1 : m.val < i.val
    · simp only [h1, show m.val ≤ i.val by omega, ↓reduceIte, ↓reduceDIte]
    · simp only [h1, show ¬(m.val + 1 ≤ i.val) by omega, ↓reduceIte, ↓reduceDIte]
      exact congrArg σ.verts (Fin.ext (by dsimp only; omega))
  · intro m
    by_cases hm1 : m.val + 1 < i.val
    · exact (nerveFace_edges_lt ⟨i.val, by omega⟩ (nerveDegen i σ) m hm1).trans
        (nerveDegen_edges_lt i σ ⟨m.val, by omega⟩ (by dsimp only; omega))
    · by_cases hm2 : m.val < i.val
      · have ha := nerveFace_edges_eq ⟨i.val, by omega⟩ (nerveDegen i σ) m hm2 hm1
        have hb1 := nerveDegen_edges_eq i σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hb2 := nerveDegen_edges_lt i σ ⟨m.val, by omega⟩ (by dsimp only; omega)
        have hL : HEq ((nerveFace ⟨i.val, by omega⟩ (nerveDegen i σ)).edges m)
            (Γ.comp (Γ.id (σ.verts ⟨m.val + 1, by omega⟩)) (σ.edges ⟨m.val, by omega⟩)) :=
          ha.trans (heq_comp
            (by dsimp only [nerveDegen]; simp only [show m.val ≤ i.val by omega, ↓reduceDIte])
            (by dsimp only [nerveDegen]; simp only [show m.val + 1 ≤ i.val by omega, ↓reduceDIte])
            (by dsimp only [nerveDegen]; simp only [show ¬(m.val + 2 ≤ i.val) by omega, ↓reduceDIte]; exact congrArg σ.verts (Fin.ext (by dsimp only; omega)))
            hb1 hb2)
        exact hL.trans (heq_of_eq (Γ.id_comp _))
      · have ha := nerveFace_edges_gt ⟨i.val, by omega⟩ (nerveDegen i σ) m hm2
        have hb := nerveDegen_edges_gt i σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
        exact (ha.trans hb).trans (heq_of_fin_congr (f := σ.edges) (by dsimp only; omega))

private theorem nerve_face_degen_succ {Γ : Groupoid.{u}} {n : Nat}
    (i : Fin (n + 1)) (σ : NerveSimplex Γ n) :
    nerveFace ⟨i.val + 1, by omega⟩ (nerveDegen i σ) = σ := by
  apply nerveSimplex_ext_eq
  · funext m
    dsimp only [nerveFace, nerveDegen]
    by_cases h1 : m.val < i.val + 1
    · simp only [h1, show m.val ≤ i.val by omega, ↓reduceIte, ↓reduceDIte]
    · simp only [h1, show ¬(m.val + 1 ≤ i.val) by omega, ↓reduceIte, ↓reduceDIte]
      exact congrArg σ.verts (Fin.ext (by dsimp only; omega))
  · intro m
    by_cases hm1 : m.val + 1 < i.val + 1
    · exact (nerveFace_edges_lt ⟨i.val + 1, by omega⟩ (nerveDegen i σ) m hm1).trans
        (nerveDegen_edges_lt i σ ⟨m.val, by omega⟩ (by dsimp only; omega))
    · by_cases hm2 : m.val < i.val + 1
      · have ha := nerveFace_edges_eq ⟨i.val + 1, by omega⟩ (nerveDegen i σ) m hm2 hm1
        have hb1 := nerveDegen_edges_gt i σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
        have hb2 := nerveDegen_edges_eq i σ ⟨m.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        have hL : HEq ((nerveFace ⟨i.val + 1, by omega⟩ (nerveDegen i σ)).edges m)
            (Γ.comp (σ.edges ⟨m.val, by omega⟩) (Γ.id (σ.verts ⟨m.val, by omega⟩))) :=
          ha.trans (heq_comp
            (by dsimp only [nerveDegen]; simp only [show m.val ≤ i.val by omega, ↓reduceDIte])
            (by dsimp only [nerveDegen]; simp only [show ¬(m.val + 1 ≤ i.val) by omega, ↓reduceDIte]; exact congrArg σ.verts (Fin.ext (by dsimp only; omega)))
            (by dsimp only [nerveDegen]; simp only [show ¬(m.val + 2 ≤ i.val) by omega, ↓reduceDIte]; exact congrArg σ.verts (Fin.ext (by dsimp only; omega)))
            (hb1.trans (heq_of_fin_congr (f := σ.edges) (by dsimp only; omega))) hb2)
        exact hL.trans (heq_of_eq (Γ.comp_id _))
      · have ha := nerveFace_edges_gt ⟨i.val + 1, by omega⟩ (nerveDegen i σ) m hm2
        have hb := nerveDegen_edges_gt i σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
        exact (ha.trans hb).trans (heq_of_fin_congr (f := σ.edges) (by dsimp only; omega))

private theorem nerve_face_degen_gt {Γ : Groupoid.{u}} {n : Nat}
    (i : Fin (n + 3)) (j : Fin (n + 2)) (σ : NerveSimplex Γ (n + 1)) (hgt : j.val + 1 < i.val) :
    nerveFace i (nerveDegen j σ) =
    nerveDegen ⟨j.val, by omega⟩ (nerveFace ⟨i.val - 1, by omega⟩ σ) := by
  apply nerveSimplex_ext_eq
  · funext m
    dsimp only [nerveFace, nerveDegen]
    by_cases h1 : m.val ≤ j.val
    · have h2 : m.val < i.val := by omega
      have h3 : m.val < i.val - 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    · by_cases h2 : m.val < i.val
      · have h3 : m.val - 1 < i.val - 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      · have h3 : ¬(m.val - 1 < i.val - 1) := by omega
        have h4 : ¬(m.val + 1 ≤ j.val) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  · intro m
    by_cases hm1 : m.val + 1 ≤ j.val
    · have ha := nerveFace_edges_lt i (nerveDegen j σ) m (by omega)
      have hb := nerveDegen_edges_lt j σ ⟨m.val, by omega⟩ hm1
      have hc := nerveDegen_edges_lt ⟨j.val, by omega⟩ (nerveFace ⟨i.val - 1, by omega⟩ σ) m hm1
      have hd := nerveFace_edges_lt ⟨i.val - 1, by omega⟩ σ ⟨m.val, by omega⟩ (by dsimp only; omega)
      exact (ha.trans hb).trans (hc.trans hd).symm
    · by_cases hm2 : m.val ≤ j.val
      · have ha := nerveFace_edges_lt i (nerveDegen j σ) m (by omega)
        have hb := nerveDegen_edges_eq j σ ⟨m.val, by omega⟩ hm2 hm1
        have hc := nerveDegen_edges_eq ⟨j.val, by omega⟩ (nerveFace ⟨i.val - 1, by omega⟩ σ) m hm2 hm1
        have hv : (nerveFace ⟨i.val - 1, by omega⟩ σ).verts ⟨m.val, by omega⟩ = σ.verts ⟨m.val, by omega⟩ := by
          dsimp only [nerveFace]; simp only [show m.val < i.val - 1 by omega, ↓reduceIte]
        exact (ha.trans hb).trans (hc.trans (heq_id hv)).symm
      · by_cases hm3 : m.val + 1 < i.val
        · have ha := nerveFace_edges_lt i (nerveDegen j σ) m hm3
          have hb := nerveDegen_edges_gt j σ ⟨m.val, by omega⟩ hm2
          have hc := nerveDegen_edges_gt ⟨j.val, by omega⟩ (nerveFace ⟨i.val - 1, by omega⟩ σ) m hm2
          have hd := nerveFace_edges_lt ⟨i.val - 1, by omega⟩ σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega)
          exact (ha.trans hb).trans (hc.trans hd).symm
        · by_cases hm4 : m.val < i.val
          · have ha := nerveFace_edges_eq i (nerveDegen j σ) m hm4 hm3
            have hb1 := nerveDegen_edges_gt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
            have hb2 := nerveDegen_edges_gt j σ ⟨m.val, by omega⟩ hm2
            have hc := nerveDegen_edges_gt ⟨j.val, by omega⟩ (nerveFace ⟨i.val - 1, by omega⟩ σ) m hm2
            have hd := nerveFace_edges_eq ⟨i.val - 1, by omega⟩ σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            have hL : HEq ((nerveFace i (nerveDegen j σ)).edges m)
                (Γ.comp (σ.edges ⟨m.val - 1 + 1, by omega⟩) (σ.edges ⟨m.val - 1, by omega⟩)) :=
              ha.trans (heq_comp
                (by dsimp only [nerveDegen]; simp only [show ¬(m.val ≤ j.val) by omega, ↓reduceDIte])
                (by dsimp only [nerveDegen]; simp only [show ¬(m.val + 1 ≤ j.val) by omega, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega)
                (by dsimp only [nerveDegen]; simp only [show ¬(m.val + 2 ≤ j.val) by omega, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega)
                (hb1.trans (heq_of_fin_congr (f := σ.edges) (by dsimp only; omega))) hb2)
            exact hL.trans (hc.trans hd).symm
          · have ha := nerveFace_edges_gt i (nerveDegen j σ) m hm4
            have hb := nerveDegen_edges_gt j σ ⟨m.val + 1, by omega⟩ (by dsimp only; omega)
            have hc := nerveDegen_edges_gt ⟨j.val, by omega⟩ (nerveFace ⟨i.val - 1, by omega⟩ σ) m hm2
            have hd := nerveFace_edges_gt ⟨i.val - 1, by omega⟩ σ ⟨m.val - 1, by omega⟩ (by dsimp only; omega)
            have hf : HEq (σ.edges ⟨m.val + 1 - 1, by omega⟩) (σ.edges ⟨m.val - 1 + 1, by omega⟩) :=
              heq_of_fin_congr (f := σ.edges) (by dsimp only; omega)
            exact (ha.trans hb).trans (hf.trans (hc.trans hd).symm)

private def nerveSSet (Γ : Groupoid.{u}) : SSet.{u} where
  obj := NerveSimplex Γ
  face := nerveFace
  degen := nerveDegen
  face_face := fun i j x h => nerve_face_face i j x h
  degen_degen := fun i j x h => nerve_degen_degen i j x h
  face_degen_lt := fun i j x h => nerve_face_degen_lt i j x h
  face_degen_eq := fun i x => nerve_face_degen_eq i x
  face_degen_succ := fun i x => nerve_face_degen_succ i x
  face_degen_gt := fun i j x h => nerve_face_degen_gt i j x h

private theorem nerve_isKan (Γ : Groupoid.{u}) : IsKanComplex (nerveSSet Γ) := by
  intro n k h
  match n with
  | 0 =>
    -- 1-horn: single vertex given, fill with identity morphism
    let j0 : Fin 2 := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj0 : j0 ≠ k := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [j0] at hv
      split at hv <;> simp only at hv <;> omega
    let v : Γ.Obj := (h.faces j0 hj0).verts ⟨0, by omega⟩
    refine ⟨⟨fun _ => v, fun _ => Γ.id v⟩, fun j hj => ?_⟩
    apply nerveSimplex_ext_eq
    · funext m
      have hm : m = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hm
      have hjj0 : j = j0 := Fin.ext (by
        have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
        dsimp only [j0]; split <;> dsimp only <;> omega)
      subst hjj0
      dsimp only [nerveSSet, nerveFace]
      split <;> rfl
    · intro i; exact Fin.elim0 i
  | 1 =>
    -- 2-horn: compose or invert in groupoid Γ
    have hk_cases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hk_cases with hk0 | hk1 | hk2
    · have h1 : (⟨1, by omega⟩ : Fin 3) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
      have h2 : (⟨2, by omega⟩ : Fin 3) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
      let d1 := h.faces ⟨1, by omega⟩ h1
      let d2 := h.faces ⟨2, by omega⟩ h2
      have hcompat := h.compat ⟨1, by omega⟩ ⟨2, by omega⟩ h1 h2 (by dsimp only; omega)
      have hv0 : d2.verts ⟨0, by omega⟩ = d1.verts ⟨0, by omega⟩ := by
        have := congrArg (fun s => s.verts ⟨0, by omega⟩) hcompat
        dsimp only [nerveSSet, nerveFace] at this
        exact this
      let f02 : Γ.Hom (d2.verts ⟨0, by omega⟩) (d1.verts ⟨1, by omega⟩) :=
        hv0.symm ▸ d1.edges ⟨0, by omega⟩
      let e01 : Γ.Hom (d2.verts ⟨0, by omega⟩) (d2.verts ⟨1, by omega⟩) :=
        d2.edges ⟨0, by omega⟩
      let e12 : Γ.Hom (d2.verts ⟨1, by omega⟩) (d1.verts ⟨1, by omega⟩) :=
        Γ.comp f02 (Γ.inv e01)
      let x : NerveSimplex Γ 2 :=
        { verts := fun m => match m.val with
            | 0 => d2.verts ⟨0, by omega⟩
            | 1 => d2.verts ⟨1, by omega⟩
            | _ => d1.verts ⟨1, by omega⟩
          edges := fun i => match i with
            | ⟨0, _⟩ => e01
            | ⟨1, _⟩ => e12 }
      refine ⟨x, fun j hj => ?_⟩
      have hj_cases : j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
        have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
        by_cases h1' : j.val = 1
        · left; exact Fin.ext h1'
        · right; exact Fin.ext (by dsimp only; omega)
      rcases hj_cases with rfl | rfl
      · apply nerveSimplex_ext_eq
        · funext m
          match m with
          | ⟨0, _⟩ => exact hv0
          | ⟨1, _⟩ => rfl
        · intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi
          dsimp only [nerveSSet, nerveFace, x, e12, f02]
          have hcomp : Γ.comp (Γ.comp (hv0.symm ▸ d1.edges ⟨0, by omega⟩) (Γ.inv e01)) e01 =
              hv0.symm ▸ d1.edges ⟨0, by omega⟩ := by
            rw [Γ.comp_assoc, Γ.inv_comp, Γ.comp_id]
          rw [hcomp]
          exact cast_hom_left_heq hv0.symm (d1.edges ⟨0, by omega⟩)
      · apply nerveSimplex_ext_eq
        · funext m
          match m with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        · intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi
          exact HEq.rfl
    · have h0 : (⟨0, by omega⟩ : Fin 3) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
      have h2 : (⟨2, by omega⟩ : Fin 3) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
      let d0 := h.faces ⟨0, by omega⟩ h0
      let d2 := h.faces ⟨2, by omega⟩ h2
      have hcompat := h.compat ⟨0, by omega⟩ ⟨2, by omega⟩ h0 h2 (by dsimp only; omega)
      have hv1 : d2.verts ⟨1, by omega⟩ = d0.verts ⟨0, by omega⟩ := by
        have := congrArg (fun s => s.verts ⟨0, by omega⟩) hcompat
        dsimp only [nerveSSet, nerveFace] at this
        simp only [show (0 : Nat) < 2 - 1 by omega, show ¬((0 : Nat) < 0) by omega, ↓reduceIte] at this
        exact this
      let e01 : Γ.Hom (d2.verts ⟨0, by omega⟩) (d2.verts ⟨1, by omega⟩) :=
        d2.edges ⟨0, by omega⟩
      let e12 : Γ.Hom (d2.verts ⟨1, by omega⟩) (d0.verts ⟨1, by omega⟩) :=
        hv1.symm ▸ d0.edges ⟨0, by omega⟩
      let x : NerveSimplex Γ 2 :=
        { verts := fun m => match m.val with
            | 0 => d2.verts ⟨0, by omega⟩
            | 1 => d2.verts ⟨1, by omega⟩
            | _ => d0.verts ⟨1, by omega⟩
          edges := fun i => match i with
            | ⟨0, _⟩ => e01
            | ⟨1, _⟩ => e12 }
      refine ⟨x, fun j hj => ?_⟩
      have hj_cases : j = ⟨0, by omega⟩ ∨ j = ⟨2, by omega⟩ := by
        have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
        by_cases h0' : j.val = 0
        · left; exact Fin.ext h0'
        · right; exact Fin.ext (by dsimp only; omega)
      rcases hj_cases with rfl | rfl
      · apply nerveSimplex_ext_eq
        · funext m
          match m with
          | ⟨0, _⟩ => exact hv1
          | ⟨1, _⟩ => rfl
        · intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi
          dsimp only [nerveSSet, nerveFace, x, e12]
          exact cast_hom_left_heq hv1.symm (d0.edges ⟨0, by omega⟩)
      · apply nerveSimplex_ext_eq
        · funext m
          match m with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        · intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi
          exact HEq.rfl
    · have h0 : (⟨0, by omega⟩ : Fin 3) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
      have h1 : (⟨1, by omega⟩ : Fin 3) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
      let d0 := h.faces ⟨0, by omega⟩ h0
      let d1 := h.faces ⟨1, by omega⟩ h1
      have hcompat := h.compat ⟨0, by omega⟩ ⟨1, by omega⟩ h0 h1 (by dsimp only; omega)
      have hv2 : d0.verts ⟨1, by omega⟩ = d1.verts ⟨1, by omega⟩ := by
        have := congrArg (fun s => s.verts ⟨0, by omega⟩) hcompat
        dsimp only [nerveSSet, nerveFace] at this
        exact this.symm
      let e12 : Γ.Hom (d0.verts ⟨0, by omega⟩) (d1.verts ⟨1, by omega⟩) :=
        hv2 ▸ d0.edges ⟨0, by omega⟩
      let f02 : Γ.Hom (d1.verts ⟨0, by omega⟩) (d1.verts ⟨1, by omega⟩) :=
        d1.edges ⟨0, by omega⟩
      let e01 : Γ.Hom (d1.verts ⟨0, by omega⟩) (d0.verts ⟨0, by omega⟩) :=
        Γ.comp (Γ.inv e12) f02
      let x : NerveSimplex Γ 2 :=
        { verts := fun m => match m.val with
            | 0 => d1.verts ⟨0, by omega⟩
            | 1 => d0.verts ⟨0, by omega⟩
            | _ => d1.verts ⟨1, by omega⟩
          edges := fun i => match i with
            | ⟨0, _⟩ => e01
            | ⟨1, _⟩ => e12 }
      refine ⟨x, fun j hj => ?_⟩
      have hj_cases : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
        have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
        by_cases h0' : j.val = 0
        · left; exact Fin.ext h0'
        · right; exact Fin.ext (by dsimp only; omega)
      rcases hj_cases with rfl | rfl
      · apply nerveSimplex_ext_eq
        · funext m
          match m with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => exact hv2.symm
        · intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi
          dsimp only [nerveSSet, nerveFace, x, e12]
          exact cast_hom_right_heq hv2 (d0.edges ⟨0, by omega⟩)
      · apply nerveSimplex_ext_eq
        · funext m
          match m with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        · intro i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          subst hi
          dsimp only [nerveSSet, nerveFace, x, e01, f02]
          have hcomp : Γ.comp e12 (Γ.comp (Γ.inv e12) (d1.edges ⟨0, by omega⟩)) =
              d1.edges ⟨0, by omega⟩ := by
            rw [← Γ.comp_assoc, Γ.comp_inv, Γ.id_comp]
          exact heq_of_eq hcomp
  | m + 2 =>
    -- High-dimensional horn (dim m + 3 ≥ 3): all vertices and edges are uniquely read off faces!
    let idxSkip (j v : Nat) : Nat := if v < j then v else v - 1
    -- Helper: given any vertex v < m + 4, pick a face index j ≠ k and j ≠ v
    let pickV (v : Fin (m + 4)) : Fin (m + 4) :=
      if k.val ≠ 0 ∧ v.val ≠ 0 then ⟨0, by omega⟩
      else if k.val ≠ 1 ∧ v.val ≠ 1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    have hpickV_k : ∀ v, pickV v ≠ k := by
      intro v heq
      have hv := congrArg Fin.val heq
      dsimp only [pickV] at hv
      split at hv
      · dsimp only at hv; omega
      · split at hv <;> (dsimp only at hv; omega)
    have hpickV_v : ∀ v, (pickV v).val ≠ v.val := by
      intro v
      dsimp only [pickV]
      split
      · dsimp only; omega
      · split <;> (dsimp only; omega)
    -- Vertex compatibility across any two faces j1, j2 ≠ k avoiding v
    have hvert_compat : ∀ (j₁ j₂ : Fin (m + 4)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
        (v : Fin (m + 4)) (h1 : j₁.val ≠ v.val) (h2 : j₂.val ≠ v.val),
        (h.faces j₁ hj₁).verts ⟨idxSkip j₁.val v.val, by dsimp only [idxSkip]; split <;> omega⟩ =
        (h.faces j₂ hj₂).verts ⟨idxSkip j₂.val v.val, by dsimp only [idxSkip]; split <;> omega⟩ := by
      intro j₁ j₂ hj₁ hj₂ v h1 h2
      by_cases heq : j₁ = j₂
      · subst heq; rfl
      · have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val := by
          have : j₁.val ≠ j₂.val := fun e => heq (Fin.ext e); omega
        have hstep : ∀ (a b : Fin (m + 4)) (ha : a ≠ k) (hb : b ≠ k) (hab : a.val < b.val)
            (hva : a.val ≠ v.val) (hvb : b.val ≠ v.val),
            (h.faces a ha).verts ⟨idxSkip a.val v.val, by dsimp only [idxSkip]; split <;> omega⟩ =
            (h.faces b hb).verts ⟨idxSkip b.val v.val, by dsimp only [idxSkip]; split <;> omega⟩ := by
          intro a b ha hb hab hva hvb
          have hc := h.compat a b ha hb hab
          let pos : Fin (m + 2) := ⟨if v.val < a.val then v.val else if v.val < b.val then v.val - 1 else v.val - 2, by
            split
            · omega
            · split <;> omega⟩
          have hv := congrArg (fun s => s.verts pos) hc
          dsimp only [nerveSSet, nerveFace, idxSkip, pos] at hv ⊢
          by_cases c1 : v.val < a.val
          · have c2 : v.val < b.val := by omega
            have c3 : v.val < b.val - 1 := by omega
            simp only [c1, c2, c3, ↓reduceIte] at hv ⊢
            exact hv.symm
          · by_cases c2 : v.val < b.val
            · have c3 : v.val - 1 < b.val - 1 := by omega
              have c4 : ¬(v.val - 1 < a.val) := by omega
              simp only [c1, c2, c3, c4, ↓reduceIte] at hv ⊢
              have hf : (⟨v.val - 1 + 1, by omega⟩ : Fin (m + 3)) = ⟨v.val, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hf] at hv
              exact hv.symm
            · have c3 : ¬(v.val - 2 < b.val - 1) := by omega
              have c4 : ¬(v.val - 2 < a.val) := by omega
              simp only [c1, c2, c3, c4, ↓reduceIte] at hv ⊢
              have hf1 : (⟨v.val - 2 + 1, by omega⟩ : Fin (m + 3)) = ⟨v.val - 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hf1] at hv
              exact hv.symm
        rcases hlt_or with hlt | hgt
        · exact hstep j₁ j₂ hj₁ hj₂ hlt h1 h2
        · exact (hstep j₂ j₁ hj₂ hj₁ hgt h2 h1).symm
    -- Pick a face index avoiding k, i, and i+1 (possible since m + 4 ≥ 4)
    let pickE (i : Fin (m + 3)) : Fin (m + 4) :=
      if k.val ≠ 0 ∧ i.val ≠ 0 ∧ i.val + 1 ≠ 0 then ⟨0, by omega⟩
      else if k.val ≠ 1 ∧ i.val ≠ 1 ∧ i.val + 1 ≠ 1 then ⟨1, by omega⟩
      else if k.val ≠ 2 ∧ i.val ≠ 2 ∧ i.val + 1 ≠ 2 then ⟨2, by omega⟩
      else ⟨3, by omega⟩
    have hpickE_k : ∀ i, pickE i ≠ k := by
      intro i heq
      have hv := congrArg Fin.val heq
      dsimp only [pickE] at hv
      split at hv
      · dsimp only at hv; omega
      · split at hv
        · dsimp only at hv; omega
        · split at hv <;> (dsimp only at hv; omega)
    have hpickE_i : ∀ i : Fin (m + 3), (pickE i).val ≠ i.val ∧ (pickE i).val ≠ i.val + 1 := by
      intro i
      dsimp only [pickE]
      split
      · dsimp only; omega
      · split
        · dsimp only; omega
        · split <;> (dsimp only; omega)
    let verts : Fin (m + 4) → Γ.Obj := fun v =>
      (h.faces (pickV v) (hpickV_k v)).verts
        ⟨idxSkip (pickV v).val v.val, by dsimp only [idxSkip]; have := hpickV_v v; split <;> omega⟩
    have hverts_eq : ∀ (j : Fin (m + 4)) (hj : j ≠ k) (v : Fin (m + 4)) (hv : j.val ≠ v.val),
        verts v = (h.faces j hj).verts
          ⟨idxSkip j.val v.val, by dsimp only [idxSkip]; split <;> omega⟩ := by
      intro j hj v hv
      exact hvert_compat (pickV v) j (hpickV_k v) hj v (hpickV_v v) hv
    -- Edge compatibility across any two faces avoiding i and i+1
    have hedge_compat : ∀ (j₁ j₂ : Fin (m + 4)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k)
        (i : Fin (m + 3)) (h1a : j₁.val ≠ i.val) (h1b : j₁.val ≠ i.val + 1)
        (h2a : j₂.val ≠ i.val) (h2b : j₂.val ≠ i.val + 1),
        HEq ((h.faces j₁ hj₁).edges ⟨idxSkip j₁.val i.val, by dsimp only [idxSkip]; split <;> omega⟩)
            ((h.faces j₂ hj₂).edges ⟨idxSkip j₂.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) := by
      intro j₁ j₂ hj₁ hj₂ i h1a h1b h2a h2b
      by_cases heq : j₁ = j₂
      · subst heq; exact HEq.rfl
      · have hlt_or : j₁.val < j₂.val ∨ j₂.val < j₁.val := by
          have : j₁.val ≠ j₂.val := fun e => heq (Fin.ext e); omega
        have hstep : ∀ (a b : Fin (m + 4)) (ha : a ≠ k) (hb : b ≠ k) (hab : a.val < b.val)
            (ha1 : a.val ≠ i.val) (ha2 : a.val ≠ i.val + 1)
            (hb1 : b.val ≠ i.val) (hb2 : b.val ≠ i.val + 1),
            HEq ((h.faces a ha).edges ⟨idxSkip a.val i.val, by dsimp only [idxSkip]; split <;> omega⟩)
                ((h.faces b hb).edges ⟨idxSkip b.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) := by
          intro a b ha hb hab ha1 ha2 hb1 hb2
          have hc := h.compat a b ha hb hab
          let pos : Fin (m + 1) := ⟨if i.val < a.val then i.val else if i.val < b.val then i.val - 1 else i.val - 2, by
            split
            · omega
            · split <;> omega⟩
          have he : HEq ((nerveFace ⟨a.val, by omega⟩ (h.faces b hb)).edges pos)
              ((nerveFace ⟨b.val - 1, by omega⟩ (h.faces a ha)).edges pos) := by
            change HEq (((nerveSSet Γ).face ⟨a.val, by omega⟩ (h.faces b hb)).edges pos)
              (((nerveSSet Γ).face ⟨b.val - 1, by omega⟩ (h.faces a ha)).edges pos)
            rw [hc]
          by_cases c1 : i.val < a.val
          · have hL := nerveFace_edges_lt ⟨a.val, by omega⟩ (h.faces b hb) pos (by dsimp only [pos]; simp only [c1, ↓reduceIte]; omega)
            have hR := nerveFace_edges_lt ⟨b.val - 1, by omega⟩ (h.faces a ha) pos (by dsimp only [pos]; simp only [c1, ↓reduceIte]; omega)
            have h1 : HEq ((h.faces a ha).edges ⟨pos.val, by omega⟩)
                ((h.faces a ha).edges ⟨idxSkip a.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) :=
              heq_of_fin_congr (by dsimp only [pos, idxSkip]; simp only [c1, ↓reduceIte])
            have h2 : HEq ((h.faces b hb).edges ⟨pos.val, by omega⟩)
                ((h.faces b hb).edges ⟨idxSkip b.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) :=
              heq_of_fin_congr (by dsimp only [pos, idxSkip]; simp only [c1, show i.val < b.val by omega, ↓reduceIte])
            exact h1.symm.trans ((hR.symm.trans (he.symm.trans hL)).trans h2)
          · by_cases c2 : i.val < b.val
            · have hL := nerveFace_edges_gt ⟨a.val, by omega⟩ (h.faces b hb) pos (by dsimp only [pos]; simp only [c1, c2, ↓reduceIte]; omega)
              have hR := nerveFace_edges_lt ⟨b.val - 1, by omega⟩ (h.faces a ha) pos (by dsimp only [pos]; simp only [c1, c2, ↓reduceIte]; omega)
              have h1 : HEq ((h.faces a ha).edges ⟨pos.val, by omega⟩)
                  ((h.faces a ha).edges ⟨idxSkip a.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) :=
                heq_of_fin_congr (by dsimp only [pos, idxSkip]; simp only [c1, c2, ↓reduceIte])
              have h2 : HEq ((h.faces b hb).edges ⟨pos.val + 1, by omega⟩)
                  ((h.faces b hb).edges ⟨idxSkip b.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) :=
                heq_of_fin_congr (by dsimp only [pos, idxSkip]; simp only [c1, c2, ↓reduceIte]; omega)
              exact h1.symm.trans ((hR.symm.trans (he.symm.trans hL)).trans h2)
            · have hL := nerveFace_edges_gt ⟨a.val, by omega⟩ (h.faces b hb) pos (by dsimp only [pos]; simp only [c1, c2, ↓reduceIte]; omega)
              have hR := nerveFace_edges_gt ⟨b.val - 1, by omega⟩ (h.faces a ha) pos (by dsimp only [pos]; simp only [c1, c2, ↓reduceIte]; omega)
              have h1 : HEq ((h.faces a ha).edges ⟨pos.val + 1, by omega⟩)
                  ((h.faces a ha).edges ⟨idxSkip a.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) :=
                heq_of_fin_congr (by dsimp only [pos, idxSkip]; simp only [c1, c2, ↓reduceIte]; omega)
              have h2 : HEq ((h.faces b hb).edges ⟨pos.val + 1, by omega⟩)
                  ((h.faces b hb).edges ⟨idxSkip b.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) :=
                heq_of_fin_congr (by dsimp only [pos, idxSkip]; simp only [c1, c2, ↓reduceIte]; omega)
              exact h1.symm.trans ((hR.symm.trans (he.symm.trans hL)).trans h2)
        rcases hlt_or with hlt | hgt
        · exact hstep j₁ j₂ hj₁ hj₂ hlt h1a h1b h2a h2b
        · exact (hstep j₂ j₁ hj₂ hj₁ hgt h2a h2b h1a h1b).symm
    let edges : ∀ i : Fin (m + 3), Γ.Hom (verts ⟨i.val, by omega⟩) (verts ⟨i.val + 1, by omega⟩) :=
      fun i =>
        let p := pickE i
        have hp := hpickE_i i
        have h0 : verts ⟨i.val, by omega⟩ =
            (h.faces p (hpickE_k i)).verts ⟨idxSkip p.val i.val, by dsimp only [idxSkip]; split <;> omega⟩ :=
          hverts_eq p (hpickE_k i) ⟨i.val, by omega⟩ hp.1
        have h1 : verts ⟨i.val + 1, by omega⟩ =
            (h.faces p (hpickE_k i)).verts ⟨idxSkip p.val i.val + 1, by dsimp only [idxSkip]; split <;> omega⟩ := by
          rw [hverts_eq p (hpickE_k i) ⟨i.val + 1, by omega⟩ hp.2]
          congr 1; apply Fin.ext; dsimp only [idxSkip]
          by_cases hlt : i.val < p.val
          · have hlt2 : i.val + 1 < p.val := by omega
            simp only [hlt, hlt2, ↓reduceIte]
          · have hlt2 : ¬(i.val + 1 < p.val) := by omega
            simp only [hlt, hlt2, ↓reduceIte]; omega
        h1.symm ▸ h0.symm ▸ (h.faces p (hpickE_k i)).edges
          ⟨idxSkip p.val i.val, by dsimp only [idxSkip]; split <;> omega⟩
    have hedges_eq : ∀ (j : Fin (m + 4)) (hj : j ≠ k) (i : Fin (m + 3))
        (h1 : j.val ≠ i.val) (h2 : j.val ≠ i.val + 1),
        HEq (edges i)
          ((h.faces j hj).edges ⟨idxSkip j.val i.val, by dsimp only [idxSkip]; split <;> omega⟩) := by
      intro j hj i h1 h2
      have hcast : HEq (edges i)
          ((h.faces (pickE i) (hpickE_k i)).edges
            ⟨idxSkip (pickE i).val i.val, by dsimp only [idxSkip]; have := hpickE_i i; split <;> omega⟩) := by
        dsimp only [edges]
        exact cast_hom_heq _ _ _
      exact hcast.trans (hedge_compat (pickE i) j (hpickE_k i) hj i (hpickE_i i).1 (hpickE_i i).2 h1 h2)
    refine ⟨⟨verts, edges⟩, fun j hj => ?_⟩
    apply nerveSimplex_ext_eq
    · funext v
      dsimp only [nerveSSet, nerveFace]
      by_cases hlt : v.val < j.val
      · simp only [hlt, ↓reduceIte]
        rw [hverts_eq j hj ⟨v.val, by omega⟩ (by dsimp only; omega)]
        congr 1; apply Fin.ext; dsimp only [idxSkip]; simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        rw [hverts_eq j hj ⟨v.val + 1, by omega⟩ (by dsimp only; omega)]
        congr 1; apply Fin.ext; dsimp only [idxSkip]
        simp only [show ¬(v.val + 1 < j.val) by omega, ↓reduceIte]; omega
    · intro i
      by_cases hm1 : i.val + 1 < j.val
      · have ha := nerveFace_edges_lt j ⟨verts, edges⟩ i hm1
        have hb := hedges_eq j hj ⟨i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        exact (ha.trans hb).trans (heq_of_fin_congr (by dsimp only [idxSkip]; simp only [show i.val < j.val by omega, ↓reduceIte]))
      · by_cases hm2 : i.val < j.val
        · -- Middle face: edge is composition of two edges in x; verify via another face q ≠ k, j
          have hj_eq : j.val = i.val + 1 := by omega
          have ha := nerveFace_edges_eq j ⟨verts, edges⟩ i hm2 hm1
          -- Pick q ≠ k, q ≠ j, q ≠ i, q ≠ i+2? No: just pick q ≠ k, q ≠ i, q ≠ i+1, q ≠ i+2
          -- Actually for j = i+1, we only need q ≠ k and q ≠ j! Wait: if q ∉ {k, i, i+1, i+2} may not exist for m=0!
          -- For m=0 (dim 3), {i, i+1, i+2} has 3 elements and Fin 4 has 4 elements; if k ∉ {i, i+1, i+2} then q must be in {i, i+1, i+2}!
          -- Even simpler: pick ANY q ≠ k with q ≠ j! Wait: if q = i, then d_i(h.faces j) = d_{j-1}(h.faces i) doesn't contain edge i->i+2!
          -- Wait: if m=0, j = i+1 ∈ {1, 2}. What face of Δ³ contains the 2-simplex (i, i+1, i+2)?
          -- The unique 2-face containing {i, i+1, i+2} is the face opposite the 4th vertex q!
          -- If q ≠ k, then q ∉ {i, i+1, i+2} AND q ≠ k, so h.faces q HAS edges (i, i+1), (i+1, i+2), AND its face d_{j'}(h.faces q) = d_{q'}(h.faces j) has edge (i, i+2) = comp!
          -- What if q = k (so k ∉ {i, i+1, i+2})?!
          -- WAIT A SECOND! If m=0 and k ∉ {i, i+1, i+2}, then the 3-horn Λ³_k has ONLY the 3 faces d_i, d_{i+1}, d_{i+2}, NONE of which contains the 2-simplex (i, i+1, i+2)!!
          -- Oh!! Wait: in a groupoid, d_i(h.faces (i+1)) and d_j(h.faces i) STILL force comp(e_{i+1}, e_i) = (h.faces (i+1)).edges i ONLY IF...
          -- CHECK THIS!! For Λ³_3 (missing face 3 = (0,1,2)), the horn has faces:
          --   d_0 = (1, 2, 3): gives e_{12}, e_{23}, and e_{13} = e_{23} ∘ e_{12}
          --   d_1 = (0, 2, 3): gives e_{02}, e_{23}, and e_{03} = e_{23} ∘ e_{02}
          --   d_2 = (0, 1, 3): gives e_{01}, e_{13}, and e_{03} = e_{13} ∘ e_{01}
          -- THEREFORE: e_{23} ∘ e_{02} = e_{03} = e_{13} ∘ e_{01} = (e_{23} ∘ e_{12}) ∘ e_{01} = e_{23} ∘ (e_{12} ∘ e_{01})!
          -- CANCEL e_{23} ON THE LEFT (using Γ.inv e_{23}!!) => e_{02} = e_{12} ∘ e_{01}!!
          -- THAT'S WHY A GROUPOID NERVE IS A KAN COMPLEX (cancellation via inverses)!
          by_cases hq_ex : ∃ q : Fin (m + 4), q ≠ k ∧ q.val ≠ i.val ∧ q.val ≠ i.val + 1 ∧ q.val ≠ i.val + 2
          · rcases hq_ex with ⟨q, hqk, hq0, hq1, hq2⟩
            have hne_qj : q ≠ j := fun e => hq1 (by rw [e, hj_eq])
            have he1 := hedges_eq q hqk ⟨i.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            have he0 := hedges_eq q hqk ⟨i.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
            have hidx_mid : idxSkip q.val (i.val + 1) = idxSkip q.val i.val + 1 := by
              dsimp only [idxSkip]
              by_cases hlt : i.val < q.val
              · simp only [hlt, show i.val + 1 < q.val by omega, ↓reduceIte]
              · simp only [hlt, show ¬(i.val + 1 < q.val) by omega, ↓reduceIte]; omega
            have hidx_end : idxSkip q.val (i.val + 2) = idxSkip q.val (i.val + 1) + 1 := by
              dsimp only [idxSkip]
              by_cases hlt : i.val + 1 < q.val
              · simp only [hlt, show i.val + 2 < q.val by omega, ↓reduceIte]
              · simp only [hlt, show ¬(i.val + 2 < q.val) by omega, ↓reduceIte]; omega
            have hL : HEq ((nerveFace j ⟨verts, edges⟩).edges i)
                (Γ.comp ((h.faces q hqk).edges ⟨idxSkip q.val (i.val + 1), by dsimp only [idxSkip]; split <;> omega⟩)
                  (congrArg (h.faces q hqk).verts (Fin.ext (a := ⟨idxSkip q.val i.val + 1, by dsimp only [idxSkip]; split <;> omega⟩) (b := ⟨idxSkip q.val (i.val + 1), by dsimp only [idxSkip]; split <;> omega⟩) hidx_mid.symm) ▸
                    (h.faces q hqk).edges ⟨idxSkip q.val i.val, by dsimp only [idxSkip]; split <;> omega⟩)) :=
              ha.trans (heq_comp
                (hverts_eq q hqk ⟨i.val, by omega⟩ hq0)
                (hverts_eq q hqk ⟨i.val + 1, by omega⟩ hq1)
                (by dsimp only; rw [hverts_eq q hqk ⟨i.val + 2, by omega⟩ hq2]; exact congrArg (h.faces q hqk).verts (Fin.ext hidx_end))
                he1 (he0.trans (cast_hom_right_heq _ _).symm))
            by_cases hlt_qj : q.val < j.val
            · have hc := h.compat q j hqk hj hlt_qj
              have hqlti : q.val < i.val := by omega
              let pos : Fin (m + 1) := ⟨i.val - 1, by omega⟩
              have hec : HEq ((nerveFace ⟨q.val, by omega⟩ (h.faces j hj)).edges pos)
                  ((nerveFace ⟨j.val - 1, by omega⟩ (h.faces q hqk)).edges pos) := by
                dsimp only [nerveSSet] at hc; rw [hc]
              have hf1 := nerveFace_edges_gt ⟨q.val, by omega⟩ (h.faces j hj) pos (by dsimp only [pos]; omega)
              have hf2 := nerveFace_edges_eq ⟨j.val - 1, by omega⟩ (h.faces q hqk) pos (by dsimp only [pos]; omega) (by dsimp only [pos]; omega)
              have hcomp_eq : HEq
                  (Γ.comp ((h.faces q hqk).edges ⟨idxSkip q.val (i.val + 1), by dsimp only [idxSkip]; split <;> omega⟩)
                    (congrArg (h.faces q hqk).verts (Fin.ext (a := ⟨idxSkip q.val i.val + 1, by dsimp only [idxSkip]; split <;> omega⟩) (b := ⟨idxSkip q.val (i.val + 1), by dsimp only [idxSkip]; split <;> omega⟩) hidx_mid.symm) ▸
                      (h.faces q hqk).edges ⟨idxSkip q.val i.val, by dsimp only [idxSkip]; split <;> omega⟩))
                  (Γ.comp ((h.faces q hqk).edges ⟨pos.val + 1, by omega⟩) ((h.faces q hqk).edges ⟨pos.val, by omega⟩)) := by
                refine heq_comp (congrArg (h.faces q hqk).verts (Fin.ext (by dsimp only [idxSkip, pos]; split <;> omega)))
                  (congrArg (h.faces q hqk).verts (Fin.ext (by dsimp only [idxSkip, pos]; split <;> omega)))
                  (congrArg (h.faces q hqk).verts (Fin.ext (by dsimp only [idxSkip, pos]; split <;> omega)))
                  (heq_of_fin_congr (f := (h.faces q hqk).edges) (by dsimp only [idxSkip, pos]; split <;> omega))
                  ((cast_hom_right_heq _ _).trans (heq_of_fin_congr (f := (h.faces q hqk).edges) (by dsimp only [idxSkip, pos]; split <;> omega)))
              exact ((hL.trans hcomp_eq).trans (hf2.symm.trans (hec.symm.trans hf1))).trans
                (heq_of_fin_congr (by dsimp only [pos]; omega))
            · have hlt_jq : j.val < q.val := by
                have : q.val ≠ j.val := fun e => hne_qj (Fin.ext e); omega
              have hc := h.compat j q hj hqk hlt_jq
              let pos : Fin (m + 1) := ⟨i.val, by omega⟩
              have hec : HEq ((nerveFace ⟨j.val, by omega⟩ (h.faces q hqk)).edges pos)
                  ((nerveFace ⟨q.val - 1, by omega⟩ (h.faces j hj)).edges pos) := by
                dsimp only [nerveSSet] at hc; rw [hc]
              have hf1 := nerveFace_edges_lt ⟨q.val - 1, by omega⟩ (h.faces j hj) pos (by dsimp only [pos]; omega)
              have hf2 := nerveFace_edges_eq ⟨j.val, by omega⟩ (h.faces q hqk) pos (by dsimp only [pos]; omega) (by dsimp only [pos]; omega)
              have hcomp_eq : HEq
                  (Γ.comp ((h.faces q hqk).edges ⟨idxSkip q.val (i.val + 1), by dsimp only [idxSkip]; split <;> omega⟩)
                    (congrArg (h.faces q hqk).verts (Fin.ext (a := ⟨idxSkip q.val i.val + 1, by dsimp only [idxSkip]; split <;> omega⟩) (b := ⟨idxSkip q.val (i.val + 1), by dsimp only [idxSkip]; split <;> omega⟩) hidx_mid.symm) ▸
                      (h.faces q hqk).edges ⟨idxSkip q.val i.val, by dsimp only [idxSkip]; split <;> omega⟩))
                  (Γ.comp ((h.faces q hqk).edges ⟨pos.val + 1, by omega⟩) ((h.faces q hqk).edges ⟨pos.val, by omega⟩)) := by
                refine heq_comp (congrArg (h.faces q hqk).verts (Fin.ext (by dsimp only [idxSkip, pos]; split <;> omega)))
                  (congrArg (h.faces q hqk).verts (Fin.ext (by dsimp only [idxSkip, pos]; split <;> omega)))
                  (congrArg (h.faces q hqk).verts (Fin.ext (by dsimp only [idxSkip, pos]; split <;> omega)))
                  (heq_of_fin_congr (f := (h.faces q hqk).edges) (by dsimp only [idxSkip, pos]; split <;> omega))
                  ((cast_hom_right_heq _ _).trans (heq_of_fin_congr (f := (h.faces q hqk).edges) (by dsimp only [idxSkip, pos]; split <;> omega)))
              exact (hL.trans hcomp_eq).trans (hf2.symm.trans (hec.trans hf1))
          · -- The only remaining case: m = 0, and k is the unique vertex outside {i, i+1, i+2}!
            -- Either k = 3 (with i = 0, j = 1) or k = 0 (with i = 1, j = 2).
            have hm0 : m = 0 := by
              by_cases hzm : m = 0
              · exact hzm
              · exfalso
              -- There are at least 5 vertices, so some q ∈ {0,1,2,3,4} avoids {k, i, i+1, i+2}
                have h0 : ∃ q : Fin (m + 4), q ≠ k ∧ q.val ≠ i.val ∧ q.val ≠ i.val + 1 ∧ q.val ≠ i.val + 2 := by
                  by_cases c0 : k.val ≠ 0 ∧ i.val ≠ 0 ∧ i.val + 1 ≠ 0 ∧ i.val + 2 ≠ 0
                  · exact ⟨⟨0, by omega⟩, fun e => c0.1 (congrArg Fin.val e).symm, c0.2.1.symm, c0.2.2.1.symm, c0.2.2.2.symm⟩
                  by_cases c1 : k.val ≠ 1 ∧ i.val ≠ 1 ∧ i.val + 1 ≠ 1 ∧ i.val + 2 ≠ 1
                  · exact ⟨⟨1, by omega⟩, fun e => c1.1 (congrArg Fin.val e).symm, c1.2.1.symm, c1.2.2.1.symm, c1.2.2.2.symm⟩
                  by_cases c2 : k.val ≠ 2 ∧ i.val ≠ 2 ∧ i.val + 1 ≠ 2 ∧ i.val + 2 ≠ 2
                  · exact ⟨⟨2, by omega⟩, fun e => c2.1 (congrArg Fin.val e).symm, c2.2.1.symm, c2.2.2.1.symm, c2.2.2.2.symm⟩
                  by_cases c3 : k.val ≠ 3 ∧ i.val ≠ 3 ∧ i.val + 1 ≠ 3 ∧ i.val + 2 ≠ 3
                  · exact ⟨⟨3, by omega⟩, fun e => c3.1 (congrArg Fin.val e).symm, c3.2.1.symm, c3.2.2.1.symm, c3.2.2.2.symm⟩
                  · exact ⟨⟨4, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp only at this; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
                exact hq_ex h0
            subst hm0
            -- Now dim = 3, vertices {0, 1, 2, 3}, i ∈ {0, 1}, j = i + 1
            have hi_cases : (i.val = 0 ∧ k.val = 3) ∨ (i.val = 1 ∧ k.val = 0) := by
              by_cases ci : i.val = 0
              · left; refine ⟨ci, ?_⟩
                by_cases hk3 : k.val = 3
                · exact hk3
                · exact False.elim (hq_ex ⟨⟨3, by omega⟩, fun e => hk3 (congrArg Fin.val e).symm, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
              · right; refine ⟨by omega, ?_⟩
                by_cases hk0 : k.val = 0
                · exact hk0
                · exact False.elim (hq_ex ⟨⟨0, by omega⟩, fun e => hk0 (congrArg Fin.val e).symm, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
            rcases hi_cases with ⟨hi0, hk3⟩ | ⟨hi1, hk0⟩
            · -- i = 0, j = 1, k = 3: cancel e_{23} on the left using d0, d1, d2!
              have hf0 : (⟨0, by omega⟩ : Fin 4) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              have hf2 : (⟨2, by omega⟩ : Fin 4) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hc12 := h.compat j ⟨2, by omega⟩ hj hf2 (by dsimp only; omega)
              have hc02 := h.compat ⟨0, by omega⟩ ⟨2, by omega⟩ hf0 hf2 (by dsimp only; omega)
              have he01 := hedges_eq ⟨2, by omega⟩ hf2 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have he12 := hedges_eq ⟨0, by omega⟩ hf0 ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have he23_0 := hedges_eq ⟨0, by omega⟩ hf0 ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have he23_1 := hedges_eq j hj ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have h_e13 : HEq ((h.faces ⟨2, by omega⟩ hf2).edges ⟨1, by omega⟩)
                  (Γ.comp (edges ⟨2, by omega⟩) (edges ⟨1, by omega⟩)) := by
                have h1 : HEq ((nerveFace ⟨0, by omega⟩ (h.faces ⟨2, by omega⟩ hf2)).edges ⟨0, by omega⟩)
                    ((nerveFace ⟨1, by omega⟩ (h.faces ⟨0, by omega⟩ hf0)).edges ⟨0, by omega⟩) := by
                  change HEq (((nerveSSet Γ).face ⟨0, by omega⟩ (h.faces ⟨2, by omega⟩ hf2)).edges ⟨0, by omega⟩)
                    (((nerveSSet Γ).face ⟨1, by omega⟩ (h.faces ⟨0, by omega⟩ hf0)).edges ⟨0, by omega⟩)
                  rw [hc02]; exact HEq.rfl
                have hL := nerveFace_edges_gt ⟨0, by omega⟩ (h.faces ⟨2, by omega⟩ hf2) ⟨0, by omega⟩ (by dsimp only; omega)
                have hR := nerveFace_edges_eq ⟨1, by omega⟩ (h.faces ⟨0, by omega⟩ hf0) ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have hC : HEq (Γ.comp ((h.faces ⟨0, by omega⟩ hf0).edges ⟨1, by omega⟩) ((h.faces ⟨0, by omega⟩ hf0).edges ⟨0, by omega⟩))
                    (Γ.comp (edges ⟨2, by omega⟩) (edges ⟨1, by omega⟩)) :=
                  heq_comp (hverts_eq ⟨0, by omega⟩ hf0 ⟨1, by omega⟩ (by dsimp only; omega)).symm
                    (hverts_eq ⟨0, by omega⟩ hf0 ⟨2, by omega⟩ (by dsimp only; omega)).symm
                    (hverts_eq ⟨0, by omega⟩ hf0 ⟨3, by omega⟩ (by dsimp only; omega)).symm
                    he23_0.symm he12.symm
                exact (hL.symm.trans (h1.trans hR)).trans hC
              have h_e03 : HEq (Γ.comp (edges ⟨2, by omega⟩) (Γ.comp (edges ⟨1, by omega⟩) (edges ⟨0, by omega⟩)))
                  (Γ.comp ((h.faces j hj).edges ⟨1, by omega⟩) ((h.faces j hj).edges ⟨0, by omega⟩)) := by
                have h1 : HEq ((nerveFace ⟨1, by omega⟩ (h.faces ⟨2, by omega⟩ hf2)).edges ⟨0, by omega⟩)
                    ((nerveFace ⟨1, by omega⟩ (h.faces j hj)).edges ⟨0, by omega⟩) := by
                  have hfc : nerveFace ⟨j.val, by omega⟩ (h.faces ⟨2, by omega⟩ hf2) =
                      nerveFace ⟨1, by omega⟩ (h.faces j hj) := hc12
                  have hfeq : (⟨j.val, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hfeq] at hfc
                  rw [hfc]
                have hL := nerveFace_edges_eq ⟨1, by omega⟩ (h.faces ⟨2, by omega⟩ hf2) ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have hR := nerveFace_edges_eq ⟨1, by omega⟩ (h.faces j hj) ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have hC : HEq (Γ.comp (edges ⟨2, by omega⟩) (Γ.comp (edges ⟨1, by omega⟩) (edges ⟨0, by omega⟩)))
                    (Γ.comp ((h.faces ⟨2, by omega⟩ hf2).edges ⟨1, by omega⟩) ((h.faces ⟨2, by omega⟩ hf2).edges ⟨0, by omega⟩)) :=
                  (heq_of_eq (Γ.comp_assoc _ _ _).symm).trans
                    (heq_comp (hverts_eq ⟨2, by omega⟩ hf2 ⟨0, by omega⟩ (by dsimp only; omega))
                      (hverts_eq ⟨2, by omega⟩ hf2 ⟨1, by omega⟩ (by dsimp only; omega))
                      (hverts_eq ⟨2, by omega⟩ hf2 ⟨3, by omega⟩ (by dsimp only; omega))
                      h_e13.symm he01)
                exact hC.trans (hL.symm.trans (h1.trans hR))
              have hcancel : HEq (Γ.comp (edges ⟨1, by omega⟩) (edges ⟨0, by omega⟩))
                  ((h.faces j hj).edges ⟨0, by omega⟩) := by
                have hv0 : verts ⟨0, by omega⟩ = (h.faces j hj).verts ⟨0, by omega⟩ := by
                  rw [hverts_eq j hj ⟨0, by omega⟩ (by dsimp only; omega)]; congr 1; apply Fin.ext; dsimp only [idxSkip]; simp [hj1]
                have hv2 : verts ⟨2, by omega⟩ = (h.faces j hj).verts ⟨1, by omega⟩ := by
                  rw [hverts_eq j hj ⟨2, by omega⟩ (by dsimp only; omega)]; congr 1; apply Fin.ext; dsimp only [idxSkip]; simp [hj1]
                have hv3 : verts ⟨3, by omega⟩ = (h.faces j hj).verts ⟨2, by omega⟩ := by
                  rw [hverts_eq j hj ⟨3, by omega⟩ (by dsimp only; omega)]; congr 1; apply Fin.ext; dsimp only [idxSkip]; simp [hj1]
                have he23' : HEq (edges ⟨2, by omega⟩) ((h.faces j hj).edges ⟨1, by omega⟩) :=
                  he23_1.trans (heq_of_fin_congr (by dsimp only [idxSkip]; simp [hj1]))
                let a : Γ.Hom (verts ⟨0, by omega⟩) (verts ⟨2, by omega⟩) :=
                  Γ.comp (edges ⟨1, by omega⟩) (edges ⟨0, by omega⟩)
                let b : Γ.Hom (verts ⟨0, by omega⟩) (verts ⟨2, by omega⟩) :=
                  hv2.symm ▸ hv0.symm ▸ (h.faces j hj).edges ⟨0, by omega⟩
                have hb_heq : HEq b ((h.faces j hj).edges ⟨0, by omega⟩) :=
                  cast_hom_heq hv0.symm hv2.symm _
                have hab_comp : Γ.comp (edges ⟨2, by omega⟩) a = Γ.comp (edges ⟨2, by omega⟩) b := by
                  apply eq_of_heq
                  exact h_e03.trans (heq_comp hv0 hv2 hv3 he23' hb_heq).symm
                have hab : a = b := by
                  let e2 := edges ⟨2, by omega⟩
                  have h1 : a = Γ.comp (Γ.inv e2) (Γ.comp e2 a) := by rw [← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp]
                  have h2 : Γ.comp (Γ.inv e2) (Γ.comp e2 b) = b := by rw [← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp]
                  exact h1.trans ((congrArg (Γ.comp (Γ.inv e2)) hab_comp).trans h2)
                exact (heq_of_eq hab).trans hb_heq
              have hcomp_i : HEq (Γ.comp (edges ⟨i.val + 1, by omega⟩) (edges ⟨i.val, by omega⟩))
                  (Γ.comp (edges ⟨1, by omega⟩) (edges ⟨0, by omega⟩)) :=
                heq_comp (congrArg verts (Fin.ext (by dsimp only; omega)))
                  (congrArg verts (Fin.ext (by dsimp only; omega)))
                  (congrArg verts (Fin.ext (by dsimp only; omega)))
                  (heq_of_fin_congr (f := edges) (by dsimp only; omega))
                  (heq_of_fin_congr (f := edges) (by dsimp only; omega))
              exact ((ha.trans hcomp_i).trans hcancel).trans (heq_of_fin_congr (f := (h.faces j hj).edges) (by dsimp only; omega))
            · -- i = 1, j = 2, k = 0: cancel e_{01} on the right using d1, d2, d3!
              have hf1 : (⟨1, by omega⟩ : Fin 4) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              have hf3 : (⟨3, by omega⟩ : Fin 4) ≠ k := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              have hj2 : j = ⟨2, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hc12 := h.compat ⟨1, by omega⟩ j hf1 hj (by dsimp only; omega)
              have hc13 := h.compat ⟨1, by omega⟩ ⟨3, by omega⟩ hf1 hf3 (by dsimp only; omega)
              have he01_2 := hedges_eq j hj ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have he01_3 := hedges_eq ⟨3, by omega⟩ hf3 ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have he12 := hedges_eq ⟨3, by omega⟩ hf3 ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have he23 := hedges_eq ⟨1, by omega⟩ hf1 ⟨2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
              have h_e02 : HEq ((h.faces ⟨1, by omega⟩ hf1).edges ⟨0, by omega⟩)
                  (Γ.comp (edges ⟨1, by omega⟩) (edges ⟨0, by omega⟩)) := by
                have h1 : HEq ((nerveFace ⟨1, by omega⟩ (h.faces ⟨3, by omega⟩ hf3)).edges ⟨0, by omega⟩)
                    ((nerveFace ⟨2, by omega⟩ (h.faces ⟨1, by omega⟩ hf1)).edges ⟨0, by omega⟩) := by
                  change HEq (((nerveSSet Γ).face ⟨1, by omega⟩ (h.faces ⟨3, by omega⟩ hf3)).edges ⟨0, by omega⟩)
                    (((nerveSSet Γ).face ⟨2, by omega⟩ (h.faces ⟨1, by omega⟩ hf1)).edges ⟨0, by omega⟩)
                  rw [hc13]; exact HEq.rfl
                have hL := nerveFace_edges_eq ⟨1, by omega⟩ (h.faces ⟨3, by omega⟩ hf3) ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have hR := nerveFace_edges_lt ⟨2, by omega⟩ (h.faces ⟨1, by omega⟩ hf1) ⟨0, by omega⟩ (by dsimp only; omega)
                have hC : HEq (Γ.comp ((h.faces ⟨3, by omega⟩ hf3).edges ⟨1, by omega⟩) ((h.faces ⟨3, by omega⟩ hf3).edges ⟨0, by omega⟩))
                    (Γ.comp (edges ⟨1, by omega⟩) (edges ⟨0, by omega⟩)) :=
                  heq_comp (hverts_eq ⟨3, by omega⟩ hf3 ⟨0, by omega⟩ (by dsimp only; omega)).symm
                    (hverts_eq ⟨3, by omega⟩ hf3 ⟨1, by omega⟩ (by dsimp only; omega)).symm
                    (hverts_eq ⟨3, by omega⟩ hf3 ⟨2, by omega⟩ (by dsimp only; omega)).symm
                    he12.symm he01_3.symm
                exact (hR.symm.trans (h1.symm.trans hL)).trans hC
              have h_e03 : HEq (Γ.comp (Γ.comp (edges ⟨2, by omega⟩) (edges ⟨1, by omega⟩)) (edges ⟨0, by omega⟩))
                  (Γ.comp ((h.faces j hj).edges ⟨1, by omega⟩) ((h.faces j hj).edges ⟨0, by omega⟩)) := by
                have h1 : HEq ((nerveFace ⟨1, by omega⟩ (h.faces j hj)).edges ⟨0, by omega⟩)
                    ((nerveFace ⟨1, by omega⟩ (h.faces ⟨1, by omega⟩ hf1)).edges ⟨0, by omega⟩) := by
                  have hfc : nerveFace ⟨1, by omega⟩ (h.faces j hj) =
                      nerveFace ⟨j.val - 1, by omega⟩ (h.faces ⟨1, by omega⟩ hf1) := hc12
                  have hfeq : (⟨j.val - 1, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hfeq] at hfc
                  rw [hfc]
                have hL := nerveFace_edges_eq ⟨1, by omega⟩ (h.faces j hj) ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have hR := nerveFace_edges_eq ⟨1, by omega⟩ (h.faces ⟨1, by omega⟩ hf1) ⟨0, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                have hC : HEq (Γ.comp (Γ.comp (edges ⟨2, by omega⟩) (edges ⟨1, by omega⟩)) (edges ⟨0, by omega⟩))
                    (Γ.comp ((h.faces ⟨1, by omega⟩ hf1).edges ⟨1, by omega⟩) ((h.faces ⟨1, by omega⟩ hf1).edges ⟨0, by omega⟩)) :=
                  (heq_of_eq (Γ.comp_assoc _ _ _)).trans
                    (heq_comp (hverts_eq ⟨1, by omega⟩ hf1 ⟨0, by omega⟩ (by dsimp only; omega))
                      (hverts_eq ⟨1, by omega⟩ hf1 ⟨2, by omega⟩ (by dsimp only; omega))
                      (hverts_eq ⟨1, by omega⟩ hf1 ⟨3, by omega⟩ (by dsimp only; omega))
                      he23 h_e02.symm)
                exact hC.trans (hR.symm.trans (h1.symm.trans hL))
              have hcancel : HEq (Γ.comp (edges ⟨2, by omega⟩) (edges ⟨1, by omega⟩))
                  ((h.faces j hj).edges ⟨1, by omega⟩) := by
                have hv0 : verts ⟨0, by omega⟩ = (h.faces j hj).verts ⟨0, by omega⟩ := by
                  rw [hverts_eq j hj ⟨0, by omega⟩ (by dsimp only; omega)]; congr 1; apply Fin.ext; dsimp only [idxSkip]; simp [hj2]
                have hv1 : verts ⟨1, by omega⟩ = (h.faces j hj).verts ⟨1, by omega⟩ := by
                  rw [hverts_eq j hj ⟨1, by omega⟩ (by dsimp only; omega)]; congr 1; apply Fin.ext; dsimp only [idxSkip]; simp [hj2]
                have hv3 : verts ⟨3, by omega⟩ = (h.faces j hj).verts ⟨2, by omega⟩ := by
                  rw [hverts_eq j hj ⟨3, by omega⟩ (by dsimp only; omega)]; congr 1; apply Fin.ext; dsimp only [idxSkip]; simp [hj2]
                have he01' : HEq (edges ⟨0, by omega⟩) ((h.faces j hj).edges ⟨0, by omega⟩) :=
                  he01_2.trans (heq_of_fin_congr (by dsimp only [idxSkip]; simp [hj2]))
                let a : Γ.Hom (verts ⟨1, by omega⟩) (verts ⟨3, by omega⟩) :=
                  Γ.comp (edges ⟨2, by omega⟩) (edges ⟨1, by omega⟩)
                let b : Γ.Hom (verts ⟨1, by omega⟩) (verts ⟨3, by omega⟩) :=
                  hv3.symm ▸ hv1.symm ▸ (h.faces j hj).edges ⟨1, by omega⟩
                have hb_heq : HEq b ((h.faces j hj).edges ⟨1, by omega⟩) :=
                  cast_hom_heq hv1.symm hv3.symm _
                have hab_comp : Γ.comp a (edges ⟨0, by omega⟩) = Γ.comp b (edges ⟨0, by omega⟩) := by
                  apply eq_of_heq
                  exact h_e03.trans (heq_comp hv0 hv1 hv3 hb_heq he01').symm
                have hab : a = b := by
                  let e0 := edges ⟨0, by omega⟩
                  have h1 : a = Γ.comp (Γ.comp a e0) (Γ.inv e0) := by rw [Γ.comp_assoc, Γ.comp_inv, Γ.comp_id]
                  have h2 : Γ.comp (Γ.comp b e0) (Γ.inv e0) = b := by rw [Γ.comp_assoc, Γ.comp_inv, Γ.comp_id]
                  exact h1.trans ((congrArg (fun z => Γ.comp z (Γ.inv e0)) hab_comp).trans h2)
                exact (heq_of_eq hab).trans hb_heq
              have hcomp_i : HEq (Γ.comp (edges ⟨i.val + 1, by omega⟩) (edges ⟨i.val, by omega⟩))
                  (Γ.comp (edges ⟨2, by omega⟩) (edges ⟨1, by omega⟩)) :=
                heq_comp (congrArg verts (Fin.ext (by dsimp only; omega)))
                  (congrArg verts (Fin.ext (by dsimp only; omega)))
                  (congrArg verts (Fin.ext (by dsimp only; omega)))
                  (heq_of_fin_congr (f := edges) (by dsimp only; omega))
                  (heq_of_fin_congr (f := edges) (by dsimp only; omega))
              exact ((ha.trans hcomp_i).trans hcancel).trans (heq_of_fin_congr (f := (h.faces j hj).edges) (by dsimp only; omega))
        · have ha := nerveFace_edges_gt j ⟨verts, edges⟩ i hm2
          have hb := hedges_eq j hj ⟨i.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          exact (ha.trans hb).trans (heq_of_fin_congr (by dsimp only [idxSkip]; simp only [show ¬(i.val + 1 < j.val) by omega, ↓reduceIte]; omega))

/-! ## Section 2: Action Groupoid `n`-Simplices and Internal Product Bijection -/

private def actionVerts {C : Site} (G : GroupPresheaf C) (F : Presheaf C)
    (A : PresheafAction G F) (N : C.Obj) {n : Nat}
    (x₀ : F.sec N) (gs : Fin n → G.sec N) : ∀ (m : Nat), m ≤ n → F.sec N
  | 0, _ => x₀
  | m + 1, hm => A.act (gs ⟨m, by omega⟩) (actionVerts G F A N x₀ gs m (by omega))

private def actionNerveBijection {C : Site} (G : GroupPresheaf C) (F : Presheaf C)
    (A : PresheafAction G F) (N : C.Obj) (n : Nat) :
    Bijection (NerveSimplex (actionGroupoid G F A N) n) (F.sec N × (Fin n → G.sec N)) where
  toFun σ := (σ.verts ⟨0, by omega⟩, fun i => (σ.edges i).1)
  invFun p :=
    { verts := fun j => actionVerts G F A N p.1 p.2 j.val (by omega)
      edges := fun i => ⟨p.2 i, rfl⟩ }
  left_inv σ := by
    apply nerveSimplex_ext_eq
    · funext j
      suffices h : ∀ (m : Nat) (hm : m ≤ n),
          actionVerts G F A N (σ.verts ⟨0, by omega⟩) (fun i => (σ.edges i).1) m hm =
          σ.verts ⟨m, by omega⟩ from h j.val (by omega)
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        dsimp only [actionVerts]
        rw [ih (by omega)]
        exact (σ.edges ⟨m, by omega⟩).2
    · intro i
      have hv0 : actionVerts G F A N (σ.verts ⟨0, by omega⟩) (fun j => (σ.edges j).1) i.val (by omega) =
          σ.verts ⟨i.val, by omega⟩ := by
        suffices h : ∀ (m : Nat) (hm : m ≤ n),
            actionVerts G F A N (σ.verts ⟨0, by omega⟩) (fun j => (σ.edges j).1) m hm =
            σ.verts ⟨m, by omega⟩ from h i.val (by omega)
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih => intro hm; dsimp only [actionVerts]; rw [ih (by omega)]; exact (σ.edges ⟨m, by omega⟩).2
      have hv1 : actionVerts G F A N (σ.verts ⟨0, by omega⟩) (fun j => (σ.edges j).1) (i.val + 1) (by omega) =
          σ.verts ⟨i.val + 1, by omega⟩ := by
        dsimp only [actionVerts]; rw [hv0]; exact (σ.edges i).2
      have heq_sub : ∀ {a b a' b' : F.sec N} (ha : a = a') (hb : b = b')
          (u : { g : G.sec N // A.act g a = b }) (v : { g : G.sec N // A.act g a' = b' }),
          u.1 = v.1 → HEq u v := by
        intro a b a' b' ha hb u v h1
        subst ha; subst hb; exact heq_of_eq (Subtype.ext h1)
      exact heq_sub hv0 hv1 _ _ rfl
  right_inv p := by
    cases p with | mk x₀ gs => rfl

private def iterProdBijection (C : Site) (M G : C.Obj) (N : C.Obj) :
    ∀ n : Nat, Bijection (C.Hom N M × (Fin n → C.Hom N G)) (C.Hom N (C.iterProd M G n))
  | 0 =>
    { toFun := fun p => p.1
      invFun := fun f => (f, fun i => Fin.elim0 i)
      left_inv := fun ⟨f, gs⟩ => by
        congr; funext i; exact Fin.elim0 i
      right_inv := fun _ => rfl }
  | n + 1 =>
    let ih := iterProdBijection C M G N n
    { toFun := fun p =>
        C.prodPair (ih.toFun (p.1, fun i => p.2 ⟨i.val, by omega⟩)) (p.2 ⟨n, by omega⟩)
      invFun := fun f =>
        let p := ih.invFun (C.comp (C.pbFst (C.toTerm (C.iterProd M G n)) (C.toTerm G)) f)
        let last := C.comp (C.pbSnd (C.toTerm (C.iterProd M G n)) (C.toTerm G)) f
        (p.1, fun i => if h : i.val < n then p.2 ⟨i.val, h⟩ else last)
      left_inv := fun ⟨x, gs⟩ => by
        dsimp only [CatWithPB.prodObj, CatWithPB.prodPair]
        rw [C.pbLift_fst, C.pbLift_snd, ih.left_inv]
        congr
        funext i
        by_cases h : i.val < n
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun f => by
        dsimp only [CatWithPB.iterProd, CatWithPB.prodObj, CatWithPB.prodPair]
        apply C.pbLift_uniq
        · rw [C.pbLift_fst]
          have hfn : (fun i : Fin n => if h : i.val < n then
              (ih.invFun (C.comp (C.pbFst (C.toTerm (C.iterProd M G n)) (C.toTerm G)) f)).2 ⟨i.val, h⟩
              else C.comp (C.pbSnd (C.toTerm (C.iterProd M G n)) (C.toTerm G)) f) =
              (ih.invFun (C.comp (C.pbFst (C.toTerm (C.iterProd M G n)) (C.toTerm G)) f)).2 := by
            funext i; simp only [i.isLt, ↓reduceDIte]
          rw [hfn, ih.right_inv]
        · rw [C.pbLift_snd]
          simp only [show ¬(n < n) by omega, ↓reduceDIte] }

private def bijComp {A : Type u} {B : Type v} {C : Type w}
    (f : Bijection A B) (g : Bijection B C) : Bijection A C where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by rw [g.left_inv, f.left_inv]
  right_inv c := by rw [f.right_inv, g.right_inv]

/-! ## Section 3: Non-Stack Counterexample (Finite `S¹`-Cover Subcanonical Site) -/

private inductive S1Obj : Type
  | empty | wp | wm | w | u0 | u1 | top
  deriving DecidableEq

/-- Membership of 4 points `{0, 1, 2, 3}`:
`wp = {0}`, `wm = {1}`, `w = {0,1}`, `u0 = {0,1,2}`, `u1 = {0,1,3}`, `top = {0,1,2,3}`. -/
private def s1Mem (X : S1Obj) (p : Fin 4) : Bool :=
  match X, p.val with
  | .empty, _ => false
  | .wp, 0 => true
  | .wp, _ => false
  | .wm, 1 => true
  | .wm, _ => false
  | .w, 0 | .w, 1 => true
  | .w, _ => false
  | .u0, 0 | .u0, 1 | .u0, 2 => true
  | .u0, _ => false
  | .u1, 0 | .u1, 1 | .u1, 3 => true
  | .u1, _ => false
  | .top, _ => true

private def s1Le (X Y : S1Obj) : Prop :=
  ∀ p : Fin 4, s1Mem X p = true → s1Mem Y p = true

private def s1Meet (X Y : S1Obj) : S1Obj :=
  match X, Y with
  | .empty, _ | _, .empty => .empty
  | .top, Z | Z, .top => Z
  | .wp, .wm | .wm, .wp => .empty
  | .wp, _ | _, .wp => .wp
  | .wm, _ | _, .wm => .wm
  | .w, _ | _, .w => .w
  | .u0, .u0 => .u0
  | .u1, .u1 => .u1
  | .u0, .u1 | .u1, .u0 => .w

private theorem s1Mem_meet (X Y : S1Obj) (p : Fin 4) :
    s1Mem (s1Meet X Y) p = (s1Mem X p && s1Mem Y p) := by
  cases X <;> cases Y <;> match p with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private abbrev s1Site : Site where
  Obj := S1Obj
  Hom X Y := PLift (s1Le X Y)
  id X := ⟨fun _ h => h⟩
  comp h g := ⟨fun p hp => h.down p (g.down p hp)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  pbObj {X Y _} _ _ := s1Meet X Y
  pbFst {X Y _} _ _ := ⟨fun p hp => by
    rw [s1Mem_meet] at hp; exact (Bool.and_eq_true _ _).mp hp |>.1⟩
  pbSnd {X Y _} _ _ := ⟨fun p hp => by
    rw [s1Mem_meet] at hp; exact (Bool.and_eq_true _ _).mp hp |>.2⟩
  pb_comm _ _ := rfl
  pbLift a b _ := ⟨fun p hp => by
    rw [s1Mem_meet]; exact (Bool.and_eq_true _ _).mpr ⟨a.down p hp, b.down p hp⟩⟩
  pbLift_fst _ _ _ := rfl
  pbLift_snd _ _ _ := rfl
  pbLift_uniq _ _ _ _ := by cases ‹PLift _›; rfl
  term := .top
  toTerm _ := ⟨fun _ _ => rfl⟩
  toTerm_uniq a b := by cases a; cases b; rfl
  IsCover {N} 𝒰 := ∀ p : Fin 4, s1Mem N p = true → ∃ i : 𝒰.Idx, s1Mem (𝒰.dom i) p = true
  isCover_id _ _ hp := ⟨(), hp⟩
  isCover_pullback f 𝒰 h𝒰 p hp := by
    rcases h𝒰 p (f.down p hp) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    dsimp only [pullbackCoverFamily]
    rw [s1Mem_meet]
    exact (Bool.and_eq_true _ _).mpr ⟨hp, hi⟩
  isCover_comp 𝒰 𝒱 h𝒰 h𝒱 p hp := by
    rcases h𝒰 p hp with ⟨i, hi⟩
    rcases h𝒱 i p hi with ⟨j, hj⟩
    exact ⟨⟨i, j⟩, hj⟩

private theorem s1Site_subcanonical : IsSubcanonical s1Site := by
  intro M N 𝒰 h𝒰 s _
  refine ⟨⟨fun p hp => ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
  rcases h𝒰 p hp with ⟨i, hi⟩
  exact (s i).down p hi

private def z2AbstractGroup : AbstractGroup where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl

/-- Locally constant `ℤ/2`-valued sheaf on `s1Site`: `Unit` on `empty`, `Bool × Bool` on `w`,
and `Bool` on every connected open (`wp, wm, u0, u1, top`). -/
private def z2Sec : S1Obj → Type
  | .empty => Unit
  | .w => Bool × Bool
  | _ => Bool

private def z2Res {U V : S1Obj} (f : s1Site.Hom V U) : z2Sec U → z2Sec V :=
  match U, V with
  | _, .empty => fun _ => ()
  | .empty, .wp => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl)
  | .empty, .wm => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨1, by decide⟩ rfl)
  | .empty, .w => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl)
  | .empty, .u0 => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl)
  | .empty, .u1 => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl)
  | .empty, .top => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl)
  | .w, .wp => fun p => p.1
  | .w, .wm => fun p => p.2
  | .w, .w => id
  | .w, .u0 => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨2, by decide⟩ rfl)
  | .w, .u1 => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨3, by decide⟩ rfl)
  | .w, .top => fun _ => by exfalso; exact Bool.false_ne_true (f.down ⟨2, by decide⟩ rfl)
  | .wp, .w | .wm, .w | .u0, .w | .u1, .w | .top, .w => fun b => (b, b)
  | .wp, .wp | .wp, .wm | .wp, .u0 | .wp, .u1 | .wp, .top
  | .wm, .wp | .wm, .wm | .wm, .u0 | .wm, .u1 | .wm, .top
  | .u0, .wp | .u0, .wm | .u0, .u0 | .u0, .u1 | .u0, .top
  | .u1, .wp | .u1, .wm | .u1, .u0 | .u1, .u1 | .u1, .top
  | .top, .wp | .top, .wm | .top, .u0 | .top, .u1 | .top, .top => id

private def z2One : ∀ U, z2Sec U
  | .empty => ()
  | .w => (false, false)
  | .wp | .wm | .u0 | .u1 | .top => false

private def z2Mul : ∀ {U}, z2Sec U → z2Sec U → z2Sec U
  | .empty, _, _ => ()
  | .w, a, b => (xor a.1 b.1, xor a.2 b.2)
  | .wp, a, b | .wm, a, b | .u0, a, b | .u1, a, b | .top, a, b => xor a b

private def z2Sheaf : GroupSheaf s1Site where
  sec := z2Sec
  res := z2Res
  res_id {U} x := by cases U <;> rfl
  res_comp {U V W} f g x := by
    cases U <;> cases V <;> cases W
    all_goals first
      | rfl
      | (exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨1, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨2, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨3, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (g.down ⟨0, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (g.down ⟨2, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (g.down ⟨3, by decide⟩ rfl))
  one := z2One
  mul := z2Mul
  inv := id
  mul_assoc {U} a b c := by
    cases U
    · rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
    · cases a <;> cases b <;> cases c <;> rfl
  one_mul {U} a := by
    cases U
    · rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
  mul_one {U} a := by
    cases U
    · rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
  inv_mul {U} a := by
    cases U
    · rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
  mul_inv {U} a := by
    cases U
    · rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a with | mk a1 a2 => cases a1 <;> cases a2 <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
    · cases a <;> rfl
  res_one {U V} f := by
    cases U <;> cases V
    all_goals first
      | rfl
      | (exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨1, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨2, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨3, by decide⟩ rfl))
  res_mul {U V} f a b := by
    cases U <;> cases V
    all_goals first
      | rfl
      | (exfalso; exact Bool.false_ne_true (f.down ⟨0, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨1, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨2, by decide⟩ rfl))
      | (exfalso; exact Bool.false_ne_true (f.down ⟨3, by decide⟩ rfl))
  res_inv {U V} f a := rfl
  isSheaf {N} 𝒰 h𝒰 s hmatch := by
    let at0 : ∀ (U : S1Obj), s1Mem U ⟨0, by decide⟩ = true → z2Sec U → Bool := fun U hU x =>
      match U, x with
      | .empty, _ => False.elim (Bool.false_ne_true hU)
      | .wm, _ => False.elim (Bool.false_ne_true hU)
      | .w, p => p.1
      | .wp, b | .u0, b | .u1, b | .top, b => b
    let at1 : ∀ (U : S1Obj), s1Mem U ⟨1, by decide⟩ = true → z2Sec U → Bool := fun U hU x =>
      match U, x with
      | .empty, _ => False.elim (Bool.false_ne_true hU)
      | .wp, _ => False.elim (Bool.false_ne_true hU)
      | .w, p => p.2
      | .wm, b | .u0, b | .u1, b | .top, b => b
    have at0_res : ∀ {U V : S1Obj} (f : s1Site.Hom V U) (hV : s1Mem V ⟨0, by decide⟩ = true) (x : z2Sec U),
        at0 V hV (z2Res f x) = at0 U (f.down ⟨0, by decide⟩ hV) x := by
      intro U V f hV x
      cases U <;> cases V
      all_goals first
        | rfl
        | exact False.elim (Bool.false_ne_true hV)
        | exact False.elim (Bool.false_ne_true (f.down ⟨0, by decide⟩ hV))
        | exact False.elim (Bool.false_ne_true (f.down ⟨2, by decide⟩ rfl))
        | exact False.elim (Bool.false_ne_true (f.down ⟨3, by decide⟩ rfl))
    have at1_res : ∀ {U V : S1Obj} (f : s1Site.Hom V U) (hV : s1Mem V ⟨1, by decide⟩ = true) (x : z2Sec U),
        at1 V hV (z2Res f x) = at1 U (f.down ⟨1, by decide⟩ hV) x := by
      intro U V f hV x
      cases U <;> cases V
      all_goals first
        | rfl
        | exact False.elim (Bool.false_ne_true hV)
        | exact False.elim (Bool.false_ne_true (f.down ⟨1, by decide⟩ hV))
        | exact False.elim (Bool.false_ne_true (f.down ⟨2, by decide⟩ rfl))
        | exact False.elim (Bool.false_ne_true (f.down ⟨3, by decide⟩ rfl))
    have ext_sec : ∀ {U : S1Obj} (x y : z2Sec U),
        (∀ h0, at0 U h0 x = at0 U h0 y) → (∀ h1, at1 U h1 x = at1 U h1 y) → x = y := by
      intro U x y h0 h1
      cases U
      · cases x; cases y; rfl
      · exact h0 rfl
      · exact h1 rfl
      · exact Prod.ext (h0 rfl) (h1 rfl)
      · exact h0 rfl
      · exact h0 rfl
      · exact h0 rfl
    have eq0 : ∀ (i j : 𝒰.Idx) (hi : s1Mem (𝒰.dom i) ⟨0, by decide⟩ = true)
        (hj : s1Mem (𝒰.dom j) ⟨0, by decide⟩ = true),
        at0 (𝒰.dom i) hi (s i) = at0 (𝒰.dom j) hj (s j) := by
      intro i j hi hj
      have hmeet : s1Mem (s1Meet (𝒰.dom i) (𝒰.dom j)) ⟨0, by decide⟩ = true := by
        rw [s1Mem_meet]; exact (Bool.and_eq_true _ _).mpr ⟨hi, hj⟩
      have hm := congrArg (at0 _ hmeet) (hmatch i j)
      rw [at0_res, at0_res] at hm
      exact hm
    have eq1 : ∀ (i j : 𝒰.Idx) (hi : s1Mem (𝒰.dom i) ⟨1, by decide⟩ = true)
        (hj : s1Mem (𝒰.dom j) ⟨1, by decide⟩ = true),
        at1 (𝒰.dom i) hi (s i) = at1 (𝒰.dom j) hj (s j) := by
      intro i j hi hj
      have hmeet : s1Mem (s1Meet (𝒰.dom i) (𝒰.dom j)) ⟨1, by decide⟩ = true := by
        rw [s1Mem_meet]; exact (Bool.and_eq_true _ _).mpr ⟨hi, hj⟩
      have hm := congrArg (at1 _ hmeet) (hmatch i j)
      rw [at1_res, at1_res] at hm
      exact hm
    have h01_of_2 : ∀ (U : S1Obj) (h2 : s1Mem U ⟨2, by decide⟩ = true)
        (h0 : s1Mem U ⟨0, by decide⟩ = true) (h1 : s1Mem U ⟨1, by decide⟩ = true) (x : z2Sec U),
        at0 U h0 x = at1 U h1 x := by
      intro U h2 h0 h1 x; cases U <;> first | rfl | exact False.elim (Bool.false_ne_true h2)
    have h01_of_3 : ∀ (U : S1Obj) (h3 : s1Mem U ⟨3, by decide⟩ = true)
        (h0 : s1Mem U ⟨0, by decide⟩ = true) (h1 : s1Mem U ⟨1, by decide⟩ = true) (x : z2Sec U),
        at0 U h0 x = at1 U h1 x := by
      intro U h3 h0 h1 x; cases U <;> first | rfl | exact False.elim (Bool.false_ne_true h3)
    have mk_glue : ∀ (x : z2Sec N),
        (∀ hN0 : s1Mem N ⟨0, by decide⟩ = true, ∀ i (hi : s1Mem (𝒰.dom i) ⟨0, by decide⟩ = true),
          at0 N hN0 x = at0 (𝒰.dom i) hi (s i)) →
        (∀ hN1 : s1Mem N ⟨1, by decide⟩ = true, ∀ i (hi : s1Mem (𝒰.dom i) ⟨1, by decide⟩ = true),
          at1 N hN1 x = at1 (𝒰.dom i) hi (s i)) →
        (∀ i, z2Res (𝒰.mor i) x = s i) ∧ (∀ y, (∀ i, z2Res (𝒰.mor i) y = s i) → y = x) := by
      intro x hx0 hx1
      refine ⟨fun i => ext_sec _ _
        (fun h0 => by rw [at0_res]; exact hx0 _ i h0)
        (fun h1 => by rw [at1_res]; exact hx1 _ i h1),
        fun y hy => ext_sec y x
          (fun h0 => by
            rcases h𝒰 ⟨0, by decide⟩ h0 with ⟨i, hi⟩
            rw [← at0_res (𝒰.mor i) hi y, hy i, hx0 h0 i hi])
          (fun h1 => by
            rcases h𝒰 ⟨1, by decide⟩ h1 with ⟨i, hi⟩
            rw [← at1_res (𝒰.mor i) hi y, hy i, hx1 h1 i hi])⟩
    cases N
    · exact ⟨(), (mk_glue () (fun h => False.elim (Bool.false_ne_true h)) (fun h => False.elim (Bool.false_ne_true h)))⟩
    · rcases h𝒰 ⟨0, by decide⟩ rfl with ⟨i0, hi0⟩
      exact ⟨at0 _ hi0 (s i0), mk_glue _ (fun _ i hi => eq0 i0 i hi0 hi) (fun h => False.elim (Bool.false_ne_true h))⟩
    · rcases h𝒰 ⟨1, by decide⟩ rfl with ⟨i1, hi1⟩
      exact ⟨at1 _ hi1 (s i1), mk_glue _ (fun h => False.elim (Bool.false_ne_true h)) (fun _ i hi => eq1 i1 i hi1 hi)⟩
    · rcases h𝒰 ⟨0, by decide⟩ rfl with ⟨i0, hi0⟩
      rcases h𝒰 ⟨1, by decide⟩ rfl with ⟨i1, hi1⟩
      exact ⟨(at0 _ hi0 (s i0), at1 _ hi1 (s i1)),
        mk_glue _ (fun _ i hi => eq0 i0 i hi0 hi) (fun _ i hi => eq1 i1 i hi1 hi)⟩
    · rcases h𝒰 ⟨2, by decide⟩ rfl with ⟨i2, hi2⟩
      have h0i2 : s1Mem (𝒰.dom i2) ⟨0, by decide⟩ = true := by
        cases hd : 𝒰.dom i2 <;> rw [hd] at hi2 <;> first | rfl | exact False.elim (Bool.false_ne_true hi2)
      have h1i2 : s1Mem (𝒰.dom i2) ⟨1, by decide⟩ = true := by
        cases hd : 𝒰.dom i2 <;> rw [hd] at hi2 <;> first | rfl | exact False.elim (Bool.false_ne_true hi2)
      have h01 : at0 (𝒰.dom i2) h0i2 (s i2) = at1 (𝒰.dom i2) h1i2 (s i2) :=
        h01_of_2 (𝒰.dom i2) hi2 h0i2 h1i2 (s i2)
      exact ⟨at0 _ h0i2 (s i2), mk_glue _ (fun _ i hi => eq0 i2 i h0i2 hi) (fun _ i hi => h01.trans (eq1 i2 i h1i2 hi))⟩
    · rcases h𝒰 ⟨3, by decide⟩ rfl with ⟨i3, hi3⟩
      have h0i3 : s1Mem (𝒰.dom i3) ⟨0, by decide⟩ = true := by
        cases hd : 𝒰.dom i3 <;> rw [hd] at hi3 <;> first | rfl | exact False.elim (Bool.false_ne_true hi3)
      have h1i3 : s1Mem (𝒰.dom i3) ⟨1, by decide⟩ = true := by
        cases hd : 𝒰.dom i3 <;> rw [hd] at hi3 <;> first | rfl | exact False.elim (Bool.false_ne_true hi3)
      have h01 : at0 (𝒰.dom i3) h0i3 (s i3) = at1 (𝒰.dom i3) h1i3 (s i3) :=
        h01_of_3 (𝒰.dom i3) hi3 h0i3 h1i3 (s i3)
      exact ⟨at0 _ h0i3 (s i3), mk_glue _ (fun _ i hi => eq0 i3 i h0i3 hi) (fun _ i hi => h01.trans (eq1 i3 i h1i3 hi))⟩
    · rcases h𝒰 ⟨2, by decide⟩ rfl with ⟨i2, hi2⟩
      have h0i2 : s1Mem (𝒰.dom i2) ⟨0, by decide⟩ = true := by
        cases hd : 𝒰.dom i2 <;> rw [hd] at hi2 <;> first | rfl | exact False.elim (Bool.false_ne_true hi2)
      have h1i2 : s1Mem (𝒰.dom i2) ⟨1, by decide⟩ = true := by
        cases hd : 𝒰.dom i2 <;> rw [hd] at hi2 <;> first | rfl | exact False.elim (Bool.false_ne_true hi2)
      have h01 : at0 (𝒰.dom i2) h0i2 (s i2) = at1 (𝒰.dom i2) h1i2 (s i2) :=
        h01_of_2 (𝒰.dom i2) hi2 h0i2 h1i2 (s i2)
      exact ⟨at0 _ h0i2 (s i2), mk_glue _ (fun _ i hi => eq0 i2 i h0i2 hi) (fun _ i hi => h01.trans (eq1 i2 i h1i2 hi))⟩

private theorem constAction_not_stack :
    ¬ IsStack (actionPshGrpd (constGroupPresheaf s1Site z2AbstractGroup)
        (termSheaf s1Site).toPresheaf (termAction (constGroupPresheaf s1Site z2AbstractGroup))) := by
  intro hStack
  let 𝒰 : CoverFamily s1Site.toCatWithPB S1Obj.empty :=
    { Idx := Empty
      dom := Empty.elim
      mor := fun i => Empty.elim i }
  have h𝒰 : s1Site.IsCover 𝒰 := fun p hp => False.elim (Bool.false_ne_true hp)
  have hff := (hStack 𝒰 h𝒰).1 () ()
  let H := actionPshGrpd (constGroupPresheaf s1Site z2AbstractGroup)
    (termSheaf s1Site).toPresheaf (termAction (constGroupPresheaf s1Site z2AbstractGroup))
  let g : (descentGroupoid H 𝒰).Hom
      ((descentRestriction H 𝒰).mapObj ()) ((descentRestriction H 𝒰).mapObj ()) :=
    { comp := fun i => Empty.elim i, compat := fun i => Empty.elim i }
  rcases hff g with ⟨f, _, huniq⟩
  have hdeq : ∀ (a b : DescentHom ((descentRestriction H 𝒰).mapObj ()) ((descentRestriction H 𝒰).mapObj ())),
      a = b := by
    intro a b; cases a; cases b; congr; funext i; exact Empty.elim i
  have htrue : (⟨true, rfl⟩ : (H.grpd S1Obj.empty).Hom () ()) = f := huniq ⟨true, rfl⟩ (hdeq _ _)
  have hfalse : (⟨false, rfl⟩ : (H.grpd S1Obj.empty).Hom () ()) = f := huniq ⟨false, rfl⟩ (hdeq _ _)
  exact Bool.false_ne_true (congrArg Subtype.val (htrue.trans hfalse.symm)).symm

private theorem sheafAction_not_stack :
    ¬ IsStack (actionPshGrpd z2Sheaf.toGroupPresheaf
        (termSheaf s1Site).toPresheaf (termAction z2Sheaf.toGroupPresheaf)) := by
  intro hStack
  let 𝒰 : CoverFamily s1Site.toCatWithPB S1Obj.top :=
    { Idx := Bool
      dom := fun b => if b then S1Obj.u0 else S1Obj.u1
      mor := fun b => match b with
        | true => ⟨fun _ _ => rfl⟩
        | false => ⟨fun _ _ => rfl⟩ }
  have h𝒰 : s1Site.IsCover 𝒰 := by
    intro p _
    match p with
    | ⟨0, _⟩ => exact ⟨true, rfl⟩
    | ⟨1, _⟩ => exact ⟨true, rfl⟩
    | ⟨2, _⟩ => exact ⟨true, rfl⟩
    | ⟨3, _⟩ => exact ⟨false, rfl⟩
  have hes := (hStack 𝒰 h𝒰).2
  let H := actionPshGrpd z2Sheaf.toGroupPresheaf
    (termSheaf s1Site).toPresheaf (termAction z2Sheaf.toGroupPresheaf)
  -- Möbius Z/2-cocycle: (false, true) on u0 ∩ u1 = w
  let mobiusTrans : ∀ (i j : Bool),
      (H.grpd (s1Site.pbObj (𝒰.mor i) (𝒰.mor j))).Hom () () := fun i j =>
    match i, j with
    | true, true => ⟨false, rfl⟩
    | false, false => ⟨false, rfl⟩
    | true, false => ⟨(false, true), rfl⟩
    | false, true => ⟨(false, true), rfl⟩
  let d : DescentDatum H 𝒰 :=
    { obj := fun _ => ()
      trans := mobiusTrans
      cocycle := fun i j k => Subtype.ext (by
        cases i <;> cases j <;> cases k <;> rfl) }
  rcases hes d with ⟨_, ⟨φ⟩⟩
  have hc := congrArg Subtype.val (φ.compat true false)
  dsimp only [descentRestriction, descentRestrictionObj, H, actionPshGrpd,
    actionGroupoid, z2Sheaf, z2Mul, z2Res, mobiusTrans, d, 𝒰, s1Site, s1Meet] at hc
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  generalize (φ.comp true).1 = a at h1 h2
  generalize (φ.comp false).1 = b at h1 h2
  cases a <;> cases b <;> first | exact Bool.false_ne_true h1 | exact Bool.false_ne_true h1.symm | exact Bool.false_ne_true h2 | exact Bool.false_ne_true h2.symm


/-! ## Section 4: `BG` and `Bun_G^F` as Stacks (Čech Descent) -/

private theorem presheafHom_ext {C : Site} {F G : Presheaf C} {φ ψ : PresheafHom F G}
    (h : ∀ {V} (x : F.sec V), φ.app x = ψ.app x) : φ = ψ := by
  cases φ; cases ψ; congr; funext V x; exact h x

private theorem bundleIso_ext {C : Site} {G : GroupSheaf C} {N : C.Obj}
    {P Q : PrincipalBundle G N} {φ ψ : BundleIso P Q}
    (h : ∀ {V} (p : P.total.sec V), φ.toHom.app p = ψ.toHom.app p) : φ = ψ := by
  cases φ; cases ψ; congr; exact presheafHom_ext h

private theorem equivBundleIso_ext {C : Site} {G : GroupSheaf C} {F : Sheaf C}
    {A : PresheafAction G.toGroupPresheaf F.toPresheaf} {N : C.Obj}
    {P Q : EquivBundle G F A N} {φ ψ : EquivBundleIso P Q}
    (h : ∀ {V} (p : P.bundle.total.sec V), φ.toHom.app p = ψ.toHom.app p) : φ = ψ := by
  cases φ with | mk b₁ _ =>
  cases ψ with | mk b₂ _ =>
  congr; exact bundleIso_ext h

private theorem descentHom_ext {C : Site} {H : PshGrpd.{u} C} {N : C.Obj}
    {𝒰 : CoverFamily C.toCatWithPB N} {d₁ d₂ : DescentDatum H 𝒰}
    {a b : DescentHom d₁ d₂} (h : ∀ i, a.comp i = b.comp i) : a = b := by
  cases a; cases b; congr; funext i; exact h i

private theorem pshGrpdIso_ext {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {Φ Ψ : PshGrpdHom H K} {α β : PshGrpdIso Φ Ψ}
    (h : ∀ {U} (x : (H.grpd U).Obj), α.comp x = β.comp x) : α = β := by
  cases α; cases β; congr; funext U x; exact h x

private theorem sheaf_uniq {C : Site} (F : Sheaf C) {N : C.Obj}
    (𝒰 : CoverFamily C.toCatWithPB N) (h𝒰 : C.IsCover 𝒰)
    {x y : F.sec N} (h : ∀ i, F.res (𝒰.mor i) x = F.res (𝒰.mor i) y) : x = y := by
  have hmatch : ∀ i j, F.res (C.pbFst (𝒰.mor i) (𝒰.mor j)) (F.res (𝒰.mor i) y) =
      F.res (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (F.res (𝒰.mor j) y) := fun i j => by
    rw [← F.res_comp, ← F.res_comp, C.pb_comm]
  rcases F.isSheaf 𝒰 h𝒰 (fun i => F.res (𝒰.mor i) y) hmatch with ⟨z, _, hz⟩
  exact (hz x h).trans (hz y (fun _ => rfl)).symm

private theorem subcanonical_uniq {C : Site} (hSub : IsSubcanonical C) {M N : C.Obj}
    (𝒰 : CoverFamily C.toCatWithPB N) (h𝒰 : C.IsCover 𝒰)
    {f g : C.Hom N M} (h : ∀ i, C.comp f (𝒰.mor i) = C.comp g (𝒰.mor i)) : f = g := by
  have hmatch : ∀ i j, C.comp (C.comp g (𝒰.mor i)) (C.pbFst (𝒰.mor i) (𝒰.mor j)) =
      C.comp (C.comp g (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) := fun i j => by
    rw [C.comp_assoc, C.comp_assoc, C.pb_comm]
  rcases hSub M 𝒰 h𝒰 (fun i => C.comp g (𝒰.mor i)) hmatch with ⟨z, _, hz⟩
  exact (hz f h).trans (hz g (fun _ => rfl)).symm

private theorem bundleIso_inj {C : Site} {G : GroupSheaf C} {N : C.Obj}
    {P Q : PrincipalBundle G N} (φ : BundleIso P Q) {V : C.Obj}
    {p₁ p₂ : P.total.sec V} (h : φ.toHom.app p₁ = φ.toHom.app p₂) : p₁ = p₂ := by
  have hp : P.proj.app p₁ = P.proj.app p₂ := by
    rw [← φ.proj_compat p₁, ← φ.proj_compat p₂, h]
  rcases P.free_trans p₁ p₂ hp with ⟨g, hg, _⟩
  have hq : Q.action.act g (φ.toHom.app p₁) = φ.toHom.app p₁ := by
    rw [← φ.equivar, hg, h]
  rcases Q.free_trans (φ.toHom.app p₁) (φ.toHom.app p₁) rfl with ⟨g₀, _, hg₀⟩
  have h1 : g = G.one V := (hg₀ g hq).trans (hg₀ (G.one V) (Q.action.one_act _)).symm
  rw [← hg, h1, P.action.one_act]

private theorem bundleIso_surj {C : Site} {G : GroupSheaf C} {N : C.Obj}
    {P Q : PrincipalBundle G N} (φ : BundleIso P Q) {V : C.Obj}
    (q : Q.total.sec V) : ∃ p : P.total.sec V, φ.toHom.app p = q := by
  rcases P.locally_nonempty with ⟨𝒰, h𝒰, hs⟩
  let f : C.Hom V N := Q.proj.app q
  let 𝒱 := pullbackCoverFamily f 𝒰
  have h𝒱 : C.IsCover 𝒱 := C.isCover_pullback f 𝒰 h𝒰
  have hloc : ∀ i : 𝒱.Idx, ∃ t : P.total.sec (𝒱.dom i),
      φ.toHom.app t = Q.total.res (𝒱.mor i) q := by
    intro (i : 𝒰.Idx)
    rcases hs i with ⟨si, hsi⟩
    let pi : P.total.sec (C.pbObj f (𝒰.mor i)) := P.total.res (C.pbSnd f (𝒰.mor i)) si
    let qi : Q.total.sec (C.pbObj f (𝒰.mor i)) := Q.total.res (C.pbFst f (𝒰.mor i)) q
    have hproj : Q.proj.app (φ.toHom.app pi) = Q.proj.app qi := by
      rw [φ.proj_compat]
      have hn1 := P.proj.natural (C.pbSnd f (𝒰.mor i)) si
      have hn2 := Q.proj.natural (C.pbFst f (𝒰.mor i)) q
      dsimp only [yoneda] at hn1 hn2
      exact hn1.trans ((congrArg (fun u => C.comp u (C.pbSnd f (𝒰.mor i))) hsi).trans
        ((C.pb_comm f (𝒰.mor i)).symm.trans hn2.symm))
    rcases Q.free_trans (φ.toHom.app pi) qi hproj with ⟨gi, hgi, _⟩
    exact ⟨P.action.act gi pi, (φ.equivar gi pi).trans hgi⟩
  let t : ∀ i : 𝒱.Idx, P.total.sec (𝒱.dom i) := fun i => Classical.choose (hloc i)
  have ht : ∀ i, φ.toHom.app (t i) = Q.total.res (𝒱.mor i) q := fun i =>
    Classical.choose_spec (hloc i)
  have hmatch : ∀ i j, P.total.res (C.pbFst (𝒱.mor i) (𝒱.mor j)) (t i) =
      P.total.res (C.pbSnd (𝒱.mor i) (𝒱.mor j)) (t j) := by
    intro i j
    apply bundleIso_inj φ
    rw [φ.toHom.natural, φ.toHom.natural, ht i, ht j, ← Q.total.res_comp, ← Q.total.res_comp, C.pb_comm]
  rcases P.total.isSheaf 𝒱 h𝒱 t hmatch with ⟨p, hp, _⟩
  refine ⟨p, sheaf_uniq Q.total 𝒱 h𝒱 (fun i => ?_)⟩
  rw [← φ.toHom.natural, hp i, ht i]

private noncomputable def bundleIsoInv {C : Site} {G : GroupSheaf C} {N : C.Obj}
    {P Q : PrincipalBundle G N} (φ : BundleIso P Q) : BundleIso Q P where
  toHom :=
    { app := fun {_} q => Classical.choose (bundleIso_surj φ q)
      natural := fun {U V} f q => by
        apply bundleIso_inj φ
        rw [Classical.choose_spec (bundleIso_surj φ _), φ.toHom.natural,
            Classical.choose_spec (bundleIso_surj φ q)] }
  proj_compat q := by
    rw [← φ.proj_compat, Classical.choose_spec (bundleIso_surj φ q)]
  equivar g q := by
    apply bundleIso_inj φ
    rw [Classical.choose_spec (bundleIso_surj φ _), φ.equivar,
        Classical.choose_spec (bundleIso_surj φ q)]

private theorem bundleIso_inv_comp {C : Site} {G : GroupSheaf C} {N : C.Obj}
    {P Q : PrincipalBundle G N} (φ : BundleIso P Q) {V} (p : P.total.sec V) :
    (bundleIsoInv φ).toHom.app (φ.toHom.app p) = p :=
  bundleIso_inj φ (Classical.choose_spec (bundleIso_surj φ (φ.toHom.app p)))

private theorem bundleIso_comp_inv {C : Site} {G : GroupSheaf C} {N : C.Obj}
    {P Q : PrincipalBundle G N} (φ : BundleIso P Q) {V} (q : Q.total.sec V) :
    φ.toHom.app ((bundleIsoInv φ).toHom.app q) = q :=
  Classical.choose_spec (bundleIso_surj φ q)

private def bundleIsoId {C : Site} {G : GroupSheaf C} {N : C.Obj}
    (P : PrincipalBundle G N) : BundleIso P P where
  toHom := { app := fun x => x, natural := fun _ _ => rfl }
  proj_compat _ := rfl
  equivar _ _ := rfl

private def bundleIsoComp {C : Site} {G : GroupSheaf C} {N : C.Obj}
    {P Q R : PrincipalBundle G N} (ψ : BundleIso Q R) (φ : BundleIso P Q) : BundleIso P R where
  toHom :=
    { app := fun x => ψ.toHom.app (φ.toHom.app x)
      natural := fun f x => by rw [φ.toHom.natural, ψ.toHom.natural] }
  proj_compat x := by rw [ψ.proj_compat, φ.proj_compat]
  equivar g x := by dsimp only; rw [φ.equivar, ψ.equivar]

private noncomputable def bgGroupoid {C : Site} (G : GroupSheaf C) (N : C.Obj) : Groupoid.{1} where
  Obj := PrincipalBundle G N
  Hom P Q := ULift.{1, 0} (BundleIso P Q)
  id P := ⟨bundleIsoId P⟩
  comp ψ φ := ⟨bundleIsoComp ψ.down φ.down⟩
  inv φ := ⟨bundleIsoInv φ.down⟩
  id_comp _ := congrArg ULift.up (bundleIso_ext fun _ => rfl)
  comp_id _ := congrArg ULift.up (bundleIso_ext fun _ => rfl)
  comp_assoc _ _ _ := congrArg ULift.up (bundleIso_ext fun _ => rfl)
  inv_comp φ := congrArg ULift.up (bundleIso_ext fun p => bundleIso_inv_comp φ.down p)
  comp_inv φ := congrArg ULift.up (bundleIso_ext fun q => bundleIso_comp_inv φ.down q)

private noncomputable def equivBundleIsoInv {C : Site} {G : GroupSheaf C} {F : Sheaf C}
    {A : PresheafAction G.toGroupPresheaf F.toPresheaf} {N : C.Obj}
    {P Q : EquivBundle G F A N} (φ : EquivBundleIso P Q) : EquivBundleIso Q P where
  toBundleIso := bundleIsoInv φ.toBundleIso
  mapF_compat q := by
    rw [← φ.mapF_compat, bundleIso_comp_inv φ.toBundleIso q]

private noncomputable def bunGroupoid {C : Site} (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf) (N : C.Obj) : Groupoid.{1} where
  Obj := EquivBundle G F A N
  Hom P Q := ULift.{1, 0} (EquivBundleIso P Q)
  id P := ⟨{ toBundleIso := bundleIsoId P.bundle, mapF_compat := fun _ => rfl }⟩
  comp ψ φ := ⟨{
    toBundleIso := bundleIsoComp ψ.down.toBundleIso φ.down.toBundleIso
    mapF_compat := fun p => by
      dsimp only [bundleIsoComp]; rw [ψ.down.mapF_compat, φ.down.mapF_compat] }⟩
  inv φ := ⟨equivBundleIsoInv φ.down⟩
  id_comp _ := congrArg ULift.up (equivBundleIso_ext fun _ => rfl)
  comp_id _ := congrArg ULift.up (equivBundleIso_ext fun _ => rfl)
  comp_assoc _ _ _ := congrArg ULift.up (equivBundleIso_ext fun _ => rfl)
  inv_comp φ := congrArg ULift.up (equivBundleIso_ext fun p => bundleIso_inv_comp φ.down.toBundleIso p)
  comp_inv φ := congrArg ULift.up (equivBundleIso_ext fun q => bundleIso_comp_inv φ.down.toBundleIso q)

/-! ### Pullback of Principal Bundles and Equivariant Bundles -/

private def pbTotal {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {U V : C.Obj} (f : C.Hom V U) (P : PrincipalBundle G U) : Sheaf C where
  sec W := { pr : P.total.sec W × C.Hom W V // P.proj.app pr.1 = C.comp f pr.2 }
  res k x := ⟨(P.total.res k x.1.1, C.comp x.1.2 k), by
    have := P.proj.natural k x.1.1
    dsimp only [yoneda] at this
    rw [this, x.2, C.comp_assoc]⟩
  res_id x := Subtype.ext (Prod.ext (P.total.res_id x.1.1) (C.comp_id x.1.2))
  res_comp k₁ k₂ x := Subtype.ext (Prod.ext (P.total.res_comp k₁ k₂ x.1.1) (C.comp_assoc x.1.2 k₂ k₁).symm)
  isSheaf {W} 𝒱 h𝒱 s hmatch := by
    have hp_match : ∀ i j, P.total.res (C.pbFst (𝒱.mor i) (𝒱.mor j)) (s i).1.1 =
        P.total.res (C.pbSnd (𝒱.mor i) (𝒱.mor j)) (s j).1.1 :=
      fun i j => congrArg (fun x => x.1.1) (hmatch i j)
    have hh_match : ∀ i j, C.comp (s i).1.2 (C.pbFst (𝒱.mor i) (𝒱.mor j)) =
        C.comp (s j).1.2 (C.pbSnd (𝒱.mor i) (𝒱.mor j)) :=
      fun i j => congrArg (fun x => x.1.2) (hmatch i j)
    rcases P.total.isSheaf 𝒱 h𝒱 (fun i => (s i).1.1) hp_match with ⟨p, hp, hp_uniq⟩
    rcases hSub V 𝒱 h𝒱 (fun i => (s i).1.2) hh_match with ⟨h, hh, hh_uniq⟩
    have hcompat : P.proj.app p = C.comp f h := by
      apply subcanonical_uniq hSub 𝒱 h𝒱
      intro i
      have hn := P.proj.natural (𝒱.mor i) p
      dsimp only [yoneda] at hn hh
      rw [← hn, hp i, (s i).2, ← hh i]; exact (C.comp_assoc f h (𝒱.mor i)).symm
    refine ⟨⟨(p, h), hcompat⟩, fun i => Subtype.ext (Prod.ext (hp i) (hh i)), fun y hy => ?_⟩
    apply Subtype.ext
    exact Prod.ext
      (hp_uniq y.1.1 (fun i => congrArg (fun x => x.1.1) (hy i)))
      (hh_uniq y.1.2 (fun i => congrArg (fun x => x.1.2) (hy i)))

private def pbBundle {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {U V : C.Obj} (f : C.Hom V U) (P : PrincipalBundle G U) : PrincipalBundle G V where
  total := pbTotal hSub f P
  proj := { app := fun x => x.1.2, natural := fun _ _ => rfl }
  action :=
    { act := fun g x => ⟨(P.action.act g x.1.1, x.1.2), by rw [P.proj_act, x.2]⟩
      one_act := fun x => Subtype.ext (Prod.ext (P.action.one_act x.1.1) rfl)
      mul_act := fun g₁ g₂ x => Subtype.ext (Prod.ext (P.action.mul_act g₁ g₂ x.1.1) rfl)
      res_act := fun k g x => Subtype.ext (Prod.ext (P.action.res_act k g x.1.1) rfl) }
  proj_act _ _ := rfl
  free_trans x y hxy := by
    have hxy' : x.1.2 = y.1.2 := hxy
    have hp : P.proj.app x.1.1 = P.proj.app y.1.1 := (x.2).trans ((congrArg (C.comp f) hxy').trans y.2.symm)
    rcases P.free_trans x.1.1 y.1.1 hp with ⟨g, hg, hguniq⟩
    exact ⟨g, Subtype.ext (Prod.ext hg hxy'), fun g' hg' => hguniq g' (congrArg (fun z => z.1.1) hg')⟩
  locally_nonempty := by
    rcases P.locally_nonempty with ⟨𝒰, h𝒰, hs⟩
    refine ⟨pullbackCoverFamily f 𝒰, C.isCover_pullback f 𝒰 h𝒰, fun i => ?_⟩
    rcases hs i with ⟨si, hsi⟩
    refine ⟨⟨(P.total.res (C.pbSnd f (𝒰.mor i)) si, C.pbFst f (𝒰.mor i)), ?_⟩, rfl⟩
    have hn := P.proj.natural (C.pbSnd f (𝒰.mor i)) si
    dsimp only [yoneda] at hn
    exact hn.trans ((congrArg (fun u => C.comp u (C.pbSnd f (𝒰.mor i))) hsi).trans (C.pb_comm f (𝒰.mor i)).symm)

private def pbBundleHom {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {U V : C.Obj} (f : C.Hom V U) {P Q : PrincipalBundle G U}
    (φ : BundleIso P Q) : BundleIso (pbBundle hSub f P) (pbBundle hSub f Q) where
  toHom :=
    { app := fun x => ⟨(φ.toHom.app x.1.1, x.1.2), by rw [φ.proj_compat, x.2]⟩
      natural := fun k x => Subtype.ext (Prod.ext (φ.toHom.natural k x.1.1) rfl) }
  proj_compat _ := rfl
  equivar g x := Subtype.ext (Prod.ext (φ.equivar g x.1.1) rfl)

private theorem bg_cast_id_app {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {U V : C.Obj} {a b : C.Hom V U} (e : a = b) (P : PrincipalBundle G U)
    {Z : C.Obj} (x : (pbTotal hSub a P).sec Z) :
    ((cast (by rw [e]) ((bgGroupoid G V).id (pbBundle hSub a P)) :
      (bgGroupoid G V).Hom (pbBundle hSub a P) (pbBundle hSub b P)).down.toHom.app x).1 = x.1 := by
  cases e; rfl

private noncomputable def bgPshGrpd {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) : PshGrpd.{1} C where
  grpd := bgGroupoid G
  resObj f P := pbBundle hSub f P
  resHom := fun {_ _} f {_ _} φ => ⟨pbBundleHom hSub f φ.down⟩
  resHom_id := fun _ _ => congrArg ULift.up (bundleIso_ext fun _ => rfl)
  resHom_comp := fun {_ _} _ {_ _ _} _ _ => congrArg ULift.up (bundleIso_ext fun _ => rfl)
  resId P := ⟨{
    toHom := { app := fun x => x.1.1, natural := fun _ _ => rfl }
    proj_compat := fun x => (x.2).trans (C.id_comp x.1.2)
    equivar := fun _ _ => rfl }⟩
  resId_nat _ := congrArg ULift.up (bundleIso_ext fun _ => rfl)
  resComp f g P := ⟨{
    toHom :=
      { app := fun x => ⟨(⟨(x.1.1, C.comp f x.1.2), (x.2).trans (C.comp_assoc g f x.1.2)⟩, x.1.2), rfl⟩
        natural := fun k x => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (C.comp_assoc f x.1.2 k).symm)) rfl) }
    proj_compat := fun _ => rfl
    equivar := fun _ _ => rfl }⟩
  resComp_nat := fun {_ _ _} _ _ {_ _} _ => congrArg ULift.up (bundleIso_ext fun _ => rfl)
  resComp_assoc {T U V W} h f g P := by
    apply congrArg ULift.up
    apply bundleIso_ext
    intro Z x
    have hc := bg_cast_id_app hSub (C.comp_assoc g f h) P x
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1.symm ?_)) ?_)) h2.symm
    · exact (C.comp_assoc f h x.1.2).symm.trans (congrArg (C.comp (C.comp f h)) h2.symm)
    · exact congrArg (C.comp h) h2.symm

private def pbEquivBundle {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {F : Sheaf C} {A : PresheafAction G.toGroupPresheaf F.toPresheaf}
    {U V : C.Obj} (f : C.Hom V U) (P : EquivBundle G F A U) : EquivBundle G F A V where
  bundle := pbBundle hSub f P.bundle
  mapF := { app := fun x => P.mapF.app x.1.1, natural := fun k x => P.mapF.natural k x.1.1 }
  mapF_equivar g x := P.mapF_equivar g x.1.1

private def pbEquivBundleHom {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {F : Sheaf C} {A : PresheafAction G.toGroupPresheaf F.toPresheaf}
    {U V : C.Obj} (f : C.Hom V U) {P Q : EquivBundle G F A U}
    (φ : EquivBundleIso P Q) : EquivBundleIso (pbEquivBundle hSub f P) (pbEquivBundle hSub f Q) where
  toBundleIso := pbBundleHom hSub f φ.toBundleIso
  mapF_compat x := φ.mapF_compat x.1.1

private theorem bun_cast_id_app {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {F : Sheaf C} {A : PresheafAction G.toGroupPresheaf F.toPresheaf}
    {U V : C.Obj} {a b : C.Hom V U} (e : a = b) (P : EquivBundle G F A U)
    {Z : C.Obj} (x : (pbTotal hSub a P.bundle).sec Z) :
    ((cast (by rw [e]) ((bunGroupoid G F A V).id (pbEquivBundle hSub a P)) :
      (bunGroupoid G F A V).Hom (pbEquivBundle hSub a P) (pbEquivBundle hSub b P)).down.toHom.app x).1 = x.1 := by
  cases e; rfl

private noncomputable def bunPshGrpd {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf) : PshGrpd.{1} C where
  grpd := bunGroupoid G F A
  resObj f P := pbEquivBundle hSub f P
  resHom := fun {_ _} f {_ _} φ => ⟨pbEquivBundleHom hSub f φ.down⟩
  resHom_id := fun _ _ => congrArg ULift.up (equivBundleIso_ext fun _ => rfl)
  resHom_comp := fun {_ _} _ {_ _ _} _ _ => congrArg ULift.up (equivBundleIso_ext fun _ => rfl)
  resId P := ⟨{
    toBundleIso := ((bgPshGrpd hSub G).resId P.bundle).down
    mapF_compat := fun _ => rfl }⟩
  resId_nat _ := congrArg ULift.up (equivBundleIso_ext fun _ => rfl)
  resComp f g P := ⟨{
    toBundleIso := ((bgPshGrpd hSub G).resComp f g P.bundle).down
    mapF_compat := fun _ => rfl }⟩
  resComp_nat := fun {_ _ _} _ _ {_ _} _ => congrArg ULift.up (equivBundleIso_ext fun _ => rfl)
  resComp_assoc {T U V W} h f g P := by
    apply congrArg ULift.up
    apply equivBundleIso_ext
    intro Z x
    have hc := bun_cast_id_app hSub (C.comp_assoc g f h) P x
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext h1.symm ?_)) ?_)) h2.symm
    · exact (C.comp_assoc f h x.1.2).symm.trans (congrArg (C.comp (C.comp f h)) h2.symm)
    · exact congrArg (C.comp h) h2.symm

/-! ### Čech Descent for `bgPshGrpd` -/

private theorem pb_double_comm {C : Site} {V N U₁ U₂ : C.Obj}
    (h : C.Hom V N) (u₁ : C.Hom U₁ N) (u₂ : C.Hom U₂ N) :
    C.comp u₁ (C.comp (C.pbSnd h u₁) (C.pbFst (C.pbFst h u₁) (C.pbFst h u₂))) =
    C.comp u₂ (C.comp (C.pbSnd h u₂) (C.pbSnd (C.pbFst h u₁) (C.pbFst h u₂))) := by
  rw [← C.comp_assoc, ← C.pb_comm h u₁, C.comp_assoc, C.pb_comm (C.pbFst h u₁) (C.pbFst h u₂),
      ← C.comp_assoc, C.pb_comm h u₂, C.comp_assoc]

private theorem bg_eqRes_app {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {U V : C.Obj} {f g : C.Hom V U} (e : f = g) (P : PrincipalBundle G U)
    {W : C.Obj} (x : (pbBundle hSub f P).total.sec W) :
    (((bgPshGrpd hSub G).eqRes e P).down.toHom.app x).1 = x.1 := by
  cases e; rfl

private theorem bg_descent_ff {C : Site} (hSub : IsSubcanonical C) (G : GroupSheaf C)
    {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N) (h𝒰 : C.IsCover 𝒰)
    (P Q : PrincipalBundle G N)
    (φ : (descentGroupoid (bgPshGrpd hSub G) 𝒰).Hom
      ((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj P)
      ((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj Q)) :
    ∃ ψ : (bgGroupoid G N).Hom P Q,
      (descentRestriction (bgPshGrpd hSub G) 𝒰).mapHom ψ = φ ∧
      ∀ ψ' : (bgGroupoid G N).Hom P Q,
        (descentRestriction (bgPshGrpd hSub G) 𝒰).mapHom ψ' = φ → ψ' = ψ := by
  have hgl : ∀ {V : C.Obj} (p : P.total.sec V),
      ∃ q : Q.total.sec V,
        (∀ i : 𝒰.Idx,
          Q.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) q =
            ((φ.comp i).down.toHom.app
              ⟨(P.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) p, C.pbSnd (P.proj.app p) (𝒰.mor i)),
                by dsimp only; have hn := P.proj.natural (C.pbFst (P.proj.app p) (𝒰.mor i)) p
                   dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm (P.proj.app p) (𝒰.mor i))⟩).1.1) ∧
        (∀ q' : Q.total.sec V,
          (∀ i : 𝒰.Idx,
            Q.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) q' =
              ((φ.comp i).down.toHom.app
                ⟨(P.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) p, C.pbSnd (P.proj.app p) (𝒰.mor i)),
                  by dsimp only; have hn := P.proj.natural (C.pbFst (P.proj.app p) (𝒰.mor i)) p
                     dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm (P.proj.app p) (𝒰.mor i))⟩).1.1) → q' = q) := by
    intro V p
    let h := P.proj.app p
    let 𝒱 := pullbackCoverFamily h 𝒰
    have h𝒱 : C.IsCover 𝒱 := C.isCover_pullback h 𝒰 h𝒰
    let locP : ∀ i : 𝒰.Idx, (pbBundle hSub (𝒰.mor i) P).total.sec (𝒱.dom i) := fun i =>
      ⟨(P.total.res (C.pbFst h (𝒰.mor i)) p, C.pbSnd h (𝒰.mor i)),
        by dsimp only; have hn := P.proj.natural (C.pbFst h (𝒰.mor i)) p
           dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm h (𝒰.mor i))⟩
    let locQ : ∀ i : 𝒰.Idx, Q.total.sec (𝒱.dom i) := fun i =>
      ((φ.comp i).down.toHom.app (locP i)).1.1
    have hmatch : ∀ i j, Q.total.res (C.pbFst (𝒱.mor i) (𝒱.mor j)) (locQ i) =
        Q.total.res (C.pbSnd (𝒱.mor i) (𝒱.mor j)) (locQ j) := by
      intro i j
      let W := C.pbObj (𝒱.mor i) (𝒱.mor j)
      let p1 : C.Hom W (𝒱.dom i) := C.pbFst (𝒱.mor i) (𝒱.mor j)
      let p2 : C.Hom W (𝒱.dom j) := C.pbSnd (𝒱.mor i) (𝒱.mor j)
      let m : C.Hom W (C.pbObj (𝒰.mor i) (𝒰.mor j)) :=
        C.pbLift (C.comp (C.pbSnd h (𝒰.mor i)) p1) (C.comp (C.pbSnd h (𝒰.mor j)) p2)
          (pb_double_comm h (𝒰.mor i) (𝒰.mor j))
      let x1 : (pbBundle hSub (𝒰.mor j) P).total.sec W :=
        ⟨(P.total.res (C.comp (𝒱.mor j) p2) p, C.comp (C.pbSnd h (𝒰.mor j)) p2),
          by dsimp only; have hn := P.proj.natural (C.comp (𝒱.mor j) p2) p
             dsimp only [yoneda, 𝒱, pullbackCoverFamily] at hn ⊢
             exact hn.trans ((C.comp_assoc h (C.pbFst h (𝒰.mor j)) p2).symm.trans ((congrArg (fun u => C.comp u p2) (C.pb_comm h (𝒰.mor j))).trans (C.comp_assoc (𝒰.mor j) (C.pbSnd h (𝒰.mor j)) p2)))⟩
      let x : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (pbBundle hSub (𝒰.mor j) P)).total.sec W :=
        ⟨(x1, m), by dsimp only [pbBundle, x1, m]; exact (C.pbLift_snd _ _ _).symm⟩
      have hc := congrArg (fun u => ((u.down.toHom.app x).1.1).1.1) (φ.compat i j)
      have hR : (((((bgPshGrpd hSub G).grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).comp
          ((bgPshGrpd hSub G).resHom (C.pbFst (𝒰.mor i) (𝒰.mor j)) (φ.comp i))
          (((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj P).trans i j)).down.toHom.app x).1.1).1.1 =
          Q.total.res p1 (locQ i) := by
        let y : (pbBundle hSub (C.comp (𝒰.mor j) (C.pbSnd (𝒰.mor i) (𝒰.mor j))) P).total.sec W :=
          ⟨(P.total.res (C.comp (𝒱.mor j) p2) p, m), by
            dsimp only; have hn := P.proj.natural (C.comp (𝒱.mor j) p2) p
            dsimp only [yoneda, 𝒱, pullbackCoverFamily] at hn ⊢
            exact hn.trans ((C.comp_assoc h (C.pbFst h (𝒰.mor j)) p2).symm.trans ((congrArg (fun u => C.comp u p2) (C.pb_comm h (𝒰.mor j))).trans ((C.comp_assoc (𝒰.mor j) (C.pbSnd h (𝒰.mor j)) p2).trans ((congrArg (C.comp (𝒰.mor j)) (C.pbLift_snd _ _ _).symm).trans (C.comp_assoc (𝒰.mor j) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) m).symm))))⟩
        have hinv_eq : (((bgPshGrpd hSub G).grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).inv
            ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) P)).down.toHom.app x = y := by
          apply bundleIso_inj ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) P).down
          have hci := bundleIso_comp_inv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) P).down x
          dsimp only [bgPshGrpd, bgGroupoid] at hci ⊢
          rw [hci]
          apply Subtype.ext; refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl
          dsimp only [y, x, x1, m]; exact (C.pbLift_snd _ _ _).symm
        have htrans : ((((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj P).trans i j).down.toHom.app x).1.1 =
            (pbBundle hSub (𝒰.mor i) P).total.res p1 (locP i) := by
          change ((((bgPshGrpd hSub G).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) P).down.toHom.app
            (((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P).down.toHom.app
              ((((bgPshGrpd hSub G).grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).inv
                ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) P)).down.toHom.app x))).1.1) = _
          rw [hinv_eq]
          have heq := bg_eqRes_app hSub (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P y
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · change ((((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P).down.toHom.app y).1.1) = _
            rw [congrArg Prod.fst heq]
            dsimp only [y, locP, pbBundle, pbTotal]
            exact (congrArg (fun k => P.total.res k p) (C.pb_comm (𝒱.mor i) (𝒱.mor j)).symm).trans (P.total.res_comp p1 (𝒱.mor i) p)
          · change C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j))
              ((((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P).down.toHom.app y).1.2) = _
            rw [congrArg Prod.snd heq]
            dsimp only [y, locP, pbBundle, pbTotal, m]; exact C.pbLift_fst _ _ _
        have hnat := (φ.comp i).down.toHom.natural p1 (locP i)
        change ((φ.comp i).down.toHom.app ((((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj P).trans i j).down.toHom.app x).1.1).1.1 =
          Q.total.res p1 (locQ i)
        rw [htrans]
        exact congrArg (fun z => z.1.1) hnat
      have hL : (((((bgPshGrpd hSub G).grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).comp
          (((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj Q).trans i j)
          ((bgPshGrpd hSub G).resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (φ.comp j))).down.toHom.app x).1.1).1.1 =
          Q.total.res p2 (locQ j) := by
        let qx := ((φ.comp j).down.toHom.app x.1.1)
        have h1 : qx.1.2 = C.comp (C.pbSnd h (𝒰.mor j)) p2 := (φ.comp j).down.proj_compat x.1.1
        let y : (pbBundle hSub (C.comp (𝒰.mor j) (C.pbSnd (𝒰.mor i) (𝒰.mor j))) Q).total.sec W :=
          ⟨(qx.1.1, m), by
            dsimp only
            rw [qx.2, h1, C.comp_assoc (𝒰.mor j)]
            exact congrArg (C.comp (𝒰.mor j)) (C.pbLift_snd _ _ _).symm⟩
        have hinv_eq : (((bgPshGrpd hSub G).grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).inv
            ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) Q)).down.toHom.app
            (((bgPshGrpd hSub G).resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (φ.comp j)).down.toHom.app x) = y := by
          apply bundleIso_inj ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) Q).down
          have hci := bundleIso_comp_inv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) Q).down
            (((bgPshGrpd hSub G).resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (φ.comp j)).down.toHom.app x)
          dsimp only [bgPshGrpd, bgGroupoid] at hci ⊢
          rw [hci]
          apply Subtype.ext; refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) rfl
          exact h1.trans (C.pbLift_snd _ _ _).symm
        change ((((bgPshGrpd hSub G).resComp _ _ Q).down.toHom.app
          (((bgPshGrpd hSub G).eqRes _ Q).down.toHom.app
            ((((bgPshGrpd hSub G).grpd _).inv ((bgPshGrpd hSub G).resComp _ _ Q)).down.toHom.app
              (((bgPshGrpd hSub G).resHom _ (φ.comp j)).down.toHom.app x)))).1.1).1.1 = _
        rw [hinv_eq]
        have heq := bg_eqRes_app hSub (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm Q y
        change ((((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm Q).down.toHom.app y).1.1) = _
        rw [congrArg Prod.fst heq]
        dsimp only [y, qx]
        have hnat := (φ.comp j).down.toHom.natural p2 (locP j)
        have hres_eq : (pbBundle hSub (𝒰.mor j) P).total.res p2 (locP j) = x.1.1 :=
          Subtype.ext (Prod.ext (P.total.res_comp p2 (𝒱.mor j) p).symm rfl)
        rw [← hres_eq]
        exact congrArg (fun z => z.1.1) hnat
      rw [← hR, ← hL, hc]
    exact Q.total.isSheaf 𝒱 h𝒱 locQ hmatch
  let toApp : ∀ {V}, P.total.sec V → Q.total.sec V := fun p => Classical.choose (hgl p)
  have htoApp : ∀ {V} (p : P.total.sec V) (i : 𝒰.Idx),
      Q.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) (toApp p) =
        ((φ.comp i).down.toHom.app
          ⟨(P.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) p, C.pbSnd (P.proj.app p) (𝒰.mor i)),
            by dsimp only; have hn := P.proj.natural (C.pbFst (P.proj.app p) (𝒰.mor i)) p
               dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm (P.proj.app p) (𝒰.mor i))⟩).1.1 :=
    fun p => (Classical.choose_spec (hgl p)).1
  let ψ : BundleIso P Q :=
    { toHom :=
        { app := fun p => toApp p
          natural := fun {U V} f p => by
            let h := P.proj.app (P.total.res f p)
            let 𝒱 := pullbackCoverFamily h 𝒰
            apply sheaf_uniq Q.total 𝒱 (C.isCover_pullback h 𝒰 h𝒰)
            intro (i : 𝒰.Idx)
            change Q.total.res (C.pbFst h (𝒰.mor i)) (toApp (P.total.res f p)) =
              Q.total.res (C.pbFst h (𝒰.mor i)) (Q.total.res f (toApp p))
            rw [htoApp (P.total.res f p) i, ← Q.total.res_comp]
            have hcomm : C.comp (P.proj.app p) (C.comp f (C.pbFst h (𝒰.mor i))) =
                C.comp (𝒰.mor i) (C.pbSnd h (𝒰.mor i)) := by
              have hn := P.proj.natural f p
              dsimp only [yoneda] at hn
              exact (C.comp_assoc (P.proj.app p) f (C.pbFst h (𝒰.mor i))).symm.trans
                ((congrArg (fun u => C.comp u (C.pbFst h (𝒰.mor i))) hn.symm).trans (C.pb_comm h (𝒰.mor i)))
            let l : C.Hom (C.pbObj h (𝒰.mor i)) (C.pbObj (P.proj.app p) (𝒰.mor i)) :=
              C.pbLift (C.comp f (C.pbFst h (𝒰.mor i))) (C.pbSnd h (𝒰.mor i)) hcomm
            rw [← C.pbLift_fst (C.comp f (C.pbFst h (𝒰.mor i))) (C.pbSnd h (𝒰.mor i)) hcomm,
                Q.total.res_comp, htoApp p i]
            have hnat := (φ.comp i).down.toHom.natural l
              ⟨(P.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) p, C.pbSnd (P.proj.app p) (𝒰.mor i)),
                by dsimp only; have hn := P.proj.natural (C.pbFst (P.proj.app p) (𝒰.mor i)) p
                   dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm (P.proj.app p) (𝒰.mor i))⟩
            have hnat1 : Q.total.res l (((φ.comp i).down.toHom.app _).1.1) = ((φ.comp i).down.toHom.app _).1.1 :=
              (congrArg (fun z => z.1.1) hnat).symm
            rw [hnat1]
            apply congrArg (fun z => ((φ.comp i).down.toHom.app z).1.1)
            apply Subtype.ext
            refine Prod.ext ?_ ?_
            · change P.total.res (C.pbFst h (𝒰.mor i)) (P.total.res f p) = P.total.res l (P.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) p)
              rw [← P.total.res_comp, ← P.total.res_comp]; exact congrArg (fun k => P.total.res k p) (C.pbLift_fst _ _ hcomm).symm
            · exact (C.pbLift_snd _ _ _).symm }
      proj_compat := fun {V} p => by
        let h := P.proj.app p
        let 𝒱 := pullbackCoverFamily h 𝒰
        apply subcanonical_uniq hSub 𝒱 (C.isCover_pullback h 𝒰 h𝒰)
        intro (i : 𝒰.Idx)
        have hn := Q.proj.natural (C.pbFst h (𝒰.mor i)) (toApp p)
        dsimp only [yoneda] at hn
        change C.comp (Q.proj.app (toApp p)) (C.pbFst h (𝒰.mor i)) = C.comp h (C.pbFst h (𝒰.mor i))
        rw [← hn, htoApp p i]
        have hp := ((φ.comp i).down.toHom.app
          ⟨(P.total.res (C.pbFst h (𝒰.mor i)) p, C.pbSnd h (𝒰.mor i)),
            by dsimp only; have hn' := P.proj.natural (C.pbFst h (𝒰.mor i)) p
               dsimp only [yoneda] at hn'; exact hn'.trans (C.pb_comm h (𝒰.mor i))⟩).2
        have hpc := (φ.comp i).down.proj_compat
          ⟨(P.total.res (C.pbFst h (𝒰.mor i)) p, C.pbSnd h (𝒰.mor i)),
            by dsimp only; have hn' := P.proj.natural (C.pbFst h (𝒰.mor i)) p
               dsimp only [yoneda] at hn'; exact hn'.trans (C.pb_comm h (𝒰.mor i))⟩
        have hpc' : ((φ.comp i).down.toHom.app _).1.2 = C.pbSnd h (𝒰.mor i) := hpc
        rw [hp, hpc']; exact (C.pb_comm h (𝒰.mor i)).symm
      equivar := fun {V} g p => by
        let h := P.proj.app (P.action.act g p)
        let 𝒱 := pullbackCoverFamily h 𝒰
        apply sheaf_uniq Q.total 𝒱 (C.isCover_pullback h 𝒰 h𝒰)
        intro (i : 𝒰.Idx)
        have hp_eq : h = P.proj.app p := P.proj_act g p
        change Q.total.res (C.pbFst h (𝒰.mor i)) (toApp (P.action.act g p)) =
          Q.total.res (C.pbFst h (𝒰.mor i)) (Q.action.act g (toApp p))
        rw [htoApp (P.action.act g p) i, Q.action.res_act]
        have hloc_eq : ∀ (h' : C.Hom V N) (hh' : h' = P.proj.app p),
            Q.total.res (C.pbFst h' (𝒰.mor i)) (toApp p) =
            ((φ.comp i).down.toHom.app
              ⟨(P.total.res (C.pbFst h' (𝒰.mor i)) p, C.pbSnd h' (𝒰.mor i)),
                by dsimp only; have hn := P.proj.natural (C.pbFst h' (𝒰.mor i)) p
                   dsimp only [yoneda] at hn; rw [hn, ← hh']; exact C.pb_comm h' (𝒰.mor i)⟩).1.1 := by
          rintro _ rfl; exact htoApp p i
        rw [hloc_eq h hp_eq]
        have heq := (φ.comp i).down.equivar (G.res (C.pbFst h (𝒰.mor i)) g)
          ⟨(P.total.res (C.pbFst h (𝒰.mor i)) p, C.pbSnd h (𝒰.mor i)),
            by dsimp only; have hn := P.proj.natural (C.pbFst h (𝒰.mor i)) p
               dsimp only [yoneda] at hn; rw [hn, ← hp_eq]; exact C.pb_comm h (𝒰.mor i)⟩
        have heq1 : Q.action.act (G.res (C.pbFst h (𝒰.mor i)) g)
            (((φ.comp i).down.toHom.app
              ⟨(P.total.res (C.pbFst h (𝒰.mor i)) p, C.pbSnd h (𝒰.mor i)),
                by dsimp only; have hn := P.proj.natural (C.pbFst h (𝒰.mor i)) p
                   dsimp only [yoneda] at hn; rw [hn, ← hp_eq]; exact C.pb_comm h (𝒰.mor i)⟩).1.1) =
            ((φ.comp i).down.toHom.app
              ⟨(P.action.act (G.res (C.pbFst h (𝒰.mor i)) g) (P.total.res (C.pbFst h (𝒰.mor i)) p), C.pbSnd h (𝒰.mor i)),
                by dsimp only; rw [P.proj_act]; have hn := P.proj.natural (C.pbFst h (𝒰.mor i)) p
                   dsimp only [yoneda] at hn; rw [hn, ← hp_eq]; exact C.pb_comm h (𝒰.mor i)⟩).1.1 :=
          (congrArg (fun z => z.1.1) heq).symm
        rw [heq1]
        exact congrArg (fun z => ((φ.comp i).down.toHom.app z).1.1)
          (Subtype.ext (Prod.ext (P.action.res_act (C.pbFst h (𝒰.mor i)) g p) rfl)) }
  refine ⟨⟨ψ⟩, ?_, ?_⟩
  · apply descentHom_ext
    intro i
    apply congrArg ULift.up
    apply bundleIso_ext
    intro V x
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · dsimp only [descentRestriction, bgPshGrpd, pbBundleHom, pbBundle, pbTotal]
      have hcomm : C.comp (P.proj.app x.1.1) (C.id V) = C.comp (𝒰.mor i) x.1.2 :=
        (C.comp_id (P.proj.app x.1.1)).trans x.2
      let l : C.Hom V (C.pbObj (P.proj.app x.1.1) (𝒰.mor i)) :=
        C.pbLift (C.id V) x.1.2 hcomm
      calc toApp x.1.1
          = Q.total.res (C.id V) (toApp x.1.1) := (Q.total.res_id _).symm
        _ = Q.total.res l (Q.total.res (C.pbFst (P.proj.app x.1.1) (𝒰.mor i)) (toApp x.1.1)) := by
            rw [← Q.total.res_comp]; exact congrArg (fun k => Q.total.res k (toApp x.1.1)) (C.pbLift_fst (C.id V) x.1.2 hcomm).symm
        _ = ((φ.comp i).down.toHom.app x).1.1 := by
            rw [htoApp x.1.1 i]
            have hnat := (φ.comp i).down.toHom.natural l
              ⟨(P.total.res (C.pbFst (P.proj.app x.1.1) (𝒰.mor i)) x.1.1, C.pbSnd (P.proj.app x.1.1) (𝒰.mor i)),
                by dsimp only; have hn := P.proj.natural (C.pbFst (P.proj.app x.1.1) (𝒰.mor i)) x.1.1
                   dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm (P.proj.app x.1.1) (𝒰.mor i))⟩
            have hnat1 : Q.total.res l (((φ.comp i).down.toHom.app _).1.1) = ((φ.comp i).down.toHom.app _).1.1 :=
              (congrArg (fun z => z.1.1) hnat).symm
            rw [hnat1]
            apply congrArg (fun z => ((φ.comp i).down.toHom.app z).1.1)
            apply Subtype.ext
            refine Prod.ext ?_ ?_
            · change P.total.res l (P.total.res (C.pbFst (P.proj.app x.1.1) (𝒰.mor i)) x.1.1) = x.1.1
              rw [← P.total.res_comp]; exact (congrArg (fun k => P.total.res k x.1.1) (C.pbLift_fst _ _ hcomm)).trans (P.total.res_id x.1.1)
            · exact C.pbLift_snd _ _ _
    · have hpc := (φ.comp i).down.proj_compat x
      dsimp only [descentRestriction, bgPshGrpd, pbBundleHom, pbBundle] at hpc ⊢
      exact hpc.symm
  · intro ψ' hψ'
    apply congrArg ULift.up
    apply bundleIso_ext
    intro V p
    apply (Classical.choose_spec (hgl p)).2 (ψ'.down.toHom.app p)
    intro i
    have hcomp := congrArg (fun d => ((d.comp i).down.toHom.app
      ⟨(P.total.res (C.pbFst (P.proj.app p) (𝒰.mor i)) p, C.pbSnd (P.proj.app p) (𝒰.mor i)),
        by dsimp only; have hn := P.proj.natural (C.pbFst (P.proj.app p) (𝒰.mor i)) p
           dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm (P.proj.app p) (𝒰.mor i))⟩).1.1) hψ'
    dsimp only [descentRestriction, bgPshGrpd, pbBundleHom] at hcomp
    exact (ψ'.down.toHom.natural (C.pbFst (P.proj.app p) (𝒰.mor i)) p).symm.trans hcomp

/-- A glued section over `V` for a descent datum `d` of principal `G`-bundles over `𝒰`. -/
private structure GluedSec {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) (V : C.Obj) where
  base : C.Hom V N
  sec : ∀ i : 𝒰.Idx, (d.obj i).total.sec (C.pbObj base (𝒰.mor i))
  proj_eq : ∀ i : 𝒰.Idx, (d.obj i).proj.app (sec i) = C.pbSnd base (𝒰.mor i)
  compat : ∀ i j : 𝒰.Idx,
    let W := C.pbObj (C.pbFst base (𝒰.mor i)) (C.pbFst base (𝒰.mor j))
    let p1 := C.pbFst (C.pbFst base (𝒰.mor i)) (C.pbFst base (𝒰.mor j))
    let p2 := C.pbSnd (C.pbFst base (𝒰.mor i)) (C.pbFst base (𝒰.mor j))
    let m : C.Hom W (C.pbObj (𝒰.mor i) (𝒰.mor j)) :=
      C.pbLift (C.comp (C.pbSnd base (𝒰.mor i)) p1) (C.comp (C.pbSnd base (𝒰.mor j)) p2)
        (pb_double_comm base (𝒰.mor i) (𝒰.mor j))
    (((d.trans i j).down.toHom.app
      ⟨((d.obj j).total.res p2 (sec j), m), by
        dsimp only; have hn := (d.obj j).proj.natural p2 (sec j)
        dsimp only [yoneda] at hn
        exact hn.trans ((congrArg (fun u => C.comp u p2) (proj_eq j)).trans (C.pbLift_snd _ _ _).symm)⟩).1.1) =
      (d.obj i).total.res p1 (sec i)

private theorem gluedSec_ext {C : Site} {hSub : IsSubcanonical C} {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    {d : DescentDatum (bgPshGrpd hSub G) 𝒰} {V : C.Obj}
    {x y : GluedSec hSub d V} (hb : x.base = y.base)
    (hs : ∀ i, HEq (x.sec i) (y.sec i)) : x = y := by
  cases x with | mk bx sx px cx =>
  cases y with | mk by_ sy py cy =>
  dsimp only at hb hs
  subst hb
  congr
  funext i
  exact eq_of_heq (hs i)

private def gluedSecRes {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) {V W : C.Obj}
    (f : C.Hom W V) (x : GluedSec hSub d V) : GluedSec hSub d W where
  base := C.comp x.base f
  sec i :=
    let l : C.Hom (C.pbObj (C.comp x.base f) (𝒰.mor i)) (C.pbObj x.base (𝒰.mor i)) :=
      C.pbLift (C.comp f (C.pbFst (C.comp x.base f) (𝒰.mor i)))
        (C.pbSnd (C.comp x.base f) (𝒰.mor i)) (by rw [← C.comp_assoc, C.pb_comm])
    (d.obj i).total.res l (x.sec i)
  proj_eq i := by
    have hn := (d.obj i).proj.natural
      (C.pbLift (C.comp f (C.pbFst (C.comp x.base f) (𝒰.mor i)))
        (C.pbSnd (C.comp x.base f) (𝒰.mor i)) (by rw [← C.comp_assoc, C.pb_comm]))
      (x.sec i)
    dsimp only [yoneda] at hn
    rw [hn, x.proj_eq i, C.pbLift_snd]
  compat i j := by
    let p1 := C.pbFst (C.pbFst (C.comp x.base f) (𝒰.mor i)) (C.pbFst (C.comp x.base f) (𝒰.mor j))
    let p2 := C.pbSnd (C.pbFst (C.comp x.base f) (𝒰.mor i)) (C.pbFst (C.comp x.base f) (𝒰.mor j))
    let q1 := C.pbFst (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j))
    let q2 := C.pbSnd (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j))
    let l1 : C.Hom (C.pbObj (C.comp x.base f) (𝒰.mor i)) (C.pbObj x.base (𝒰.mor i)) :=
      C.pbLift (C.comp f (C.pbFst (C.comp x.base f) (𝒰.mor i)))
        (C.pbSnd (C.comp x.base f) (𝒰.mor i)) (by rw [← C.comp_assoc, C.pb_comm])
    let l2 : C.Hom (C.pbObj (C.comp x.base f) (𝒰.mor j)) (C.pbObj x.base (𝒰.mor j)) :=
      C.pbLift (C.comp f (C.pbFst (C.comp x.base f) (𝒰.mor j)))
        (C.pbSnd (C.comp x.base f) (𝒰.mor j)) (by rw [← C.comp_assoc, C.pb_comm])
    let k : C.Hom (C.pbObj (C.pbFst (C.comp x.base f) (𝒰.mor i)) (C.pbFst (C.comp x.base f) (𝒰.mor j)))
        (C.pbObj (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j))) :=
      C.pbLift (C.comp l1 p1) (C.comp l2 p2) (by
        rw [← C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, C.pbLift_fst,
            C.comp_assoc, C.comp_assoc, C.pb_comm])
    let arg0 : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.sec
        (C.pbObj (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j))) :=
      ⟨((d.obj j).total.res q2 (x.sec j),
        C.pbLift (C.comp (C.pbSnd x.base (𝒰.mor i)) q1) (C.comp (C.pbSnd x.base (𝒰.mor j)) q2)
          (pb_double_comm x.base (𝒰.mor i) (𝒰.mor j))),
        by dsimp only; have hn := (d.obj j).proj.natural q2 (x.sec j)
           dsimp only [yoneda] at hn
           exact hn.trans ((congrArg (fun u => C.comp u q2) (x.proj_eq j)).trans (C.pbLift_snd _ _ _).symm)⟩
    have hnat := (d.trans i j).down.toHom.natural k arg0
    have hres_arg :
        (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res k arg0 =
        ⟨((d.obj j).total.res p2 ((d.obj j).total.res l2 (x.sec j)),
          C.pbLift (C.comp (C.pbSnd (C.comp x.base f) (𝒰.mor i)) p1)
            (C.comp (C.pbSnd (C.comp x.base f) (𝒰.mor j)) p2)
            (pb_double_comm (C.comp x.base f) (𝒰.mor i) (𝒰.mor j))),
          by dsimp only
             have hn := (d.obj j).proj.natural p2 ((d.obj j).total.res l2 (x.sec j))
             have hn2 := (d.obj j).proj.natural l2 (x.sec j)
             dsimp only [yoneda] at hn hn2
             rw [hn, hn2, x.proj_eq j, C.pbLift_snd]
             exact (C.pbLift_snd _ _ _).symm⟩ := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · dsimp only [pbBundle, pbTotal, arg0]; rw [← (d.obj j).total.res_comp, C.pbLift_snd, (d.obj j).total.res_comp]
      · dsimp only [pbBundle, pbTotal, arg0]
        apply C.pbLift_uniq
        · rw [C.pbLift_fst, ← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, C.pbLift_snd]
        · rw [C.pbLift_snd, ← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, C.pbLift_snd]
    have hnat1 : ((d.trans i j).down.toHom.app ((pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res k arg0)).1.1 =
        (d.obj i).total.res k (((d.trans i j).down.toHom.app arg0).1.1) := congrArg (fun z => z.1.1) hnat
    dsimp only at *
    rw [← hres_arg, hnat1]
    dsimp only [pbBundle, pbTotal, arg0]
    rw [x.compat i j, ← (d.obj i).total.res_comp, C.pbLift_fst, (d.obj i).total.res_comp]

private theorem pb_res_heq {C : Site} {F : Presheaf C} {N U V₁ V₂ : C.Obj}
    {f₁ f₂ : C.Hom U N} {g : C.Hom V₁ N} (hf : f₁ = f₂)
    {k₁ : C.Hom (C.pbObj f₁ g) V₂} {k₂ : C.Hom (C.pbObj f₂ g) V₂}
    (hk : HEq k₁ k₂) (x : F.sec V₂) :
    HEq (F.res k₁ x) (F.res k₂ x) := by
  subst hf
  rw [eq_of_heq hk]

private theorem pbLift_id_heq {C : Site} {V N U : C.Obj} {b a : C.Hom V N} (hb : b = a)
    (u : C.Hom U N) (hcomm : C.comp a (C.comp (C.id V) (C.pbFst b u)) = C.comp u (C.pbSnd b u)) :
    HEq (C.pbLift (C.comp (C.id V) (C.pbFst b u)) (C.pbSnd b u) hcomm) (C.id (C.pbObj a u)) := by
  subst hb
  apply heq_of_eq
  apply C.pbLift_uniq
  · rw [C.pbLift_fst, C.id_comp, C.comp_id]
  · rw [C.pbLift_snd, C.comp_id]

private theorem pbLift_comp_heq {C : Site} {U V W N T : C.Obj}
    {a : C.Hom U N} (g : C.Hom V U) (f : C.Hom W V) (u : C.Hom T N)
    {b1 b2 : C.Hom W N} (hb : b1 = b2)
    (h1 : C.comp a (C.comp (C.comp g f) (C.pbFst b2 u)) = C.comp u (C.pbSnd b2 u))
    (h2 : C.comp (C.comp a g) (C.comp f (C.pbFst b1 u)) = C.comp u (C.pbSnd b1 u))
    (h3 : C.comp a (C.comp g (C.pbFst (C.comp a g) u)) = C.comp u (C.pbSnd (C.comp a g) u)) :
    HEq (C.comp (C.pbLift (C.comp g (C.pbFst (C.comp a g) u)) (C.pbSnd (C.comp a g) u) h3)
          (C.pbLift (C.comp f (C.pbFst b1 u)) (C.pbSnd b1 u) h2))
        (C.pbLift (C.comp (C.comp g f) (C.pbFst b2 u)) (C.pbSnd b2 u) h1) := by
  subst hb
  apply heq_of_eq
  apply C.pbLift_uniq
  · rw [C.pbLift_fst, ← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, ← C.comp_assoc]
  · rw [C.pbLift_snd, ← C.comp_assoc, C.pbLift_snd, C.pbLift_snd]

private theorem gluedSecRes_id {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) {V : C.Obj} (x : GluedSec hSub d V) :
    gluedSecRes hSub d (C.id V) x = x := by
  apply gluedSec_ext (C.comp_id x.base)
  intro i
  dsimp only [gluedSecRes]
  exact (pb_res_heq (C.comp_id x.base) (pbLift_id_heq (C.comp_id x.base) (𝒰.mor i) _) (x.sec i)).trans
    (heq_of_eq ((d.obj i).total.res_id (x.sec i)))

private theorem gluedSecRes_comp {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) {U V W : C.Obj}
    (f : C.Hom W V) (g : C.Hom V U) (x : GluedSec hSub d U) :
    gluedSecRes hSub d f (gluedSecRes hSub d g x) = gluedSecRes hSub d (C.comp g f) x := by
  apply gluedSec_ext (C.comp_assoc x.base g f)
  intro i
  dsimp only [gluedSecRes]
  rw [← (d.obj i).total.res_comp]
  exact pb_res_heq (C.comp_assoc x.base g f)
    (pbLift_comp_heq g f (𝒰.mor i) (C.comp_assoc x.base g f) _ _ _) (x.sec i)

private theorem pb_glued_mor_heq {C : Site} {N U V Z : C.Obj}
    {b1 b2 : C.Hom V N} (hb : b1 = b2) (u : C.Hom U N)
    (kab : C.Hom Z V) (m1 m2 : C.Hom Z U) (hm : m1 = m2)
    (h1 : C.comp b1 kab = C.comp u m1) (h2 : C.comp b2 kab = C.comp u m2) :
    HEq (C.pbLift kab m1 h1) (C.pbLift kab m2 h2) := by
  subst hb; subst hm; exact heq_of_eq rfl

private theorem pb_res_heq2 {C : Site} {F : Presheaf C} {N V U Z : C.Obj}
    {b1 b2 : C.Hom V N} (hb : b1 = b2) (u : C.Hom U N)
    {f1 : C.Hom Z (C.pbObj b1 u)} {f2 : C.Hom Z (C.pbObj b2 u)}
    {u1 : F.sec (C.pbObj b1 u)} {u2 : F.sec (C.pbObj b2 u)}
    (hf : HEq f1 f2) (hu : HEq u1 u2) : F.res f1 u1 = F.res f2 u2 := by
  subst hb; rw [eq_of_heq hf, eq_of_heq hu]

private theorem pb_l0_comp_id_heq {C : Site} {W N U V : C.Obj}
    {h : C.Hom W N} (v : C.Hom V W) (u : C.Hom U N)
    {ba sa : C.Hom V N} (hba : ba = C.comp h v) (hsa : ba = sa)
    (h1 : C.comp sa (C.pbSnd (C.pbFst h u) v) = C.comp u (C.comp (C.pbSnd h u) (C.pbFst (C.pbFst h u) v)))
    (h2 : C.comp h (C.comp v (C.pbFst ba u)) = C.comp u (C.pbSnd ba u)) :
    let l0 : C.Hom (C.pbObj ba u) (C.pbObj (C.pbFst h u) v) :=
      C.pbLift (C.pbLift (C.comp v (C.pbFst ba u)) (C.pbSnd ba u) h2) (C.pbFst ba u) (C.pbLift_fst _ _ h2)
    HEq (C.comp (C.pbLift (C.pbSnd (C.pbFst h u) v) (C.comp (C.pbSnd h u) (C.pbFst (C.pbFst h u) v)) h1) l0)
        (C.id (C.pbObj sa u)) := by
  subst hsa; subst hba
  apply heq_of_eq
  apply C.pbLift_uniq
  · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_snd, C.comp_id]
  · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_fst, C.pbLift_snd, C.comp_id]

private def gluedTotalPsh {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) : Presheaf C where
  sec := GluedSec hSub d
  res := gluedSecRes hSub d
  res_id := gluedSecRes_id hSub d
  res_comp f g x := (gluedSecRes_comp hSub d f g x).symm

private theorem gluedTotal_isSheaf {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) :
    IsSheaf (gluedTotalPsh hSub d) := by
  intro W 𝒱 h𝒱 s hmatch
  have hb_match : ∀ a b, C.comp (s a).base (C.pbFst (𝒱.mor a) (𝒱.mor b)) =
      C.comp (s b).base (C.pbSnd (𝒱.mor a) (𝒱.mor b)) :=
    fun a b => congrArg GluedSec.base (hmatch a b)
  rcases hSub N 𝒱 h𝒱 (fun a => (s a).base) hb_match with ⟨h, hh, hh_uniq⟩
  change C.Hom W N at h
  dsimp only [yoneda] at hh
  have hcomm_la : ∀ (i : 𝒰.Idx) (a : 𝒱.Idx),
      C.comp (s a).base (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) =
      C.comp (𝒰.mor i) (C.comp (C.pbSnd h (𝒰.mor i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a))) := by
    intro i a
    rw [← hh a, C.comp_assoc, ← C.pb_comm (C.pbFst h (𝒰.mor i)) (𝒱.mor a),
        ← C.comp_assoc, C.pb_comm h (𝒰.mor i), C.comp_assoc]
  have hsec_gl : ∀ i : 𝒰.Idx,
      ∃ ti : (d.obj i).total.sec (C.pbObj h (𝒰.mor i)),
        (∀ a : 𝒱.Idx,
          let l : C.Hom (C.pbObj (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) (C.pbObj (s a).base (𝒰.mor i)) :=
            C.pbLift (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor a))
              (C.comp (C.pbSnd h (𝒰.mor i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)))
              (hcomm_la i a)
          (d.obj i).total.res (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) ti =
            (d.obj i).total.res l ((s a).sec i)) ∧
        (∀ ti' : (d.obj i).total.sec (C.pbObj h (𝒰.mor i)),
          (∀ a : 𝒱.Idx,
            let l : C.Hom (C.pbObj (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) (C.pbObj (s a).base (𝒰.mor i)) :=
              C.pbLift (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor a))
                (C.comp (C.pbSnd h (𝒰.mor i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)))
                (hcomm_la i a)
            (d.obj i).total.res (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) ti' =
              (d.obj i).total.res l ((s a).sec i)) → ti' = ti) := by
    intro i
    let 𝒲 := pullbackCoverFamily (C.pbFst h (𝒰.mor i)) 𝒱
    have h𝒲 : C.IsCover 𝒲 := C.isCover_pullback _ 𝒱 h𝒱
    let l : ∀ a : 𝒱.Idx, C.Hom (𝒲.dom a) (C.pbObj (s a).base (𝒰.mor i)) := fun a =>
      C.pbLift (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor a))
        (C.comp (C.pbSnd h (𝒰.mor i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)))
        (hcomm_la i a)
    have hsm : ∀ a b,
        (d.obj i).total.res (C.pbFst (𝒲.mor a) (𝒲.mor b)) ((d.obj i).total.res (l a) ((s a).sec i)) =
        (d.obj i).total.res (C.pbSnd (𝒲.mor a) (𝒲.mor b)) ((d.obj i).total.res (l b) ((s b).sec i)) := by
      intro a b
      let Z := C.pbObj (𝒲.mor a) (𝒲.mor b)
      let q1 := C.pbFst (𝒲.mor a) (𝒲.mor b)
      let q2 := C.pbSnd (𝒲.mor a) (𝒲.mor b)
      let kab : C.Hom Z (C.pbObj (𝒱.mor a) (𝒱.mor b)) :=
        C.pbLift (C.comp (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) q1)
          (C.comp (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor b)) q2)
          (pb_double_comm (C.pbFst h (𝒰.mor i)) (𝒱.mor a) (𝒱.mor b))
      have hr_a : C.comp (C.comp (s a).base (C.pbFst (𝒱.mor a) (𝒱.mor b))) kab =
          C.comp (𝒰.mor i) (C.comp (C.pbSnd h (𝒰.mor i)) (C.comp (𝒲.mor a) q1)) := by
        exact (C.comp_assoc _ _ _).trans ((congrArg (C.comp (s a).base) (C.pbLift_fst _ _ _)).trans ((C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u q1) (hcomm_la i a)).trans ((C.comp_assoc _ _ _).trans (congrArg (C.comp (𝒰.mor i)) (C.comp_assoc _ _ _))))))
      have hr_b : C.comp (C.comp (s b).base (C.pbSnd (𝒱.mor a) (𝒱.mor b))) kab =
          C.comp (𝒰.mor i) (C.comp (C.pbSnd h (𝒰.mor i)) (C.comp (𝒲.mor b) q2)) := by
        exact (C.comp_assoc _ _ _).trans ((congrArg (C.comp (s b).base) (C.pbLift_snd _ _ _)).trans ((C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u q2) (hcomm_la i b)).trans ((C.comp_assoc _ _ _).trans (congrArg (C.comp (𝒰.mor i)) (C.comp_assoc _ _ _))))))
      let ra : C.Hom Z (C.pbObj (C.comp (s a).base (C.pbFst (𝒱.mor a) (𝒱.mor b))) (𝒰.mor i)) :=
        C.pbLift kab (C.comp (C.pbSnd h (𝒰.mor i)) (C.comp (𝒲.mor a) q1)) hr_a
      let rb : C.Hom Z (C.pbObj (C.comp (s b).base (C.pbSnd (𝒱.mor a) (𝒱.mor b))) (𝒰.mor i)) :=
        C.pbLift kab (C.comp (C.pbSnd h (𝒰.mor i)) (C.comp (𝒲.mor b) q2)) hr_b
      have hma : (d.obj i).total.res q1 ((d.obj i).total.res (l a) ((s a).sec i)) =
          (d.obj i).total.res ra ((gluedSecRes hSub d (C.pbFst (𝒱.mor a) (𝒱.mor b)) (s a)).sec i) := by
        dsimp only [gluedSecRes]
        rw [← (d.obj i).total.res_comp, ← (d.obj i).total.res_comp]
        congr 1; apply C.pbLift_uniq
        · exact (C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u q1) (C.pbLift_fst _ _ _)).trans
            ((C.pbLift_fst _ _ _).symm.trans ((congrArg (fun u => C.comp (C.pbFst (𝒱.mor a) (𝒱.mor b)) u) (C.pbLift_fst _ _ _).symm).trans
              ((C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u ra) (C.pbLift_fst _ _ _).symm).trans (C.comp_assoc _ _ _))))))
        · exact (C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u q1) (C.pbLift_snd _ _ _)).trans
            ((C.comp_assoc _ _ _).trans ((C.pbLift_snd _ _ _).symm.trans
              ((congrArg (fun u => C.comp u ra) (C.pbLift_snd _ _ _).symm).trans (C.comp_assoc _ _ _)))))
      have hmb : (d.obj i).total.res q2 ((d.obj i).total.res (l b) ((s b).sec i)) =
          (d.obj i).total.res rb ((gluedSecRes hSub d (C.pbSnd (𝒱.mor a) (𝒱.mor b)) (s b)).sec i) := by
        dsimp only [gluedSecRes]
        rw [← (d.obj i).total.res_comp, ← (d.obj i).total.res_comp]
        congr 1; apply C.pbLift_uniq
        · exact (C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u q2) (C.pbLift_fst _ _ _)).trans
            ((C.pbLift_snd _ _ _).symm.trans ((congrArg (fun u => C.comp (C.pbSnd (𝒱.mor a) (𝒱.mor b)) u) (C.pbLift_fst _ _ _).symm).trans
              ((C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u rb) (C.pbLift_fst _ _ _).symm).trans (C.comp_assoc _ _ _))))))
        · exact (C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u q2) (C.pbLift_snd _ _ _)).trans
            ((C.comp_assoc _ _ _).trans ((C.pbLift_snd _ _ _).symm.trans
              ((congrArg (fun u => C.comp u rb) (C.pbLift_snd _ _ _).symm).trans (C.comp_assoc _ _ _)))))
      rw [hma, hmb]
      have hm_eq : C.comp (C.pbSnd h (𝒰.mor i)) (C.comp (𝒲.mor a) q1) =
          C.comp (C.pbSnd h (𝒰.mor i)) (C.comp (𝒲.mor b) q2) :=
        congrArg (C.comp (C.pbSnd h (𝒰.mor i))) (C.pb_comm (𝒲.mor a) (𝒲.mor b))
      have hsec_eq : HEq ((gluedSecRes hSub d (C.pbFst (𝒱.mor a) (𝒱.mor b)) (s a)).sec i)
          ((gluedSecRes hSub d (C.pbSnd (𝒱.mor a) (𝒱.mor b)) (s b)).sec i) := by
        have hm : gluedSecRes hSub d (C.pbFst (𝒱.mor a) (𝒱.mor b)) (s a) =
            gluedSecRes hSub d (C.pbSnd (𝒱.mor a) (𝒱.mor b)) (s b) := hmatch a b
        rw [hm]
      exact pb_res_heq2 (hb_match a b) (𝒰.mor i)
        (pb_glued_mor_heq (hb_match a b) (𝒰.mor i) kab _ _ hm_eq hr_a hr_b) hsec_eq
    exact (d.obj i).total.isSheaf 𝒲 h𝒲 (fun a => (d.obj i).total.res (l a) ((s a).sec i)) hsm
  let t : ∀ i : 𝒰.Idx, (d.obj i).total.sec (C.pbObj h (𝒰.mor i)) := fun i => Classical.choose (hsec_gl i)
  have ht : ∀ i a,
      (d.obj i).total.res (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) (t i) =
        (d.obj i).total.res
          (C.pbLift (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor a))
            (C.comp (C.pbSnd h (𝒰.mor i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)))
            (hcomm_la i a))
          ((s a).sec i) :=
    fun i => (Classical.choose_spec (hsec_gl i)).1
  have ht_proj : ∀ i : 𝒰.Idx, (d.obj i).proj.app (t i) = C.pbSnd h (𝒰.mor i) := fun i => by
    let 𝒲 := pullbackCoverFamily (C.pbFst h (𝒰.mor i)) 𝒱
    apply subcanonical_uniq hSub 𝒲 (C.isCover_pullback _ 𝒱 h𝒱)
    intro (a : 𝒱.Idx)
    have hn := (d.obj i).proj.natural (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) (t i)
    dsimp only [yoneda] at hn
    change C.comp ((d.obj i).proj.app (t i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) =
      C.comp (C.pbSnd h (𝒰.mor i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a))
    rw [← hn, ht i a]
    have hn2 := (d.obj i).proj.natural (C.pbLift (C.pbSnd (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) (C.comp (C.pbSnd h (𝒰.mor i)) (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a))) (hcomm_la i a)) ((s a).sec i)
    dsimp only [yoneda] at hn2
    rw [hn2, (s a).proj_eq i, C.pbLift_snd]
  let glued : GluedSec hSub d W :=
    { base := h
      sec := t
      proj_eq := ht_proj
      compat := fun i j => by
        let Pij := C.pbObj (C.pbFst h (𝒰.mor i)) (C.pbFst h (𝒰.mor j))
        let p1 := C.pbFst (C.pbFst h (𝒰.mor i)) (C.pbFst h (𝒰.mor j))
        let p2 := C.pbSnd (C.pbFst h (𝒰.mor i)) (C.pbFst h (𝒰.mor j))
        let toW : C.Hom Pij W := C.comp (C.pbFst h (𝒰.mor i)) p1
        let 𝒲 := pullbackCoverFamily toW 𝒱
        apply sheaf_uniq (d.obj i).total 𝒲 (C.isCover_pullback toW 𝒱 h𝒱)
        intro (a : 𝒱.Idx)
        let Z := C.pbObj toW (𝒱.mor a)
        let qW := C.pbFst toW (𝒱.mor a)
        let qV := C.pbSnd toW (𝒱.mor a)
        have hli_c : C.comp (s a).base qV = C.comp (𝒰.mor i) (C.comp (C.pbSnd h (𝒰.mor i)) (C.comp p1 qW)) := by
          rw [← hh a, C.comp_assoc, ← C.pb_comm toW (𝒱.mor a)]
          dsimp only [toW]
          rw [← C.comp_assoc, ← C.comp_assoc, C.pb_comm h (𝒰.mor i), C.comp_assoc, C.comp_assoc]
        have hlj_c : C.comp (s a).base qV = C.comp (𝒰.mor j) (C.comp (C.pbSnd h (𝒰.mor j)) (C.comp p2 qW)) :=
          calc C.comp (s a).base qV
              = C.comp (C.comp h (𝒱.mor a)) qV := congrArg (fun u => C.comp u qV) (hh a).symm
            _ = C.comp h (C.comp (𝒱.mor a) qV) := C.comp_assoc h (𝒱.mor a) qV
            _ = C.comp h (C.comp toW qW) := congrArg (C.comp h) (C.pb_comm toW (𝒱.mor a)).symm
            _ = C.comp h (C.comp (C.comp (C.pbFst h (𝒰.mor j)) p2) qW) :=
                congrArg (fun u => C.comp h (C.comp u qW)) (C.pb_comm (C.pbFst h (𝒰.mor i)) (C.pbFst h (𝒰.mor j)))
            _ = C.comp (C.comp h (C.pbFst h (𝒰.mor j))) (C.comp p2 qW) := by rw [C.comp_assoc, C.comp_assoc]
            _ = C.comp (C.comp (𝒰.mor j) (C.pbSnd h (𝒰.mor j))) (C.comp p2 qW) :=
                congrArg (fun u => C.comp u (C.comp p2 qW)) (C.pb_comm h (𝒰.mor j))
            _ = C.comp (𝒰.mor j) (C.comp (C.pbSnd h (𝒰.mor j)) (C.comp p2 qW)) := C.comp_assoc _ _ _
        let li : C.Hom Z (C.pbObj (s a).base (𝒰.mor i)) :=
          C.pbLift qV (C.comp (C.pbSnd h (𝒰.mor i)) (C.comp p1 qW)) hli_c
        let lj : C.Hom Z (C.pbObj (s a).base (𝒰.mor j)) :=
          C.pbLift qV (C.comp (C.pbSnd h (𝒰.mor j)) (C.comp p2 qW)) hlj_c
        let ka : C.Hom Z (C.pbObj (C.pbFst (s a).base (𝒰.mor i)) (C.pbFst (s a).base (𝒰.mor j))) :=
          C.pbLift li lj (by dsimp only [li, lj]; rw [C.pbLift_fst, C.pbLift_fst])
        have hti : (d.obj i).total.res qW ((d.obj i).total.res p1 (t i)) =
            (d.obj i).total.res li ((s a).sec i) := by
          have hki_c : C.comp (C.pbFst h (𝒰.mor i)) (C.comp p1 qW) = C.comp (𝒱.mor a) qV :=
            (C.comp_assoc (C.pbFst h (𝒰.mor i)) p1 qW).symm.trans (C.pb_comm toW (𝒱.mor a))
          let ki : C.Hom Z (C.pbObj (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) := C.pbLift (C.comp p1 qW) qV hki_c
          rw [← (d.obj i).total.res_comp, ← C.pbLift_fst (C.comp p1 qW) qV hki_c,
              (d.obj i).total.res_comp, ht i a, ← (d.obj i).total.res_comp]
          congr 1; apply C.pbLift_uniq
          · dsimp only [li]; rw [C.pbLift_fst, ← C.comp_assoc, C.pbLift_fst, C.pbLift_snd]
          · dsimp only [li]; rw [C.pbLift_snd, ← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_fst]
        have htj : (d.obj j).total.res qW ((d.obj j).total.res p2 (t j)) =
            (d.obj j).total.res lj ((s a).sec j) := by
          have hkj_c : C.comp (C.pbFst h (𝒰.mor j)) (C.comp p2 qW) = C.comp (𝒱.mor a) qV := by
            rw [← C.comp_assoc, ← C.pb_comm (C.pbFst h (𝒰.mor i)) (C.pbFst h (𝒰.mor j))]
            exact C.pb_comm toW (𝒱.mor a)
          let kj : C.Hom Z (C.pbObj (C.pbFst h (𝒰.mor j)) (𝒱.mor a)) := C.pbLift (C.comp p2 qW) qV hkj_c
          rw [← (d.obj j).total.res_comp, ← C.pbLift_fst (C.comp p2 qW) qV hkj_c,
              (d.obj j).total.res_comp, ht j a, ← (d.obj j).total.res_comp]
          congr 1; apply C.pbLift_uniq
          · dsimp only [lj]; rw [C.pbLift_fst, ← C.comp_assoc, C.pbLift_fst, C.pbLift_snd]
          · dsimp only [lj]; rw [C.pbLift_snd, ← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_fst]
        let arg1 : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.sec Pij :=
          ⟨((d.obj j).total.res p2 (t j),
            C.pbLift (C.comp (C.pbSnd h (𝒰.mor i)) p1) (C.comp (C.pbSnd h (𝒰.mor j)) p2)
              (pb_double_comm h (𝒰.mor i) (𝒰.mor j))),
            by dsimp only; have hn := (d.obj j).proj.natural p2 (t j)
               dsimp only [yoneda] at hn
               exact hn.trans ((congrArg (fun u => C.comp u p2) (ht_proj j)).trans (C.pbLift_snd _ _ _).symm)⟩
        let arg2 : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.sec
            (C.pbObj (C.pbFst (s a).base (𝒰.mor i)) (C.pbFst (s a).base (𝒰.mor j))) :=
          ⟨((d.obj j).total.res (C.pbSnd (C.pbFst (s a).base (𝒰.mor i)) (C.pbFst (s a).base (𝒰.mor j))) ((s a).sec j),
            C.pbLift
              (C.comp (C.pbSnd (s a).base (𝒰.mor i)) (C.pbFst (C.pbFst (s a).base (𝒰.mor i)) (C.pbFst (s a).base (𝒰.mor j))))
              (C.comp (C.pbSnd (s a).base (𝒰.mor j)) (C.pbSnd (C.pbFst (s a).base (𝒰.mor i)) (C.pbFst (s a).base (𝒰.mor j))))
              (pb_double_comm (s a).base (𝒰.mor i) (𝒰.mor j))),
            by dsimp only
               have hn := (d.obj j).proj.natural (C.pbSnd (C.pbFst (s a).base (𝒰.mor i)) (C.pbFst (s a).base (𝒰.mor j))) ((s a).sec j)
               dsimp only [yoneda] at hn
               exact hn.trans ((congrArg (fun u => C.comp u _) ((s a).proj_eq j)).trans (C.pbLift_snd _ _ _).symm)⟩
        have hnat1 := (d.trans i j).down.toHom.natural qW arg1
        have hnat2 := (d.trans i j).down.toHom.natural ka arg2
        have heq_in :
            (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res qW arg1 =
            (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res ka arg2 := by
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · change (d.obj j).total.res qW ((d.obj j).total.res p2 (t j)) =
              (d.obj j).total.res ka ((d.obj j).total.res _ ((s a).sec j))
            rw [htj, ← (d.obj j).total.res_comp]; dsimp only [ka]; rw [C.pbLift_snd]
          · change C.comp arg1.1.2 qW = C.comp arg2.1.2 ka
            apply C.pbLift_uniq
            · dsimp only [arg1, arg2, ka, li]
              rw [← C.comp_assoc, C.pbLift_fst, ← C.comp_assoc, C.pbLift_fst,
                  C.comp_assoc (C.pbSnd (s a).base (𝒰.mor i)), C.pbLift_fst, C.pbLift_snd, C.comp_assoc]
            · dsimp only [arg1, arg2, ka, lj]
              rw [← C.comp_assoc, C.pbLift_snd, ← C.comp_assoc, C.pbLift_snd,
                  C.comp_assoc (C.pbSnd (s a).base (𝒰.mor j)), C.pbLift_snd, C.pbLift_snd, C.comp_assoc]
        have h1 : ((d.trans i j).down.toHom.app ((pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res qW arg1)).1.1 =
            (d.obj i).total.res qW (((d.trans i j).down.toHom.app arg1).1.1) := congrArg (fun z => z.1.1) hnat1
        have h2 : ((d.trans i j).down.toHom.app ((pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res ka arg2)).1.1 =
            (d.obj i).total.res ka (((d.trans i j).down.toHom.app arg2).1.1) := congrArg (fun z => z.1.1) hnat2
        change (d.obj i).total.res qW (((d.trans i j).down.toHom.app arg1).1.1) =
          (d.obj i).total.res qW ((d.obj i).total.res p1 (t i))
        rw [← h1, heq_in, h2, (s a).compat i j, ← (d.obj i).total.res_comp]
        dsimp only [ka]; rw [C.pbLift_fst, hti] }
  refine ⟨glued, fun a => ?_, fun y hy => ?_⟩
  · apply gluedSec_ext (hh a)
    intro i
    dsimp only [gluedSecRes, glued]
    have h0_c : C.comp h (C.comp (𝒱.mor a) (C.pbFst (C.comp h (𝒱.mor a)) (𝒰.mor i))) =
        C.comp (𝒰.mor i) (C.pbSnd (C.comp h (𝒱.mor a)) (𝒰.mor i)) :=
      (C.comp_assoc h (𝒱.mor a) _).symm.trans (C.pb_comm (C.comp h (𝒱.mor a)) (𝒰.mor i))
    let l0 : C.Hom (C.pbObj (C.comp h (𝒱.mor a)) (𝒰.mor i)) (C.pbObj (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) :=
      C.pbLift
        (C.pbLift (C.comp (𝒱.mor a) (C.pbFst (C.comp h (𝒱.mor a)) (𝒰.mor i)))
          (C.pbSnd (C.comp h (𝒱.mor a)) (𝒰.mor i)) h0_c)
        (C.pbFst (C.comp h (𝒱.mor a)) (𝒰.mor i))
        (C.pbLift_fst _ _ h0_c)
    have hres1 : (d.obj i).total.res
        (C.pbLift (C.comp (𝒱.mor a) (C.pbFst (C.comp h (𝒱.mor a)) (𝒰.mor i)))
          (C.pbSnd (C.comp h (𝒱.mor a)) (𝒰.mor i)) h0_c)
        (t i) =
        (d.obj i).total.res l0 ((d.obj i).total.res (C.pbFst (C.pbFst h (𝒰.mor i)) (𝒱.mor a)) (t i)) := by
      rw [← (d.obj i).total.res_comp]; dsimp only [l0]; rw [C.pbLift_fst]
    dsimp only [gluedTotalPsh, gluedSecRes]; rw [hres1, ht i a, ← (d.obj i).total.res_comp]
    have hcomp_id := pb_l0_comp_id_heq (𝒱.mor a) (𝒰.mor i) rfl (hh a) (hcomm_la i a) h0_c
    exact (pb_res_heq (hh a) hcomp_id ((s a).sec i)).trans (heq_of_eq ((d.obj i).total.res_id ((s a).sec i)))
  · have hyb : y.base = h := hh_uniq y.base (fun a => congrArg GluedSec.base (hy a))
    apply gluedSec_ext hyb
    intro i
    cases y with | mk by_ sy py cy =>
    dsimp only at hyb hy
    subst hyb
    apply heq_of_eq
    apply (Classical.choose_spec (hsec_gl i)).2
    intro a
    have hya : HEq ((gluedSecRes hSub d (𝒱.mor a) ⟨by_, sy, py, cy⟩).sec i) ((s a).sec i) := by
      have hm : gluedSecRes hSub d (𝒱.mor a) ⟨by_, sy, py, cy⟩ = s a := hy a
      rw [hm]
    have hcomm_a' : C.comp (C.comp by_ (𝒱.mor a)) (C.pbSnd (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a)) =
        C.comp (𝒰.mor i) (C.comp (C.pbSnd by_ (𝒰.mor i)) (C.pbFst (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a))) := by
      rw [C.comp_assoc, ← C.pb_comm (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a),
          ← C.comp_assoc, C.pb_comm by_ (𝒰.mor i), C.comp_assoc]
    let la' : C.Hom (C.pbObj (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a)) (C.pbObj (C.comp by_ (𝒱.mor a)) (𝒰.mor i)) :=
      C.pbLift (C.pbSnd (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a))
        (C.comp (C.pbSnd by_ (𝒰.mor i)) (C.pbFst (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a))) hcomm_a'
    have heq_r : (d.obj i).total.res la' ((gluedSecRes hSub d (𝒱.mor a) ⟨by_, sy, py, cy⟩).sec i) =
        (d.obj i).total.res
          (C.pbLift (C.pbSnd (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a))
            (C.comp (C.pbSnd by_ (𝒰.mor i)) (C.pbFst (C.pbFst by_ (𝒰.mor i)) (𝒱.mor a)))
            (hcomm_la i a))
          ((s a).sec i) :=
      pb_res_heq2 (hh a) (𝒰.mor i)
        (pb_glued_mor_heq (hh a) (𝒰.mor i) _ _ _ rfl hcomm_a' (hcomm_la i a)) hya
    refine Eq.trans ?_ heq_r
    dsimp only [gluedSecRes]
    rw [← (d.obj i).total.res_comp]
    congr 1; apply C.pbLift_uniq
    · exact ((C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u la') (C.pbLift_fst _ _ _)).trans
        ((C.comp_assoc _ _ _).trans ((congrArg (C.comp (𝒱.mor a)) (C.pbLift_fst _ _ _)).trans (C.pb_comm _ _).symm)))).symm
    · exact ((C.comp_assoc _ _ _).symm.trans ((congrArg (fun u => C.comp u la') (C.pbLift_snd _ _ _)).trans (C.pbLift_snd _ _ _))).symm


private noncomputable def gluedTotal {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) : Sheaf C where
  toPresheaf := gluedTotalPsh hSub d
  isSheaf := gluedTotal_isSheaf hSub d

private theorem gluedAct_compat {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) {U : C.Obj}
    (g : G.sec U) (x : GluedSec hSub d U) (i j : 𝒰.Idx) :
    let W := C.pbObj (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j))
    let p1 := C.pbFst (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j))
    let p2 := C.pbSnd (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j))
    let m : C.Hom W (C.pbObj (𝒰.mor i) (𝒰.mor j)) :=
      C.pbLift (C.comp (C.pbSnd x.base (𝒰.mor i)) p1) (C.comp (C.pbSnd x.base (𝒰.mor j)) p2)
        (pb_double_comm x.base (𝒰.mor i) (𝒰.mor j))
    (((d.trans i j).down.toHom.app
      ⟨((d.obj j).total.res p2 ((d.obj j).action.act (G.res (C.pbFst x.base (𝒰.mor j)) g) (x.sec j)), m), by
        dsimp only; have hn := (d.obj j).proj.natural p2 ((d.obj j).action.act (G.res (C.pbFst x.base (𝒰.mor j)) g) (x.sec j))
        dsimp only [yoneda] at hn
        rw [hn, (d.obj j).proj_act, x.proj_eq j, C.pbLift_snd]⟩).1.1) =
    (d.obj i).total.res p1 ((d.obj i).action.act (G.res (C.pbFst x.base (𝒰.mor i)) g) (x.sec i)) := by
  intro W p1 p2 m
  let g1 := G.res (C.comp (C.pbFst x.base (𝒰.mor i)) p1) g
  have hg12 : g1 = G.res (C.comp (C.pbFst x.base (𝒰.mor j)) p2) g :=
    congrArg (fun u => G.res u g) (C.pb_comm (C.pbFst x.base (𝒰.mor i)) (C.pbFst x.base (𝒰.mor j)))
  have hact1 : (d.obj i).total.res p1 ((d.obj i).action.act (G.res (C.pbFst x.base (𝒰.mor i)) g) (x.sec i)) =
      (d.obj i).action.act g1 ((d.obj i).total.res p1 (x.sec i)) := by
    rw [(d.obj i).action.res_act, ← G.res_comp]
  have hact2 : (d.obj j).total.res p2 ((d.obj j).action.act (G.res (C.pbFst x.base (𝒰.mor j)) g) (x.sec j)) =
      (d.obj j).action.act g1 ((d.obj j).total.res p2 (x.sec j)) := by
    rw [(d.obj j).action.res_act, ← G.res_comp, ← hg12]
  let y : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.sec W :=
    ⟨((d.obj j).total.res p2 (x.sec j), m), by
      have hn := (d.obj j).proj.natural p2 (x.sec j)
      dsimp only [yoneda] at hn; rw [hn, x.proj_eq j, C.pbLift_snd]⟩
  have harg : (⟨((d.obj j).total.res p2 ((d.obj j).action.act (G.res (C.pbFst x.base (𝒰.mor j)) g) (x.sec j)), m),
      by dsimp only; have hn := (d.obj j).proj.natural p2 ((d.obj j).action.act (G.res (C.pbFst x.base (𝒰.mor j)) g) (x.sec j))
         dsimp only [yoneda] at hn; rw [hn, (d.obj j).proj_act, x.proj_eq j, C.pbLift_snd]⟩ :
      (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.sec W) =
      (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).action.act g1 y :=
    Subtype.ext (Prod.ext hact2 rfl)
  have heq_g : ((d.trans i j).down.toHom.app ((pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).action.act g1 y)).1.1 =
      (d.obj i).action.act g1 ((d.trans i j).down.toHom.app y).1.1 :=
    congrArg (fun z => z.1.1) ((d.trans i j).down.equivar g1 y)
  have hstep := congrArg (fun u => ((d.trans i j).down.toHom.app u).1.1) harg
  exact hstep.trans (heq_g.trans ((congrArg ((d.obj i).action.act g1) (x.compat i j)).trans hact1.symm))

private def gluedAct {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) {U : C.Obj}
    (g : G.sec U) (x : GluedSec hSub d U) : GluedSec hSub d U where
  base := x.base
  sec i := (d.obj i).action.act (G.res (C.pbFst x.base (𝒰.mor i)) g) (x.sec i)
  proj_eq i := by rw [(d.obj i).proj_act, x.proj_eq i]
  compat i j := gluedAct_compat hSub d g x i j

private noncomputable def gluedAction {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) :
    PresheafAction G.toGroupPresheaf (gluedTotal hSub d).toPresheaf where
  act := gluedAct hSub d
  one_act x := gluedSec_ext rfl (fun i => heq_of_eq (by
    dsimp only [gluedAct]; rw [G.res_one, (d.obj i).action.one_act]))
  mul_act g₁ g₂ x := gluedSec_ext rfl (fun i => heq_of_eq (by
    dsimp only [gluedAct]; rw [G.res_mul, (d.obj i).action.mul_act]))
  res_act f g x := gluedSec_ext rfl (fun i => heq_of_eq (by
    dsimp only [gluedTotal, gluedTotalPsh, gluedSecRes, gluedAct]
    rw [(d.obj i).action.res_act, ← G.res_comp, C.pbLift_fst, G.res_comp]))

private theorem gluedFreeTrans {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N} (h𝒰 : C.IsCover 𝒰)
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) {V : C.Obj}
    (x y : (gluedTotal hSub d).sec V) (hxy : x.base = y.base) :
    ∃ g : G.sec V, (gluedAction hSub d).act g x = y ∧
      ∀ g' : G.sec V, (gluedAction hSub d).act g' x = y → g' = g := by
  cases x with | mk bx sx px cx =>
  cases y with | mk by_ sy py cy =>
  dsimp only at hxy; subst hxy
  let 𝒱 := pullbackCoverFamily bx 𝒰
  have h𝒱 : C.IsCover 𝒱 := C.isCover_pullback bx 𝒰 h𝒰
  have hloc : ∀ i : 𝒰.Idx, ∃ g : G.sec (𝒱.dom i),
      (d.obj i).action.act g (sx i) = sy i ∧
      ∀ g' : G.sec (𝒱.dom i), (d.obj i).action.act g' (sx i) = sy i → g' = g :=
    fun i => (d.obj i).free_trans (sx i) (sy i) ((px i).trans (py i).symm)
  let gs : ∀ i : 𝒰.Idx, G.sec (𝒱.dom i) := fun i => Classical.choose (hloc i)
  have hgs : ∀ i, (d.obj i).action.act (gs i) (sx i) = sy i := fun i => (Classical.choose_spec (hloc i)).1
  have hgs_match : ∀ i j, G.res (C.pbFst (𝒱.mor i) (𝒱.mor j)) (gs i) =
      G.res (C.pbSnd (𝒱.mor i) (𝒱.mor j)) (gs j) := by
    intro i j
    let p1 := C.pbFst (C.pbFst bx (𝒰.mor i)) (C.pbFst bx (𝒰.mor j))
    let p2 := C.pbSnd (C.pbFst bx (𝒰.mor i)) (C.pbFst bx (𝒰.mor j))
    have h1 : (d.obj i).action.act (G.res p1 (gs i)) ((d.obj i).total.res p1 (sx i)) =
        (d.obj i).total.res p1 (sy i) :=
      ((d.obj i).action.res_act p1 (gs i) (sx i)).symm.trans (congrArg ((d.obj i).total.res p1) (hgs i))
    have h2 : (d.obj i).action.act (G.res p2 (gs j)) ((d.obj i).total.res p1 (sx i)) =
        (d.obj i).total.res p1 (sy i) := by
      let m := C.pbLift (C.comp (C.pbSnd bx (𝒰.mor i)) p1) (C.comp (C.pbSnd bx (𝒰.mor j)) p2)
        (by rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc, C.pb_comm,
                ← C.comp_assoc, C.pb_comm, C.comp_assoc])
      let yx : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.sec _ :=
        ⟨((d.obj j).total.res p2 (sx j), m), by
          have hn := (d.obj j).proj.natural p2 (sx j)
          dsimp only [yoneda] at hn; rw [hn, px j, C.pbLift_snd]⟩
      let yy : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.sec _ :=
        ⟨((d.obj j).total.res p2 (sy j), m), by
          have hn := (d.obj j).proj.natural p2 (sy j)
          dsimp only [yoneda] at hn; rw [hn, py j, C.pbLift_snd]⟩
      have hact_y : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).action.act (G.res p2 (gs j)) yx = yy :=
        Subtype.ext (Prod.ext (((d.obj j).action.res_act p2 (gs j) (sx j)).symm.trans
          (congrArg ((d.obj j).total.res p2) (hgs j))) rfl)
      have heq : ((d.trans i j).down.toHom.app ((pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).action.act (G.res p2 (gs j)) yx)).1.1 =
          (d.obj i).action.act (G.res p2 (gs j)) ((d.trans i j).down.toHom.app yx).1.1 :=
        congrArg (fun z => z.1.1) ((d.trans i j).down.equivar (G.res p2 (gs j)) yx)
      exact (congrArg ((d.obj i).action.act (G.res p2 (gs j))) (cx i j).symm).trans
        (heq.symm.trans ((congrArg (fun u => ((d.trans i j).down.toHom.app u).1.1) hact_y).trans (cy i j)))
    rcases (d.obj i).free_trans ((d.obj i).total.res p1 (sx i)) ((d.obj i).total.res p1 (sy i))
      (by have h1' := (d.obj i).proj.natural p1 (sx i); have h2' := (d.obj i).proj.natural p1 (sy i)
          dsimp only [yoneda] at h1' h2'; rw [h1', h2', px i, py i]) with ⟨g₀, _, hg₀⟩
    exact (hg₀ _ h1).trans (hg₀ _ h2).symm
  rcases G.isSheaf 𝒱 h𝒱 gs hgs_match with ⟨g, hg, hg_uniq⟩
  refine ⟨g, gluedSec_ext rfl (fun i => heq_of_eq (by
    dsimp only [gluedAction, gluedAct]; exact (congrArg (fun u => (d.obj i).action.act u (sx i)) (hg i)).trans (hgs i))),
    fun g' hg' => ?_⟩
  apply hg_uniq
  intro i
  have hsec_eq : ∀ {x y : GluedSec hSub d V}, x = y → HEq (x.sec i) (y.sec i) := fun h => by subst h; rfl
  have hi : (d.obj i).action.act (G.res (C.pbFst bx (𝒰.mor i)) g') (sx i) = sy i := eq_of_heq (hsec_eq hg')
  exact (Classical.choose_spec (hloc i)).2 (G.res (C.pbFst bx (𝒰.mor i)) g') hi

private theorem gluedLocallyNonempty {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N} (h𝒰 : C.IsCover 𝒰)
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) :
    ∃ 𝒲 : CoverFamily C.toCatWithPB N, C.IsCover 𝒲 ∧
      ∀ a : 𝒲.Idx, ∃ x : (gluedTotal hSub d).sec (𝒲.dom a), x.base = 𝒲.mor a := by
  let 𝒱 : ∀ i : 𝒰.Idx, CoverFamily C.toCatWithPB (𝒰.dom i) := fun i =>
    Classical.choose (d.obj i).locally_nonempty
  have h𝒱 : ∀ i : 𝒰.Idx, C.IsCover (𝒱 i) := fun i =>
    (Classical.choose_spec (d.obj i).locally_nonempty).1
  have hsec : ∀ (i : 𝒰.Idx) (a : (𝒱 i).Idx),
      ∃ t : (d.obj i).total.sec ((𝒱 i).dom a), (d.obj i).proj.app t = (𝒱 i).mor a := fun i a =>
    (Classical.choose_spec (d.obj i).locally_nonempty).2 a
  let 𝒲 : CoverFamily C.toCatWithPB N :=
    { Idx := Σ i : 𝒰.Idx, (𝒱 i).Idx
      dom := fun ⟨i, a⟩ => (𝒱 i).dom a
      mor := fun ⟨i, a⟩ => C.comp (𝒰.mor i) ((𝒱 i).mor a) }
  refine ⟨𝒲, C.isCover_comp 𝒰 𝒱 h𝒰 h𝒱, fun ⟨i, a⟩ => ?_⟩
  let ti : (d.obj i).total.sec ((𝒱 i).dom a) := Classical.choose (hsec i a)
  have hti : (d.obj i).proj.app ti = (𝒱 i).mor a := Classical.choose_spec (hsec i a)
  let h := C.comp (𝒰.mor i) ((𝒱 i).mor a)
  let mkSec : ∀ j : 𝒰.Idx, (d.obj j).total.sec (C.pbObj h (𝒰.mor j)) := fun j =>
    let m : C.Hom (C.pbObj h (𝒰.mor j)) (C.pbObj (𝒰.mor j) (𝒰.mor i)) :=
      C.pbLift (C.pbSnd h (𝒰.mor j)) (C.comp ((𝒱 i).mor a) (C.pbFst h (𝒰.mor j)))
        (by rw [← C.comp_assoc]; exact (C.pb_comm h (𝒰.mor j)).symm)
    ((d.trans j i).down.toHom.app
      ⟨((d.obj i).total.res (C.pbFst h (𝒰.mor j)) ti, m), by
        have hn := (d.obj i).proj.natural (C.pbFst h (𝒰.mor j)) ti
        dsimp only [yoneda] at hn
        rw [hn, hti, C.pbLift_snd]⟩).1.1
  have hmk_proj : ∀ j : 𝒰.Idx, (d.obj j).proj.app (mkSec j) = C.pbSnd h (𝒰.mor j) := fun j => by
    dsimp only [mkSec]
    let mj : C.Hom (C.pbObj h (𝒰.mor j)) (C.pbObj (𝒰.mor j) (𝒰.mor i)) :=
      C.pbLift (C.pbSnd h (𝒰.mor j)) (C.comp ((𝒱 i).mor a) (C.pbFst h (𝒰.mor j)))
        (by rw [← C.comp_assoc]; exact (C.pb_comm h (𝒰.mor j)).symm)
    let argj : (pbBundle hSub (C.pbSnd (𝒰.mor j) (𝒰.mor i)) (d.obj i)).total.sec (C.pbObj h (𝒰.mor j)) :=
      ⟨((d.obj i).total.res (C.pbFst h (𝒰.mor j)) ti, mj), by
        have hn := (d.obj i).proj.natural (C.pbFst h (𝒰.mor j)) ti
        dsimp only [yoneda] at hn; rw [hn, hti, C.pbLift_snd]⟩
    have h1 := ((d.trans j i).down.toHom.app argj).2
    have h2 := (d.trans j i).down.proj_compat argj
    exact h1.trans ((congrArg (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor i))) h2).trans (C.pbLift_fst _ _ _))
  refine ⟨{
    base := h
    sec := mkSec
    proj_eq := hmk_proj
    compat := fun j k => by
      let W := C.pbObj (C.pbFst h (𝒰.mor j)) (C.pbFst h (𝒰.mor k))
      let p1 := C.pbFst (C.pbFst h (𝒰.mor j)) (C.pbFst h (𝒰.mor k))
      let p2 := C.pbSnd (C.pbFst h (𝒰.mor j)) (C.pbFst h (𝒰.mor k))
      let mjk : C.Hom W (C.pbObj (𝒰.mor j) (𝒰.mor k)) :=
        C.pbLift (C.comp (C.pbSnd h (𝒰.mor j)) p1) (C.comp (C.pbSnd h (𝒰.mor k)) p2)
          (by rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc, C.pb_comm,
                  ← C.comp_assoc, C.pb_comm, C.comp_assoc])
      let mki : C.Hom W (C.pbObj (𝒰.mor k) (𝒰.mor i)) :=
        C.pbLift (C.comp (C.pbSnd h (𝒰.mor k)) p2)
          (C.comp ((𝒱 i).mor a) (C.comp (C.pbFst h (𝒰.mor k)) p2))
          (by rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc, C.comp_assoc])
      let m3 : C.Hom W (tripleOverlap 𝒰 j k i) :=
        C.pbLift mjk mki (by rw [C.pbLift_snd, C.pbLift_fst])
      let x3 : (pbBundle hSub (C.comp (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (tripleQ23 𝒰 j k i)) (d.obj i)).total.sec W :=
        ⟨((d.obj i).total.res (C.comp (C.pbFst h (𝒰.mor k)) p2) ti, m3), by
          have hn := (d.obj i).proj.natural (C.comp (C.pbFst h (𝒰.mor k)) p2) ti
          dsimp only [yoneda] at hn
          rw [hn, hti, C.comp_assoc, C.pbLift_snd, C.pbLift_snd]⟩
      have hcoc := congrArg (fun u => (u.down.toHom.app x3).1.1) (d.cocycle j k i)
      have hpull_gen : ∀ {j' k' : 𝒰.Idx} {A : C.Obj} (q : C.Hom (tripleOverlap 𝒰 j k i) A)
          (g₁ : C.Hom A (𝒰.dom j')) (g₂ : C.Hom A (𝒰.dom k'))
          (φ : ULift (BundleIso (pbBundle hSub g₂ (d.obj k')) (pbBundle hSub g₁ (d.obj j'))))
          (y : (pbBundle hSub (C.comp g₂ q) (d.obj k')).total.sec W),
          ((PshGrpd.pullHom (bgPshGrpd hSub G) q g₁ g₂ φ).down.toHom.app y).1 =
          ((φ.down.toHom.app ⟨(y.1.1, C.comp q y.1.2), by rw [y.2, C.comp_assoc]⟩).1.1, y.1.2) := by
        intro j' k' A q g₁ g₂ φ y
        have hci := bundleIso_comp_inv ((bgPshGrpd hSub G).resComp q g₁ (d.obj j')).down
          ((pbBundleHom hSub q φ.down).toHom.app (((bgPshGrpd hSub G).resComp q g₂ (d.obj k')).down.toHom.app y))
        have h1 := congrArg (fun u => u.1.1.1.1) hci
        have h2 := congrArg (fun u => u.1.2) hci
        exact Prod.ext h1 h2
      have hstep1 := hpull_gen (tripleQ23 𝒰 j k i) (C.pbFst (𝒰.mor k) (𝒰.mor i))
        (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (d.trans k i) x3
      have hstep2 := bg_eqRes_app hSub
        (C.pb_comm (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (C.pbFst (𝒰.mor k) (𝒰.mor i))).symm (d.obj k)
        ((PshGrpd.pullHom (bgPshGrpd hSub G) (tripleQ23 𝒰 j k i) (C.pbFst (𝒰.mor k) (𝒰.mor i))
          (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (d.trans k i)).down.toHom.app x3)
      have hstep3 := hpull_gen (tripleQ12 𝒰 j k i) (C.pbFst (𝒰.mor j) (𝒰.mor k))
        (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (d.trans j k)
        (((bgPshGrpd hSub G).eqRes (C.pb_comm (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (C.pbFst (𝒰.mor k) (𝒰.mor i))).symm (d.obj k)).down.toHom.app
          ((PshGrpd.pullHom (bgPshGrpd hSub G) (tripleQ23 𝒰 j k i) (C.pbFst (𝒰.mor k) (𝒰.mor i))
            (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (d.trans k i)).down.toHom.app x3))
      have hLHS_eq : (((bgPshGrpd hSub G).pullHom (tripleQ12 𝒰 j k i) (C.pbFst (𝒰.mor j) (𝒰.mor k))
          (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (d.trans j k)).down.toHom.app
          (((bgPshGrpd hSub G).eqRes (C.pb_comm (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (C.pbFst (𝒰.mor k) (𝒰.mor i))).symm (d.obj k)).down.toHom.app
            (((bgPshGrpd hSub G).pullHom (tripleQ23 𝒰 j k i) (C.pbFst (𝒰.mor k) (𝒰.mor i))
              (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (d.trans k i)).down.toHom.app x3))).1.1 =
          ((d.trans j k).down.toHom.app
            ⟨((d.obj k).total.res p2 (mkSec k), mjk), by
              have hn := (d.obj k).proj.natural p2 (mkSec k)
              dsimp only [yoneda] at hn
              rw [hn, hmk_proj k, C.pbLift_snd]⟩).1.1 := by
        rw [congrArg Prod.fst hstep3]
        apply congrArg (fun u => ((d.trans j k).down.toHom.app u).1.1)
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rw [congrArg Prod.fst hstep2, congrArg Prod.fst hstep1]
          dsimp only [mkSec]
          have hnat := (d.trans k i).down.toHom.natural p2
            ⟨((d.obj i).total.res (C.pbFst h (𝒰.mor k)) ti,
              C.pbLift (C.pbSnd h (𝒰.mor k)) (C.comp ((𝒱 i).mor a) (C.pbFst h (𝒰.mor k)))
                (by rw [← C.comp_assoc]; exact (C.pb_comm h (𝒰.mor k)).symm)),
              by have hn := (d.obj i).proj.natural (C.pbFst h (𝒰.mor k)) ti
                 dsimp only [yoneda] at hn; rw [hn, hti, C.pbLift_snd]⟩
          have harg_ki : (⟨((d.obj i).total.res (C.comp (C.pbFst h (𝒰.mor k)) p2) ti, C.comp (tripleQ23 𝒰 j k i) m3),
              by have hn := (d.obj i).proj.natural (C.comp (C.pbFst h (𝒰.mor k)) p2) ti
                 dsimp only [yoneda] at hn
                 rw [hn, hti]
                 exact (C.pbLift_snd _ _ _).symm.trans (congrArg (C.comp (C.pbSnd (𝒰.mor k) (𝒰.mor i))) (C.pbLift_snd _ _ _).symm)⟩ :
              (pbBundle hSub (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (d.obj i)).total.sec W) =
              (pbBundle hSub (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (d.obj i)).total.res p2
                ⟨((d.obj i).total.res (C.pbFst h (𝒰.mor k)) ti,
                  C.pbLift (C.pbSnd h (𝒰.mor k)) (C.comp ((𝒱 i).mor a) (C.pbFst h (𝒰.mor k)))
                    (by rw [← C.comp_assoc]; exact (C.pb_comm h (𝒰.mor k)).symm)),
                  by have hn := (d.obj i).proj.natural (C.pbFst h (𝒰.mor k)) ti
                     dsimp only [yoneda] at hn; rw [hn, hti, C.pbLift_snd]⟩ := by
            apply Subtype.ext; refine Prod.ext ?_ ?_
            · exact (d.obj i).total.res_comp p2 (C.pbFst h (𝒰.mor k)) ti
            · dsimp only [pbBundle, pbTotal, m3]; rw [C.pbLift_snd]
              apply C.pbLift_uniq
              · rw [← C.comp_assoc, C.pbLift_fst, C.pbLift_fst]
              · rw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd, C.comp_assoc]
          exact (congrArg (fun u => ((d.trans k i).down.toHom.app u).1.1) harg_ki).trans (congrArg (fun z => z.1.1) hnat)
        · exact (congrArg (C.comp (tripleQ12 𝒰 j k i)) ((congrArg Prod.snd hstep2).trans (congrArg Prod.snd hstep1))).trans (C.pbLift_fst _ _ _)
      have he_i : C.comp (C.pbSnd (𝒰.mor k) (𝒰.mor i)) (tripleQ23 𝒰 j k i) =
          C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor i)) (tripleQ13 𝒰 j k i) := (C.pbLift_snd _ _ _).symm
      have he_j : C.comp (C.pbFst (𝒰.mor j) (𝒰.mor i)) (tripleQ13 𝒰 j k i) =
          C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ12 𝒰 j k i) := C.pbLift_fst _ _ _
      have hr1 := bg_eqRes_app hSub he_i (d.obj i) x3
      have hr2 := hpull_gen (tripleQ13 𝒰 j k i) (C.pbFst (𝒰.mor j) (𝒰.mor i))
        (C.pbSnd (𝒰.mor j) (𝒰.mor i)) (d.trans j i)
        (((bgPshGrpd hSub G).eqRes he_i (d.obj i)).down.toHom.app x3)
      have hr3 := bg_eqRes_app hSub he_j (d.obj j)
        (((bgPshGrpd hSub G).pullHom (tripleQ13 𝒰 j k i) (C.pbFst (𝒰.mor j) (𝒰.mor i))
          (C.pbSnd (𝒰.mor j) (𝒰.mor i)) (d.trans j i)).down.toHom.app
          (((bgPshGrpd hSub G).eqRes he_i (d.obj i)).down.toHom.app x3))
      have hRHS_eq : (((bgPshGrpd hSub G).eqRes he_j (d.obj j)).down.toHom.app
          (((bgPshGrpd hSub G).pullHom (tripleQ13 𝒰 j k i) (C.pbFst (𝒰.mor j) (𝒰.mor i))
            (C.pbSnd (𝒰.mor j) (𝒰.mor i)) (d.trans j i)).down.toHom.app
            (((bgPshGrpd hSub G).eqRes he_i (d.obj i)).down.toHom.app x3))).1.1 =
          (d.obj j).total.res p1 (mkSec j) := by
        have hnat := (d.trans j i).down.toHom.natural p1
          ⟨((d.obj i).total.res (C.pbFst h (𝒰.mor j)) ti,
            C.pbLift (C.pbSnd h (𝒰.mor j)) (C.comp ((𝒱 i).mor a) (C.pbFst h (𝒰.mor j)))
              (by rw [← C.comp_assoc]; exact (C.pb_comm h (𝒰.mor j)).symm)),
            by have hn := (d.obj i).proj.natural (C.pbFst h (𝒰.mor j)) ti
               dsimp only [yoneda] at hn; rw [hn, hti, C.pbLift_snd]⟩
        have harg_ji : (⟨((((bgPshGrpd hSub G).eqRes he_i (d.obj i)).down.toHom.app x3).1.1,
            C.comp (tripleQ13 𝒰 j k i) ((((bgPshGrpd hSub G).eqRes he_i (d.obj i)).down.toHom.app x3).1.2)),
            by rw [(((bgPshGrpd hSub G).eqRes he_i (d.obj i)).down.toHom.app x3).2, C.comp_assoc]⟩ :
            (pbBundle hSub (C.pbSnd (𝒰.mor j) (𝒰.mor i)) (d.obj i)).total.sec W) =
            (pbBundle hSub (C.pbSnd (𝒰.mor j) (𝒰.mor i)) (d.obj i)).total.res p1
              ⟨((d.obj i).total.res (C.pbFst h (𝒰.mor j)) ti,
                C.pbLift (C.pbSnd h (𝒰.mor j)) (C.comp ((𝒱 i).mor a) (C.pbFst h (𝒰.mor j)))
                  (by rw [← C.comp_assoc]; exact (C.pb_comm h (𝒰.mor j)).symm)),
                by have hn := (d.obj i).proj.natural (C.pbFst h (𝒰.mor j)) ti
                   dsimp only [yoneda] at hn; rw [hn, hti, C.pbLift_snd]⟩ := by
          apply Subtype.ext; refine Prod.ext ?_ ?_
          · exact (congrArg Prod.fst hr1).trans ((congrArg (fun u => (d.obj i).total.res u ti) (C.pb_comm _ _).symm).trans
              ((d.obj i).total.res_comp p1 (C.pbFst h (𝒰.mor j)) ti))
          · refine (congrArg (C.comp (tripleQ13 𝒰 j k i)) (congrArg Prod.snd hr1)).trans ?_
            dsimp only [pbBundle, pbTotal, x3, m3]
            apply C.pbLift_uniq
            · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, C.pbLift_fst,
                  ← C.comp_assoc, C.pbLift_fst]
            · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, C.pbLift_snd,
                  ← C.comp_assoc (C.pbSnd (𝒰.mor j) (𝒰.mor i)), C.pbLift_snd,
                  C.comp_assoc, C.pb_comm]
        exact (congrArg Prod.fst hr3).trans ((congrArg Prod.fst hr2).trans
          ((congrArg (fun u => ((d.trans j i).down.toHom.app u).1.1) harg_ji).trans
            (congrArg (fun z => z.1.1) hnat)))
      exact hLHS_eq.symm.trans (hcoc.trans hRHS_eq) }, rfl⟩

private noncomputable def gluedBundle {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N} (h𝒰 : C.IsCover 𝒰)
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) : PrincipalBundle G N where
  total := gluedTotal hSub d
  proj := { app := fun x => x.base, natural := fun _ _ => rfl }
  action := gluedAction hSub d
  proj_act _ _ := rfl
  free_trans x y hxy := gluedFreeTrans hSub h𝒰 d x y hxy
  locally_nonempty := gluedLocallyNonempty hSub h𝒰 d

private noncomputable def gluedBundleDescComp {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N} (h𝒰 : C.IsCover 𝒰)
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) (i : 𝒰.Idx) :
    BundleIso (pbBundle hSub (𝒰.mor i) (gluedBundle hSub h𝒰 d)) (d.obj i) where
  toHom :=
    { app := fun {V} x =>
        (d.obj i).total.res (C.pbLift (C.id V) x.1.2 ((C.comp_id _).trans x.2)) (x.1.1.sec i)
      natural := fun {U V} f x => by
        dsimp only [pbBundle, pbTotal, gluedBundle, gluedTotal, gluedTotalPsh, gluedSecRes]
        rw [← (d.obj i).total.res_comp, ← (d.obj i).total.res_comp]
        congr 1; apply C.pbLift_uniq
        · erw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, C.comp_id, ← C.comp_assoc, C.pbLift_fst, C.id_comp]
        · erw [← C.comp_assoc, C.pbLift_snd, C.pbLift_snd, ← C.comp_assoc, C.pbLift_snd] }
  proj_compat := fun {V} x => by
    have hn := (d.obj i).proj.natural (C.pbLift (C.id V) x.1.2 ((C.comp_id _).trans x.2)) (x.1.1.sec i)
    dsimp only [yoneda] at hn
    exact hn.trans ((congrArg (fun u => C.comp u _) (x.1.1.proj_eq i)).trans (C.pbLift_snd _ _ _))
  equivar := fun {V} g x => by
    dsimp only [pbBundle, gluedBundle, gluedAction, gluedAct]
    erw [(d.obj i).action.res_act, ← G.res_comp, C.pbLift_fst, G.res_id]

private noncomputable def gluedBundleDescIso {C : Site} (hSub : IsSubcanonical C) {G : GroupSheaf C}
    {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N} (h𝒰 : C.IsCover 𝒰)
    (d : DescentDatum (bgPshGrpd hSub G) 𝒰) :
    (descentGroupoid (bgPshGrpd hSub G) 𝒰).Hom
      ((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj (gluedBundle hSub h𝒰 d)) d where
  comp i := ⟨gluedBundleDescComp hSub h𝒰 d i⟩
  compat i j := by
    apply congrArg ULift.up
    apply bundleIso_ext
    intro V x
    let p : GluedSec hSub d V := x.1.1.1.1
    let m : C.Hom V (C.pbObj (𝒰.mor i) (𝒰.mor j)) := x.1.2
    have hpb : p.base = C.comp (𝒰.mor j) (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) m) :=
      x.1.1.2.trans (congrArg (C.comp (𝒰.mor j)) x.2)
    let l1 : C.Hom V (C.pbObj p.base (𝒰.mor i)) :=
      C.pbLift (C.id V) (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) m)
        (by rw [C.comp_id, hpb, ← C.comp_assoc, ← C.comp_assoc, C.pb_comm])
    let l2 : C.Hom V (C.pbObj p.base (𝒰.mor j)) :=
      C.pbLift (C.id V) (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) m)
        (by rw [C.comp_id, hpb])
    let l12 : C.Hom V (C.pbObj (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))) :=
      C.pbLift l1 l2 (by rw [C.pbLift_fst, C.pbLift_fst])
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · have hLHS : (((((bgPshGrpd hSub G).grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).comp (d.trans i j)
          ((bgPshGrpd hSub G).resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j))
            ⟨gluedBundleDescComp hSub h𝒰 d j⟩)).down.toHom.app x).1.1) =
          (d.obj i).total.res l1 (p.sec i) := by
        dsimp only [bgPshGrpd, bgGroupoid, bundleIsoComp, pbBundleHom]
        have hnat := (d.trans i j).down.toHom.natural l12
          ⟨((d.obj j).total.res (C.pbSnd (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))) (p.sec j),
            C.pbLift (C.comp (C.pbSnd p.base (𝒰.mor i)) (C.pbFst (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))))
              (C.comp (C.pbSnd p.base (𝒰.mor j)) (C.pbSnd (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))))
              (by rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc, C.pb_comm,
                      ← C.comp_assoc, C.pb_comm, C.comp_assoc])),
            by have hn := (d.obj j).proj.natural (C.pbSnd (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))) (p.sec j)
               dsimp only [yoneda] at hn; rw [hn, p.proj_eq j, C.pbLift_snd]⟩
        have harg : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res l12
            ⟨((d.obj j).total.res (C.pbSnd (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))) (p.sec j),
              C.pbLift (C.comp (C.pbSnd p.base (𝒰.mor i)) (C.pbFst (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))))
                (C.comp (C.pbSnd p.base (𝒰.mor j)) (C.pbSnd (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))))
                (by rw [← C.comp_assoc, ← C.pb_comm, C.comp_assoc, C.pb_comm,
                        ← C.comp_assoc, C.pb_comm, C.comp_assoc])),
              by have hn := (d.obj j).proj.natural (C.pbSnd (C.pbFst p.base (𝒰.mor i)) (C.pbFst p.base (𝒰.mor j))) (p.sec j)
                 dsimp only [yoneda] at hn; rw [hn, p.proj_eq j, C.pbLift_snd]⟩ =
            ⟨((d.obj j).total.res (C.pbLift (C.id V) x.1.1.1.2 ((C.comp_id _).trans x.1.1.2)) (p.sec j), m),
              by have hn := (d.obj j).proj.natural (C.pbLift (C.id V) x.1.1.1.2 ((C.comp_id _).trans x.1.1.2)) (p.sec j)
                 dsimp only [yoneda] at hn; exact hn.trans ((congrArg (fun u => C.comp u _) (p.proj_eq j)).trans ((C.pbLift_snd _ _ _).trans x.2))⟩ := by
          apply Subtype.ext; refine Prod.ext ?_ ?_
          · dsimp only [pbBundle, pbTotal]; rw [← (d.obj j).total.res_comp, C.pbLift_snd]
            congr 1; apply C.pbLift_uniq
            · erw [C.pbLift_fst, C.pbLift_fst]
            · erw [C.pbLift_snd, C.pbLift_snd]; exact x.2.symm
          · dsimp only [pbBundle, pbTotal]
            apply C.pbLift_uniq
            · rw [← C.comp_assoc, C.pbLift_fst, C.comp_assoc, C.pbLift_fst, C.pbLift_snd]
            · rw [← C.comp_assoc, C.pbLift_snd, C.comp_assoc, C.pbLift_snd, C.pbLift_snd]
        have h1 : ((d.trans i j).down.toHom.app ((pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j)).total.res l12 _)).1.1 =
            (d.obj i).total.res l12 ((d.trans i j).down.toHom.app _).1.1 :=
          congrArg (fun z => z.1.1) hnat
        have hstep := congrArg (fun u => ((d.trans i j).down.toHom.app u).1.1) harg.symm
        exact hstep.trans (h1.trans ((congrArg ((d.obj i).total.res l12) (p.compat i j)).trans
          (((d.obj i).total.res_comp l12 _ (p.sec i)).symm.trans (congrArg (fun u => (d.obj i).total.res u (p.sec i)) (C.pbLift_fst _ _ _)))))
      have hRHS : (((((bgPshGrpd hSub G).grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).comp
          ((bgPshGrpd hSub G).resHom (C.pbFst (𝒰.mor i) (𝒰.mor j))
            ⟨gluedBundleDescComp hSub h𝒰 d i⟩)
          (((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj (gluedBundle hSub h𝒰 d)).trans i j)).down.toHom.app x).1.1) =
          (d.obj i).total.res l1 (p.sec i) := by
        let y : (pbBundle hSub (C.comp (𝒰.mor j) (C.pbSnd (𝒰.mor i) (𝒰.mor j))) (gluedBundle hSub h𝒰 d)).total.sec V :=
          ⟨(p, m), hpb.trans (C.comp_assoc _ _ _).symm⟩
        have hinv_eq : (bundleIsoInv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) (gluedBundle hSub h𝒰 d)).down).toHom.app x = y := by
          apply bundleIso_inj ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) (gluedBundle hSub h𝒰 d)).down
          exact (bundleIso_comp_inv _ x).trans (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl x.2)) rfl))
        change (gluedBundleDescComp hSub h𝒰 d i).toHom.app
          (((bgPshGrpd hSub G).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) (gluedBundle hSub h𝒰 d)).down.toHom.app
            (((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm (gluedBundle hSub h𝒰 d)).down.toHom.app
              ((bundleIsoInv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) (gluedBundle hSub h𝒰 d)).down).toHom.app x))).1.1 = _
        rw [hinv_eq]
        have heq := bg_eqRes_app hSub (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm (gluedBundle hSub h𝒰 d) y
        have hp_eq : ((((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm (gluedBundle hSub h𝒰 d)).down.toHom.app y).1.1) = p :=
          congrArg Prod.fst heq
        have hm_eq : ((((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm (gluedBundle hSub h𝒰 d)).down.toHom.app y).1.2) = m :=
          congrArg Prod.snd heq
        revert hp_eq hm_eq
        generalize (((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm (gluedBundle hSub h𝒰 d)).down.toHom.app y) = z
        intro hp_eq hm_eq
        cases z with | mk pr hpr =>
        cases pr with | mk p' m' =>
        dsimp only at hp_eq hm_eq
        subst hp_eq; subst hm_eq; rfl
      exact hLHS.trans hRHS.symm
    · have h1 : ((d.trans i j).down.toHom.app ((pbBundleHom hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (gluedBundleDescComp hSub h𝒰 d j)).toHom.app x)).1.2 = x.1.2 :=
        (d.trans i j).down.proj_compat ((pbBundleHom hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (gluedBundleDescComp hSub h𝒰 d j)).toHom.app x)
      have hci := bundleIso_comp_inv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) (gluedBundle hSub h𝒰 d)).down x
      have h2 : ((bundleIsoInv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) (gluedBundle hSub h𝒰 d)).down).toHom.app x).1.2 = x.1.2 :=
        congrArg (fun u => u.1.2) hci
      have h3 := congrArg Prod.snd (bg_eqRes_app hSub (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm (gluedBundle hSub h𝒰 d)
        ((bundleIsoInv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) (gluedBundle hSub h𝒰 d)).down).toHom.app x))
      exact h1.trans (h3.trans h2).symm

private theorem bgPshGrpd_isStack {C : Site} (hSub : IsSubcanonical C) (G : GroupSheaf C) :
    IsStack (bgPshGrpd hSub G) := fun 𝒰 h𝒰 =>
  ⟨bg_descent_ff hSub G 𝒰 h𝒰, fun d => ⟨gluedBundle hSub h𝒰 d, ⟨gluedBundleDescIso hSub h𝒰 d⟩⟩⟩

/-! ### Čech Descent for `bunPshGrpd` (Factored via `bgPshGrpd_isStack`) -/

private noncomputable def forgetDescentDatum {C : Site} (hSub : IsSubcanonical C)
    {G : GroupSheaf C} {F : Sheaf C}
    {A : PresheafAction G.toGroupPresheaf F.toPresheaf} {N : C.Obj}
    {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum (bunPshGrpd hSub G F A) 𝒰) :
    DescentDatum (bgPshGrpd hSub G) 𝒰 where
  obj i := (d.obj i).bundle
  trans i j := ⟨(d.trans i j).down.toBundleIso⟩
  cocycle i j k := by
    have hc := d.cocycle i j k
    apply congrArg ULift.up
    apply bundleIso_ext
    intro V x
    have hx := congrArg (fun u => u.down.toHom.app x) hc
    -- Wait: pullHom and eqRes on bunPshGrpd have identical underlying toHom to bgPshGrpd!
    -- Verify by checking both sides match componentwise:
    have heq_bg_bun : ∀ {U W : C.Obj} {f g : C.Hom W U} (e : f = g) (P : EquivBundle G F A U)
        {Z : C.Obj} (y : (pbBundle hSub f P.bundle).total.sec Z),
        (((bgPshGrpd hSub G).eqRes e P.bundle).down.toHom.app y) =
        (((bunPshGrpd hSub G F A).eqRes e P).down.toHom.app y) := by
      intro U W f g e P Z y; cases e; rfl
    change ((PshGrpd.pullHom (bgPshGrpd hSub G) (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) ⟨(d.trans i j).down.toBundleIso⟩).down.toHom.app
        (((bgPshGrpd hSub G).eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (d.obj j).bundle).down.toHom.app
          ((PshGrpd.pullHom (bgPshGrpd hSub G) (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) ⟨(d.trans j k).down.toBundleIso⟩).down.toHom.app x))) =
      (((bgPshGrpd hSub G).eqRes (C.pbLift_fst _ _ _) (d.obj i).bundle).down.toHom.app
        ((PshGrpd.pullHom (bgPshGrpd hSub G) (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) ⟨(d.trans i k).down.toBundleIso⟩).down.toHom.app
          (((bgPshGrpd hSub G).eqRes (C.pbLift_snd _ _ _).symm (d.obj k).bundle).down.toHom.app x)))
    change ((PshGrpd.pullHom (bunPshGrpd hSub G F A) (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.trans i j)).down.toHom.app
        (((bunPshGrpd hSub G F A).eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (d.obj j)).down.toHom.app
          ((PshGrpd.pullHom (bunPshGrpd hSub G F A) (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (d.trans j k)).down.toHom.app x))) =
      (((bunPshGrpd hSub G F A).eqRes (C.pbLift_fst _ _ _) (d.obj i)).down.toHom.app
        ((PshGrpd.pullHom (bunPshGrpd hSub G F A) (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (d.trans i k)).down.toHom.app
          (((bunPshGrpd hSub G F A).eqRes (C.pbLift_snd _ _ _).symm (d.obj k)).down.toHom.app x))) at hx
    erw [heq_bg_bun, heq_bg_bun, heq_bg_bun]
    exact hx

private theorem bunPshGrpd_isStack {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf) :
    IsStack (bunPshGrpd hSub G F A) := by
  intro N 𝒰 h𝒰
  refine ⟨?_, ?_⟩
  · -- Fully faithful: forget mapF_compat, apply bg_descent_ff, verify mapF_compat via F.isSheaf
    intro P Q φ
    let φb : (descentGroupoid (bgPshGrpd hSub G) 𝒰).Hom
        ((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj P.bundle)
        ((descentRestriction (bgPshGrpd hSub G) 𝒰).mapObj Q.bundle) :=
      { comp := fun i => ⟨(φ.comp i).down.toBundleIso⟩
        compat := fun i j => by
          have hc := φ.compat i j
          apply congrArg ULift.up; apply bundleIso_ext; intro V x
          have hx := congrArg (fun u => u.down.toHom.app x) hc
          have heq_bg_bun : ∀ {U W : C.Obj} {f g : C.Hom W U} (e : f = g) (R : EquivBundle G F A U)
              {Z : C.Obj} (y : (pbBundle hSub f R.bundle).total.sec Z),
              (((bgPshGrpd hSub G).eqRes e R.bundle).down.toHom.app y) =
              (((bunPshGrpd hSub G F A).eqRes e R).down.toHom.app y) := by
            intro U W f g e R Z y; cases e; rfl
          change (((bgPshGrpd hSub G).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) Q.bundle).down.toHom.app
              (((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm Q.bundle).down.toHom.app
                ((bundleIsoInv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) Q.bundle).down).toHom.app
                  ((pbBundleHom hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (φ.comp j).down.toBundleIso).toHom.app x)))) =
            ((pbBundleHom hSub (C.pbFst (𝒰.mor i) (𝒰.mor j)) (φ.comp i).down.toBundleIso).toHom.app
              (((bgPshGrpd hSub G).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) P.bundle).down.toHom.app
                (((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P.bundle).down.toHom.app
                  ((bundleIsoInv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) P.bundle).down).toHom.app x))))
          change (((bunPshGrpd hSub G F A).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) Q).down.toHom.app
              (((bunPshGrpd hSub G F A).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm Q).down.toHom.app
                ((equivBundleIsoInv ((bunPshGrpd hSub G F A).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) Q).down).toHom.app
                  ((pbEquivBundleHom hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (φ.comp j).down).toHom.app x)))) =
            ((pbEquivBundleHom hSub (C.pbFst (𝒰.mor i) (𝒰.mor j)) (φ.comp i).down).toHom.app
              (((bunPshGrpd hSub G F A).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) P).down.toHom.app
                (((bunPshGrpd hSub G F A).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P).down.toHom.app
                  ((equivBundleIsoInv ((bunPshGrpd hSub G F A).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) P).down).toHom.app x)))) at hx
          erw [heq_bg_bun, heq_bg_bun]
          exact hx }
    rcases bg_descent_ff hSub G 𝒰 h𝒰 P.bundle Q.bundle φb with ⟨ψb, hψb, hψb_uniq⟩
    have hmapF : ∀ {V} (p : P.bundle.total.sec V), Q.mapF.app (ψb.down.toHom.app p) = P.mapF.app p := by
      intro V p
      let h := P.bundle.proj.app p
      let 𝒱 := pullbackCoverFamily h 𝒰
      apply sheaf_uniq F 𝒱 (C.isCover_pullback h 𝒰 h𝒰)
      intro i
      rw [← Q.mapF.natural, ← P.mapF.natural, ← ψb.down.toHom.natural]
      let locP : (pbBundle hSub (𝒰.mor i) P.bundle).total.sec (𝒱.dom i) :=
        ⟨(P.bundle.total.res (C.pbFst h (𝒰.mor i)) p, C.pbSnd h (𝒰.mor i)),
          by have hn := P.bundle.proj.natural (C.pbFst h (𝒰.mor i)) p
             dsimp only [yoneda] at hn; exact hn.trans (C.pb_comm h (𝒰.mor i))⟩
      have hi := congrArg (fun d => ((d.comp i).down.toHom.app locP).1.1) hψb
      dsimp only [descentRestriction, bgPshGrpd, pbBundleHom, φb] at hi
      change Q.mapF.app (ψb.down.toHom.app locP.1.1) = P.mapF.app locP.1.1
      rw [hi]
      exact (φ.comp i).down.mapF_compat locP
    let ψ : (bunGroupoid G F A N).Hom P Q := ⟨{ toBundleIso := ψb.down, mapF_compat := hmapF }⟩
    refine ⟨ψ, ?_, ?_⟩
    · apply descentHom_ext; intro i; apply congrArg ULift.up; apply equivBundleIso_ext; intro V x
      exact congrArg (fun d => (d.comp i).down.toHom.app x) hψb
    · intro ψ' hψ'
      apply congrArg ULift.up; apply equivBundleIso_ext; intro V p
      have hres_b : (descentRestriction (bgPshGrpd hSub G) 𝒰).mapHom ⟨ψ'.down.toBundleIso⟩ = φb := by
        apply descentHom_ext; intro i; apply congrArg ULift.up; apply bundleIso_ext; intro W x
        exact congrArg (fun d => (d.comp i).down.toHom.app x) hψ'
      exact congrArg (fun u => u.down.toHom.app p) (hψb_uniq ⟨ψ'.down.toBundleIso⟩ hres_b)
  · -- Essentially surjective: glue underlying bundle via gluedBundle, then glue mapF via F.isSheaf
    intro d
    let db := forgetDescentDatum hSub d
    let Pb := gluedBundle hSub h𝒰 db
    let ψb := gluedBundleDescIso hSub h𝒰 db
    have hmapF_gl : ∀ {V} (p : Pb.total.sec V),
        ∃ fx : F.sec V,
          (∀ i : 𝒰.Idx,
            F.res (C.pbFst p.base (𝒰.mor i)) fx = (d.obj i).mapF.app (p.sec i)) ∧
          (∀ fx' : F.sec V,
            (∀ i : 𝒰.Idx, F.res (C.pbFst p.base (𝒰.mor i)) fx' = (d.obj i).mapF.app (p.sec i)) →
            fx' = fx) := by
      intro V p
      let 𝒱 := pullbackCoverFamily p.base 𝒰
      have h𝒱 : C.IsCover 𝒱 := C.isCover_pullback p.base 𝒰 h𝒰
      have hmatch : ∀ i j,
          F.res (C.pbFst (𝒱.mor i) (𝒱.mor j)) ((d.obj i).mapF.app (p.sec i)) =
          F.res (C.pbSnd (𝒱.mor i) (𝒱.mor j)) ((d.obj j).mapF.app (p.sec j)) := by
        intro i j
        have h1 := ((d.obj i).mapF.natural (C.pbFst (𝒱.mor i) (𝒱.mor j)) (p.sec i)).symm
        have h2 := ((d.obj j).mapF.natural (C.pbSnd (𝒱.mor i) (𝒱.mor j)) (p.sec j)).symm
        let p1 := C.pbFst (𝒱.mor i) (𝒱.mor j)
        let p2 := C.pbSnd (𝒱.mor i) (𝒱.mor j)
        let m : C.Hom (C.pbObj (𝒱.mor i) (𝒱.mor j)) (C.pbObj (𝒰.mor i) (𝒰.mor j)) :=
          C.pbLift (C.comp (C.pbSnd p.base (𝒰.mor i)) p1) (C.comp (C.pbSnd p.base (𝒰.mor j)) p2)
            (pb_double_comm p.base (𝒰.mor i) (𝒰.mor j))
        let y : (pbBundle hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.obj j).bundle).total.sec (C.pbObj (𝒱.mor i) (𝒱.mor j)) :=
          ⟨((d.obj j).bundle.total.res p2 (p.sec j), m), by
            have hn := (d.obj j).bundle.proj.natural p2 (p.sec j)
            dsimp only [yoneda] at hn
            exact hn.trans ((congrArg (fun u => C.comp u p2) (p.proj_eq j)).trans (C.pbLift_snd _ _ _).symm)⟩
        have hc := congrArg (d.obj i).mapF.app (p.compat i j).symm
        have hm : (d.obj i).mapF.app ((d.trans i j).down.toHom.app y).1.1 =
            (d.obj j).mapF.app ((d.obj j).bundle.total.res p2 (p.sec j)) :=
          (d.trans i j).down.mapF_compat y
        exact h1.trans (hc.trans (hm.trans h2.symm))
      exact F.isSheaf 𝒱 h𝒱 (fun i => (d.obj i).mapF.app (p.sec i)) hmatch
    let gluedMapF : PresheafHom Pb.total.toPresheaf F.toPresheaf :=
      { app := fun p => Classical.choose (hmapF_gl p)
        natural := fun {U V} f p => by
          let 𝒱 := pullbackCoverFamily (C.comp p.base f) 𝒰
          apply sheaf_uniq F 𝒱 (C.isCover_pullback _ 𝒰 h𝒰)
          intro i
          change F.res (C.pbFst (Pb.total.res f p).base (𝒰.mor i)) (Classical.choose (hmapF_gl (Pb.total.res f p))) = _
          rw [(Classical.choose_spec (hmapF_gl (Pb.total.res f p))).1 i, ← F.res_comp]
          have hcomm_l : C.comp p.base (C.comp f (C.pbFst (C.comp p.base f) (𝒰.mor i))) =
              C.comp (𝒰.mor i) (C.pbSnd (C.comp p.base f) (𝒰.mor i)) :=
            (C.comp_assoc p.base f _).symm.trans (C.pb_comm (C.comp p.base f) (𝒰.mor i))
          let l : C.Hom (𝒱.dom i) (C.pbObj p.base (𝒰.mor i)) :=
            C.pbLift (C.comp f (C.pbFst (C.comp p.base f) (𝒰.mor i)))
              (C.pbSnd (C.comp p.base f) (𝒰.mor i)) hcomm_l
          change (d.obj i).mapF.app ((d.obj i).bundle.total.res l (p.sec i)) =
            F.res (C.comp f (C.pbFst (C.comp p.base f) (𝒰.mor i))) (Classical.choose (hmapF_gl p))
          have hlf : C.comp (C.pbFst p.base (𝒰.mor i)) l = C.comp f (C.pbFst (C.comp p.base f) (𝒰.mor i)) :=
            C.pbLift_fst _ _ hcomm_l
          erw [← hlf, F.res_comp, (Classical.choose_spec (hmapF_gl p)).1 i, ← (d.obj i).mapF.natural]; rfl }
    let P : EquivBundle G F A N :=
      { bundle := Pb
        mapF := gluedMapF
        mapF_equivar := fun {V} g p => by
          let 𝒱 := pullbackCoverFamily p.base 𝒰
          apply sheaf_uniq F 𝒱 (C.isCover_pullback p.base 𝒰 h𝒰)
          intro i
          change F.res (C.pbFst (Pb.action.act g p).base (𝒰.mor i)) (Classical.choose (hmapF_gl (Pb.action.act g p))) =
            F.res (C.pbFst p.base (𝒰.mor i)) (A.act g (Classical.choose (hmapF_gl p)))
          rw [(Classical.choose_spec (hmapF_gl (Pb.action.act g p))).1 i, A.res_act,
              (Classical.choose_spec (hmapF_gl p)).1 i]
          exact (d.obj i).mapF_equivar _ _ }
    refine ⟨P, ⟨{
      comp := fun i => ⟨{
        toBundleIso := (ψb.comp i).down
        mapF_compat := fun {V} x => by
          let l := C.pbLift (C.id V) x.1.2 ((C.comp_id _).trans x.2)
          have h1 := (d.obj i).mapF.natural l (x.1.1.sec i)
          have h2 := ((Classical.choose_spec (hmapF_gl x.1.1)).1 i).symm
          have h3 := (F.res_comp l (C.pbFst x.1.1.base (𝒰.mor i)) (Classical.choose (hmapF_gl x.1.1))).symm
          have h4 := congrArg (fun u => F.res u (Classical.choose (hmapF_gl x.1.1))) (C.pbLift_fst (C.id V) x.1.2 ((C.comp_id _).trans x.2))
          exact h1.trans ((congrArg (F.res l) h2).trans (h3.trans (h4.trans (F.res_id _)))) }⟩
      compat := fun i j => by
        apply congrArg ULift.up; apply equivBundleIso_ext; intro V x
        have hc := congrArg (fun u => u.down.toHom.app x) (ψb.compat i j)
        have heq_bun_bg : ∀ {U W : C.Obj} {f g : C.Hom W U} (e : f = g) (R : EquivBundle G F A U)
            {Z : C.Obj} (y : (pbBundle hSub f R.bundle).total.sec Z),
            (((bunPshGrpd hSub G F A).eqRes e R).down.toHom.app y) =
            (((bgPshGrpd hSub G).eqRes e R.bundle).down.toHom.app y) := by
          intro U W f g e R Z y; cases e; rfl
        change (d.trans i j).down.toHom.app ((pbBundleHom hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (ψb.comp j).down).toHom.app x) =
          (pbBundleHom hSub (C.pbFst (𝒰.mor i) (𝒰.mor j)) (ψb.comp i).down).toHom.app
            (((bunPshGrpd hSub G F A).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) P).down.toHom.app
              (((bunPshGrpd hSub G F A).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P).down.toHom.app
                ((equivBundleIsoInv ((bunPshGrpd hSub G F A).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) P).down).toHom.app x)))
        change (db.trans i j).down.toHom.app ((pbBundleHom hSub (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (ψb.comp j).down).toHom.app x) =
          (pbBundleHom hSub (C.pbFst (𝒰.mor i) (𝒰.mor j)) (ψb.comp i).down).toHom.app
            (((bgPshGrpd hSub G).resComp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i) Pb).down.toHom.app
              (((bgPshGrpd hSub G).eqRes (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm Pb).down.toHom.app
                ((bundleIsoInv ((bgPshGrpd hSub G).resComp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j) Pb).down).toHom.app x))) at hc
        erw [heq_bun_bg]
        exact hc }⟩⟩


/-! ## 5. Stackification `η : actionPshGrpd → bunPshGrpd` and 2-Categorical Universal Property -/

/-! ### 5A. General Groupoid, `PshGrpd`, and `IsStack` Helpers -/

private theorem grpd_cancel_left {Γ : Groupoid.{u}} {x y z : Γ.Obj}
    (h : Γ.Hom y z) {f g : Γ.Hom x y} (heq : Γ.comp h f = Γ.comp h g) : f = g := by
  have h1 := congrArg (Γ.comp (Γ.inv h)) heq
  rw [← Γ.comp_assoc, ← Γ.comp_assoc, Γ.inv_comp, Γ.id_comp, Γ.id_comp] at h1
  exact h1

private theorem grpd_cancel_right {Γ : Groupoid.{u}} {x y z : Γ.Obj}
    (h : Γ.Hom x y) {f g : Γ.Hom y z} (heq : Γ.comp f h = Γ.comp g h) : f = g := by
  have h1 := congrArg (fun u => Γ.comp u (Γ.inv h)) heq
  rw [Γ.comp_assoc, Γ.comp_assoc, Γ.comp_inv, Γ.comp_id, Γ.comp_id] at h1
  exact h1

private theorem grpd_inv_uniq {Γ : Groupoid.{u}} {x y : Γ.Obj} (f : Γ.Hom x y) (g : Γ.Hom y x)
    (h : Γ.comp f g = Γ.id y) : g = Γ.inv f :=
  grpd_cancel_left f (h.trans (Γ.comp_inv f).symm)

private theorem grpd_inv_id {Γ : Groupoid.{u}} (x : Γ.Obj) : Γ.inv (Γ.id x) = Γ.id x :=
  (grpd_inv_uniq (Γ.id x) (Γ.id x) (Γ.id_comp (Γ.id x))).symm

private theorem grpd_inv_comp {Γ : Groupoid.{u}} {x y z : Γ.Obj} (f : Γ.Hom y z) (g : Γ.Hom x y) :
    Γ.inv (Γ.comp f g) = Γ.comp (Γ.inv g) (Γ.inv f) :=
  (grpd_inv_uniq (Γ.comp f g) (Γ.comp (Γ.inv g) (Γ.inv f)) (by
    rw [Γ.comp_assoc, ← Γ.comp_assoc g, Γ.comp_inv, Γ.id_comp, Γ.comp_inv])).symm

private theorem grpd_inv_inv {Γ : Groupoid.{u}} {x y : Γ.Obj} (f : Γ.Hom x y) :
    Γ.inv (Γ.inv f) = f :=
  (grpd_inv_uniq (Γ.inv f) f (Γ.inv_comp f)).symm

private theorem pshGrpd_resHom_inv {C : Site} (K : PshGrpd.{u} C) {U V : C.Obj} (f : C.Hom V U)
    {x y : (K.grpd U).Obj} (φ : (K.grpd U).Hom x y) :
    K.resHom f ((K.grpd U).inv φ) = (K.grpd V).inv (K.resHom f φ) :=
  grpd_inv_uniq (K.resHom f φ) (K.resHom f ((K.grpd U).inv φ)) (by
    rw [← K.resHom_comp, (K.grpd U).comp_inv, K.resHom_id])

private theorem pshGrpdHom_mapHom_inv {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (Φ : PshGrpdHom H K) {U : C.Obj} {x y : (H.grpd U).Obj} (φ : (H.grpd U).Hom x y) :
    Φ.mapHom ((H.grpd U).inv φ) = (K.grpd U).inv (Φ.mapHom φ) :=
  grpd_inv_uniq (Φ.mapHom φ) (Φ.mapHom ((H.grpd U).inv φ)) (by
    rw [← Φ.mapHom_comp, (H.grpd U).comp_inv, Φ.mapHom_id])

private theorem pshGrpd_eqRes_rfl {C : Site} (K : PshGrpd.{u} C) {U V : C.Obj} (f : C.Hom V U)
    (x : (K.grpd U).Obj) : K.eqRes (rfl : f = f) x = (K.grpd V).id (K.resObj f x) := rfl

private theorem pshGrpd_eqRes_nat {C : Site} (K : PshGrpd.{u} C) {U V : C.Obj} {f g : C.Hom V U}
    (e : f = g) {x y : (K.grpd U).Obj} (φ : (K.grpd U).Hom x y) :
    (K.grpd V).comp (K.resHom g φ) (K.eqRes e x) =
    (K.grpd V).comp (K.eqRes e y) (K.resHom f φ) := by
  cases e
  simp only [pshGrpd_eqRes_rfl, (K.grpd V).comp_id, (K.grpd V).id_comp]

private theorem pshGrpd_eqRes_trans {C : Site} (K : PshGrpd.{u} C) {U V : C.Obj} {f g h : C.Hom V U}
    (e₁ : f = g) (e₂ : g = h) (x : (K.grpd U).Obj) :
    (K.grpd V).comp (K.eqRes e₂ x) (K.eqRes e₁ x) = K.eqRes (e₁.trans e₂) x := by
  cases e₁; cases e₂
  exact (K.grpd V).id_comp _

private theorem pshGrpd_eqRes_symm {C : Site} (K : PshGrpd.{u} C) {U V : C.Obj} {f g : C.Hom V U}
    (e : f = g) (x : (K.grpd U).Obj) :
    (K.grpd V).inv (K.eqRes e x) = K.eqRes e.symm x := by
  cases e; exact grpd_inv_id _

private theorem pshGrpdHom_mapRes_eq {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (Φ : PshGrpdHom H K) {U V : C.Obj} {f g : C.Hom V U} (e : f = g) (x : (H.grpd U).Obj) :
    (K.grpd V).comp (Φ.mapRes g x) (K.eqRes e (Φ.mapObj x)) =
    (K.grpd V).comp (Φ.mapHom (H.eqRes e x)) (Φ.mapRes f x) := by
  cases e
  simp only [pshGrpd_eqRes_rfl, Φ.mapHom_id, (K.grpd V).comp_id, (K.grpd V).id_comp]

private theorem stack_hom_uniq {C : Site} {S : PshGrpd.{w} C} (hS : IsStack S)
    {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N) (h𝒰 : C.IsCover 𝒰)
    {X Y : (S.grpd N).Obj} {f g : (S.grpd N).Hom X Y}
    (h : ∀ i : 𝒰.Idx, S.resHom (𝒰.mor i) f = S.resHom (𝒰.mor i) g) : f = g := by
  have hff := (hS 𝒰 h𝒰).1 X Y ((descentRestriction S 𝒰).mapHom f)
  rcases hff with ⟨u, _, hu_uniq⟩
  have hf : u = f := (hu_uniq f rfl).symm
  have hg : g = u := hu_uniq g (descentHom_ext (fun i => (h i).symm))
  exact hf.symm.trans hg.symm

/-! ### 5B. Trivial Principal `G`-Bundles and the Comparison Morphism `η` -/

private def trivialTotalPsh {C : Site} (G : GroupSheaf C) (U : C.Obj) : Presheaf C where
  sec V := G.sec V × C.Hom V U
  res f p := (G.res f p.1, C.comp p.2 f)
  res_id p := Prod.ext (G.res_id p.1) (C.comp_id p.2)
  res_comp f g p := Prod.ext (G.res_comp f g p.1) (C.comp_assoc p.2 g f).symm

private theorem trivialTotal_isSheaf {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (U : C.Obj) : IsSheaf (trivialTotalPsh G U) := by
  intro W 𝒱 h𝒱 s hmatch
  have hg_m : ∀ i j, G.res (C.pbFst (𝒱.mor i) (𝒱.mor j)) (s i).1 =
      G.res (C.pbSnd (𝒱.mor i) (𝒱.mor j)) (s j).1 :=
    fun i j => congrArg Prod.fst (hmatch i j)
  have hh_m : ∀ i j, C.comp (s i).2 (C.pbFst (𝒱.mor i) (𝒱.mor j)) =
      C.comp (s j).2 (C.pbSnd (𝒱.mor i) (𝒱.mor j)) :=
    fun i j => congrArg Prod.snd (hmatch i j)
  rcases G.isSheaf 𝒱 h𝒱 (fun i => (s i).1) hg_m with ⟨g, hg, hg_u⟩
  rcases hSub U 𝒱 h𝒱 (fun i => (s i).2) hh_m with ⟨h, hh, hh_u⟩
  refine ⟨(g, h), fun i => Prod.ext (hg i) (hh i), fun y hy => ?_⟩
  exact Prod.ext (hg_u y.1 (fun i => congrArg Prod.fst (hy i)))
    (hh_u y.2 (fun i => congrArg Prod.snd (hy i)))

private def trivialTotal {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (U : C.Obj) : Sheaf C where
  toPresheaf := trivialTotalPsh G U
  isSheaf := trivialTotal_isSheaf hSub G U

private def trivialAction {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (U : C.Obj) :
    PresheafAction G.toGroupPresheaf (trivialTotal hSub G U).toPresheaf where
  act g p := (G.mul g p.1, p.2)
  one_act p := Prod.ext (G.one_mul p.1) rfl
  mul_act g₁ g₂ p := Prod.ext (G.mul_assoc g₁ g₂ p.1) rfl
  res_act f g p := Prod.ext (G.res_mul f g p.1) rfl

private theorem trivialBundle_free_trans {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (U : C.Obj) {V : C.Obj}
    (p q : (trivialTotal hSub G U).sec V) (hpq : p.2 = q.2) :
    ∃ g : G.sec V, (trivialAction hSub G U).act g p = q ∧
      ∀ g' : G.sec V, (trivialAction hSub G U).act g' p = q → g' = g := by
  refine ⟨G.mul q.1 (G.inv p.1), Prod.ext (by dsimp only [trivialAction]; rw [G.mul_assoc, G.inv_mul, G.mul_one]) hpq,
    fun g' hg' => ?_⟩
  have h1 : G.mul g' p.1 = q.1 := congrArg Prod.fst hg'
  have h2 := congrArg (fun u => G.mul u (G.inv p.1)) h1
  rw [G.mul_assoc, G.mul_inv, G.mul_one] at h2
  exact h2

private theorem trivialBundle_loc_ne {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (U : C.Obj) :
    ∃ 𝒰 : CoverFamily C.toCatWithPB U, C.IsCover 𝒰 ∧
      ∀ i : 𝒰.Idx, ∃ s : (trivialTotal hSub G U).sec (𝒰.dom i), s.2 = 𝒰.mor i :=
  ⟨{ Idx := PUnit, dom := fun _ => U, mor := fun _ => C.id U }, C.isCover_id U,
    fun _ => ⟨(G.one U, C.id U), rfl⟩⟩

private def trivialBundle {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (U : C.Obj) : PrincipalBundle G U where
  total := trivialTotal hSub G U
  proj := { app := fun p => p.2, natural := fun _ _ => rfl }
  action := trivialAction hSub G U
  proj_act _ _ := rfl
  free_trans p q hpq := trivialBundle_free_trans hSub G U p q hpq
  locally_nonempty := trivialBundle_loc_ne hSub G U

private def trivialEquivBundle {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf)
    (U : C.Obj) (x : F.sec U) : EquivBundle G F A U where
  bundle := trivialBundle hSub G U
  mapF :=
    { app := fun p => A.act p.1 (F.res p.2 x)
      natural := fun f p => by
        dsimp only [trivialBundle, trivialTotal, trivialTotalPsh]
        rw [A.res_act, F.res_comp] }
  mapF_equivar g p := by
    dsimp only [trivialBundle, trivialAction]
    exact A.mul_act g p.1 (F.res p.2 x)

private theorem groupSheaf_res_inv {C : Site} (G : GroupSheaf C) {U V : C.Obj} (f : C.Hom V U)
    (g : G.sec U) : G.res f (G.inv g) = G.inv (G.res f g) := by
  have h : G.mul (G.res f g) (G.res f (G.inv g)) = G.one V := by
    rw [← G.res_mul, G.mul_inv, G.res_one]
  have h2 := congrArg (G.mul (G.inv (G.res f g))) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h2
  exact h2

private theorem groupSheaf_inv_one {C : Site} (G : GroupSheaf C) (U : C.Obj) :
    G.inv (G.one U) = G.one U := by
  have h := G.mul_inv (G.one U)
  rw [G.one_mul] at h
  exact h

private theorem groupSheaf_inv_mul {C : Site} (G : GroupSheaf C) {U : C.Obj} (g₁ g₂ : G.sec U) :
    G.inv (G.mul g₁ g₂) = G.mul (G.inv g₂) (G.inv g₁) := by
  have h : G.mul (G.mul g₁ g₂) (G.mul (G.inv g₂) (G.inv g₁)) = G.one U := by
    rw [G.mul_assoc, ← G.mul_assoc g₂, G.mul_inv, G.one_mul, G.mul_inv]
  have h2 := congrArg (G.mul (G.inv (G.mul g₁ g₂))) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h2
  exact h2.symm

private theorem groupSheaf_inv_inv {C : Site} (G : GroupSheaf C) {U : C.Obj} (g : G.sec U) :
    G.inv (G.inv g) = g := by
  have h := G.inv_mul g
  have h2 := congrArg (G.mul (G.inv (G.inv g))) h
  rw [← G.mul_assoc, G.inv_mul, G.one_mul, G.mul_one] at h2
  exact h2.symm

private def etaMapHom {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf) {U : C.Obj}
    {x y : F.sec U} (g : (actionGroupoid G.toGroupPresheaf F.toPresheaf A U).Hom x y) :
    EquivBundleIso (trivialEquivBundle hSub G F A U x) (trivialEquivBundle hSub G F A U y) where
  toHom :=
    { app := fun p => (G.mul p.1 (G.res p.2 (G.inv g.1)), p.2)
      natural := fun f p => Prod.ext (by
        dsimp only [trivialEquivBundle, trivialBundle, trivialTotal, trivialTotalPsh]
        rw [G.res_mul, G.res_comp]) rfl }
  proj_compat _ := rfl
  equivar k p := Prod.ext (G.mul_assoc k p.1 (G.res p.2 (G.inv g.1))) rfl
  mapF_compat p := by
    dsimp only [trivialEquivBundle]
    have hgy : F.res p.2 y = F.res p.2 (A.act g.1 x) := congrArg (F.res p.2) g.2.symm
    rw [hgy, A.res_act, A.mul_act, ← A.mul_act (G.res p.2 (G.inv g.1)), ← G.res_mul, G.inv_mul, G.res_one, A.one_act]

private def etaMapRes {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf)
    {U V : C.Obj} (f : C.Hom V U) (x : F.sec U) :
    EquivBundleIso
      (pbEquivBundle hSub f (trivialEquivBundle hSub G F A U x))
      (trivialEquivBundle hSub G F A V (F.res f x)) where
  toHom :=
    { app := fun p => (p.1.1.1, p.1.2)
      natural := fun _ _ => rfl }
  proj_compat _ := rfl
  equivar _ _ := rfl
  mapF_compat p := by
    dsimp only [pbEquivBundle, trivialEquivBundle]
    have h2 : p.1.1.2 = C.comp f p.1.2 := p.2
    rw [← F.res_comp, ← h2]

private noncomputable def etaStackify {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf) :
    PshGrpdHom (actionPshGrpd G.toGroupPresheaf F.toPresheaf A) (bunPshGrpd hSub G F A) where
  mapObj x := trivialEquivBundle hSub G F A _ x
  mapHom g := ⟨etaMapHom hSub G F A g⟩
  mapHom_id x := congrArg ULift.up (equivBundleIso_ext (fun p =>
    Prod.ext (by
      dsimp only [etaMapHom, bunPshGrpd, bunGroupoid, bgGroupoid, bundleIsoId,
        actionPshGrpd, actionGroupoid]
      rw [groupSheaf_inv_one, G.res_one, G.mul_one]) rfl))
  mapHom_comp g₁ g₂ := congrArg ULift.up (equivBundleIso_ext (fun p =>
    Prod.ext (by
      dsimp only [etaMapHom, bunPshGrpd, bunGroupoid, bgGroupoid, bundleIsoComp,
        actionPshGrpd, actionGroupoid]
      rw [groupSheaf_inv_mul, G.res_mul, G.mul_assoc]) rfl))
  mapRes f x := ⟨etaMapRes hSub G F A f x⟩
  mapRes_nat := fun {_ _} f {_ _} g => congrArg ULift.up (equivBundleIso_ext (fun p =>
    Prod.ext (by
      dsimp only [etaMapRes, etaMapHom, bunPshGrpd, bunGroupoid, bgGroupoid, bundleIsoComp,
        pbEquivBundleHom, pbBundleHom, actionPshGrpd]
      have h2 : p.1.1.2 = C.comp f p.1.2 := p.2
      rw [h2, G.res_comp, ← groupSheaf_res_inv]) rfl))
  mapRes_comp := fun {_ _ _} f g x => congrArg ULift.up (equivBundleIso_ext (fun p =>
    Prod.ext (by
      dsimp only [etaMapRes, etaMapHom, bunPshGrpd, bunGroupoid, bgPshGrpd, bgGroupoid,
        bundleIsoComp, pbEquivBundleHom, pbBundleHom, actionPshGrpd]
      rw [groupSheaf_inv_one, G.res_one, G.mul_one]) rfl))

/-! ### 5C. `etaStackify` is Objectwise Fully Faithful and Locally Essentially Surjective -/

private theorem etaStackify_ff {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf)
    (U : C.Obj) (x y : F.sec U)
    (φ : ULift (EquivBundleIso (trivialEquivBundle hSub G F A U x) (trivialEquivBundle hSub G F A U y))) :
    ∃ ψ : (actionGroupoid G.toGroupPresheaf F.toPresheaf A U).Hom x y,
      (etaStackify hSub G F A).mapHom ψ = φ ∧
      ∀ ψ' : (actionGroupoid G.toGroupPresheaf F.toPresheaf A U).Hom x y,
        (etaStackify hSub G F A).mapHom ψ' = φ → ψ' = ψ := by
  let b₀ : G.sec U := (φ.down.toHom.app (G.one U, C.id U)).1
  have hb₀_map : A.act b₀ y = x := by
    have hmc := φ.down.mapF_compat (G.one U, C.id U)
    have hpc : (φ.down.toHom.app (G.one U, C.id U)).2 = C.id U :=
      φ.down.proj_compat (G.one U, C.id U)
    dsimp only [trivialEquivBundle] at hmc
    rw [hpc, F.res_id, F.res_id, A.one_act] at hmc
    exact hmc
  let g : G.sec U := G.inv b₀
  have hg_act : A.act g x = y := by
    rw [← hb₀_map, ← A.mul_act, G.inv_mul, A.one_act]
  refine ⟨⟨g, hg_act⟩, ?_, ?_⟩
  · apply congrArg ULift.up; apply equivBundleIso_ext; intro V p
    have hpc : (φ.down.toHom.app p).2 = p.2 := φ.down.proj_compat p
    have hp_eq : p = (trivialEquivBundle hSub G F A U x).bundle.action.act p.1
        ((trivialEquivBundle hSub G F A U x).bundle.total.res p.2 (G.one U, C.id U)) :=
      Prod.ext (by dsimp only [trivialEquivBundle, trivialBundle, trivialAction, trivialTotal, trivialTotalPsh]
                   rw [G.res_one, G.mul_one])
               (by dsimp only [trivialEquivBundle, trivialBundle, trivialAction, trivialTotal, trivialTotalPsh]
                   rw [C.id_comp])
    have heq1 := congrArg φ.down.toHom.app hp_eq
    have hnat := φ.down.toHom.natural p.2 (G.one U, C.id U)
    rw [φ.down.equivar, hnat] at heq1
    apply Prod.ext
    · have hfst := congrArg Prod.fst heq1
      dsimp only [etaStackify, etaMapHom, trivialEquivBundle, trivialBundle, trivialAction, trivialTotal, trivialTotalPsh] at hfst ⊢
      rw [hfst, groupSheaf_inv_inv]
    · exact hpc.symm
  · intro ψ' hψ'
    apply Subtype.ext
    have h1 := congrArg (fun u => (u.down.toHom.app (G.one U, C.id U)).1) hψ'
    dsimp only [etaStackify, etaMapHom] at h1
    rw [G.res_id, G.one_mul] at h1
    have h2 := congrArg G.inv h1
    rw [groupSheaf_inv_inv] at h2
    exact h2

private def localTrivIso {C : Site} (hSub : IsSubcanonical C)
    {G : GroupSheaf C} {F : Sheaf C}
    {A : PresheafAction G.toGroupPresheaf F.toPresheaf} {N U : C.Obj}
    (P : EquivBundle G F A N) (f : C.Hom U N)
    (s : P.bundle.total.sec U) (hs : P.bundle.proj.app s = f) :
    EquivBundleIso
      (trivialEquivBundle hSub G F A U (P.mapF.app s))
      (pbEquivBundle hSub f P) where
  toHom :=
    { app := fun {V} p =>
        ⟨(P.bundle.action.act p.1 (P.bundle.total.res p.2 s), p.2), by
          rw [P.bundle.proj_act]
          have hn := P.bundle.proj.natural p.2 s
          dsimp only [yoneda] at hn
          rw [hn, hs]⟩
      natural := fun {V W} k p => by
        apply Subtype.ext; refine Prod.ext ?_ rfl
        dsimp only [trivialEquivBundle, trivialBundle, trivialTotal, trivialTotalPsh, pbEquivBundle, pbBundle, pbTotal]
        rw [P.bundle.action.res_act, P.bundle.total.res_comp] }
  proj_compat _ := rfl
  equivar g p := by
    apply Subtype.ext; refine Prod.ext ?_ rfl
    dsimp only [trivialEquivBundle, trivialBundle, trivialAction, pbEquivBundle, pbBundle]
    exact P.bundle.action.mul_act g p.1 _
  mapF_compat p := by
    dsimp only [trivialEquivBundle, pbEquivBundle]
    rw [P.mapF_equivar, P.mapF.natural]

private theorem etaStackify_loc_es {C : Site} (hSub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C)
    (A : PresheafAction G.toGroupPresheaf F.toPresheaf)
    (N : C.Obj) (P : EquivBundle G F A N) :
    ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
      ∀ i : 𝒰.Idx, ∃ x : F.sec (𝒰.dom i),
        Nonempty (ULift (EquivBundleIso
          (trivialEquivBundle hSub G F A (𝒰.dom i) x)
          (pbEquivBundle hSub (𝒰.mor i) P))) := by
  rcases P.bundle.locally_nonempty with ⟨𝒰, h𝒰, hsec⟩
  refine ⟨𝒰, h𝒰, fun i => ?_⟩
  rcases hsec i with ⟨s, hs⟩
  exact ⟨P.mapF.app s, ⟨⟨localTrivIso hSub P (𝒰.mor i) s hs⟩⟩⟩

/-! ### 5D. Abstract Stackification Lemmas: Descent Push/Pull and 2-Isomorphism Descent -/

private theorem tripleQ13_fst {C : Site} {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N) (i j k : 𝒰.Idx) :
    C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k) =
    C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k) :=
  C.pbLift_fst _ _ _

private theorem tripleQ13_snd {C : Site} {N : C.Obj} (𝒰 : CoverFamily C.toCatWithPB N) (i j k : 𝒰.Idx) :
    C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k) =
    C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k) :=
  C.pbLift_snd _ _ _

private theorem pshGrpdHom_pullHom {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (Φ : PshGrpdHom H K) {U₁ U₂ V W : C.Obj}
    (f : C.Hom W V) (g₁ : C.Hom V U₁) (g₂ : C.Hom V U₂)
    {x₁ : (H.grpd U₁).Obj} {x₂ : (H.grpd U₂).Obj}
    (φ : (H.grpd V).Hom (H.resObj g₂ x₂) (H.resObj g₁ x₁)) :
    K.pullHom f g₁ g₂
      ((K.grpd V).comp ((K.grpd V).inv (Φ.mapRes g₁ x₁))
        ((K.grpd V).comp (Φ.mapHom φ) (Φ.mapRes g₂ x₂))) =
    (K.grpd W).comp ((K.grpd W).inv (Φ.mapRes (C.comp g₁ f) x₁))
      ((K.grpd W).comp (Φ.mapHom (H.pullHom f g₁ g₂ φ)) (Φ.mapRes (C.comp g₂ f) x₂)) := by
  let Γ := K.grpd W
  have h1 : Γ.comp (Φ.mapHom (H.resComp f g₁ x₁)) (Φ.mapRes (C.comp g₁ f) x₁) =
      Γ.comp (Φ.mapRes f (H.resObj g₁ x₁))
        (Γ.comp (K.resHom f (Φ.mapRes g₁ x₁)) (K.resComp f g₁ (Φ.mapObj x₁))) :=
    Φ.mapRes_comp f g₁ x₁
  have h1_inv : Γ.comp (Γ.inv (K.resComp f g₁ (Φ.mapObj x₁)))
      (Γ.comp (K.resHom f ((K.grpd V).inv (Φ.mapRes g₁ x₁)))
        (Γ.inv (Φ.mapRes f (H.resObj g₁ x₁)))) =
      Γ.comp (Γ.inv (Φ.mapRes (C.comp g₁ f) x₁))
        (Γ.inv (Φ.mapHom (H.resComp f g₁ x₁))) := by
    rw [pshGrpd_resHom_inv]
    have hi := congrArg Γ.inv h1
    rw [grpd_inv_comp, grpd_inv_comp, grpd_inv_comp, Γ.comp_assoc] at hi
    exact hi.symm
  have h2 : Γ.comp (Φ.mapHom (H.resComp f g₂ x₂)) (Φ.mapRes (C.comp g₂ f) x₂) =
      Γ.comp (Φ.mapRes f (H.resObj g₂ x₂))
        (Γ.comp (K.resHom f (Φ.mapRes g₂ x₂)) (K.resComp f g₂ (Φ.mapObj x₂))) :=
    Φ.mapRes_comp f g₂ x₂
  have hnat : K.resHom f (Φ.mapHom φ) =
      Γ.comp (Γ.inv (Φ.mapRes f (H.resObj g₁ x₁)))
        (Γ.comp (Φ.mapHom (H.resHom f φ)) (Φ.mapRes f (H.resObj g₂ x₂))) := by
    have hn := Φ.mapRes_nat f φ
    apply grpd_cancel_left (Φ.mapRes f (H.resObj g₁ x₁))
    rw [← Γ.comp_assoc, Γ.comp_inv, Γ.id_comp]
    exact hn.symm
  dsimp only [PshGrpd.pullHom]
  rw [K.resHom_comp, K.resHom_comp, hnat, Φ.mapHom_comp, Φ.mapHom_comp, pshGrpdHom_mapHom_inv]
  calc Γ.comp (Γ.inv (K.resComp f g₁ (Φ.mapObj x₁)))
        (Γ.comp (Γ.comp (K.resHom f ((K.grpd V).inv (Φ.mapRes g₁ x₁)))
          (Γ.comp (Γ.comp (Γ.inv (Φ.mapRes f (H.resObj g₁ x₁)))
            (Γ.comp (Φ.mapHom (H.resHom f φ)) (Φ.mapRes f (H.resObj g₂ x₂))))
            (K.resHom f (Φ.mapRes g₂ x₂))))
          (K.resComp f g₂ (Φ.mapObj x₂)))
      = Γ.comp (Γ.comp (Γ.inv (K.resComp f g₁ (Φ.mapObj x₁)))
          (Γ.comp (K.resHom f ((K.grpd V).inv (Φ.mapRes g₁ x₁)))
            (Γ.inv (Φ.mapRes f (H.resObj g₁ x₁)))))
          (Γ.comp (Φ.mapHom (H.resHom f φ))
            (Γ.comp (Φ.mapRes f (H.resObj g₂ x₂))
              (Γ.comp (K.resHom f (Φ.mapRes g₂ x₂)) (K.resComp f g₂ (Φ.mapObj x₂))))) := by
        simp only [Γ.comp_assoc]
    _ = Γ.comp (Γ.comp (Γ.inv (Φ.mapRes (C.comp g₁ f) x₁))
          (Γ.inv (Φ.mapHom (H.resComp f g₁ x₁))))
          (Γ.comp (Φ.mapHom (H.resHom f φ))
            (Γ.comp (Φ.mapHom (H.resComp f g₂ x₂)) (Φ.mapRes (C.comp g₂ f) x₂))) := by
        rw [h1_inv, ← h2]
    _ = Γ.comp (Γ.inv (Φ.mapRes (C.comp g₁ f) x₁))
          (Γ.comp (Γ.comp (Γ.inv (Φ.mapHom (H.resComp f g₁ x₁)))
            (Γ.comp (Φ.mapHom (H.resHom f φ)) (Φ.mapHom (H.resComp f g₂ x₂))))
            (Φ.mapRes (C.comp g₂ f) x₂)) := by
        simp only [Γ.comp_assoc]

private def conjDescentDatum {C : Site} {K : PshGrpd.{u} C} {N : C.Obj}
    {𝒰 : CoverFamily C.toCatWithPB N} (d : DescentDatum K 𝒰)
    (y : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Obj)
    (φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (y i) (d.obj i)) :
    DescentDatum K 𝒰 where
  obj := y
  trans i j :=
    let p₁ := C.pbFst (𝒰.mor i) (𝒰.mor j)
    let p₂ := C.pbSnd (𝒰.mor i) (𝒰.mor j)
    (K.grpd _).comp ((K.grpd _).inv (K.resHom p₁ (φ i)))
      ((K.grpd _).comp (d.trans i j) (K.resHom p₂ (φ j)))
  cocycle i j k := by
    let Γ := K.grpd (tripleOverlap 𝒰 i j k)
    have hpull_conj : ∀ (i' j' : 𝒰.Idx) (q : C.Hom (tripleOverlap 𝒰 i j k) (C.pbObj (𝒰.mor i') (𝒰.mor j'))),
        K.pullHom q (C.pbFst (𝒰.mor i') (𝒰.mor j')) (C.pbSnd (𝒰.mor i') (𝒰.mor j'))
          ((K.grpd _).comp ((K.grpd _).inv (K.resHom (C.pbFst (𝒰.mor i') (𝒰.mor j')) (φ i')))
            ((K.grpd _).comp (d.trans i' j') (K.resHom (C.pbSnd (𝒰.mor i') (𝒰.mor j')) (φ j')))) =
        Γ.comp (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor i') (𝒰.mor j')) q) (φ i')))
          (Γ.comp (K.pullHom q (C.pbFst (𝒰.mor i') (𝒰.mor j')) (C.pbSnd (𝒰.mor i') (𝒰.mor j')) (d.trans i' j'))
            (K.resHom (C.comp (C.pbSnd (𝒰.mor i') (𝒰.mor j')) q) (φ j'))) := by
      intro i' j' q
      let p₁ := C.pbFst (𝒰.mor i') (𝒰.mor j')
      let p₂ := C.pbSnd (𝒰.mor i') (𝒰.mor j')
      dsimp only [PshGrpd.pullHom]
      rw [K.resHom_comp, K.resHom_comp, pshGrpd_resHom_inv]
      have hn1 : Γ.comp (Γ.inv (K.resComp q p₁ (y i'))) (Γ.inv (K.resHom q (K.resHom p₁ (φ i')))) =
          Γ.comp (Γ.inv (K.resHom (C.comp p₁ q) (φ i'))) (Γ.inv (K.resComp q p₁ (d.obj i'))) := by
        have h := congrArg Γ.inv (K.resComp_nat q p₁ (φ i'))
        rw [grpd_inv_comp, grpd_inv_comp] at h
        exact h
      have hn2 := K.resComp_nat q p₂ (φ j')
      calc Γ.comp (Γ.inv (K.resComp q p₁ (y i')))
            (Γ.comp (Γ.comp (Γ.inv (K.resHom q (K.resHom p₁ (φ i'))))
              (Γ.comp (K.resHom q (d.trans i' j')) (K.resHom q (K.resHom p₂ (φ j')))))
              (K.resComp q p₂ (y j')))
          = Γ.comp (Γ.comp (Γ.inv (K.resComp q p₁ (y i'))) (Γ.inv (K.resHom q (K.resHom p₁ (φ i')))))
              (Γ.comp (K.resHom q (d.trans i' j'))
                (Γ.comp (K.resHom q (K.resHom p₂ (φ j'))) (K.resComp q p₂ (y j')))) := by
            simp only [Γ.comp_assoc]
        _ = Γ.comp (Γ.comp (Γ.inv (K.resHom (C.comp p₁ q) (φ i'))) (Γ.inv (K.resComp q p₁ (d.obj i'))))
              (Γ.comp (K.resHom q (d.trans i' j'))
                (Γ.comp (K.resComp q p₂ (d.obj j')) (K.resHom (C.comp p₂ q) (φ j')))) := by
            rw [hn1, hn2]
        _ = Γ.comp (Γ.inv (K.resHom (C.comp p₁ q) (φ i')))
              (Γ.comp (Γ.comp (Γ.inv (K.resComp q p₁ (d.obj i')))
                (Γ.comp (K.resHom q (d.trans i' j')) (K.resComp q p₂ (d.obj j'))))
                (K.resHom (C.comp p₂ q) (φ j'))) := by
            simp only [Γ.comp_assoc]
    rw [hpull_conj i j (tripleQ12 𝒰 i j k), hpull_conj j k (tripleQ23 𝒰 i j k),
        hpull_conj i k (tripleQ13 𝒰 i j k)]
    have hej := pshGrpd_eqRes_nat K
      (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (φ j)
    have hei := pshGrpd_eqRes_nat K (tripleQ13_fst 𝒰 i j k) (φ i)
    have hek := pshGrpd_eqRes_nat K (tripleQ13_snd 𝒰 i j k).symm (φ k)
    have hmid_j : Γ.comp (K.resHom (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (φ j))
        (Γ.comp (K.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (y j))
          (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (φ j)))) =
        K.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (d.obj j) := by
      rw [← Γ.comp_assoc, hej, Γ.comp_assoc, Γ.comp_inv, Γ.comp_id]
    have hleft_i : Γ.comp (K.eqRes (tripleQ13_fst 𝒰 i j k) (y i))
        (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (φ i))) =
        Γ.comp (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (φ i)))
          (K.eqRes (tripleQ13_fst 𝒰 i j k) (d.obj i)) := by
      apply grpd_cancel_left (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (φ i))
      apply grpd_cancel_right (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (φ i))
      dsimp only [Γ]
      simp only [(K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).comp_id]
      rw [← (K.grpd _).comp_assoc, (K.grpd _).comp_inv, (K.grpd _).id_comp, hei]
    have hright_k : Γ.comp (K.resHom (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (φ k))
        (K.eqRes (tripleQ13_snd 𝒰 i j k).symm (y k)) =
        Γ.comp (K.eqRes (tripleQ13_snd 𝒰 i j k).symm (d.obj k))
          (K.resHom (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (φ k)) := hek
    calc Γ.comp (Γ.comp (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (φ i)))
          (Γ.comp (K.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.trans i j))
            (K.resHom (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (φ j))))
          (Γ.comp (K.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (y j))
            (Γ.comp (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (φ j)))
              (Γ.comp (K.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (d.trans j k))
                (K.resHom (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (φ k)))))
        = Γ.comp (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (φ i)))
            (Γ.comp (Γ.comp (K.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.trans i j))
              (Γ.comp (K.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (d.obj j))
                (K.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (d.trans j k))))
              (K.resHom (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (φ k))) := by
          simp only [Γ, (K.grpd _).comp_assoc]
          rw [← (K.grpd _).comp_assoc (K.eqRes _ (y j)), ← (K.grpd _).comp_assoc (K.resHom _ (φ j)), hmid_j]
      _ = Γ.comp (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (φ i)))
            (Γ.comp (Γ.comp (K.eqRes (tripleQ13_fst 𝒰 i j k) (d.obj i))
              (Γ.comp (K.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (d.trans i k))
                (K.eqRes (tripleQ13_snd 𝒰 i j k).symm (d.obj k))))
              (K.resHom (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (φ k))) := by
          rw [d.cocycle i j k]
      _ = Γ.comp (K.eqRes (tripleQ13_fst 𝒰 i j k) (y i))
            (Γ.comp (Γ.comp (Γ.inv (K.resHom (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (φ i)))
              (Γ.comp (K.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (d.trans i k))
                (K.resHom (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (φ k))))
              (K.eqRes (tripleQ13_snd 𝒰 i j k).symm (y k))) := by
          simp only [Γ.comp_assoc]
          rw [← Γ.comp_assoc (Γ.inv (K.resHom _ (φ i))), ← hleft_i]
          simp only [Γ.comp_assoc]
          rw [← hright_k]

private def pushDescentDatum {C : Site} {H : PshGrpd.{u} C} {S : PshGrpd.{w} C}
    (Φ : PshGrpdHom H S) {N : C.Obj} {𝒰 : CoverFamily C.toCatWithPB N}
    (d : DescentDatum H 𝒰) : DescentDatum S 𝒰 where
  obj i := Φ.mapObj (d.obj i)
  trans i j :=
    let p₁ := C.pbFst (𝒰.mor i) (𝒰.mor j)
    let p₂ := C.pbSnd (𝒰.mor i) (𝒰.mor j)
    (S.grpd _).comp ((S.grpd _).inv (Φ.mapRes p₁ (d.obj i)))
      ((S.grpd _).comp (Φ.mapHom (d.trans i j)) (Φ.mapRes p₂ (d.obj j)))
  cocycle i j k := by
    let Γ := S.grpd (tripleOverlap 𝒰 i j k)
    rw [pshGrpdHom_pullHom Φ, pshGrpdHom_pullHom Φ, pshGrpdHom_pullHom Φ]
    have hej := pshGrpdHom_mapRes_eq Φ
      (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (d.obj j)
    have hei := pshGrpdHom_mapRes_eq Φ (tripleQ13_fst 𝒰 i j k) (d.obj i)
    have hek := pshGrpdHom_mapRes_eq Φ (tripleQ13_snd 𝒰 i j k).symm (d.obj k)
    have hmid_j : Γ.comp (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (d.obj j))
        (Γ.comp (S.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (Φ.mapObj (d.obj j)))
          (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (d.obj j)))) =
        Φ.mapHom (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (d.obj j)) := by
      rw [← Γ.comp_assoc, hej, Γ.comp_assoc, Γ.comp_inv, Γ.comp_id]
    have hleft_i : Γ.comp (S.eqRes (tripleQ13_fst 𝒰 i j k) (Φ.mapObj (d.obj i)))
        (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (d.obj i))) =
        Γ.comp (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (d.obj i)))
          (Φ.mapHom (H.eqRes (tripleQ13_fst 𝒰 i j k) (d.obj i))) := by
      apply grpd_cancel_left (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (d.obj i))
      apply grpd_cancel_right (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (d.obj i))
      dsimp only [Γ]
      simp only [(S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
      rw [← (S.grpd _).comp_assoc, (S.grpd _).comp_inv, (S.grpd _).id_comp, hei]
    have hright_k : Γ.comp (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (d.obj k))
        (S.eqRes (tripleQ13_snd 𝒰 i j k).symm (Φ.mapObj (d.obj k))) =
        Γ.comp (Φ.mapHom (H.eqRes (tripleQ13_snd 𝒰 i j k).symm (d.obj k)))
          (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (d.obj k)) := hek
    calc Γ.comp (Γ.comp (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (d.obj i)))
          (Γ.comp (Φ.mapHom (H.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.trans i j)))
            (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (d.obj j))))
          (Γ.comp (S.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (Φ.mapObj (d.obj j)))
            (Γ.comp (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (d.obj j)))
              (Γ.comp (Φ.mapHom (H.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (d.trans j k)))
                (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (d.obj k)))))
        = Γ.comp (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (d.obj i)))
            (Γ.comp (Φ.mapHom ((H.grpd _).comp
              (H.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (d.trans i j))
              ((H.grpd _).comp (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (d.obj j))
                (H.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (d.trans j k)))))
              (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (d.obj k))) := by
          rw [Φ.mapHom_comp, Φ.mapHom_comp]
          simp only [Γ, (S.grpd _).comp_assoc]
          rw [← (S.grpd _).comp_assoc (S.eqRes _ (Φ.mapObj (d.obj j))), ← (S.grpd _).comp_assoc (Φ.mapRes _ (d.obj j)), hmid_j]
      _ = Γ.comp (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (d.obj i)))
            (Γ.comp (Φ.mapHom ((H.grpd _).comp
              (H.eqRes (tripleQ13_fst 𝒰 i j k) (d.obj i))
              ((H.grpd _).comp (H.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (d.trans i k))
                (H.eqRes (tripleQ13_snd 𝒰 i j k).symm (d.obj k)))))
              (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (d.obj k))) := by
          rw [d.cocycle i j k]
      _ = Γ.comp (S.eqRes (tripleQ13_fst 𝒰 i j k) (Φ.mapObj (d.obj i)))
            (Γ.comp (Γ.comp (Γ.inv (Φ.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (d.obj i)))
              (Γ.comp (Φ.mapHom (H.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (d.trans i k)))
                (Φ.mapRes (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (d.obj k))))
              (S.eqRes (tripleQ13_snd 𝒰 i j k).symm (Φ.mapObj (d.obj k)))) := by
          rw [Φ.mapHom_comp, Φ.mapHom_comp]
          simp only [Γ, (S.grpd _).comp_assoc]
          rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (Φ.mapRes _ (d.obj i))), ← hleft_i]
          simp only [Γ, (S.grpd _).comp_assoc]
          rw [← hright_k]

private noncomputable def trivDescentTrans {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    {N : C.Obj} (P : (K.grpd N).Obj)
    (𝒰 : CoverFamily C.toCatWithPB N)
    (x : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj)
    (φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (η.mapObj (x i)) (K.resObj (𝒰.mor i) P))
    (i j : 𝒰.Idx) :
    (H.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))).Hom
      (H.resObj (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (x j))
      (H.resObj (C.pbFst (𝒰.mor i) (𝒰.mor j)) (x i)) :=
  let p₁ := C.pbFst (𝒰.mor i) (𝒰.mor j)
  let p₂ := C.pbSnd (𝒰.mor i) (𝒰.mor j)
  let Γ := K.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))
  Classical.choose (hff (C.pbObj (𝒰.mor i) (𝒰.mor j))
    (H.resObj p₂ (x j)) (H.resObj p₁ (x i))
    (Γ.comp (η.mapRes p₁ (x i))
      (Γ.comp (Γ.inv (K.resHom p₁ (φ i)))
        (Γ.comp ((descentRestrictionObj K 𝒰 P).trans i j)
          (Γ.comp (K.resHom p₂ (φ j)) (Γ.inv (η.mapRes p₂ (x j))))))))

private theorem trivDescentTrans_spec {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    {N : C.Obj} (P : (K.grpd N).Obj)
    (𝒰 : CoverFamily C.toCatWithPB N)
    (x : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj)
    (φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (η.mapObj (x i)) (K.resObj (𝒰.mor i) P))
    (i j : 𝒰.Idx) :
    let p₁ := C.pbFst (𝒰.mor i) (𝒰.mor j)
    let p₂ := C.pbSnd (𝒰.mor i) (𝒰.mor j)
    let Γ := K.grpd (C.pbObj (𝒰.mor i) (𝒰.mor j))
    η.mapHom (trivDescentTrans η hff P 𝒰 x φ i j) =
      Γ.comp (η.mapRes p₁ (x i))
        (Γ.comp (Γ.inv (K.resHom p₁ (φ i)))
          (Γ.comp ((descentRestrictionObj K 𝒰 P).trans i j)
            (Γ.comp (K.resHom p₂ (φ j)) (Γ.inv (η.mapRes p₂ (x j)))))) :=
  (Classical.choose_spec (hff (C.pbObj (𝒰.mor i) (𝒰.mor j))
    (H.resObj (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (x j))
    (H.resObj (C.pbFst (𝒰.mor i) (𝒰.mor j)) (x i))
    ((K.grpd _).comp (η.mapRes (C.pbFst (𝒰.mor i) (𝒰.mor j)) (x i))
      ((K.grpd _).comp ((K.grpd _).inv (K.resHom (C.pbFst (𝒰.mor i) (𝒰.mor j)) (φ i)))
        ((K.grpd _).comp ((descentRestrictionObj K 𝒰 P).trans i j)
          ((K.grpd _).comp (K.resHom (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (φ j))
            ((K.grpd _).inv (η.mapRes (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (x j))))))))).1

private theorem trivDescentDatum_cocycle {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    {N : C.Obj} (P : (K.grpd N).Obj)
    (𝒰 : CoverFamily C.toCatWithPB N)
    (x : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj)
    (φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (η.mapObj (x i)) (K.resObj (𝒰.mor i) P))
    (i j k : 𝒰.Idx) :
    (H.grpd (tripleOverlap 𝒰 i j k)).comp
      (H.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j))
        (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (trivDescentTrans η hff P 𝒰 x φ i j))
      ((H.grpd (tripleOverlap 𝒰 i j k)).comp
        (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (x j))
        (H.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k))
          (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (trivDescentTrans η hff P 𝒰 x φ j k))) =
    (H.grpd (tripleOverlap 𝒰 i j k)).comp
      (H.eqRes (tripleQ13_fst 𝒰 i j k) (x i))
      ((H.grpd (tripleOverlap 𝒰 i j k)).comp
        (H.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k))
          (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (trivDescentTrans η hff P 𝒰 x φ i k))
        (H.eqRes (tripleQ13_snd 𝒰 i j k).symm (x k))) := by
  let dK := conjDescentDatum (descentRestrictionObj K 𝒰 P) (fun i => η.mapObj (x i)) φ
  have hγ_dK : ∀ i' j',
      (K.grpd _).comp ((K.grpd _).inv (η.mapRes (C.pbFst (𝒰.mor i') (𝒰.mor j')) (x i')))
        ((K.grpd _).comp (η.mapHom (trivDescentTrans η hff P 𝒰 x φ i' j'))
          (η.mapRes (C.pbSnd (𝒰.mor i') (𝒰.mor j')) (x j'))) = dK.trans i' j' := by
    intro i' j'
    have hsp := trivDescentTrans_spec η hff P 𝒰 x φ i' j'
    dsimp only at hsp
    rw [hsp]
    dsimp only [dK, conjDescentDatum]
    rw [← (K.grpd _).comp_assoc, ← (K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).id_comp]
    exact ((K.grpd _).comp_assoc _ _ _).trans (congrArg ((K.grpd _).comp _)
      (((K.grpd _).comp_assoc ((descentRestrictionObj K 𝒰 P).trans i' j') _ _).trans
        (congrArg ((K.grpd _).comp _)
          (((K.grpd _).comp_assoc _ _ _).trans
            ((congrArg ((K.grpd _).comp _) ((K.grpd _).inv_comp _)).trans ((K.grpd _).comp_id _))))))
  have hinj : ∀ {u₁ u₂ : (H.grpd (tripleOverlap 𝒰 i j k)).Obj} {a b : (H.grpd (tripleOverlap 𝒰 i j k)).Hom u₁ u₂},
      η.mapHom a = η.mapHom b → a = b := by
    intro u₁ u₂ a b hab
    rcases hff _ _ _ (η.mapHom a) with ⟨u, _, hu⟩
    exact (hu a rfl).trans (hu b hab.symm).symm
  apply hinj
  let Γ := K.grpd (tripleOverlap 𝒰 i j k)
  have hpull : ∀ (i' j' : 𝒰.Idx)
      (q : C.Hom (tripleOverlap 𝒰 i j k) (C.pbObj (𝒰.mor i') (𝒰.mor j'))),
      Γ.comp (Γ.inv (η.mapRes (C.comp (C.pbFst (𝒰.mor i') (𝒰.mor j')) q) (x i')))
        (Γ.comp (η.mapHom (H.pullHom q (C.pbFst (𝒰.mor i') (𝒰.mor j')) (C.pbSnd (𝒰.mor i') (𝒰.mor j'))
          (trivDescentTrans η hff P 𝒰 x φ i' j')))
          (η.mapRes (C.comp (C.pbSnd (𝒰.mor i') (𝒰.mor j')) q) (x j'))) =
      K.pullHom q (C.pbFst (𝒰.mor i') (𝒰.mor j')) (C.pbSnd (𝒰.mor i') (𝒰.mor j')) (dK.trans i' j') := by
    intro i' j' q
    rw [← pshGrpdHom_pullHom η, hγ_dK]; rfl
  apply grpd_cancel_left (Γ.inv (η.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (x i)))
  apply grpd_cancel_right (η.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (x k))
  have hej := pshGrpdHom_mapRes_eq η
    (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (x j)
  have hei := pshGrpdHom_mapRes_eq η (tripleQ13_fst 𝒰 i j k) (x i)
  have hek := pshGrpdHom_mapRes_eq η (tripleQ13_snd 𝒰 i j k).symm (x k)
  have hmid_j : Γ.comp (η.mapRes (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (x j))
      (Γ.comp (K.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (η.mapObj (x j)))
        (Γ.inv (η.mapRes (C.comp (C.pbFst (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (x j)))) =
      η.mapHom (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (x j)) := by
    rw [← Γ.comp_assoc, hej, Γ.comp_assoc, Γ.comp_inv, Γ.comp_id]
  have hleft_i : Γ.comp (K.eqRes (tripleQ13_fst 𝒰 i j k) (η.mapObj (x i)))
      (Γ.inv (η.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (x i))) =
      Γ.comp (Γ.inv (η.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (x i)))
        (η.mapHom (H.eqRes (tripleQ13_fst 𝒰 i j k) (x i))) := by
    apply grpd_cancel_left (η.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (x i))
    apply grpd_cancel_right (η.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (x i))
    dsimp only [Γ]
    simp only [(K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).comp_id]
    rw [← (K.grpd _).comp_assoc, (K.grpd _).comp_inv, (K.grpd _).id_comp, hei]
  have hright_k : Γ.comp (η.mapRes (C.comp (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (tripleQ13 𝒰 i j k)) (x k))
      (K.eqRes (tripleQ13_snd 𝒰 i j k).symm (η.mapObj (x k))) =
      Γ.comp (η.mapHom (H.eqRes (tripleQ13_snd 𝒰 i j k).symm (x k)))
        (η.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (x k)) := hek
  rw [η.mapHom_comp, η.mapHom_comp, η.mapHom_comp, η.mapHom_comp]
  have hs1 :
      Γ.comp (Γ.inv (η.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (x i)))
        (Γ.comp (Γ.comp (η.mapHom (H.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (trivDescentTrans η hff P 𝒰 x φ i j)))
          (Γ.comp (η.mapHom (H.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (x j)))
            (η.mapHom (H.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (trivDescentTrans η hff P 𝒰 x φ j k)))))
          (η.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (x k))) =
      Γ.comp (K.pullHom (tripleQ12 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor j)) (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (dK.trans i j))
        (Γ.comp (K.eqRes (C.pb_comm (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (C.pbFst (𝒰.mor j) (𝒰.mor k))).symm (dK.obj j))
          (K.pullHom (tripleQ23 𝒰 i j k) (C.pbFst (𝒰.mor j) (𝒰.mor k)) (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (dK.trans j k))) := by
    rw [← hpull i j, ← hpull j k, ← hmid_j]; dsimp only [dK, conjDescentDatum]; simp only [Γ, (K.grpd _).comp_assoc]
  have hs3 :
      Γ.comp (K.eqRes (tripleQ13_fst 𝒰 i j k) (dK.obj i))
        (Γ.comp (K.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (dK.trans i k))
          (K.eqRes (tripleQ13_snd 𝒰 i j k).symm (dK.obj k))) =
      Γ.comp (Γ.inv (η.mapRes (C.comp (C.pbFst (𝒰.mor i) (𝒰.mor j)) (tripleQ12 𝒰 i j k)) (x i)))
        (Γ.comp (Γ.comp (η.mapHom (H.eqRes (tripleQ13_fst 𝒰 i j k) (x i)))
          (Γ.comp (η.mapHom (H.pullHom (tripleQ13 𝒰 i j k) (C.pbFst (𝒰.mor i) (𝒰.mor k)) (C.pbSnd (𝒰.mor i) (𝒰.mor k)) (trivDescentTrans η hff P 𝒰 x φ i k)))
            (η.mapHom (H.eqRes (tripleQ13_snd 𝒰 i j k).symm (x k)))))
          (η.mapRes (C.comp (C.pbSnd (𝒰.mor j) (𝒰.mor k)) (tripleQ23 𝒰 i j k)) (x k))) := by
    rw [← hpull i k]; dsimp only [dK, conjDescentDatum]; simp only [Γ, (K.grpd _).comp_assoc]
    rw [← (K.grpd _).comp_assoc (K.eqRes (tripleQ13_fst 𝒰 i j k) _), hleft_i]
    simp only [Γ, (K.grpd _).comp_assoc]; rw [hright_k]
  simpa only [Γ, (K.grpd _).comp_assoc] using hs1.trans ((dK.cocycle i j k).trans hs3)

private noncomputable def trivDescentDatum {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    {N : C.Obj} (P : (K.grpd N).Obj)
    (𝒰 : CoverFamily C.toCatWithPB N)
    (x : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj)
    (φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (η.mapObj (x i)) (K.resObj (𝒰.mor i) P)) :
    DescentDatum H 𝒰 where
  obj := x
  trans := trivDescentTrans η hff P 𝒰 x φ
  cocycle := trivDescentDatum_cocycle η hff P 𝒰 x φ

/-! ### 5E. Abstract Stackification: 2-Isomorphism Descent (`abstract_stackification_2iso`) -/

/-- Helper extracting `α.comp x` with unfolded domain/codomain `Ψ₁.mapObj (η.mapObj x)`. -/
private def alphaComp {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K} {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {U : C.Obj} (x : (H.grpd U).Obj) :
    (S.grpd U).Hom (Ψ₁.mapObj (η.mapObj x)) (Ψ₂.mapObj (η.mapObj x)) :=
  α.comp x

/-- Local formula for a descended 2-isomorphism on a trivializing morphism `f : V → N`. -/
private def local2Iso {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K} {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {N V : C.Obj} (f : C.Hom V N) (P : (K.grpd N).Obj)
    (x : (H.grpd V).Obj) (φ : (K.grpd V).Hom (η.mapObj x) (K.resObj f P)) :
    (S.grpd V).Hom (S.resObj f (Ψ₁.mapObj P)) (S.resObj f (Ψ₂.mapObj P)) :=
  let Γ := S.grpd V
  Γ.comp (Γ.inv (Ψ₂.mapRes f P))
    (Γ.comp (Ψ₂.mapHom φ)
      (Γ.comp (alphaComp α x)
        (Γ.comp (Γ.inv (Ψ₁.mapHom φ)) (Ψ₁.mapRes f P))))

private theorem local2Iso_indep {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {N V : C.Obj} (f : C.Hom V N) (P : (K.grpd N).Obj)
    (x₁ x₂ : (H.grpd V).Obj)
    (φ₁ : (K.grpd V).Hom (η.mapObj x₁) (K.resObj f P))
    (φ₂ : (K.grpd V).Hom (η.mapObj x₂) (K.resObj f P)) :
    local2Iso α f P x₁ φ₁ = local2Iso α f P x₂ φ₂ := by
  let ΓK := K.grpd V
  let ΓS := S.grpd V
  rcases hff V x₁ x₂ (ΓK.comp (ΓK.inv φ₂) φ₁) with ⟨γ, hγ, _⟩
  have hnat : ΓS.comp (Ψ₂.mapHom (η.mapHom γ)) (alphaComp α x₁) =
      ΓS.comp (alphaComp α x₂) (Ψ₁.mapHom (η.mapHom γ)) := α.natural γ
  rw [hγ, Ψ₂.mapHom_comp, pshGrpdHom_mapHom_inv, Ψ₁.mapHom_comp, pshGrpdHom_mapHom_inv] at hnat
  have hmid : ΓS.comp (Ψ₂.mapHom φ₁) (ΓS.comp (alphaComp α x₁) (ΓS.inv (Ψ₁.mapHom φ₁))) =
      ΓS.comp (Ψ₂.mapHom φ₂) (ΓS.comp (alphaComp α x₂) (ΓS.inv (Ψ₁.mapHom φ₂))) := by
    apply grpd_cancel_left (ΓS.inv (Ψ₂.mapHom φ₂))
    apply grpd_cancel_right (Ψ₁.mapHom φ₁)
    have hL : ΓS.comp (ΓS.comp (ΓS.inv (Ψ₂.mapHom φ₂))
        (ΓS.comp (Ψ₂.mapHom φ₁) (ΓS.comp (alphaComp α x₁) (ΓS.inv (Ψ₁.mapHom φ₁))))) (Ψ₁.mapHom φ₁) =
        ΓS.comp (ΓS.comp (ΓS.inv (Ψ₂.mapHom φ₂)) (Ψ₂.mapHom φ₁)) (alphaComp α x₁) := by
      simp only [ΓS, (S.grpd V).comp_assoc, (S.grpd V).inv_comp, (S.grpd V).comp_id]
    have hR : ΓS.comp (ΓS.comp (ΓS.inv (Ψ₂.mapHom φ₂))
        (ΓS.comp (Ψ₂.mapHom φ₂) (ΓS.comp (alphaComp α x₂) (ΓS.inv (Ψ₁.mapHom φ₂))))) (Ψ₁.mapHom φ₁) =
        ΓS.comp (alphaComp α x₂) (ΓS.comp (ΓS.inv (Ψ₁.mapHom φ₂)) (Ψ₁.mapHom φ₁)) := by
      rw [← ΓS.comp_assoc (ΓS.inv (Ψ₂.mapHom φ₂)), ΓS.inv_comp, ΓS.id_comp,
          ΓS.comp_assoc (alphaComp α x₂)]
    exact hL.trans (hnat.trans hR.symm)
  dsimp only [local2Iso]
  have h1 : (S.grpd V).comp (Ψ₂.mapHom φ₁)
      ((S.grpd V).comp (alphaComp α x₁) ((S.grpd V).comp ((S.grpd V).inv (Ψ₁.mapHom φ₁)) (Ψ₁.mapRes f P))) =
      (S.grpd V).comp ((S.grpd V).comp (Ψ₂.mapHom φ₁)
        ((S.grpd V).comp (alphaComp α x₁) ((S.grpd V).inv (Ψ₁.mapHom φ₁)))) (Ψ₁.mapRes f P) := by
    simp only [(S.grpd V).comp_assoc]
  have h2 : (S.grpd V).comp (Ψ₂.mapHom φ₂)
      ((S.grpd V).comp (alphaComp α x₂) ((S.grpd V).comp ((S.grpd V).inv (Ψ₁.mapHom φ₂)) (Ψ₁.mapRes f P))) =
      (S.grpd V).comp ((S.grpd V).comp (Ψ₂.mapHom φ₂)
        ((S.grpd V).comp (alphaComp α x₂) ((S.grpd V).inv (Ψ₁.mapHom φ₂)))) (Ψ₁.mapRes f P) := by
    simp only [(S.grpd V).comp_assoc]
  rw [h1, h2, hmid]

private theorem local2Iso_res {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K} {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {N V W : C.Obj} (g : C.Hom W V) (f : C.Hom V N) (P : (K.grpd N).Obj)
    (x : (H.grpd V).Obj) (φ : (K.grpd V).Hom (η.mapObj x) (K.resObj f P)) :
    let φ' : (K.grpd W).Hom (η.mapObj (H.resObj g x)) (K.resObj (C.comp f g) P) :=
      (K.grpd W).comp ((K.grpd W).inv (K.resComp g f P))
        ((K.grpd W).comp (K.resHom g φ) ((K.grpd W).inv (η.mapRes g x)))
    (S.grpd W).comp (S.resHom g (local2Iso α f P x φ)) (S.resComp g f (Ψ₁.mapObj P)) =
    (S.grpd W).comp (S.resComp g f (Ψ₂.mapObj P)) (local2Iso α (C.comp f g) P (H.resObj g x) φ') := by
  intro φ'
  let Γ := S.grpd W
  have hc1 := Ψ₁.mapRes_comp g f P
  have hc2 := Ψ₂.mapRes_comp g f P
  have ha : Γ.comp (Γ.comp (Ψ₂.mapHom (η.mapRes g x)) (Ψ₂.mapRes g (η.mapObj x)))
      (S.resHom g (alphaComp α x)) =
    Γ.comp (alphaComp α (H.resObj g x))
      (Γ.comp (Ψ₁.mapHom (η.mapRes g x)) (Ψ₁.mapRes g (η.mapObj x))) := α.compat_res g x
  have hn1 := Ψ₁.mapRes_nat g φ
  have hn2 := Ψ₂.mapRes_nat g φ
  have h1_inv : Γ.comp (Ψ₁.mapRes g (η.mapObj x)) (Γ.inv (S.resHom g (Ψ₁.mapHom φ))) =
      Γ.comp (Γ.inv (Ψ₁.mapHom (K.resHom g φ))) (Ψ₁.mapRes g (K.resObj f P)) := by
    apply grpd_cancel_left (Ψ₁.mapHom (K.resHom g φ))
    apply grpd_cancel_right (S.resHom g (Ψ₁.mapHom φ))
    simp only [Γ, (S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id]
    rw [← (S.grpd W).comp_assoc (Ψ₁.mapHom (K.resHom g φ)), (S.grpd W).comp_inv, (S.grpd W).id_comp, hn1]
  have h2_inv : Γ.comp (S.resHom g (Ψ₂.mapHom φ)) (Γ.inv (Ψ₂.mapRes g (η.mapObj x))) =
      Γ.comp (Γ.inv (Ψ₂.mapRes g (K.resObj f P))) (Ψ₂.mapHom (K.resHom g φ)) := by
    apply grpd_cancel_left (Ψ₂.mapRes g (K.resObj f P))
    apply grpd_cancel_right (Ψ₂.mapRes g (η.mapObj x))
    simp only [Γ, (S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id]
    rw [← (S.grpd W).comp_assoc (Ψ₂.mapRes g (K.resObj f P)), (S.grpd W).comp_inv, (S.grpd W).id_comp, hn2]
  have hha : S.resHom g (alphaComp α x) =
      Γ.comp (Γ.inv (Ψ₂.mapRes g (η.mapObj x)))
        (Γ.comp (Γ.inv (Ψ₂.mapHom (η.mapRes g x)))
          (Γ.comp (alphaComp α (H.resObj g x))
            (Γ.comp (Ψ₁.mapHom (η.mapRes g x)) (Ψ₁.mapRes g (η.mapObj x))))) := by
    apply grpd_cancel_left (Γ.comp (Ψ₂.mapHom (η.mapRes g x)) (Ψ₂.mapRes g (η.mapObj x)))
    rw [ha]
    dsimp only [Γ]
    rw [(S.grpd W).comp_assoc (Ψ₂.mapHom (η.mapRes g x)),
        ← (S.grpd W).comp_assoc (Ψ₂.mapRes g (η.mapObj x)),
        (S.grpd W).comp_inv, (S.grpd W).id_comp,
        ← (S.grpd W).comp_assoc (Ψ₂.mapHom (η.mapRes g x)),
        (S.grpd W).comp_inv, (S.grpd W).id_comp]
  have hL : Γ.comp (S.resHom g (local2Iso α f P x φ)) (S.resComp g f (Ψ₁.mapObj P)) =
      Γ.comp (Γ.inv (S.resHom g (Ψ₂.mapRes f P)))
        (Γ.comp (Γ.inv (Ψ₂.mapRes g (K.resObj f P)))
          (Γ.comp (Ψ₂.mapHom (K.resHom g φ))
            (Γ.comp (Γ.inv (Ψ₂.mapHom (η.mapRes g x)))
              (Γ.comp (alphaComp α (H.resObj g x))
                (Γ.comp (Ψ₁.mapHom (η.mapRes g x))
                  (Γ.comp (Γ.inv (Ψ₁.mapHom (K.resHom g φ)))
                    (Γ.comp (Ψ₁.mapHom (K.resComp g f P)) (Ψ₁.mapRes (C.comp f g) P)))))))) := by
    dsimp only [local2Iso]
    rw [S.resHom_comp, S.resHom_comp, S.resHom_comp, S.resHom_comp,
        pshGrpd_resHom_inv, pshGrpd_resHom_inv, hha]
    calc Γ.comp (Γ.comp (Γ.inv (S.resHom g (Ψ₂.mapRes f P)))
          (Γ.comp (S.resHom g (Ψ₂.mapHom φ))
            (Γ.comp (Γ.comp (Γ.inv (Ψ₂.mapRes g (η.mapObj x)))
              (Γ.comp (Γ.inv (Ψ₂.mapHom (η.mapRes g x)))
                (Γ.comp (alphaComp α (H.resObj g x))
                  (Γ.comp (Ψ₁.mapHom (η.mapRes g x)) (Ψ₁.mapRes g (η.mapObj x))))))
              (Γ.comp (Γ.inv (S.resHom g (Ψ₁.mapHom φ))) (S.resHom g (Ψ₁.mapRes f P))))))
          (S.resComp g f (Ψ₁.mapObj P))
        = Γ.comp (Γ.inv (S.resHom g (Ψ₂.mapRes f P)))
            (Γ.comp (Γ.comp (S.resHom g (Ψ₂.mapHom φ)) (Γ.inv (Ψ₂.mapRes g (η.mapObj x))))
              (Γ.comp (Γ.inv (Ψ₂.mapHom (η.mapRes g x)))
                (Γ.comp (alphaComp α (H.resObj g x))
                  (Γ.comp (Ψ₁.mapHom (η.mapRes g x))
                    (Γ.comp (Γ.comp (Ψ₁.mapRes g (η.mapObj x)) (Γ.inv (S.resHom g (Ψ₁.mapHom φ))))
                      (Γ.comp (S.resHom g (Ψ₁.mapRes f P)) (S.resComp g f (Ψ₁.mapObj P)))))))) := by
          simp only [Γ, (S.grpd W).comp_assoc]
      _ = Γ.comp (Γ.inv (S.resHom g (Ψ₂.mapRes f P)))
            (Γ.comp (Γ.comp (Γ.inv (Ψ₂.mapRes g (K.resObj f P))) (Ψ₂.mapHom (K.resHom g φ)))
              (Γ.comp (Γ.inv (Ψ₂.mapHom (η.mapRes g x)))
                (Γ.comp (alphaComp α (H.resObj g x))
                  (Γ.comp (Ψ₁.mapHom (η.mapRes g x))
                    (Γ.comp (Γ.comp (Γ.inv (Ψ₁.mapHom (K.resHom g φ))) (Ψ₁.mapRes g (K.resObj f P)))
                      (Γ.comp (S.resHom g (Ψ₁.mapRes f P)) (S.resComp g f (Ψ₁.mapObj P)))))))) := by
          rw [h2_inv, h1_inv]
      _ = _ := by
          simp only [Γ, (S.grpd W).comp_assoc]
          rw [← hc1]
  have h2_front : Γ.comp (S.resComp g f (Ψ₂.mapObj P))
      (Γ.comp (Γ.inv (Ψ₂.mapRes (C.comp f g) P)) (Γ.inv (Ψ₂.mapHom (K.resComp g f P)))) =
      Γ.comp (Γ.inv (S.resHom g (Ψ₂.mapRes f P))) (Γ.inv (Ψ₂.mapRes g (K.resObj f P))) := by
    apply grpd_cancel_left (S.resHom g (Ψ₂.mapRes f P))
    apply grpd_cancel_left (Ψ₂.mapRes g (K.resObj f P))
    dsimp only [Γ]
    rw [← (S.grpd W).comp_assoc (S.resHom g (Ψ₂.mapRes f P)),
        ← (S.grpd W).comp_assoc (Ψ₂.mapRes g (K.resObj f P)),
        ← hc2, (S.grpd W).comp_assoc (Ψ₂.mapHom (K.resComp g f P)),
        ← (S.grpd W).comp_assoc (Ψ₂.mapRes (C.comp f g) P), (S.grpd W).comp_inv, (S.grpd W).id_comp,
        (S.grpd W).comp_inv, ← (S.grpd W).comp_assoc (S.resHom g (Ψ₂.mapRes f P)),
        (S.grpd W).comp_inv, (S.grpd W).id_comp, (S.grpd W).comp_inv]
  rw [hL]
  dsimp only [local2Iso, φ']
  rw [Ψ₂.mapHom_comp, Ψ₂.mapHom_comp, pshGrpdHom_mapHom_inv, pshGrpdHom_mapHom_inv,
      Ψ₁.mapHom_comp, Ψ₁.mapHom_comp, pshGrpdHom_mapHom_inv, pshGrpdHom_mapHom_inv,
      grpd_inv_comp, grpd_inv_comp, grpd_inv_inv, grpd_inv_inv]
  simp only [Γ, (S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc ((S.grpd W).inv (S.resHom g (Ψ₂.mapRes f P))), ← h2_front]
  simp only [Γ, (S.grpd W).comp_assoc]

private theorem local2Iso_eq {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K} {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {N V : C.Obj} {f₁ f₂ : C.Hom V N} (e : f₁ = f₂) (P : (K.grpd N).Obj)
    (x : (H.grpd V).Obj) (φ : (K.grpd V).Hom (η.mapObj x) (K.resObj f₁ P)) :
    (S.grpd V).comp (S.eqRes e (Ψ₂.mapObj P)) (local2Iso α f₁ P x φ) =
    (S.grpd V).comp (local2Iso α f₂ P x ((K.grpd V).comp (K.eqRes e P) φ))
      (S.eqRes e (Ψ₁.mapObj P)) := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [(K.grpd V).id_comp, (S.grpd V).id_comp, (S.grpd V).comp_id]

private theorem local2Iso_bridge {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {N V₁ V₂ W : C.Obj}
    (p₁ : C.Hom W V₁) (f₁ : C.Hom V₁ N)
    (p₂ : C.Hom W V₂) (f₂ : C.Hom V₂ N)
    (e : C.comp f₂ p₂ = C.comp f₁ p₁)
    (P : (K.grpd N).Obj)
    (x₁ : (H.grpd V₁).Obj) (φ₁ : (K.grpd V₁).Hom (η.mapObj x₁) (K.resObj f₁ P))
    (x₂ : (H.grpd V₂).Obj) (φ₂ : (K.grpd V₂).Hom (η.mapObj x₂) (K.resObj f₂ P)) :
    let Γ := S.grpd W
    let t₁ := Γ.comp (S.resComp p₁ f₁ (Ψ₁.mapObj P))
      (Γ.comp (S.eqRes e (Ψ₁.mapObj P)) (Γ.inv (S.resComp p₂ f₂ (Ψ₁.mapObj P))))
    let t₂ := Γ.comp (S.resComp p₁ f₁ (Ψ₂.mapObj P))
      (Γ.comp (S.eqRes e (Ψ₂.mapObj P)) (Γ.inv (S.resComp p₂ f₂ (Ψ₂.mapObj P))))
    Γ.comp t₂ (S.resHom p₂ (local2Iso α f₂ P x₂ φ₂)) =
    Γ.comp (S.resHom p₁ (local2Iso α f₁ P x₁ φ₁)) t₁ := by
  intro Γ t₁ t₂
  let φ₁' : (K.grpd W).Hom (η.mapObj (H.resObj p₁ x₁)) (K.resObj (C.comp f₁ p₁) P) :=
    (K.grpd W).comp ((K.grpd W).inv (K.resComp p₁ f₁ P))
      ((K.grpd W).comp (K.resHom p₁ φ₁) ((K.grpd W).inv (η.mapRes p₁ x₁)))
  let φ₂' : (K.grpd W).Hom (η.mapObj (H.resObj p₂ x₂)) (K.resObj (C.comp f₂ p₂) P) :=
    (K.grpd W).comp ((K.grpd W).inv (K.resComp p₂ f₂ P))
      ((K.grpd W).comp (K.resHom p₂ φ₂) ((K.grpd W).inv (η.mapRes p₂ x₂)))
  have hr1 : Γ.comp (S.resHom p₁ (local2Iso α f₁ P x₁ φ₁)) (S.resComp p₁ f₁ (Ψ₁.mapObj P)) =
      Γ.comp (S.resComp p₁ f₁ (Ψ₂.mapObj P)) (local2Iso α (C.comp f₁ p₁) P (H.resObj p₁ x₁) φ₁') :=
    local2Iso_res α p₁ f₁ P x₁ φ₁
  have hr2 : Γ.comp (S.resHom p₂ (local2Iso α f₂ P x₂ φ₂)) (S.resComp p₂ f₂ (Ψ₁.mapObj P)) =
      Γ.comp (S.resComp p₂ f₂ (Ψ₂.mapObj P)) (local2Iso α (C.comp f₂ p₂) P (H.resObj p₂ x₂) φ₂') :=
    local2Iso_res α p₂ f₂ P x₂ φ₂
  have heq := local2Iso_eq α e P (H.resObj p₂ x₂) φ₂'
  have hind := local2Iso_indep hff α (C.comp f₁ p₁) P
    (H.resObj p₂ x₂) (H.resObj p₁ x₁)
    ((K.grpd W).comp (K.eqRes e P) φ₂') φ₁'
  apply grpd_cancel_right (S.resComp p₂ f₂ (Ψ₁.mapObj P))
  dsimp only [t₁, t₂]
  calc Γ.comp (Γ.comp (Γ.comp (S.resComp p₁ f₁ (Ψ₂.mapObj P))
        (Γ.comp (S.eqRes e (Ψ₂.mapObj P)) (Γ.inv (S.resComp p₂ f₂ (Ψ₂.mapObj P)))))
        (S.resHom p₂ (local2Iso α f₂ P x₂ φ₂)))
        (S.resComp p₂ f₂ (Ψ₁.mapObj P))
      = Γ.comp (S.resComp p₁ f₁ (Ψ₂.mapObj P))
          (Γ.comp (S.eqRes e (Ψ₂.mapObj P))
            (Γ.comp (Γ.inv (S.resComp p₂ f₂ (Ψ₂.mapObj P)))
              (Γ.comp (S.resHom p₂ (local2Iso α f₂ P x₂ φ₂))
                (S.resComp p₂ f₂ (Ψ₁.mapObj P))))) := by
        simp only [Γ, (S.grpd W).comp_assoc]
    _ = Γ.comp (S.resComp p₁ f₁ (Ψ₂.mapObj P))
          (Γ.comp (S.eqRes e (Ψ₂.mapObj P))
            (local2Iso α (C.comp f₂ p₂) P (H.resObj p₂ x₂) φ₂')) := by
        rw [hr2, ← (S.grpd W).comp_assoc ((S.grpd W).inv (S.resComp p₂ f₂ (Ψ₂.mapObj P))),
            (S.grpd W).inv_comp, (S.grpd W).id_comp]
    _ = Γ.comp (Γ.comp (S.resComp p₁ f₁ (Ψ₂.mapObj P))
          (local2Iso α (C.comp f₁ p₁) P (H.resObj p₁ x₁) φ₁'))
          (S.eqRes e (Ψ₁.mapObj P)) := by
        rw [heq, hind]; simp only [Γ, (S.grpd W).comp_assoc]
    _ = Γ.comp (Γ.comp (S.resHom p₁ (local2Iso α f₁ P x₁ φ₁))
          (Γ.comp (S.resComp p₁ f₁ (Ψ₁.mapObj P))
            (Γ.comp (S.eqRes e (Ψ₁.mapObj P)) (Γ.inv (S.resComp p₂ f₂ (Ψ₁.mapObj P))))))
          (S.resComp p₂ f₂ (Ψ₁.mapObj P)) := by
        rw [← hr1]
        simp only [Γ, (S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id]

private noncomputable def descend2IsoComp {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (hes : ∀ (N : C.Obj) (P : (K.grpd N).Obj),
      ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
        ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
          Nonempty ((K.grpd (𝒰.dom i)).Hom (η.mapObj x) (K.resObj (𝒰.mor i) P)))
    (hS : IsStack S)
    {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {N : C.Obj} (P : (K.grpd N).Obj) :
    (S.grpd N).Hom (Ψ₁.mapObj P) (Ψ₂.mapObj P) :=
  let 𝒰 := Classical.choose (hes N P)
  let h𝒰 := (Classical.choose_spec (hes N P)).1
  let hx := (Classical.choose_spec (hes N P)).2
  let x : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj := fun i => Classical.choose (hx i)
  let φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (η.mapObj (x i)) (K.resObj (𝒰.mor i) P) :=
    fun i => Classical.choice (Classical.choose_spec (hx i))
  let m : DescentHom (descentRestrictionObj S 𝒰 (Ψ₁.mapObj P))
      (descentRestrictionObj S 𝒰 (Ψ₂.mapObj P)) :=
    ⟨fun i => local2Iso α (𝒰.mor i) P (x i) (φ i),
     fun i j => local2Iso_bridge hff α
       (C.pbFst (𝒰.mor i) (𝒰.mor j)) (𝒰.mor i)
       (C.pbSnd (𝒰.mor i) (𝒰.mor j)) (𝒰.mor j)
       (C.pb_comm (𝒰.mor i) (𝒰.mor j)).symm P (x i) (φ i) (x j) (φ j)⟩
  Classical.choose ((hS 𝒰 h𝒰).1 (Ψ₁.mapObj P) (Ψ₂.mapObj P) m)

private theorem descend2IsoComp_char {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (hes : ∀ (N : C.Obj) (P : (K.grpd N).Obj),
      ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
        ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
          Nonempty ((K.grpd (𝒰.dom i)).Hom (η.mapObj x) (K.resObj (𝒰.mor i) P)))
    (hS : IsStack S)
    {Ψ₁ Ψ₂ : PshGrpdHom K S}
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η))
    {N V : C.Obj} (f : C.Hom V N) (P : (K.grpd N).Obj)
    (y : (H.grpd V).Obj) (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) :
    S.resHom f (descend2IsoComp hff hes hS α P) = local2Iso α f P y ψ := by
  let 𝒰 := Classical.choose (hes N P)
  let h𝒰 := (Classical.choose_spec (hes N P)).1
  let hx := (Classical.choose_spec (hes N P)).2
  let x : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj := fun i => Classical.choose (hx i)
  let φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (η.mapObj (x i)) (K.resObj (𝒰.mor i) P) :=
    fun i => Classical.choice (Classical.choose_spec (hx i))
  have hβ_𝒰 : ∀ i : 𝒰.Idx,
      S.resHom (𝒰.mor i) (descend2IsoComp hff hes hS α P) =
      local2Iso α (𝒰.mor i) P (x i) (φ i) := fun i =>
    congrArg (fun d => d.comp i) (Classical.choose_spec ((hS 𝒰 h𝒰).1 (Ψ₁.mapObj P) (Ψ₂.mapObj P)
      ⟨fun j => local2Iso α (𝒰.mor j) P (x j) (φ j),
       fun i' j' => local2Iso_bridge hff α
         (C.pbFst (𝒰.mor i') (𝒰.mor j')) (𝒰.mor i')
         (C.pbSnd (𝒰.mor i') (𝒰.mor j')) (𝒰.mor j')
         (C.pb_comm (𝒰.mor i') (𝒰.mor j')).symm P (x i') (φ i') (x j') (φ j')⟩)).1
  apply stack_hom_uniq hS (pullbackCoverFamily f 𝒰) (C.isCover_pullback f 𝒰 h𝒰)
  intro i
  let q₁ := C.pbFst f (𝒰.mor i)
  let q₂ := C.pbSnd f (𝒰.mor i)
  let Γ := S.grpd (C.pbObj f (𝒰.mor i))
  have hbr := local2Iso_bridge hff α q₁ f q₂ (𝒰.mor i) (C.pb_comm f (𝒰.mor i)).symm
    P y ψ (x i) (φ i)
  dsimp only [pullbackCoverFamily]
  let t₁ := Γ.comp (S.resComp q₁ f (Ψ₁.mapObj P))
    (Γ.comp (S.eqRes (C.pb_comm f (𝒰.mor i)).symm (Ψ₁.mapObj P))
      (Γ.inv (S.resComp q₂ (𝒰.mor i) (Ψ₁.mapObj P))))
  let t₂ := Γ.comp (S.resComp q₁ f (Ψ₂.mapObj P))
    (Γ.comp (S.eqRes (C.pb_comm f (𝒰.mor i)).symm (Ψ₂.mapObj P))
      (Γ.inv (S.resComp q₂ (𝒰.mor i) (Ψ₂.mapObj P))))
  apply grpd_cancel_right t₁
  have hL : Γ.comp (S.resHom q₁ (S.resHom f (descend2IsoComp hff hes hS α P))) t₁ =
      Γ.comp t₂ (S.resHom q₂ (S.resHom (𝒰.mor i) (descend2IsoComp hff hes hS α P))) := by
    dsimp only [t₁, t₂]
    have h1 := S.resComp_nat q₁ f (descend2IsoComp hff hes hS α P)
    have h2 := S.resComp_nat q₂ (𝒰.mor i) (descend2IsoComp hff hes hS α P)
    have he := pshGrpd_eqRes_nat S (C.pb_comm f (𝒰.mor i)).symm (descend2IsoComp hff hes hS α P)
    have h2_inv : Γ.comp (Γ.inv (S.resComp q₂ (𝒰.mor i) (Ψ₂.mapObj P)))
        (S.resHom q₂ (S.resHom (𝒰.mor i) (descend2IsoComp hff hes hS α P))) =
        Γ.comp (S.resHom (C.comp (𝒰.mor i) q₂) (descend2IsoComp hff hes hS α P))
          (Γ.inv (S.resComp q₂ (𝒰.mor i) (Ψ₁.mapObj P))) := by
      apply grpd_cancel_left (S.resComp q₂ (𝒰.mor i) (Ψ₂.mapObj P))
      apply grpd_cancel_right (S.resComp q₂ (𝒰.mor i) (Ψ₁.mapObj P))
      simp only [Γ, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
      rw [← (S.grpd _).comp_assoc (S.resComp q₂ (𝒰.mor i) (Ψ₂.mapObj P)),
          (S.grpd _).comp_inv, (S.grpd _).id_comp, h2]
    calc Γ.comp (S.resHom q₁ (S.resHom f (descend2IsoComp hff hes hS α P)))
          (Γ.comp (S.resComp q₁ f (Ψ₁.mapObj P))
            (Γ.comp (S.eqRes (C.pb_comm f (𝒰.mor i)).symm (Ψ₁.mapObj P))
              (Γ.inv (S.resComp q₂ (𝒰.mor i) (Ψ₁.mapObj P)))))
        = Γ.comp (S.resComp q₁ f (Ψ₂.mapObj P))
            (Γ.comp (Γ.comp (S.resHom (C.comp f q₁) (descend2IsoComp hff hes hS α P))
              (S.eqRes (C.pb_comm f (𝒰.mor i)).symm (Ψ₁.mapObj P)))
              (Γ.inv (S.resComp q₂ (𝒰.mor i) (Ψ₁.mapObj P)))) := by
          rw [← (S.grpd _).comp_assoc, h1]; simp only [Γ, (S.grpd _).comp_assoc]
      _ = Γ.comp (S.resComp q₁ f (Ψ₂.mapObj P))
            (Γ.comp (S.eqRes (C.pb_comm f (𝒰.mor i)).symm (Ψ₂.mapObj P))
              (Γ.comp (S.resHom (C.comp (𝒰.mor i) q₂) (descend2IsoComp hff hes hS α P))
                (Γ.inv (S.resComp q₂ (𝒰.mor i) (Ψ₁.mapObj P))))) := by
          dsimp only [q₁, q₂] at *; rw [he]; simp only [Γ, (S.grpd _).comp_assoc]
      _ = _ := by rw [← h2_inv]; simp only [Γ, (S.grpd _).comp_assoc]
  rw [hL, hβ_𝒰 i]
  exact hbr

private theorem abstract_stackification_2iso {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (hes : ∀ (N : C.Obj) (P : (K.grpd N).Obj),
      ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
        ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
          Nonempty ((K.grpd (𝒰.dom i)).Hom (η.mapObj x) (K.resObj (𝒰.mor i) P)))
    (hS : IsStack S)
    (Ψ₁ Ψ₂ : PshGrpdHom K S)
    (α : PshGrpdIso (Ψ₁.comp η) (Ψ₂.comp η)) :
    ∃ β : PshGrpdIso Ψ₁ Ψ₂, β.whiskerRight η = α ∧
      ∀ β' : PshGrpdIso Ψ₁ Ψ₂, β'.whiskerRight η = α → β' = β := by
  let β : PshGrpdIso Ψ₁ Ψ₂ :=
    { comp := fun P => descend2IsoComp hff hes hS α P
      natural := fun {N P Q} θ => by
        rcases hes N P with ⟨𝒰, h𝒰, hloc⟩
        apply stack_hom_uniq hS 𝒰 h𝒰
        intro i
        rcases hloc i with ⟨x, ⟨φ⟩⟩
        let u := 𝒰.mor i
        let Γ := S.grpd (𝒰.dom i)
        rw [S.resHom_comp, S.resHom_comp,
            descend2IsoComp_char hff hes hS α u P x φ,
            descend2IsoComp_char hff hes hS α u Q x ((K.grpd _).comp (K.resHom u θ) φ)]
        dsimp only [local2Iso]
        rw [Ψ₂.mapHom_comp, Ψ₁.mapHom_comp, grpd_inv_comp]
        have hn1 := Ψ₁.mapRes_nat u θ
        have hn2 := Ψ₂.mapRes_nat u θ
        have h1 : Γ.comp (Γ.inv (Ψ₁.mapHom (K.resHom u θ)))
            (Γ.comp (Ψ₁.mapRes u Q) (S.resHom u (Ψ₁.mapHom θ))) = Ψ₁.mapRes u P := by
          apply grpd_cancel_left (Ψ₁.mapHom (K.resHom u θ))
          rw [← Γ.comp_assoc, Γ.comp_inv, Γ.id_comp, hn1]
        have h2 : Γ.comp (S.resHom u (Ψ₂.mapHom θ)) (Γ.inv (Ψ₂.mapRes u P)) =
            Γ.comp (Γ.inv (Ψ₂.mapRes u Q)) (Ψ₂.mapHom (K.resHom u θ)) := by
          apply grpd_cancel_left (Ψ₂.mapRes u Q)
          apply grpd_cancel_right (Ψ₂.mapRes u P)
          simp only [Γ, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
          rw [← (S.grpd _).comp_assoc (Ψ₂.mapRes u Q), (S.grpd _).comp_inv, (S.grpd _).id_comp, hn2]
        simp only [(S.grpd _).comp_assoc]
        rw [← (S.grpd _).comp_assoc (S.resHom u (Ψ₂.mapHom θ)), h2]
        rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (Ψ₁.mapHom (K.resHom u θ))),
            (S.grpd _).comp_assoc ((S.grpd _).inv (Ψ₁.mapHom (K.resHom u θ))) (Ψ₁.mapRes u Q),
            h1]
        exact (S.grpd _).comp_assoc _ _ _
      compat_res := fun {N V} f P => by
        rcases hes V (K.resObj f P) with ⟨𝒱, h𝒱, hloc⟩
        apply stack_hom_uniq hS 𝒱 h𝒱
        intro i
        rcases hloc i with ⟨y, ⟨ψ⟩⟩
        let v := 𝒱.mor i
        let Γ := S.grpd (𝒱.dom i)
        rw [S.resHom_comp, S.resHom_comp,
            descend2IsoComp_char hff hes hS α v (K.resObj f P) y ψ]
        have hcomp := descend2IsoComp_char hff hes hS α (C.comp f v) P y
          ((K.grpd _).comp ((K.grpd _).inv (K.resComp v f P)) ψ)
        have hnat := S.resComp_nat v f (descend2IsoComp hff hes hS α P)
        apply grpd_cancel_right (S.resComp v f (Ψ₁.mapObj P))
        have hL : Γ.comp (Γ.comp (S.resHom v (Ψ₂.mapRes f P))
            (S.resHom v (S.resHom f (descend2IsoComp hff hes hS α P))))
            (S.resComp v f (Ψ₁.mapObj P)) =
            Γ.comp (S.resHom v (Ψ₂.mapRes f P))
              (Γ.comp (S.resComp v f (Ψ₂.mapObj P))
                (local2Iso α (C.comp f v) P y ((K.grpd _).comp ((K.grpd _).inv (K.resComp v f P)) ψ))) := by
          rw [Γ.comp_assoc, hnat, hcomp]
        rw [hL]
        dsimp only [local2Iso]
        rw [Ψ₂.mapHom_comp, pshGrpdHom_mapHom_inv, Ψ₁.mapHom_comp, pshGrpdHom_mapHom_inv,
            grpd_inv_comp, grpd_inv_inv]
        have hc1 := Ψ₁.mapRes_comp v f P
        have hc2 := Ψ₂.mapRes_comp v f P
        apply grpd_cancel_left (Ψ₂.mapRes v (K.resObj f P))
        dsimp only [Γ]
        simp only [(S.grpd _).comp_assoc]
        rw [← (S.grpd _).comp_assoc (S.resHom v (Ψ₂.mapRes f P)),
            ← (S.grpd _).comp_assoc (Ψ₂.mapRes v (K.resObj f P)),
            ← hc2, (S.grpd _).comp_assoc (Ψ₂.mapHom (K.resComp v f P)),
            ← (S.grpd _).comp_assoc (Ψ₂.mapRes (C.comp f v) P), (S.grpd _).comp_inv, (S.grpd _).id_comp,
            ← (S.grpd _).comp_assoc (Ψ₂.mapHom (K.resComp v f P)), (S.grpd _).comp_inv, (S.grpd _).id_comp,
            ← (S.grpd _).comp_assoc (Ψ₂.mapRes v (K.resObj f P)), (S.grpd _).comp_inv, (S.grpd _).id_comp,
            hc1] }
  refine ⟨β, ?_, ?_⟩
  · apply pshGrpdIso_ext; intro U x
    change descend2IsoComp hff hes hS α (η.mapObj x) = alphaComp α x
    let Γ := S.grpd U
    have hch := descend2IsoComp_char hff hes hS α (C.id U) (η.mapObj x)
      (H.resObj (C.id U) x) ((K.grpd U).inv (η.mapRes (C.id U) x))
    have ha : Γ.comp (Γ.comp (Ψ₂.mapHom (η.mapRes (C.id U) x)) (Ψ₂.mapRes (C.id U) (η.mapObj x)))
        (S.resHom (C.id U) (alphaComp α x)) =
      Γ.comp (alphaComp α (H.resObj (C.id U) x))
        (Γ.comp (Ψ₁.mapHom (η.mapRes (C.id U) x)) (Ψ₁.mapRes (C.id U) (η.mapObj x))) :=
      α.compat_res (C.id U) x
    have hres : S.resHom (C.id U) (descend2IsoComp hff hes hS α (η.mapObj x)) =
        S.resHom (C.id U) (alphaComp α x) := by
      rw [hch]
      dsimp only [local2Iso]
      rw [pshGrpdHom_mapHom_inv, pshGrpdHom_mapHom_inv, grpd_inv_inv]
      apply grpd_cancel_left (Γ.comp (Ψ₂.mapHom (η.mapRes (C.id U) x)) (Ψ₂.mapRes (C.id U) (η.mapObj x)))
      rw [ha]
      dsimp only [Γ]
      rw [(S.grpd U).comp_assoc (Ψ₂.mapHom (η.mapRes (C.id U) x)),
          ← (S.grpd U).comp_assoc (Ψ₂.mapRes (C.id U) (η.mapObj x)),
          (S.grpd U).comp_inv, (S.grpd U).id_comp,
          ← (S.grpd U).comp_assoc (Ψ₂.mapHom (η.mapRes (C.id U) x)),
          (S.grpd U).comp_inv, (S.grpd U).id_comp]
    have h1 := S.resId_nat (descend2IsoComp hff hes hS α (η.mapObj x))
    have h2 := S.resId_nat (alphaComp α x)
    rw [hres] at h1
    exact grpd_cancel_right (S.resId (Ψ₁.mapObj (η.mapObj x))) (h1.trans h2.symm)
  · intro β' hβ'
    apply pshGrpdIso_ext; intro N P
    rcases hes N P with ⟨𝒰, h𝒰, hloc⟩
    apply stack_hom_uniq hS 𝒰 h𝒰
    intro i
    rcases hloc i with ⟨x, ⟨φ⟩⟩
    let u := 𝒰.mor i
    let Γ := S.grpd (𝒰.dom i)
    have hch := descend2IsoComp_char hff hes hS α u P x φ
    have hc := β'.compat_res u P
    have hn := β'.natural φ
    have hw : β'.comp (η.mapObj x) = alphaComp α x := congrArg (fun γ => γ.comp x) hβ'
    rw [hch]
    dsimp only [local2Iso]
    apply grpd_cancel_left (Ψ₂.mapRes u P)
    rw [hc, ← Γ.comp_assoc, Γ.comp_inv, Γ.id_comp]
    apply grpd_cancel_right (Γ.inv (Ψ₁.mapRes u P))
    rw [Γ.comp_assoc, Γ.comp_inv, Γ.comp_id,
        Γ.comp_assoc (Ψ₂.mapHom φ), Γ.comp_assoc (alphaComp α x),
        Γ.comp_assoc (Γ.inv (Ψ₁.mapHom φ)), Γ.comp_inv, Γ.comp_id]
    apply grpd_cancel_right (Ψ₁.mapHom φ)
    rw [← hn, hw, Γ.comp_assoc (Ψ₂.mapHom φ), Γ.comp_assoc (alphaComp α x),
        Γ.inv_comp, Γ.comp_id]

/-! ### 5F. Abstract Stackification: 1-Morphism Local Trivialization (`extLocal`) -/

/-- Helper: `S.resComp_assoc` rewritten with `S.eqRes` instead of `cast`. -/
private theorem pshGrpd_resComp_assoc_eqRes {C : Site} (H : PshGrpd.{u} C)
    {T U V W : C.Obj} (h : C.Hom T W) (f : C.Hom W V) (g : C.Hom V U) (x : (H.grpd U).Obj) :
    (H.grpd T).comp (H.resHom h (H.resComp f g x)) (H.resComp h (C.comp g f) x) =
    (H.grpd T).comp (H.resComp h f (H.resObj g x))
      ((H.grpd T).comp (H.resComp (C.comp f h) g x) (H.eqRes (C.comp_assoc g f h) x)) := by
  have hcast : ∀ {p q : C.Hom T U} (e : p = q),
      cast (by rw [e]) ((H.grpd T).id (H.resObj p x)) = H.eqRes e x := by
    intro p q e; cases e; rfl
  have ha := H.resComp_assoc h f g x
  rw [hcast (C.comp_assoc g f h)] at ha
  exact ha

/-- Helper: `H.eqRes` commutes with `H.resComp` on the first morphism. -/
private theorem pshGrpd_eqRes_resComp {C : Site} (H : PshGrpd.{u} C)
    {U V W : C.Obj} {f₁ f₂ : C.Hom W V} (e : f₁ = f₂) (g : C.Hom V U) (x : (H.grpd U).Obj) :
    (H.grpd W).comp (H.eqRes e (H.resObj g x)) (H.resComp f₁ g x) =
    (H.grpd W).comp (H.resComp f₂ g x) (H.eqRes (congrArg (C.comp g) e) x) := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [(H.grpd W).id_comp, (H.grpd W).comp_id]

/-- Helper: `H.resHom a (H.eqRes e x)` commutes with `H.resComp`. -/
private theorem pshGrpd_resHom_eqRes {C : Site} (H : PshGrpd.{u} C)
    {U V W : C.Obj} (a : C.Hom W V) {f₁ f₂ : C.Hom V U} (e : f₁ = f₂) (x : (H.grpd U).Obj) :
    (H.grpd W).comp (H.resHom a (H.eqRes e x)) (H.resComp a f₁ x) =
    (H.grpd W).comp (H.resComp a f₂ x) (H.eqRes (congrArg (fun k => C.comp k a) e) x) := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [H.resHom_id, (H.grpd W).id_comp, (H.grpd W).comp_id]

/-- Bundled chosen local trivialization and descended object in `S` for `P : K(N)`. -/
private structure ExtData {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (Φ : PshGrpdHom H S) {N : C.Obj} (P : (K.grpd N).Obj) where
  cov : CoverFamily C.toCatWithPB N
  isCov : C.IsCover cov
  locObj : ∀ i : cov.Idx, (H.grpd (cov.dom i)).Obj
  locIso : ∀ i : cov.Idx, (K.grpd (cov.dom i)).Hom (η.mapObj (locObj i)) (K.resObj (cov.mor i) P)
  obj : (S.grpd N).Obj
  delta : DescentHom (descentRestrictionObj S cov obj)
    (pushDescentDatum Φ (trivDescentDatum η hff P cov locObj locIso))

/-- Typed wrapper for `extDelta E i` with clean domain and codomain. -/
private def extDelta {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (i : E.cov.Idx) :
    (S.grpd (E.cov.dom i)).Hom (S.resObj (E.cov.mor i) E.obj) (Φ.mapObj (E.locObj i)) :=
  E.delta.comp i

private noncomputable def chooseExtData {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (hes : ∀ (N : C.Obj) (P : (K.grpd N).Obj),
      ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
        ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
          Nonempty ((K.grpd (𝒰.dom i)).Hom (η.mapObj x) (K.resObj (𝒰.mor i) P)))
    (hS : IsStack S) (Φ : PshGrpdHom H S) {N : C.Obj} (P : (K.grpd N).Obj) :
    ExtData η hff Φ P :=
  let 𝒰 := Classical.choose (hes N P)
  let h𝒰 := (Classical.choose_spec (hes N P)).1
  let hx := (Classical.choose_spec (hes N P)).2
  let x : ∀ i : 𝒰.Idx, (H.grpd (𝒰.dom i)).Obj := fun i => Classical.choose (hx i)
  let φ : ∀ i : 𝒰.Idx, (K.grpd (𝒰.dom i)).Hom (η.mapObj (x i)) (K.resObj (𝒰.mor i) P) :=
    fun i => Classical.choice (Classical.choose_spec (hx i))
  let d := pushDescentDatum Φ (trivDescentDatum η hff P 𝒰 x φ)
  let hex := (hS 𝒰 h𝒰).2 d
  let X := Classical.choose hex
  let δ := Classical.choice (Classical.choose_spec hex)
  { cov := 𝒰, isCov := h𝒰, locObj := x, locIso := φ, obj := X, delta := δ }

/-- Given a factorization `C.comp (E.cov.mor i) q = h` and a trivialization `(y, ψ)` of `K.resObj h P`,
lift the comparison morphism `η(H.resObj q (E.locObj i)) → η(y)` along `η` via `hff`. -/
private noncomputable def extLift {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) {W : C.Obj} (i : E.cov.Idx) (q : C.Hom W (E.cov.dom i))
    (h : C.Hom W N) (eh : C.comp (E.cov.mor i) q = h)
    (y : (H.grpd W).Obj) (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj h P)) :
    (H.grpd W).Hom (H.resObj q (E.locObj i)) y :=
  let ΓK := K.grpd W
  Classical.choose (hff W (H.resObj q (E.locObj i)) y
    (ΓK.comp (ΓK.inv ψ)
      (ΓK.comp (K.eqRes eh P)
        (ΓK.comp (ΓK.inv (K.resComp q (E.cov.mor i) P))
          (ΓK.comp (K.resHom q (E.locIso i)) (ΓK.inv (η.mapRes q (E.locObj i))))))))

private theorem extLift_spec {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) {W : C.Obj} (i : E.cov.Idx) (q : C.Hom W (E.cov.dom i))
    (h : C.Hom W N) (eh : C.comp (E.cov.mor i) q = h)
    (y : (H.grpd W).Obj) (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj h P)) :
    let ΓK := K.grpd W
    η.mapHom (extLift E i q h eh y ψ) =
      ΓK.comp (ΓK.inv ψ)
        (ΓK.comp (K.eqRes eh P)
          (ΓK.comp (ΓK.inv (K.resComp q (E.cov.mor i) P))
            (ΓK.comp (K.resHom q (E.locIso i)) (ΓK.inv (η.mapRes q (E.locObj i)))))) :=
  (Classical.choose_spec (hff W (H.resObj q (E.locObj i)) y _)).1

/-- The local comparison isomorphism `S.resObj h E.obj → Φ.mapObj y` induced by a factorization
`C.comp (E.cov.mor i) q = h`. -/
private noncomputable def extStep {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) {W : C.Obj} (i : E.cov.Idx) (q : C.Hom W (E.cov.dom i))
    (h : C.Hom W N) (eh : C.comp (E.cov.mor i) q = h)
    (y : (H.grpd W).Obj) (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj h P)) :
    (S.grpd W).Hom (S.resObj h E.obj) (Φ.mapObj y) :=
  let Γ := S.grpd W
  Γ.comp (Φ.mapHom (extLift E i q h eh y ψ))
    (Γ.comp (Φ.mapRes q (E.locObj i))
      (Γ.comp (S.resHom q (extDelta E i))
        (Γ.comp (S.resComp q (E.cov.mor i) E.obj) (S.eqRes eh.symm E.obj))))

/-- `extStep` is independent of the choice of chart `(i, q)` through which `h` factors! -/
private theorem extStep_indep {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) {W : C.Obj}
    (i j : E.cov.Idx) (q₁ : C.Hom W (E.cov.dom i)) (q₂ : C.Hom W (E.cov.dom j))
    (h : C.Hom W N) (e₁ : C.comp (E.cov.mor i) q₁ = h) (e₂ : C.comp (E.cov.mor j) q₂ = h)
    (y : (H.grpd W).Obj) (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj h P)) :
    extStep E i q₁ h e₁ y ψ = extStep E j q₂ h e₂ y ψ := by
  let p₁ := C.pbFst (E.cov.mor i) (E.cov.mor j)
  let p₂ := C.pbSnd (E.cov.mor i) (E.cov.mor j)
  let r : C.Hom W (C.pbObj (E.cov.mor i) (E.cov.mor j)) :=
    C.pbLift q₁ q₂ (e₁.trans e₂.symm)
  have hr1 : C.comp p₁ r = q₁ := C.pbLift_fst _ _ _
  have hr2 : C.comp p₂ r = q₂ := C.pbLift_snd _ _ _
  let γ := trivDescentTrans η hff P E.cov E.locObj E.locIso i j
  let ΓH := H.grpd W
  let ΓK := K.grpd W
  let ΓS := S.grpd W
  -- Step 1: Compare `extLift E i q₁` and `extLift E j q₂` via `H.pullHom r p₁ p₂ γ`
  have hlift : ΓH.comp (extLift E i q₁ h e₁ y ψ)
      (ΓH.comp (H.eqRes hr1 (E.locObj i))
        (ΓH.comp (H.pullHom r p₁ p₂ γ) (H.eqRes hr2.symm (E.locObj j)))) =
      extLift E j q₂ h e₂ y ψ := by
    have hinj : ∀ {a b : ΓH.Hom (H.resObj q₂ (E.locObj j)) y},
        η.mapHom a = η.mapHom b → a = b := by
      intro a b hab
      rcases hff W _ _ (η.mapHom a) with ⟨u, _, hu⟩
      exact (hu a rfl).trans (hu b hab.symm).symm
    apply hinj
    rw [η.mapHom_comp, η.mapHom_comp, η.mapHom_comp,
        extLift_spec E i q₁ h e₁ y ψ, extLift_spec E j q₂ h e₂ y ψ]
    have hγ_conj : (K.grpd _).comp ((K.grpd _).inv (η.mapRes p₁ (E.locObj i)))
        ((K.grpd _).comp (η.mapHom γ) (η.mapRes p₂ (E.locObj j))) =
        (K.grpd _).comp ((K.grpd _).inv (K.resHom p₁ (E.locIso i)))
          ((K.grpd _).comp ((descentRestrictionObj K E.cov P).trans i j)
            (K.resHom p₂ (E.locIso j))) := by
      have hsp := trivDescentTrans_spec η hff P E.cov E.locObj E.locIso i j
      dsimp only at hsp
      rw [hsp, ← (K.grpd _).comp_assoc, ← (K.grpd _).comp_assoc, (K.grpd _).inv_comp,
          (K.grpd _).id_comp]
      exact ((K.grpd _).comp_assoc _ _ _).trans (congrArg ((K.grpd _).comp _)
        (((K.grpd _).comp_assoc ((descentRestrictionObj K E.cov P).trans i j) _ _).trans
          (congrArg ((K.grpd _).comp _)
            (((K.grpd _).comp_assoc _ _ _).trans
              ((congrArg ((K.grpd _).comp _) ((K.grpd _).inv_comp _)).trans
                ((K.grpd _).comp_id _))))))
    have hpull_η := pshGrpdHom_pullHom η r p₁ p₂ γ
    rw [hγ_conj] at hpull_η
    -- Compute `K.pullHom r p₁ p₂ (resHom p₁ (φ i)⁻¹ ∘ trans i j ∘ resHom p₂ (φ j))`
    have hpull_K : ΓK.comp (ΓK.inv (η.mapRes (C.comp p₁ r) (E.locObj i)))
        (ΓK.comp (η.mapHom (H.pullHom r p₁ p₂ γ)) (η.mapRes (C.comp p₂ r) (E.locObj j))) =
        ΓK.comp (ΓK.inv (K.resHom (C.comp p₁ r) (E.locIso i)))
          (ΓK.comp (K.resComp (C.comp p₁ r) (E.cov.mor i) P)
            (ΓK.comp (K.eqRes (show C.comp (E.cov.mor j) (C.comp p₂ r) =
                C.comp (E.cov.mor i) (C.comp p₁ r) by rw [hr1, hr2, e₁, e₂]) P)
              (ΓK.comp (ΓK.inv (K.resComp (C.comp p₂ r) (E.cov.mor j) P))
                (K.resHom (C.comp p₂ r) (E.locIso j))))) := by
      rw [← hpull_η]
      dsimp only [PshGrpd.pullHom, descentRestrictionObj]
      rw [K.resHom_comp, K.resHom_comp, K.resHom_comp, K.resHom_comp,
          pshGrpd_resHom_inv, pshGrpd_resHom_inv]
      have hn1 : ΓK.comp (ΓK.inv (K.resComp r p₁ (η.mapObj (E.locObj i))))
          (ΓK.inv (K.resHom r (K.resHom p₁ (E.locIso i)))) =
          ΓK.comp (ΓK.inv (K.resHom (C.comp p₁ r) (E.locIso i)))
            (ΓK.inv (K.resComp r p₁ (K.resObj (E.cov.mor i) P))) := by
        have h := congrArg ΓK.inv (K.resComp_nat r p₁ (E.locIso i))
        rw [grpd_inv_comp, grpd_inv_comp] at h; exact h
      have hn2 := K.resComp_nat r p₂ (E.locIso j)
      have ha1 := pshGrpd_resComp_assoc_eqRes K r p₁ (E.cov.mor i) P
      have ha1' : ΓK.comp (ΓK.inv (K.resComp r p₁ (K.resObj (E.cov.mor i) P)))
          (ΓK.comp (K.resHom r (K.resComp p₁ (E.cov.mor i) P))
            (K.resComp r (C.comp (E.cov.mor i) p₁) P)) =
          ΓK.comp (K.resComp (C.comp p₁ r) (E.cov.mor i) P)
            (K.eqRes (C.comp_assoc (E.cov.mor i) p₁ r) P) := by
        rw [ha1, ← ΓK.comp_assoc, ΓK.inv_comp, ΓK.id_comp]
      have ha2 := pshGrpd_resComp_assoc_eqRes K r p₂ (E.cov.mor j) P
      have ha2' : ΓK.comp (ΓK.inv (K.resComp r (C.comp (E.cov.mor j) p₂) P))
          (ΓK.comp (ΓK.inv (K.resHom r (K.resComp p₂ (E.cov.mor j) P)))
            (K.resComp r p₂ (K.resObj (E.cov.mor j) P))) =
          ΓK.comp (K.eqRes (C.comp_assoc (E.cov.mor j) p₂ r).symm P)
            (ΓK.inv (K.resComp (C.comp p₂ r) (E.cov.mor j) P)) := by
        have ha2_mid : ΓK.comp (ΓK.inv (K.resComp r p₂ (K.resObj (E.cov.mor j) P)))
            (ΓK.comp (K.resHom r (K.resComp p₂ (E.cov.mor j) P))
              (K.resComp r (C.comp (E.cov.mor j) p₂) P)) =
            ΓK.comp (K.resComp (C.comp p₂ r) (E.cov.mor j) P)
              (K.eqRes (C.comp_assoc (E.cov.mor j) p₂ r) P) := by
          rw [ha2, ← ΓK.comp_assoc, ΓK.inv_comp, ΓK.id_comp]
        have hi2 := congrArg ΓK.inv ha2_mid
        rw [grpd_inv_comp, grpd_inv_comp, grpd_inv_comp, grpd_inv_inv, pshGrpd_eqRes_symm,
            ΓK.comp_assoc] at hi2
        exact hi2
      have heq_pb : C.comp (C.comp (E.cov.mor j) p₂) r = C.comp (C.comp (E.cov.mor i) p₁) r :=
        congrArg (fun k => C.comp k r) (C.pb_comm (E.cov.mor i) (E.cov.mor j)).symm
      have heq_r := pshGrpd_resHom_eqRes K r (C.pb_comm (E.cov.mor i) (E.cov.mor j)).symm P
      have heq_r' : K.resHom r (K.eqRes (C.pb_comm (E.cov.mor i) (E.cov.mor j)).symm P) =
          ΓK.comp (K.resComp r (C.comp (E.cov.mor i) p₁) P)
            (ΓK.comp (K.eqRes heq_pb P)
              (ΓK.inv (K.resComp r (C.comp (E.cov.mor j) p₂) P))) := by
        apply grpd_cancel_right (K.resComp r (C.comp (E.cov.mor j) p₂) P)
        rw [heq_r, ΓK.comp_assoc, ΓK.comp_assoc, ΓK.inv_comp, ΓK.comp_id]
      rw [heq_r']
      calc ΓK.comp (ΓK.inv (K.resComp r p₁ (η.mapObj (E.locObj i))))
            (ΓK.comp (ΓK.comp (ΓK.inv (K.resHom r (K.resHom p₁ (E.locIso i))))
              (ΓK.comp (ΓK.comp (K.resHom r (K.resComp p₁ (E.cov.mor i) P))
                (ΓK.comp (ΓK.comp (K.resComp r (C.comp (E.cov.mor i) p₁) P)
                  (ΓK.comp (K.eqRes heq_pb P) (ΓK.inv (K.resComp r (C.comp (E.cov.mor j) p₂) P))))
                  (ΓK.inv (K.resHom r (K.resComp p₂ (E.cov.mor j) P)))))
                (K.resHom r (K.resHom p₂ (E.locIso j)))))
              (K.resComp r p₂ (η.mapObj (E.locObj j))))
          = ΓK.comp (ΓK.comp (ΓK.inv (K.resComp r p₁ (η.mapObj (E.locObj i))))
              (ΓK.inv (K.resHom r (K.resHom p₁ (E.locIso i)))))
              (ΓK.comp (K.resHom r (K.resComp p₁ (E.cov.mor i) P))
                (ΓK.comp (K.resComp r (C.comp (E.cov.mor i) p₁) P)
                  (ΓK.comp (K.eqRes heq_pb P)
                    (ΓK.comp (ΓK.inv (K.resComp r (C.comp (E.cov.mor j) p₂) P))
                      (ΓK.comp (ΓK.inv (K.resHom r (K.resComp p₂ (E.cov.mor j) P)))
                        (ΓK.comp (K.resHom r (K.resHom p₂ (E.locIso j)))
                          (K.resComp r p₂ (η.mapObj (E.locObj j))))))))) := by
            simp only [ΓK, (K.grpd W).comp_assoc]
        _ = ΓK.comp (ΓK.inv (K.resHom (C.comp p₁ r) (E.locIso i)))
              (ΓK.comp (ΓK.comp (ΓK.inv (K.resComp r p₁ (K.resObj (E.cov.mor i) P)))
                (ΓK.comp (K.resHom r (K.resComp p₁ (E.cov.mor i) P))
                  (K.resComp r (C.comp (E.cov.mor i) p₁) P)))
                (ΓK.comp (K.eqRes heq_pb P)
                  (ΓK.comp (ΓK.comp (ΓK.inv (K.resComp r (C.comp (E.cov.mor j) p₂) P))
                    (ΓK.comp (ΓK.inv (K.resHom r (K.resComp p₂ (E.cov.mor j) P)))
                      (K.resComp r p₂ (K.resObj (E.cov.mor j) P))))
                    (K.resHom (C.comp p₂ r) (E.locIso j))))) := by
            rw [hn1, hn2]; simp only [ΓK, (K.grpd W).comp_assoc]
        _ = ΓK.comp (ΓK.inv (K.resHom (C.comp p₁ r) (E.locIso i)))
              (ΓK.comp (K.resComp (C.comp p₁ r) (E.cov.mor i) P)
                (ΓK.comp (ΓK.comp (K.eqRes (C.comp_assoc (E.cov.mor i) p₁ r) P)
                  (ΓK.comp (K.eqRes heq_pb P) (K.eqRes (C.comp_assoc (E.cov.mor j) p₂ r).symm P)))
                  (ΓK.comp (ΓK.inv (K.resComp (C.comp p₂ r) (E.cov.mor j) P))
                    (K.resHom (C.comp p₂ r) (E.locIso j))))) := by
            rw [ha1', ha2']; simp only [ΓK, (K.grpd W).comp_assoc]
        _ = _ := by
            rw [pshGrpd_eqRes_trans, pshGrpd_eqRes_trans]
    -- Now combine hpull_K with η.mapRes and hr1, hr2!
    have hη1 := pshGrpdHom_mapRes_eq η hr1 (E.locObj i)
    have hη2 := pshGrpdHom_mapRes_eq η hr2.symm (E.locObj j)
    have hK_iso1 := pshGrpd_eqRes_nat K hr1 (E.locIso i)
    have hK_iso2 := pshGrpd_eqRes_nat K hr2.symm (E.locIso j)
    have hK_rc1 := pshGrpd_eqRes_resComp K hr1 (E.cov.mor i) P
    have hK_rc2 := pshGrpd_eqRes_resComp K hr2.symm (E.cov.mor j) P
    -- Simplify `η.mapRes q₁⁻¹ ∘ η.mapHom (H.eqRes hr1)` and `η.mapHom (H.eqRes hr2.symm)`
    have h1_c : ΓK.comp (ΓK.inv (η.mapRes q₁ (E.locObj i))) (η.mapHom (H.eqRes hr1 (E.locObj i))) =
        ΓK.comp (K.eqRes hr1 (η.mapObj (E.locObj i)))
          (ΓK.inv (η.mapRes (C.comp p₁ r) (E.locObj i))) := by
      apply grpd_cancel_left (η.mapRes q₁ (E.locObj i))
      apply grpd_cancel_right (η.mapRes (C.comp p₁ r) (E.locObj i))
      simp only [ΓK, (K.grpd W).comp_assoc, (K.grpd W).inv_comp, (K.grpd W).comp_id]
      rw [← (K.grpd W).comp_assoc (η.mapRes q₁ (E.locObj i)), (K.grpd W).comp_inv,
          (K.grpd W).id_comp, hη1]
    have h2_c : η.mapHom (H.eqRes hr2.symm (E.locObj j)) =
        ΓK.comp (η.mapRes (C.comp p₂ r) (E.locObj j))
          (ΓK.comp (K.eqRes hr2.symm (η.mapObj (E.locObj j)))
            (ΓK.inv (η.mapRes q₂ (E.locObj j)))) := by
      apply grpd_cancel_right (η.mapRes q₂ (E.locObj j))
      rw [← hη2]; simp only [ΓK, (K.grpd W).comp_assoc, (K.grpd W).inv_comp, (K.grpd W).comp_id]
    have hK1_inv : ΓK.comp (K.resHom q₁ (E.locIso i)) (K.eqRes hr1 (η.mapObj (E.locObj i))) =
        ΓK.comp (K.eqRes hr1 (K.resObj (E.cov.mor i) P)) (K.resHom (C.comp p₁ r) (E.locIso i)) :=
      hK_iso1
    have hK_rc1_inv : ΓK.comp (ΓK.inv (K.resComp q₁ (E.cov.mor i) P))
        (ΓK.comp (K.eqRes hr1 (K.resObj (E.cov.mor i) P))
          (K.resComp (C.comp p₁ r) (E.cov.mor i) P)) =
        K.eqRes (congrArg (C.comp (E.cov.mor i)) hr1) P := by
      rw [hK_rc1, ← ΓK.comp_assoc, ΓK.inv_comp, ΓK.id_comp]
    have hK_rc2_inv : ΓK.comp (ΓK.inv (K.resComp (C.comp p₂ r) (E.cov.mor j) P))
        (K.eqRes hr2.symm (K.resObj (E.cov.mor j) P)) =
        ΓK.comp (K.eqRes (congrArg (C.comp (E.cov.mor j)) hr2.symm) P)
          (ΓK.inv (K.resComp q₂ (E.cov.mor j) P)) := by
      apply grpd_cancel_left (K.resComp (C.comp p₂ r) (E.cov.mor j) P)
      apply grpd_cancel_right (K.resComp q₂ (E.cov.mor j) P)
      simp only [ΓK, (K.grpd W).comp_assoc, (K.grpd W).inv_comp, (K.grpd W).comp_id]
      rw [← (K.grpd W).comp_assoc (K.resComp (C.comp p₂ r) (E.cov.mor j) P),
          (K.grpd W).comp_inv, (K.grpd W).id_comp, hK_rc2]
    dsimp only [ΓK] at hpull_K h1_c h2_c hK1_inv hK_rc1_inv hK_rc2_inv
    rw [h2_c]
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc ((K.grpd W).inv (η.mapRes q₁ (E.locObj i))), h1_c]
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc (η.mapHom (H.pullHom r p₁ p₂ γ)),
        ← (K.grpd W).comp_assoc ((K.grpd W).inv (η.mapRes (C.comp p₁ r) (E.locObj i))),
        hpull_K]
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc (K.resHom q₁ (E.locIso i)), hK1_inv]
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc (K.resHom (C.comp p₁ r) (E.locIso i)),
        (K.grpd W).comp_inv, (K.grpd W).id_comp]
    rw [← (K.grpd W).comp_assoc (K.eqRes hr1 _),
        ← (K.grpd W).comp_assoc ((K.grpd W).inv (K.resComp q₁ (E.cov.mor i) P)),
        hK_rc1_inv]
    rw [← (K.grpd W).comp_assoc (K.resHom (C.comp p₂ r) (E.locIso j)), hK_iso2]
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc ((K.grpd W).inv (K.resComp (C.comp p₂ r) (E.cov.mor j) P)),
        hK_rc2_inv]
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc (K.eqRes e₁ P), pshGrpd_eqRes_trans,
        ← (K.grpd W).comp_assoc (K.eqRes _ P), pshGrpd_eqRes_trans,
        ← (K.grpd W).comp_assoc (K.eqRes _ P), pshGrpd_eqRes_trans]
  -- Step 2: Pull back `E.delta.compat i j` along `r` and substitute `hlift`!
  have hcompat := E.delta.compat i j
  have hcompat_r := congrArg (S.resHom r) hcompat
  rw [S.resHom_comp, S.resHom_comp] at hcompat_r
  dsimp only [pushDescentDatum, trivDescentDatum, descentRestrictionObj] at hcompat_r
  -- Pull `E.delta.compat` via `S.pullHom r p₁ p₂`
  have hpull_Φ := pshGrpdHom_pullHom Φ r p₁ p₂ γ
  -- Express `S.resHom r ((pushDescentDatum ...).trans i j)` using `hpull_Φ`
  have hS_trans : ΓS.comp (ΓS.inv (Φ.mapRes (C.comp p₁ r) (E.locObj i)))
      (ΓS.comp (Φ.mapHom (H.pullHom r p₁ p₂ γ))
        (ΓS.comp (Φ.mapRes (C.comp p₂ r) (E.locObj j))
          (ΓS.comp (S.resHom (C.comp p₂ r) (extDelta E j))
            (S.resComp (C.comp p₂ r) (E.cov.mor j) E.obj)))) =
      ΓS.comp (S.resHom (C.comp p₁ r) (extDelta E i))
        (ΓS.comp (S.resComp (C.comp p₁ r) (E.cov.mor i) E.obj)
          (S.eqRes (show C.comp (E.cov.mor j) (C.comp p₂ r) =
            C.comp (E.cov.mor i) (C.comp p₁ r) by rw [hr1, hr2, e₁, e₂]) E.obj)) := by
    let tS : (S.grpd (C.pbObj (E.cov.mor i) (E.cov.mor j))).Hom
        (S.resObj p₂ (S.resObj (E.cov.mor j) E.obj)) (S.resObj p₁ (S.resObj (E.cov.mor i) E.obj)) :=
      (descentRestrictionObj S E.cov E.obj).trans i j
    have hleft : ΓS.comp (S.pullHom r p₁ p₂
        ((S.grpd _).comp ((S.grpd _).inv (Φ.mapRes p₁ (E.locObj i)))
          ((S.grpd _).comp (Φ.mapHom γ) (Φ.mapRes p₂ (E.locObj j)))))
        (S.resHom (C.comp p₂ r) (extDelta E j)) =
        ΓS.comp (S.resHom (C.comp p₁ r) (extDelta E i)) (S.pullHom r p₁ p₂ tS) := by
      dsimp only [PshGrpd.pullHom]
      have hn1 := S.resComp_nat r p₁ (extDelta E i)
      have hn2 := S.resComp_nat r p₂ (extDelta E j)
      have hcompat_r' : (S.grpd W).comp
          (S.resHom r ((S.grpd (C.pbObj (E.cov.mor i) (E.cov.mor j))).comp
            ((S.grpd (C.pbObj (E.cov.mor i) (E.cov.mor j))).inv (Φ.mapRes p₁ (E.locObj i)))
            ((S.grpd (C.pbObj (E.cov.mor i) (E.cov.mor j))).comp (Φ.mapHom γ) (Φ.mapRes p₂ (E.locObj j)))))
          (S.resHom r (S.resHom p₂ (extDelta E j))) =
          (S.grpd W).comp (S.resHom r (S.resHom p₁ (extDelta E i))) (S.resHom r tS) := hcompat_r
      simp only [ΓS, (S.grpd W).comp_assoc]
      rw [← hn2, ← (S.grpd W).comp_assoc (S.resHom r _), hcompat_r']
      have hn1' : (S.grpd W).comp ((S.grpd W).inv (S.resComp r p₁ (Φ.mapObj (E.locObj i))))
          (S.resHom r (S.resHom p₁ (extDelta E i))) =
          (S.grpd W).comp (S.resHom (C.comp p₁ r) (extDelta E i))
            ((S.grpd W).inv (S.resComp r p₁ (S.resObj (E.cov.mor i) E.obj))) := by
        apply grpd_cancel_left (S.resComp r p₁ (Φ.mapObj (E.locObj i)))
        apply grpd_cancel_right (S.resComp r p₁ (S.resObj (E.cov.mor i) E.obj))
        simp only [(S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id]
        rw [← (S.grpd W).comp_assoc (S.resComp r p₁ (Φ.mapObj (E.locObj i))),
            (S.grpd W).comp_inv, (S.grpd W).id_comp, hn1]
      simp only [(S.grpd W).comp_assoc]
      rw [← (S.grpd W).comp_assoc ((S.grpd W).inv (S.resComp r p₁ (Φ.mapObj (E.locObj i)))), hn1']
      simp only [(S.grpd W).comp_assoc]
    rw [hpull_Φ] at hleft
    -- Compute `S.pullHom r p₁ p₂ tS`
    have hpull_S : S.pullHom r p₁ p₂ tS =
        ΓS.comp (S.resComp (C.comp p₁ r) (E.cov.mor i) E.obj)
          (ΓS.comp (S.eqRes (show C.comp (E.cov.mor j) (C.comp p₂ r) =
              C.comp (E.cov.mor i) (C.comp p₁ r) by rw [hr1, hr2, e₁, e₂]) E.obj)
            (ΓS.inv (S.resComp (C.comp p₂ r) (E.cov.mor j) E.obj))) := by
      dsimp only [PshGrpd.pullHom, tS, descentRestrictionObj]
      rw [S.resHom_comp, S.resHom_comp, pshGrpd_resHom_inv]
      have ha1 : ΓS.comp (ΓS.inv (S.resComp r p₁ (S.resObj (E.cov.mor i) E.obj)))
          (ΓS.comp (S.resHom r (S.resComp p₁ (E.cov.mor i) E.obj))
            (S.resComp r (C.comp (E.cov.mor i) p₁) E.obj)) =
          ΓS.comp (S.resComp (C.comp p₁ r) (E.cov.mor i) E.obj)
            (S.eqRes (C.comp_assoc (E.cov.mor i) p₁ r) E.obj) := by
        rw [pshGrpd_resComp_assoc_eqRes, ← ΓS.comp_assoc, ΓS.inv_comp, ΓS.id_comp]
      have ha2 : ΓS.comp (ΓS.inv (S.resComp r (C.comp (E.cov.mor j) p₂) E.obj))
          (ΓS.comp (ΓS.inv (S.resHom r (S.resComp p₂ (E.cov.mor j) E.obj)))
            (S.resComp r p₂ (S.resObj (E.cov.mor j) E.obj))) =
          ΓS.comp (S.eqRes (C.comp_assoc (E.cov.mor j) p₂ r).symm E.obj)
            (ΓS.inv (S.resComp (C.comp p₂ r) (E.cov.mor j) E.obj)) := by
        have hm : ΓS.comp (ΓS.inv (S.resComp r p₂ (S.resObj (E.cov.mor j) E.obj)))
            (ΓS.comp (S.resHom r (S.resComp p₂ (E.cov.mor j) E.obj))
              (S.resComp r (C.comp (E.cov.mor j) p₂) E.obj)) =
            ΓS.comp (S.resComp (C.comp p₂ r) (E.cov.mor j) E.obj)
              (S.eqRes (C.comp_assoc (E.cov.mor j) p₂ r) E.obj) := by
          rw [pshGrpd_resComp_assoc_eqRes, ← ΓS.comp_assoc, ΓS.inv_comp, ΓS.id_comp]
        have hi := congrArg ΓS.inv hm
        rw [grpd_inv_comp, grpd_inv_comp, grpd_inv_comp, grpd_inv_inv, pshGrpd_eqRes_symm,
            ΓS.comp_assoc] at hi
        exact hi
      have heq_pb : C.comp (C.comp (E.cov.mor j) p₂) r = C.comp (C.comp (E.cov.mor i) p₁) r :=
        congrArg (fun k => C.comp k r) (C.pb_comm (E.cov.mor i) (E.cov.mor j)).symm
      have heq_r : S.resHom r (S.eqRes (C.pb_comm (E.cov.mor i) (E.cov.mor j)).symm E.obj) =
          ΓS.comp (S.resComp r (C.comp (E.cov.mor i) p₁) E.obj)
            (ΓS.comp (S.eqRes heq_pb E.obj)
              (ΓS.inv (S.resComp r (C.comp (E.cov.mor j) p₂) E.obj))) := by
        apply grpd_cancel_right (S.resComp r (C.comp (E.cov.mor j) p₂) E.obj)
        rw [pshGrpd_resHom_eqRes, ΓS.comp_assoc, ΓS.comp_assoc, ΓS.inv_comp, ΓS.comp_id]
      rw [heq_r]
      calc ΓS.comp (ΓS.inv (S.resComp r p₁ (S.resObj (E.cov.mor i) E.obj)))
            (ΓS.comp (ΓS.comp (S.resHom r (S.resComp p₁ (E.cov.mor i) E.obj))
              (ΓS.comp (ΓS.comp (S.resComp r (C.comp (E.cov.mor i) p₁) E.obj)
                (ΓS.comp (S.eqRes heq_pb E.obj) (ΓS.inv (S.resComp r (C.comp (E.cov.mor j) p₂) E.obj))))
                (ΓS.inv (S.resHom r (S.resComp p₂ (E.cov.mor j) E.obj)))))
              (S.resComp r p₂ (S.resObj (E.cov.mor j) E.obj)))
          = ΓS.comp (ΓS.comp (ΓS.inv (S.resComp r p₁ (S.resObj (E.cov.mor i) E.obj)))
              (ΓS.comp (S.resHom r (S.resComp p₁ (E.cov.mor i) E.obj))
                (S.resComp r (C.comp (E.cov.mor i) p₁) E.obj)))
              (ΓS.comp (S.eqRes heq_pb E.obj)
                (ΓS.comp (ΓS.inv (S.resComp r (C.comp (E.cov.mor j) p₂) E.obj))
                  (ΓS.comp (ΓS.inv (S.resHom r (S.resComp p₂ (E.cov.mor j) E.obj)))
                    (S.resComp r p₂ (S.resObj (E.cov.mor j) E.obj))))) := by
            simp only [ΓS, (S.grpd W).comp_assoc]
        _ = ΓS.comp (S.resComp (C.comp p₁ r) (E.cov.mor i) E.obj)
              (ΓS.comp (ΓS.comp (S.eqRes (C.comp_assoc (E.cov.mor i) p₁ r) E.obj)
                (ΓS.comp (S.eqRes heq_pb E.obj) (S.eqRes (C.comp_assoc (E.cov.mor j) p₂ r).symm E.obj)))
                (ΓS.inv (S.resComp (C.comp p₂ r) (E.cov.mor j) E.obj))) := by
            rw [ha1, ha2]; simp only [ΓS, (S.grpd W).comp_assoc]
        _ = _ := by
            rw [pshGrpd_eqRes_trans, pshGrpd_eqRes_trans]
    rw [hpull_S] at hleft
    dsimp only [ΓS] at hleft ⊢
    have hleft' := congrArg (fun u => (S.grpd W).comp u (S.resComp (C.comp p₂ r) (E.cov.mor j) E.obj)) hleft
    simp only [(S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id] at hleft'
    exact hleft'
  -- Step 3: Put `hlift` and `hS_trans` together to prove `extStep E i q₁ = extStep E j q₂`!
  dsimp only [extStep]
  rw [← hlift, Φ.mapHom_comp, Φ.mapHom_comp, Φ.mapHom_comp]
  have hΦ1 := pshGrpdHom_mapRes_eq Φ hr1 (E.locObj i)
  have hΦ2 := pshGrpdHom_mapRes_eq Φ hr2.symm (E.locObj j)
  have hS_d1 := pshGrpd_eqRes_nat S hr1 (extDelta E i)
  have hS_d2 := pshGrpd_eqRes_nat S hr2.symm (extDelta E j)
  dsimp only [ΓS] at hS_trans
  have hS_rc1 := pshGrpd_eqRes_resComp S hr1 (E.cov.mor i) E.obj
  have hS_rc2 := pshGrpd_eqRes_resComp S hr2.symm (E.cov.mor j) E.obj
  -- Convert `Φ.mapHom (H.eqRes hr1) ∘ Φ.mapRes (p₁ ∘ r) = Φ.mapRes q₁ ∘ S.eqRes hr1`
  have h1_c : Φ.mapHom (H.eqRes hr1 (E.locObj i)) =
      ΓS.comp (Φ.mapRes q₁ (E.locObj i))
        (ΓS.comp (S.eqRes hr1 (Φ.mapObj (E.locObj i)))
          (ΓS.inv (Φ.mapRes (C.comp p₁ r) (E.locObj i)))) := by
    apply grpd_cancel_right (Φ.mapRes (C.comp p₁ r) (E.locObj i))
    rw [← hΦ1]; simp only [ΓS, (S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id]
  rw [h1_c]
  simp only [ΓS, (S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (Φ.mapHom (H.eqRes hr2.symm (E.locObj j))), ← hΦ2]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.eqRes hr2.symm (Φ.mapObj (E.locObj j))), ← hS_d2]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.eqRes hr2.symm (S.resObj (E.cov.mor j) E.obj)), hS_rc2]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.resHom (C.comp p₂ r) (extDelta E j)),
      ← (S.grpd W).comp_assoc (Φ.mapRes (C.comp p₂ r) (E.locObj j)),
      ← (S.grpd W).comp_assoc (Φ.mapHom (H.pullHom r p₁ p₂ γ)),
      ← (S.grpd W).comp_assoc ((S.grpd W).inv (Φ.mapRes (C.comp p₁ r) (E.locObj i))),
      hS_trans]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.eqRes hr1 (Φ.mapObj (E.locObj i))), ← hS_d1]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.eqRes hr1 (S.resObj (E.cov.mor i) E.obj)), hS_rc1]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.eqRes (congrArg (C.comp (E.cov.mor i)) hr1) E.obj),
      pshGrpd_eqRes_trans, pshGrpd_eqRes_trans, pshGrpd_eqRes_trans]

/-- Helper: restricted trivialization morphism along `a : T → W`. -/
private def resTriv {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (η : PshGrpdHom H K) {N W T : C.Obj} {P : (K.grpd N).Obj}
    (h : C.Hom W N) (y : (H.grpd W).Obj) (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj h P))
    (a : C.Hom T W) :
    (K.grpd T).Hom (η.mapObj (H.resObj a y)) (K.resObj (C.comp h a) P) :=
  (K.grpd T).comp ((K.grpd T).inv (K.resComp a h P))
    ((K.grpd T).comp (K.resHom a ψ) ((K.grpd T).inv (η.mapRes a y)))

/-- `extStep` is compatible with restriction along any morphism `a : T → W`. -/
private theorem extStep_res {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) {W T : C.Obj} (i : E.cov.Idx)
    (q : C.Hom W (E.cov.dom i)) (h : C.Hom W N) (eh : C.comp (E.cov.mor i) q = h)
    (y : (H.grpd W).Obj) (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj h P))
    (a : C.Hom T W) :
    (S.grpd T).comp (Φ.mapRes a y)
      ((S.grpd T).comp (S.resHom a (extStep E i q h eh y ψ)) (S.resComp a h E.obj)) =
    extStep E i (C.comp q a) (C.comp h a) (by rw [← C.comp_assoc, eh]) (H.resObj a y)
      (resTriv η h y ψ a) := by
  let eh' : C.comp (E.cov.mor i) (C.comp q a) = C.comp h a := by rw [← C.comp_assoc, eh]
  have hlift : (H.grpd T).comp (H.resHom a (extLift E i q h eh y ψ))
      (H.resComp a q (E.locObj i)) =
      extLift E i (C.comp q a) (C.comp h a) eh' (H.resObj a y) (resTriv η h y ψ a) := by
    have hinj : ∀ {u v : (H.grpd T).Hom (H.resObj (C.comp q a) (E.locObj i)) (H.resObj a y)},
        η.mapHom u = η.mapHom v → u = v := by
      intro u v huv
      have ⟨w, _, huniq⟩ := hff T _ _ (η.mapHom u)
      exact (huniq u rfl).trans (huniq v huv.symm).symm
    apply hinj
    rw [η.mapHom_comp, extLift_spec]
    dsimp only [resTriv]
    have hnat : η.mapHom (H.resHom a (extLift E i q h eh y ψ)) =
        (K.grpd T).comp (η.mapRes a y)
          ((K.grpd T).comp (K.resHom a (η.mapHom (extLift E i q h eh y ψ)))
            ((K.grpd T).inv (η.mapRes a (H.resObj q (E.locObj i))))) := by
      apply grpd_cancel_right (η.mapRes a (H.resObj q (E.locObj i)))
      rw [η.mapRes_nat, (K.grpd T).comp_assoc, (K.grpd T).comp_assoc,
          (K.grpd T).inv_comp, (K.grpd T).comp_id]
    have hcomp : η.mapHom (H.resComp a q (E.locObj i)) =
        (K.grpd T).comp (η.mapRes a (H.resObj q (E.locObj i)))
          ((K.grpd T).comp (K.resHom a (η.mapRes q (E.locObj i)))
            ((K.grpd T).comp (K.resComp a q (η.mapObj (E.locObj i)))
              ((K.grpd T).inv (η.mapRes (C.comp q a) (E.locObj i))))) := by
      apply grpd_cancel_right (η.mapRes (C.comp q a) (E.locObj i))
      rw [η.mapRes_comp]
      simp only [(K.grpd T).comp_assoc, (K.grpd T).inv_comp, (K.grpd T).comp_id]
    rw [hnat, hcomp, extLift_spec]
    simp only [K.resHom_comp, pshGrpd_resHom_inv, (K.grpd T).comp_assoc,
      grpd_inv_comp, grpd_inv_inv]
    rw [← (K.grpd T).comp_assoc ((K.grpd T).inv (η.mapRes a (H.resObj q (E.locObj i)))),
        (K.grpd T).inv_comp, (K.grpd T).id_comp,
        ← (K.grpd T).comp_assoc ((K.grpd T).inv (K.resHom a (η.mapRes q (E.locObj i)))),
        (K.grpd T).inv_comp, (K.grpd T).id_comp]
    have hn_iso := K.resComp_nat a q (E.locIso i)
    rw [← (K.grpd T).comp_assoc (K.resHom a (K.resHom q (E.locIso i))), hn_iso]
    simp only [(K.grpd T).comp_assoc]
    have ha := pshGrpd_resComp_assoc_eqRes K a q (E.cov.mor i) P
    have ha' : (K.grpd T).comp ((K.grpd T).inv (K.resHom a (K.resComp q (E.cov.mor i) P)))
        (K.resComp a q (K.resObj (E.cov.mor i) P)) =
        (K.grpd T).comp (K.resComp a (C.comp (E.cov.mor i) q) P)
          ((K.grpd T).comp (K.eqRes (C.comp_assoc (E.cov.mor i) q a).symm P)
            ((K.grpd T).inv (K.resComp (C.comp q a) (E.cov.mor i) P))) := by
      apply grpd_cancel_left (K.resHom a (K.resComp q (E.cov.mor i) P))
      apply grpd_cancel_right (K.resComp (C.comp q a) (E.cov.mor i) P)
      simp only [(K.grpd T).comp_assoc, (K.grpd T).inv_comp, (K.grpd T).comp_id]
      rw [← (K.grpd T).comp_assoc (K.resHom a (K.resComp q (E.cov.mor i) P)),
          (K.grpd T).comp_inv, (K.grpd T).id_comp,
          ← (K.grpd T).comp_assoc (K.resHom a (K.resComp q (E.cov.mor i) P)), ha]
      simp only [(K.grpd T).comp_assoc]
      rw [pshGrpd_eqRes_trans, pshGrpd_eqRes_rfl, (K.grpd T).comp_id]
    rw [← (K.grpd T).comp_assoc ((K.grpd T).inv (K.resHom a (K.resComp q (E.cov.mor i) P))), ha']
    simp only [(K.grpd T).comp_assoc]
    have heq := pshGrpd_resHom_eqRes K a eh P
    rw [← (K.grpd T).comp_assoc (K.resHom a (K.eqRes eh P)), heq]
    simp only [(K.grpd T).comp_assoc]
    rw [← (K.grpd T).comp_assoc (K.eqRes (congrArg (fun k => C.comp k a) eh) P),
        pshGrpd_eqRes_trans]
  dsimp only [extStep]
  rw [← hlift, Φ.mapHom_comp, S.resHom_comp, S.resHom_comp, S.resHom_comp, S.resHom_comp]
  simp only [(S.grpd T).comp_assoc]
  rw [← (S.grpd T).comp_assoc (Φ.mapRes a y), ← Φ.mapRes_nat]
  simp only [(S.grpd T).comp_assoc]
  rw [← (S.grpd T).comp_assoc (Φ.mapHom (H.resComp a q (E.locObj i))), Φ.mapRes_comp]
  simp only [(S.grpd T).comp_assoc]
  have heqS := pshGrpd_resHom_eqRes S a eh.symm E.obj
  rw [heqS]
  have haS := pshGrpd_resComp_assoc_eqRes S a q (E.cov.mor i) E.obj
  rw [← (S.grpd T).comp_assoc (S.resHom a (S.resComp q (E.cov.mor i) E.obj)), haS]
  simp only [(S.grpd T).comp_assoc]
  have hnS := S.resComp_nat a q (extDelta E i)
  rw [← (S.grpd T).comp_assoc (S.resHom a (S.resHom q (extDelta E i))), hnS]
  simp only [(S.grpd T).comp_assoc]
  rw [pshGrpd_eqRes_trans]

/-- `extStep` transforms naturally when changing the local trivialization `(y, ψ)`. -/
private theorem extStep_indep_triv {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N W : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (i : E.cov.Idx)
    (q : C.Hom W (E.cov.dom i)) (h : C.Hom W N) (eh : C.comp (E.cov.mor i) q = h)
    {y₁ y₂ : (H.grpd W).Obj}
    (ψ₁ : (K.grpd W).Hom (η.mapObj y₁) (K.resObj h P))
    (ψ₂ : (K.grpd W).Hom (η.mapObj y₂) (K.resObj h P))
    (γ : (H.grpd W).Hom y₁ y₂) (hγ : (K.grpd W).comp ψ₂ (η.mapHom γ) = ψ₁) :
    extStep E i q h eh y₂ ψ₂ = (S.grpd W).comp (Φ.mapHom γ) (extStep E i q h eh y₁ ψ₁) := by
  have hlift : extLift E i q h eh y₂ ψ₂ = (H.grpd W).comp γ (extLift E i q h eh y₁ ψ₁) := by
    have hinj : ∀ {a b : (H.grpd W).Hom (H.resObj q (E.locObj i)) y₂},
        η.mapHom a = η.mapHom b → a = b := by
      intro a b hab
      have ⟨w, _, huniq⟩ := hff W _ _ (η.mapHom a)
      exact (huniq a rfl).trans (huniq b hab.symm).symm
    apply hinj
    rw [η.mapHom_comp, extLift_spec, extLift_spec]
    have hinv : (K.grpd W).comp (η.mapHom γ) ((K.grpd W).inv ψ₁) = (K.grpd W).inv ψ₂ := by
      apply grpd_cancel_right ψ₁
      apply grpd_cancel_left ψ₂
      rw [← (K.grpd W).comp_assoc ψ₂, ← (K.grpd W).comp_assoc ψ₂, hγ,
          (K.grpd W).comp_assoc, (K.grpd W).inv_comp, (K.grpd W).comp_id,
          ← (K.grpd W).comp_assoc ψ₂, (K.grpd W).comp_inv, (K.grpd W).id_comp]
    rw [← (K.grpd W).comp_assoc (η.mapHom γ), hinv]
  dsimp only [extStep]
  rw [hlift, Φ.mapHom_comp, (S.grpd W).comp_assoc]

/-- `extStep` transports cleanly along equalities of the base morphism `h₁ = h₂`. -/
private theorem extStep_eq {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N W : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (i : E.cov.Idx)
    (q : C.Hom W (E.cov.dom i)) {h₁ h₂ : C.Hom W N} (e : h₁ = h₂)
    (eh : C.comp (E.cov.mor i) q = h₁)
    (y : (H.grpd W).Obj) (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj h₁ P)) :
    (S.grpd W).comp (extStep E i q h₂ (eh.trans e) y ((K.grpd W).comp (K.eqRes e P) ψ))
      (S.eqRes e E.obj) =
    extStep E i q h₁ eh y ψ := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [(K.grpd W).id_comp, (S.grpd W).comp_id]

/-- Compatibility of `resTriv` with double restriction `u ∘ p`. -/
private theorem resTriv_comp {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (η : PshGrpdHom H K) {N V U W : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (y : (H.grpd V).Obj) (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P))
    (u : C.Hom U V) (p : C.Hom W U) :
    (K.grpd W).comp (resTriv η (C.comp f u) (H.resObj u y) (resTriv η f y ψ u) p)
      (η.mapHom (H.resComp p u y)) =
    (K.grpd W).comp (K.eqRes (C.comp_assoc f u p).symm P)
      (resTriv η f y ψ (C.comp u p)) := by
  dsimp only [resTriv]
  have hcomp : η.mapHom (H.resComp p u y) =
      (K.grpd W).comp (η.mapRes p (H.resObj u y))
        ((K.grpd W).comp (K.resHom p (η.mapRes u y))
          ((K.grpd W).comp (K.resComp p u (η.mapObj y))
            ((K.grpd W).inv (η.mapRes (C.comp u p) y)))) := by
    apply grpd_cancel_right (η.mapRes (C.comp u p) y)
    rw [η.mapRes_comp]
    simp only [(K.grpd W).comp_assoc, (K.grpd W).inv_comp, (K.grpd W).comp_id]
  rw [hcomp]
  simp only [K.resHom_comp, pshGrpd_resHom_inv, (K.grpd W).comp_assoc]
  rw [← (K.grpd W).comp_assoc ((K.grpd W).inv (η.mapRes p (H.resObj u y))),
      (K.grpd W).inv_comp, (K.grpd W).id_comp,
      ← (K.grpd W).comp_assoc ((K.grpd W).inv (K.resHom p (η.mapRes u y))),
      (K.grpd W).inv_comp, (K.grpd W).id_comp]
  rw [← (K.grpd W).comp_assoc (K.resHom p (K.resHom u ψ)), K.resComp_nat]
  simp only [(K.grpd W).comp_assoc]
  have ha := pshGrpd_resComp_assoc_eqRes K p u f P
  have ha' : (K.grpd W).comp ((K.grpd W).inv (K.resComp p (C.comp f u) P))
      ((K.grpd W).comp ((K.grpd W).inv (K.resHom p (K.resComp u f P)))
        (K.resComp p u (K.resObj f P))) =
      (K.grpd W).comp (K.eqRes (C.comp_assoc f u p).symm P)
        ((K.grpd W).inv (K.resComp (C.comp u p) f P)) := by
    have hm : (K.grpd W).comp ((K.grpd W).inv (K.resComp p u (K.resObj f P)))
        ((K.grpd W).comp (K.resHom p (K.resComp u f P)) (K.resComp p (C.comp f u) P)) =
        (K.grpd W).comp (K.resComp (C.comp u p) f P) (K.eqRes (C.comp_assoc f u p) P) := by
      rw [ha, ← (K.grpd W).comp_assoc, (K.grpd W).inv_comp, (K.grpd W).id_comp]
    have hi := congrArg (K.grpd W).inv hm
    rw [grpd_inv_comp, grpd_inv_comp, grpd_inv_comp, grpd_inv_inv, pshGrpd_eqRes_symm,
        (K.grpd W).comp_assoc] at hi
    exact hi
  rw [← (K.grpd W).comp_assoc ((K.grpd W).inv (K.resHom p (K.resComp u f P))),
      ← (K.grpd W).comp_assoc ((K.grpd W).inv (K.resComp p (C.comp f u) P)),
      ha']
  simp only [(K.grpd W).comp_assoc]

/-- Local piece for `extLocal` on `pullbackCoverFamily f E.cov`. -/
private noncomputable def extLocalPiece {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) (y : (H.grpd V).Obj)
    (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) (k : E.cov.Idx) :
    (S.grpd (C.pbObj f (E.cov.mor k))).Hom
      (S.resObj (C.pbFst f (E.cov.mor k)) (S.resObj f E.obj))
      (S.resObj (C.pbFst f (E.cov.mor k)) (Φ.mapObj y)) :=
  let u := C.pbFst f (E.cov.mor k)
  (S.grpd _).comp ((S.grpd _).inv (Φ.mapRes u y))
    ((S.grpd _).comp
      (extStep E k (C.pbSnd f (E.cov.mor k)) (C.comp f u)
        (C.pb_comm f (E.cov.mor k)).symm (H.resObj u y) (resTriv η f y ψ u))
      ((S.grpd _).inv (S.resComp u f E.obj)))

/-- Pulling back `extLocalPiece` along any `p : W → pbObj f (E.cov.mor k)`. -/
private theorem extLocalPiece_res {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N V W : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) (y : (H.grpd V).Obj)
    (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) (k : E.cov.Idx)
    (p : C.Hom W (C.pbObj f (E.cov.mor k))) :
    S.resHom p (extLocalPiece E f y ψ k) =
    let u := C.pbFst f (E.cov.mor k)
    (S.grpd W).comp (S.resComp p u (Φ.mapObj y))
      ((S.grpd W).comp ((S.grpd W).inv (Φ.mapRes (C.comp u p) y))
        ((S.grpd W).comp
          (extStep E k (C.comp (C.pbSnd f (E.cov.mor k)) p) (C.comp f (C.comp u p))
            (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor k)).symm, C.comp_assoc])
            (H.resObj (C.comp u p) y) (resTriv η f y ψ (C.comp u p)))
          ((S.grpd W).comp ((S.grpd W).inv (S.resComp (C.comp u p) f E.obj))
            ((S.grpd W).inv (S.resComp p u (S.resObj f E.obj)))))) := by
  let u := C.pbFst f (E.cov.mor k)
  have hres := extStep_res E k (C.pbSnd f (E.cov.mor k)) (C.comp f u)
    (C.pb_comm f (E.cov.mor k)).symm (H.resObj u y) (resTriv η f y ψ u) p
  have htriv := extStep_indep_triv E k (C.comp (C.pbSnd f (E.cov.mor k)) p)
    (C.comp (C.comp f u) p) (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor k)).symm])
    ((K.grpd W).comp (K.eqRes (C.comp_assoc f u p).symm P)
      (resTriv η f y ψ (C.comp u p)))
    (resTriv η (C.comp f u) (H.resObj u y) (resTriv η f y ψ u) p)
    (H.resComp p u y) (resTriv_comp η f y ψ u p)
  have heq := extStep_eq E k (C.comp (C.pbSnd f (E.cov.mor k)) p)
    (C.comp_assoc f u p).symm
    (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor k)).symm, C.comp_assoc])
    (H.resObj (C.comp u p) y) (resTriv η f y ψ (C.comp u p))
  have hstep : (S.grpd W).comp (Φ.mapRes p (H.resObj u y))
      ((S.grpd W).comp
        (S.resHom p (extStep E k (C.pbSnd f (E.cov.mor k)) (C.comp f u)
          (C.pb_comm f (E.cov.mor k)).symm (H.resObj u y) (resTriv η f y ψ u)))
        (S.resComp p (C.comp f u) E.obj)) =
      (S.grpd W).comp (Φ.mapHom (H.resComp p u y))
        ((S.grpd W).comp
          (extStep E k (C.comp (C.pbSnd f (E.cov.mor k)) p) (C.comp f (C.comp u p))
            (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor k)).symm, C.comp_assoc])
            (H.resObj (C.comp u p) y) (resTriv η f y ψ (C.comp u p)))
          (S.eqRes (C.comp_assoc f u p) E.obj)) := by
    rw [hres, htriv]
    have heq' : extStep E k (C.comp (C.pbSnd f (E.cov.mor k)) p)
        (C.comp (C.comp f u) p)
        (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor k)).symm])
        (H.resObj (C.comp u p) y)
        ((K.grpd W).comp (K.eqRes (C.comp_assoc f u p).symm P)
          (resTriv η f y ψ (C.comp u p))) =
        (S.grpd W).comp
          (extStep E k (C.comp (C.pbSnd f (E.cov.mor k)) p) (C.comp f (C.comp u p))
            (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor k)).symm, C.comp_assoc])
            (H.resObj (C.comp u p) y) (resTriv η f y ψ (C.comp u p)))
          (S.eqRes (C.comp_assoc f u p) E.obj) := by
      apply grpd_cancel_right (S.eqRes (C.comp_assoc f u p).symm E.obj)
      rw [heq, (S.grpd W).comp_assoc, pshGrpd_eqRes_trans, pshGrpd_eqRes_rfl, (S.grpd W).comp_id]
    rw [heq']
  apply grpd_cancel_left (S.resHom p (Φ.mapRes u y))
  apply grpd_cancel_left (Φ.mapRes p (H.resObj u y))
  apply grpd_cancel_right (S.resHom p (S.resComp u f E.obj))
  apply grpd_cancel_right (S.resComp p (C.comp f u) E.obj)
  dsimp only [extLocalPiece]
  rw [S.resHom_comp, S.resHom_comp, pshGrpd_resHom_inv, pshGrpd_resHom_inv]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.resHom p (Φ.mapRes u y)), (S.grpd W).comp_inv,
      (S.grpd W).id_comp,
      ← (S.grpd W).comp_assoc ((S.grpd W).inv (S.resHom p (S.resComp u f E.obj))),
      (S.grpd W).inv_comp, (S.grpd W).id_comp, hstep]
  rw [← (S.grpd W).comp_assoc (S.resHom p (Φ.mapRes u y)) (S.resComp p u (Φ.mapObj y)),
      ← (S.grpd W).comp_assoc (Φ.mapRes p (H.resObj u y)),
      ← Φ.mapRes_comp p u y]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (Φ.mapRes (C.comp u p) y), (S.grpd W).comp_inv,
      (S.grpd W).id_comp]
  rw [pshGrpd_resComp_assoc_eqRes S p u f E.obj]
  rw [← (S.grpd W).comp_assoc ((S.grpd W).inv (S.resComp p u (S.resObj f E.obj))),
      (S.grpd W).inv_comp, (S.grpd W).id_comp,
      ← (S.grpd W).comp_assoc ((S.grpd W).inv (S.resComp (C.comp u p) f E.obj)),
      (S.grpd W).inv_comp, (S.grpd W).id_comp]

/-- Descent morphism on `pullbackCoverFamily f E.cov` built from `extLocalPiece`. -/
private noncomputable def extLocalDescentHom {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) (y : (H.grpd V).Obj)
    (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) :
    DescentHom (descentRestrictionObj S (pullbackCoverFamily f E.cov) (S.resObj f E.obj))
      (descentRestrictionObj S (pullbackCoverFamily f E.cov) (Φ.mapObj y)) where
  comp := fun i => extLocalPiece E f y ψ i
  compat := by
    intro (i : E.cov.Idx) (j : E.cov.Idx)
    dsimp only [descentRestrictionObj, pullbackCoverFamily]
    let p₁ := C.pbFst (C.pbFst f (E.cov.mor i)) (C.pbFst f (E.cov.mor j))
    let p₂ := C.pbSnd (C.pbFst f (E.cov.mor i)) (C.pbFst f (E.cov.mor j))
    have hpb : C.comp (C.pbFst f (E.cov.mor i)) p₁ = C.comp (C.pbFst f (E.cov.mor j)) p₂ :=
      C.pb_comm (C.pbFst f (E.cov.mor i)) (C.pbFst f (E.cov.mor j))
    rw [extLocalPiece_res E f y ψ i p₁, extLocalPiece_res E f y ψ j p₂]
    simp only [(S.grpd _).comp_assoc]
    rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp p₂ (C.pbFst f (E.cov.mor j)) (Φ.mapObj y))),
        (S.grpd _).inv_comp, (S.grpd _).id_comp,
        ← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp p₁ (C.pbFst f (E.cov.mor i)) (S.resObj f E.obj))),
        (S.grpd _).inv_comp, (S.grpd _).id_comp]
    apply congrArg ((S.grpd _).comp (S.resComp p₁ (C.pbFst f (E.cov.mor i)) (Φ.mapObj y)))
    have hΦ_eq : (S.grpd _).comp (S.eqRes hpb.symm (Φ.mapObj y))
        ((S.grpd _).inv (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor j)) p₂) y)) =
        (S.grpd _).comp ((S.grpd _).inv (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor i)) p₁) y))
          (Φ.mapHom (H.eqRes hpb.symm y)) := by
      apply grpd_cancel_left (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor i)) p₁) y)
      apply grpd_cancel_right (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor j)) p₂) y)
      simp only [(S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
      rw [← (S.grpd _).comp_assoc (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor i)) p₁) y),
          (S.grpd _).comp_inv, (S.grpd _).id_comp, pshGrpdHom_mapRes_eq Φ hpb.symm y]
    rw [← (S.grpd _).comp_assoc (S.eqRes hpb.symm (Φ.mapObj y)), hΦ_eq]
    simp only [(S.grpd _).comp_assoc]
    apply congrArg ((S.grpd _).comp ((S.grpd _).inv (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor i)) p₁) y)))
    have hS_rc : (S.grpd _).comp ((S.grpd _).inv (S.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f E.obj))
        (S.eqRes hpb.symm (S.resObj f E.obj)) =
        (S.grpd _).comp (S.eqRes (congrArg (C.comp f) hpb.symm) E.obj)
          ((S.grpd _).inv (S.resComp (C.comp (C.pbFst f (E.cov.mor j)) p₂) f E.obj)) := by
      apply grpd_cancel_left (S.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f E.obj)
      apply grpd_cancel_right (S.resComp (C.comp (C.pbFst f (E.cov.mor j)) p₂) f E.obj)
      simp only [(S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
      rw [← (S.grpd _).comp_assoc (S.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f E.obj),
          (S.grpd _).comp_inv, (S.grpd _).id_comp, ← pshGrpd_eqRes_resComp S hpb.symm f E.obj]
    have htriv_pb : (K.grpd _).comp (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor i)) p₁))
        (η.mapHom (H.eqRes hpb.symm y)) =
        (K.grpd _).comp (K.eqRes (congrArg (C.comp f) hpb.symm) P)
          (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor j)) p₂)) := by
      dsimp only [resTriv]
      have hη_eq : (K.grpd _).comp ((K.grpd _).inv (η.mapRes (C.comp (C.pbFst f (E.cov.mor i)) p₁) y))
          (η.mapHom (H.eqRes hpb.symm y)) =
          (K.grpd _).comp (K.eqRes hpb.symm (η.mapObj y))
            ((K.grpd _).inv (η.mapRes (C.comp (C.pbFst f (E.cov.mor j)) p₂) y)) := by
        apply grpd_cancel_left (η.mapRes (C.comp (C.pbFst f (E.cov.mor i)) p₁) y)
        apply grpd_cancel_right (η.mapRes (C.comp (C.pbFst f (E.cov.mor j)) p₂) y)
        simp only [(K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).comp_id]
        rw [← (K.grpd _).comp_assoc (η.mapRes (C.comp (C.pbFst f (E.cov.mor i)) p₁) y),
            (K.grpd _).comp_inv, (K.grpd _).id_comp, pshGrpdHom_mapRes_eq η hpb.symm y]
      simp only [(K.grpd _).comp_assoc]
      rw [hη_eq]
      rw [← (K.grpd _).comp_assoc (K.resHom (C.comp (C.pbFst f (E.cov.mor i)) p₁) ψ),
          pshGrpd_eqRes_nat K hpb.symm ψ]
      simp only [(K.grpd _).comp_assoc]
      have hK_rc : (K.grpd _).comp ((K.grpd _).inv (K.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f P))
          (K.eqRes hpb.symm (K.resObj f P)) =
          (K.grpd _).comp (K.eqRes (congrArg (C.comp f) hpb.symm) P)
            ((K.grpd _).inv (K.resComp (C.comp (C.pbFst f (E.cov.mor j)) p₂) f P)) := by
        apply grpd_cancel_left (K.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f P)
        apply grpd_cancel_right (K.resComp (C.comp (C.pbFst f (E.cov.mor j)) p₂) f P)
        simp only [(K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).comp_id]
        rw [← (K.grpd _).comp_assoc (K.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f P),
            (K.grpd _).comp_inv, (K.grpd _).id_comp, ← pshGrpd_eqRes_resComp K hpb.symm f P]
      rw [← (K.grpd _).comp_assoc ((K.grpd _).inv (K.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f P)), hK_rc]
      simp only [(K.grpd _).comp_assoc]
    have h1 := extStep_indep_triv E j (C.comp (C.pbSnd f (E.cov.mor j)) p₂)
      (C.comp f (C.comp (C.pbFst f (E.cov.mor i)) p₁))
      (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor j)).symm, C.comp_assoc, hpb])
      ((K.grpd _).comp (K.eqRes (congrArg (C.comp f) hpb.symm) P)
        (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor j)) p₂)))
      (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor i)) p₁))
      (H.eqRes hpb.symm y) htriv_pb
    have h2 := extStep_eq E j (C.comp (C.pbSnd f (E.cov.mor j)) p₂)
      (congrArg (C.comp f) hpb.symm)
      (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor j)).symm, C.comp_assoc])
      (H.resObj (C.comp (C.pbFst f (E.cov.mor j)) p₂) y)
      (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor j)) p₂))
    have h3 := extStep_indep E i j
      (C.comp (C.pbSnd f (E.cov.mor i)) p₁) (C.comp (C.pbSnd f (E.cov.mor j)) p₂)
      (C.comp f (C.comp (C.pbFst f (E.cov.mor i)) p₁))
      (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor i)).symm, C.comp_assoc])
      (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor j)).symm, C.comp_assoc, hpb])
      (H.resObj (C.comp (C.pbFst f (E.cov.mor i)) p₁) y)
      (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor i)) p₁))
    rw [h3, h1]
    simp only [(S.grpd _).comp_assoc]
    apply congrArg ((S.grpd _).comp (Φ.mapHom (H.eqRes hpb.symm y)))
    rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp (C.comp (C.pbFst f (E.cov.mor i)) p₁) f E.obj)),
        hS_rc]
    simp only [(S.grpd _).comp_assoc]
    rw [← (S.grpd _).comp_assoc (extStep E j (C.comp (C.pbSnd f (E.cov.mor j)) p₂) (C.comp f (C.comp (C.pbFst f (E.cov.mor i)) p₁)) _ _ _), h2]

/-- Local comparison morphism `S.resObj f E.obj → Φ.mapObj y` obtained by descending `extStep`
along the pullback cover `pullbackCoverFamily f E.cov`. -/
private noncomputable def extLocal {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) (y : (H.grpd V).Obj)
    (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) :
    (S.grpd V).Hom (S.resObj f E.obj) (Φ.mapObj y) :=
  Classical.choose ((hS (pullbackCoverFamily f E.cov) (C.isCover_pullback f E.cov E.isCov)).1
    (S.resObj f E.obj) (Φ.mapObj y) (extLocalDescentHom E f y ψ))

private theorem extLocal_spec {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) (y : (H.grpd V).Obj)
    (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) (i : E.cov.Idx) :
    S.resHom (C.pbFst f (E.cov.mor i)) (extLocal hS E f y ψ) = extLocalPiece E f y ψ i := by
  have hsp := (Classical.choose_spec ((hS (pullbackCoverFamily f E.cov)
    (C.isCover_pullback f E.cov E.isCov)).1 (S.resObj f E.obj) (Φ.mapObj y)
    (extLocalDescentHom E f y ψ))).1
  exact congrFun (congrArg DescentHom.comp hsp) i

/-- `extLocal` transforms naturally when changing the trivialization `(y, ψ)`. -/
private theorem extLocal_indep_triv {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) {y₁ y₂ : (H.grpd V).Obj}
    (ψ₁ : (K.grpd V).Hom (η.mapObj y₁) (K.resObj f P))
    (ψ₂ : (K.grpd V).Hom (η.mapObj y₂) (K.resObj f P))
    (γ : (H.grpd V).Hom y₁ y₂) (hγ : (K.grpd V).comp ψ₂ (η.mapHom γ) = ψ₁) :
    extLocal hS E f y₂ ψ₂ = (S.grpd V).comp (Φ.mapHom γ) (extLocal hS E f y₁ ψ₁) := by
  apply stack_hom_uniq hS (pullbackCoverFamily f E.cov) (C.isCover_pullback f E.cov E.isCov)
  intro i
  dsimp only [pullbackCoverFamily]
  let u := C.pbFst f (E.cov.mor i)
  rw [S.resHom_comp, extLocal_spec hS E f y₂ ψ₂ i, extLocal_spec hS E f y₁ ψ₁ i]
  dsimp only [extLocalPiece]
  have htriv : (K.grpd _).comp (resTriv η f y₂ ψ₂ u) (η.mapHom (H.resHom u γ)) =
      resTriv η f y₁ ψ₁ u := by
    dsimp only [resTriv]
    simp only [(K.grpd _).comp_assoc]
    have hnat : (K.grpd _).comp ((K.grpd _).inv (η.mapRes u y₂)) (η.mapHom (H.resHom u γ)) =
        (K.grpd _).comp (K.resHom u (η.mapHom γ)) ((K.grpd _).inv (η.mapRes u y₁)) := by
      apply grpd_cancel_left (η.mapRes u y₂)
      apply grpd_cancel_right (η.mapRes u y₁)
      simp only [(K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).comp_id]
      rw [← (K.grpd _).comp_assoc (η.mapRes u y₂), (K.grpd _).comp_inv, (K.grpd _).id_comp,
          η.mapRes_nat]
    rw [hnat]
    rw [← (K.grpd _).comp_assoc (K.resHom u ψ₂), ← K.resHom_comp, hγ]
  rw [extStep_indep_triv E i _ _ _ _ _ (H.resHom u γ) htriv]
  simp only [(S.grpd _).comp_assoc]
  have hΦ : (S.grpd _).comp ((S.grpd _).inv (Φ.mapRes u y₂)) (Φ.mapHom (H.resHom u γ)) =
      (S.grpd _).comp (S.resHom u (Φ.mapHom γ)) ((S.grpd _).inv (Φ.mapRes u y₁)) := by
    apply grpd_cancel_left (Φ.mapRes u y₂)
    apply grpd_cancel_right (Φ.mapRes u y₁)
    simp only [(S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
    rw [← (S.grpd _).comp_assoc (Φ.mapRes u y₂), (S.grpd _).comp_inv, (S.grpd _).id_comp,
        Φ.mapRes_nat]
  rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (Φ.mapRes u y₂)), hΦ]
  simp only [(S.grpd _).comp_assoc]
  rfl

/-- Restricting `extLocal` along `a : W → V` when `f ∘ a` factors through `E.cov.mor i`. -/
private theorem extLocal_res_fac {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) (y : (H.grpd V).Obj)
    (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) (a : C.Hom W V)
    (i : E.cov.Idx) (q : C.Hom W (E.cov.dom i)) (e : C.comp (E.cov.mor i) q = C.comp f a) :
    (S.grpd W).comp (Φ.mapRes a y)
      ((S.grpd W).comp (S.resHom a (extLocal hS E f y ψ)) (S.resComp a f E.obj)) =
    extStep E i q (C.comp f a) e (H.resObj a y) (resTriv η f y ψ a) := by
  let v := C.pbLift a q e.symm
  have hv1 : C.comp (C.pbFst f (E.cov.mor i)) v = a := C.pbLift_fst _ _ _
  have hv2 : C.comp (C.pbSnd f (E.cov.mor i)) v = q := C.pbLift_snd _ _ _
  have hsp := congrArg (S.resHom v) (extLocal_spec hS E f y ψ i)
  rw [extLocalPiece_res E f y ψ i v] at hsp
  have hnat := S.resComp_nat v (C.pbFst f (E.cov.mor i)) (extLocal hS E f y ψ)
  rw [hsp] at hnat
  have hres_eq : S.resHom (C.comp (C.pbFst f (E.cov.mor i)) v) (extLocal hS E f y ψ) =
      (S.grpd W).comp ((S.grpd W).inv (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor i)) v) y))
        ((S.grpd W).comp
          (extStep E i (C.comp (C.pbSnd f (E.cov.mor i)) v)
            (C.comp f (C.comp (C.pbFst f (E.cov.mor i)) v))
            (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor i)).symm, C.comp_assoc])
            (H.resObj (C.comp (C.pbFst f (E.cov.mor i)) v) y)
            (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor i)) v)))
          ((S.grpd W).inv (S.resComp (C.comp (C.pbFst f (E.cov.mor i)) v) f E.obj))) := by
    apply grpd_cancel_left (S.resComp v (C.pbFst f (E.cov.mor i)) (Φ.mapObj y))
    apply grpd_cancel_right ((S.grpd W).inv (S.resComp v (C.pbFst f (E.cov.mor i)) (S.resObj f E.obj)))
    rw [← (S.grpd W).comp_assoc (S.resComp v (C.pbFst f (E.cov.mor i)) (Φ.mapObj y)), ← hnat]
    simp only [(S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id]
  have hmain : (S.grpd W).comp (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor i)) v) y)
      ((S.grpd W).comp (S.resHom (C.comp (C.pbFst f (E.cov.mor i)) v) (extLocal hS E f y ψ))
        (S.resComp (C.comp (C.pbFst f (E.cov.mor i)) v) f E.obj)) =
      extStep E i (C.comp (C.pbSnd f (E.cov.mor i)) v)
        (C.comp f (C.comp (C.pbFst f (E.cov.mor i)) v))
        (by rw [← C.comp_assoc, (C.pb_comm f (E.cov.mor i)).symm, C.comp_assoc])
        (H.resObj (C.comp (C.pbFst f (E.cov.mor i)) v) y)
        (resTriv η f y ψ (C.comp (C.pbFst f (E.cov.mor i)) v)) := by
    rw [hres_eq]
    simp only [(S.grpd W).comp_assoc, (S.grpd W).inv_comp, (S.grpd W).comp_id]
    rw [← (S.grpd W).comp_assoc (Φ.mapRes (C.comp (C.pbFst f (E.cov.mor i)) v) y),
        (S.grpd W).comp_inv, (S.grpd W).id_comp]
  have htrans : ∀ {a₁ a₂ : C.Hom W V} (ea : a₁ = a₂)
      {q₁ q₂ : C.Hom W (E.cov.dom i)} (eq : q₁ = q₂)
      (e₁ : C.comp (E.cov.mor i) q₁ = C.comp f a₁)
      (e₂ : C.comp (E.cov.mor i) q₂ = C.comp f a₂),
      (S.grpd W).comp (Φ.mapRes a₁ y)
        ((S.grpd W).comp (S.resHom a₁ (extLocal hS E f y ψ)) (S.resComp a₁ f E.obj)) =
      extStep E i q₁ (C.comp f a₁) e₁ (H.resObj a₁ y) (resTriv η f y ψ a₁) →
      (S.grpd W).comp (Φ.mapRes a₂ y)
        ((S.grpd W).comp (S.resHom a₂ (extLocal hS E f y ψ)) (S.resComp a₂ f E.obj)) =
      extStep E i q₂ (C.comp f a₂) e₂ (H.resObj a₂ y) (resTriv η f y ψ a₂) := by
    intro a₁ a₂ ea q₁ q₂ eq e₁ e₂ h; cases ea; cases eq; exact h
  exact htrans hv1 hv2 _ e hmain

/-- `extLocal` is compatible with restriction along any morphism `a : W → V`. -/
private theorem extLocal_res {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) (f : C.Hom V N) (y : (H.grpd V).Obj)
    (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) (a : C.Hom W V) :
    (S.grpd W).comp (Φ.mapRes a y)
      ((S.grpd W).comp (S.resHom a (extLocal hS E f y ψ)) (S.resComp a f E.obj)) =
    extLocal hS E (C.comp f a) (H.resObj a y) (resTriv η f y ψ a) := by
  apply stack_hom_uniq hS (pullbackCoverFamily (C.comp f a) E.cov)
    (C.isCover_pullback (C.comp f a) E.cov E.isCov)
  intro (i : E.cov.Idx)
  dsimp only [pullbackCoverFamily]
  let u := C.pbFst (C.comp f a) (E.cov.mor i)
  let q := C.pbSnd (C.comp f a) (E.cov.mor i)
  rw [extLocal_spec hS E (C.comp f a) (H.resObj a y) (resTriv η f y ψ a) i]
  dsimp only [extLocalPiece]
  apply grpd_cancel_left (Φ.mapRes u (H.resObj a y))
  apply grpd_cancel_right (S.resComp u (C.comp f a) E.obj)
  simp only [u, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
  rw [← (S.grpd _).comp_assoc (Φ.mapRes (C.pbFst (C.comp f a) (E.cov.mor i)) (H.resObj a y))
        ((S.grpd _).inv (Φ.mapRes (C.pbFst (C.comp f a) (E.cov.mor i)) (H.resObj a y))),
      (S.grpd _).comp_inv, (S.grpd _).id_comp]
  rw [S.resHom_comp, S.resHom_comp]
  simp only [(S.grpd _).comp_assoc]
  rw [pshGrpd_resComp_assoc_eqRes S u a f E.obj]
  rw [← (S.grpd _).comp_assoc (S.resHom u (S.resHom a (extLocal hS E f y ψ))),
      S.resComp_nat u a (extLocal hS E f y ψ)]
  simp only [(S.grpd _).comp_assoc]
  rw [← (S.grpd _).comp_assoc (S.resHom u (Φ.mapRes a y)) (S.resComp u a (Φ.mapObj y)),
      ← (S.grpd _).comp_assoc (Φ.mapRes u (H.resObj a y)),
      ← Φ.mapRes_comp u a y]
  simp only [(S.grpd _).comp_assoc]
  have hfac := extLocal_res_fac hS E f y ψ (C.comp a u) i q
    (by rw [(C.pb_comm (C.comp f a) (E.cov.mor i)).symm, C.comp_assoc])
  rw [← (S.grpd _).comp_assoc (S.resHom (C.comp a u) (extLocal hS E f y ψ)),
      ← (S.grpd _).comp_assoc (Φ.mapRes (C.comp a u) y), hfac]
  -- Now relate `extStep` at `C.comp f (C.comp a u)` to `extStep` at `C.comp (C.comp f a) u`!
  have htriv := extStep_indep_triv E i q (C.comp (C.comp f a) u)
    (C.pb_comm (C.comp f a) (E.cov.mor i)).symm
    ((K.grpd _).comp (K.eqRes (C.comp_assoc f a u).symm P) (resTriv η f y ψ (C.comp a u)))
    (resTriv η (C.comp f a) (H.resObj a y) (resTriv η f y ψ a) u)
    (H.resComp u a y) (resTriv_comp η f y ψ a u)
  have heq := extStep_eq E i q (C.comp_assoc f a u).symm
    (by rw [(C.pb_comm (C.comp f a) (E.cov.mor i)).symm, C.comp_assoc])
    (H.resObj (C.comp a u) y) (resTriv η f y ψ (C.comp a u))
  rw [htriv]
  apply congrArg ((S.grpd _).comp (Φ.mapHom (H.resComp u a y)))
  apply grpd_cancel_right (S.eqRes (C.comp_assoc f a u).symm E.obj)
  rw [heq, (S.grpd _).comp_assoc, pshGrpd_eqRes_trans, pshGrpd_eqRes_rfl, (S.grpd _).comp_id]

/-- `extLocal` transports cleanly along equalities of the base morphism `f₁ = f₂`. -/
private theorem extLocal_eq {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C} {S : PshGrpd.{w} C}
    {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (E : ExtData η hff Φ P) {f₁ f₂ : C.Hom V N} (e : f₁ = f₂)
    (y : (H.grpd V).Obj) (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f₁ P)) :
    (S.grpd V).comp (extLocal hS E f₂ y ((K.grpd V).comp (K.eqRes e P) ψ)) (S.eqRes e E.obj) =
    extLocal hS E f₁ y ψ := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [(K.grpd V).id_comp, (S.grpd V).comp_id]

/-! ### 5G. Abstract Stackification: 1-Morphism Extension (`extPshGrpdHom`) and `bunPshGrpd_isStackification` -/

/-- Local piece for `extMapHom`: given `θ : P → Q`, `f : V → N`, and trivialization `(y, ψ)` of
`K.resObj f P`, build `S.resObj f E_P.obj → S.resObj f E_Q.obj`. -/
private noncomputable def extMapHomLoc {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q)
    (f : C.Hom V N) (y : (H.grpd V).Obj) (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) :
    (S.grpd V).Hom (S.resObj f EP.obj) (S.resObj f EQ.obj) :=
  (S.grpd V).comp
    ((S.grpd V).inv (extLocal hS EQ f y ((K.grpd V).comp (K.resHom f θ) ψ)))
    (extLocal hS EP f y ψ)

/-- `extMapHomLoc` is independent of the choice of trivialization `(y, ψ)`. -/
private theorem extMapHomLoc_indep {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q)
    (f : C.Hom V N) {y₁ y₂ : (H.grpd V).Obj}
    (ψ₁ : (K.grpd V).Hom (η.mapObj y₁) (K.resObj f P))
    (ψ₂ : (K.grpd V).Hom (η.mapObj y₂) (K.resObj f P)) :
    extMapHomLoc hS EP EQ θ f y₁ ψ₁ = extMapHomLoc hS EP EQ θ f y₂ ψ₂ := by
  have ⟨γ, hγ, _⟩ := hff V y₁ y₂ ((K.grpd V).comp ((K.grpd V).inv ψ₂) ψ₁)
  have hγ' : (K.grpd V).comp ψ₂ (η.mapHom γ) = ψ₁ := by
    rw [hγ, ← (K.grpd V).comp_assoc, (K.grpd V).comp_inv, (K.grpd V).id_comp]
  have hγQ : (K.grpd V).comp ((K.grpd V).comp (K.resHom f θ) ψ₂) (η.mapHom γ) =
      (K.grpd V).comp (K.resHom f θ) ψ₁ := by
    rw [(K.grpd V).comp_assoc, hγ']
  dsimp only [extMapHomLoc]
  rw [extLocal_indep_triv hS EP f ψ₁ ψ₂ γ hγ',
      extLocal_indep_triv hS EQ f _ _ γ hγQ,
      grpd_inv_comp, (S.grpd V).comp_assoc,
      ← (S.grpd V).comp_assoc ((S.grpd V).inv (Φ.mapHom γ)),
      (S.grpd V).inv_comp, (S.grpd V).id_comp]

/-- `extMapHomLoc` commutes with restriction along any `a : W → V`. -/
private theorem extMapHomLoc_res {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q)
    (f : C.Hom V N) (y : (H.grpd V).Obj) (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P))
    (a : C.Hom W V) :
    (S.grpd W).comp (S.resHom a (extMapHomLoc hS EP EQ θ f y ψ)) (S.resComp a f EP.obj) =
    (S.grpd W).comp (S.resComp a f EQ.obj)
      (extMapHomLoc hS EP EQ θ (C.comp f a) (H.resObj a y) (resTriv η f y ψ a)) := by
  have htrivQ : resTriv η f y ((K.grpd V).comp (K.resHom f θ) ψ) a =
      (K.grpd W).comp (K.resHom (C.comp f a) θ) (resTriv η f y ψ a) := by
    dsimp only [resTriv]
    rw [K.resHom_comp]
    apply grpd_cancel_left (K.resComp a f Q)
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc (K.resComp a f Q), (K.grpd W).comp_inv, (K.grpd W).id_comp,
        ← (K.grpd W).comp_assoc (K.resComp a f Q), ← K.resComp_nat a f θ]
    simp only [(K.grpd W).comp_assoc]
    rw [← (K.grpd W).comp_assoc (K.resComp a f P), (K.grpd W).comp_inv, (K.grpd W).id_comp]
  have hP := extLocal_res hS EP f y ψ a
  have hQ := extLocal_res hS EQ f y ((K.grpd V).comp (K.resHom f θ) ψ) a
  rw [htrivQ] at hQ
  apply grpd_cancel_left (S.resHom a (extLocal hS EQ f y ((K.grpd V).comp (K.resHom f θ) ψ)))
  apply grpd_cancel_left (Φ.mapRes a y)
  dsimp only [extMapHomLoc]
  rw [S.resHom_comp, pshGrpd_resHom_inv]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.resHom a (extLocal hS EQ f y ((K.grpd V).comp (K.resHom f θ) ψ))),
      (S.grpd W).comp_inv, (S.grpd W).id_comp, hP]
  rw [← (S.grpd W).comp_assoc (S.resHom a (extLocal hS EQ f y ((K.grpd V).comp (K.resHom f θ) ψ))),
      ← (S.grpd W).comp_assoc (Φ.mapRes a y), hQ]
  rw [← (S.grpd W).comp_assoc (extLocal hS EQ _ _ _), (S.grpd W).comp_inv, (S.grpd W).id_comp]

/-- `extMapHomLoc` transports cleanly along equalities `f₁ = f₂`. -/
private theorem extMapHomLoc_eq {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q)
    {f₁ f₂ : C.Hom V N} (e : f₁ = f₂)
    (y : (H.grpd V).Obj) (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f₁ P)) :
    (S.grpd V).comp (extMapHomLoc hS EP EQ θ f₂ y ((K.grpd V).comp (K.eqRes e P) ψ))
      (S.eqRes e EP.obj) =
    (S.grpd V).comp (S.eqRes e EQ.obj) (extMapHomLoc hS EP EQ θ f₁ y ψ) := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [(K.grpd V).id_comp, (S.grpd V).comp_id, (S.grpd V).id_comp]

/-- Descent morphism for `extMapHom` on `EP.cov`. -/
private noncomputable def extMapHomDescentHom {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q) :
    DescentHom (descentRestrictionObj S EP.cov EP.obj) (descentRestrictionObj S EP.cov EQ.obj) where
  comp i := extMapHomLoc hS EP EQ θ (EP.cov.mor i) (EP.locObj i) (EP.locIso i)
  compat := by
    intro i j
    dsimp only [descentRestrictionObj]
    let p₁ := C.pbFst (EP.cov.mor i) (EP.cov.mor j)
    let p₂ := C.pbSnd (EP.cov.mor i) (EP.cov.mor j)
    have hpb : C.comp (EP.cov.mor i) p₁ = C.comp (EP.cov.mor j) p₂ :=
      C.pb_comm (EP.cov.mor i) (EP.cov.mor j)
    apply grpd_cancel_right (S.resComp p₂ (EP.cov.mor j) EP.obj)
    simp only [p₂, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
    rw [extMapHomLoc_res]
    rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp (C.pbSnd (EP.cov.mor i) (EP.cov.mor j)) (EP.cov.mor j) EQ.obj)),
        (S.grpd _).inv_comp, (S.grpd _).id_comp]
    rw [← (S.grpd _).comp_assoc (S.resHom (C.pbFst (EP.cov.mor i) (EP.cov.mor j)) _), extMapHomLoc_res]
    simp only [(S.grpd _).comp_assoc]
    apply congrArg ((S.grpd _).comp (S.resComp p₁ (EP.cov.mor i) EQ.obj))
    rw [← extMapHomLoc_eq hS EP EQ θ hpb.symm (H.resObj p₂ (EP.locObj j))
        (resTriv η (EP.cov.mor j) (EP.locObj j) (EP.locIso j) p₂)]
    apply congrArg (fun u => (S.grpd _).comp u (S.eqRes hpb.symm EP.obj))
    exact extMapHomLoc_indep hS EP EQ θ (C.comp (EP.cov.mor i) p₁) _ _

/-- Action on morphisms of the extended 1-morphism `K → S`. -/
private noncomputable def extMapHom {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q) :
    (S.grpd N).Hom EP.obj EQ.obj :=
  Classical.choose ((hS EP.cov EP.isCov).1 EP.obj EQ.obj (extMapHomDescentHom hS EP EQ θ))

private theorem extMapHom_spec {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q)
    (i : EP.cov.Idx) :
    S.resHom (EP.cov.mor i) (extMapHom hS EP EQ θ) =
    extMapHomLoc hS EP EQ θ (EP.cov.mor i) (EP.locObj i) (EP.locIso i) := by
  have hsp := (Classical.choose_spec ((hS EP.cov EP.isCov).1 EP.obj EQ.obj
    (extMapHomDescentHom hS EP EQ θ))).1
  exact congrFun (congrArg DescentHom.comp hsp) i

/-- Universal characterization of `extMapHom`: for any `f : V → N` and trivialization `(y, ψ)` of
`K.resObj f P`, `S.resHom f (extMapHom θ) = extMapHomLoc θ f y ψ`. -/
private theorem extMapHom_char {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P Q : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (θ : (K.grpd N).Hom P Q)
    (f : C.Hom V N) (y : (H.grpd V).Obj) (ψ : (K.grpd V).Hom (η.mapObj y) (K.resObj f P)) :
    S.resHom f (extMapHom hS EP EQ θ) = extMapHomLoc hS EP EQ θ f y ψ := by
  apply stack_hom_uniq hS (pullbackCoverFamily f EP.cov) (C.isCover_pullback f EP.cov EP.isCov)
  intro (i : EP.cov.Idx)
  dsimp only [pullbackCoverFamily]
  let u := C.pbFst f (EP.cov.mor i)
  let q := C.pbSnd f (EP.cov.mor i)
  have hpb : C.comp f u = C.comp (EP.cov.mor i) q := C.pb_comm f (EP.cov.mor i)
  apply grpd_cancel_right (S.resComp u f EP.obj)
  rw [S.resComp_nat u f (extMapHom hS EP EQ θ), extMapHomLoc_res]
  apply congrArg ((S.grpd _).comp (S.resComp u f EQ.obj))
  have hsp := congrArg (S.resHom q) (extMapHom_spec hS EP EQ θ i)
  have hnat := S.resComp_nat q (EP.cov.mor i) (extMapHom hS EP EQ θ)
  rw [hsp, extMapHomLoc_res] at hnat
  have hq : S.resHom (C.comp (EP.cov.mor i) q) (extMapHom hS EP EQ θ) =
      extMapHomLoc hS EP EQ θ (C.comp (EP.cov.mor i) q) (H.resObj q (EP.locObj i))
        (resTriv η (EP.cov.mor i) (EP.locObj i) (EP.locIso i) q) := by
    apply grpd_cancel_left (S.resComp q (EP.cov.mor i) EQ.obj)
    exact hnat.symm
  apply grpd_cancel_right (S.eqRes hpb.symm EP.obj)
  rw [pshGrpd_eqRes_nat S hpb.symm (extMapHom hS EP EQ θ), hq,
      ← extMapHomLoc_eq hS EP EQ θ hpb.symm (H.resObj q (EP.locObj i))
        (resTriv η (EP.cov.mor i) (EP.locObj i) (EP.locIso i) q)]
  apply congrArg (fun v => (S.grpd _).comp v (S.eqRes hpb.symm EP.obj))
  exact extMapHomLoc_indep hS EP EQ θ (C.comp f u) _ _

private theorem extMapHom_id {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N : C.Obj} {P : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) :
    extMapHom hS EP EP ((K.grpd N).id P) = (S.grpd N).id EP.obj := by
  apply stack_hom_uniq hS EP.cov EP.isCov
  intro i
  rw [extMapHom_spec, S.resHom_id]
  dsimp only [extMapHomLoc]
  rw [K.resHom_id, (K.grpd _).id_comp, (S.grpd _).inv_comp]

private theorem extMapHom_comp {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N : C.Obj} {P Q R : (K.grpd N).Obj}
    (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q) (ER : ExtData η hff Φ R)
    (θ₂ : (K.grpd N).Hom Q R) (θ₁ : (K.grpd N).Hom P Q) :
    extMapHom hS EP ER ((K.grpd N).comp θ₂ θ₁) =
    (S.grpd N).comp (extMapHom hS EQ ER θ₂) (extMapHom hS EP EQ θ₁) := by
  apply stack_hom_uniq hS EP.cov EP.isCov
  intro i
  rw [S.resHom_comp, extMapHom_spec, extMapHom_spec,
      extMapHom_char hS EQ ER θ₂ (EP.cov.mor i) (EP.locObj i)
        ((K.grpd _).comp (K.resHom (EP.cov.mor i) θ₁) (EP.locIso i))]
  dsimp only [extMapHomLoc]
  rw [K.resHom_comp, (K.grpd _).comp_assoc, (S.grpd _).comp_assoc,
      ← (S.grpd _).comp_assoc (extLocal hS EQ _ _ _), (S.grpd _).comp_inv, (S.grpd _).id_comp]

/-- Local piece for `extMapRes`: given `f : V → N`, `u : W → V`, and trivialization `(y, ψ)` of
`K.resObj u (K.resObj f P)`, build `S.resObj u (S.resObj f EP.obj) → S.resObj u EfP.obj`. -/
private noncomputable def extMapResLoc {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P))
    (u : C.Hom W V) (y : (H.grpd W).Obj)
    (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj u (K.resObj f P))) :
    (S.grpd W).Hom (S.resObj u (S.resObj f EP.obj)) (S.resObj u EfP.obj) :=
  (S.grpd W).comp ((S.grpd W).inv (extLocal hS EfP u y ψ))
    ((S.grpd W).comp
      (extLocal hS EP (C.comp f u) y ((K.grpd W).comp ((K.grpd W).inv (K.resComp u f P)) ψ))
      ((S.grpd W).inv (S.resComp u f EP.obj)))

private theorem extMapResLoc_indep {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P))
    (u : C.Hom W V) {y₁ y₂ : (H.grpd W).Obj}
    (ψ₁ : (K.grpd W).Hom (η.mapObj y₁) (K.resObj u (K.resObj f P)))
    (ψ₂ : (K.grpd W).Hom (η.mapObj y₂) (K.resObj u (K.resObj f P))) :
    extMapResLoc hS f EP EfP u y₁ ψ₁ = extMapResLoc hS f EP EfP u y₂ ψ₂ := by
  have ⟨γ, hγ, _⟩ := hff W y₁ y₂ ((K.grpd W).comp ((K.grpd W).inv ψ₂) ψ₁)
  have hγ' : (K.grpd W).comp ψ₂ (η.mapHom γ) = ψ₁ := by
    rw [hγ, ← (K.grpd W).comp_assoc, (K.grpd W).comp_inv, (K.grpd W).id_comp]
  have hγP : (K.grpd W).comp ((K.grpd W).comp ((K.grpd W).inv (K.resComp u f P)) ψ₂) (η.mapHom γ) =
      (K.grpd W).comp ((K.grpd W).inv (K.resComp u f P)) ψ₁ := by
    rw [(K.grpd W).comp_assoc, hγ']
  dsimp only [extMapResLoc]
  rw [extLocal_indep_triv hS EfP u ψ₁ ψ₂ γ hγ',
      extLocal_indep_triv hS EP (C.comp f u) _ _ γ hγP,
      grpd_inv_comp]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc ((S.grpd W).inv (Φ.mapHom γ)), (S.grpd W).inv_comp, (S.grpd W).id_comp]

private theorem extMapResLoc_res {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W T : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P))
    (u : C.Hom W V) (y : (H.grpd W).Obj)
    (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj u (K.resObj f P))) (a : C.Hom T W) :
    (S.grpd T).comp (S.resHom a (extMapResLoc hS f EP EfP u y ψ))
      (S.resComp a u (S.resObj f EP.obj)) =
    (S.grpd T).comp (S.resComp a u EfP.obj)
      (extMapResLoc hS f EP EfP (C.comp u a) (H.resObj a y) (resTriv η u y ψ a)) := by
  have htrivP : resTriv η (C.comp f u) y ((K.grpd W).comp ((K.grpd W).inv (K.resComp u f P)) ψ) a =
      (K.grpd T).comp (K.eqRes (C.comp_assoc f u a).symm P)
        ((K.grpd T).comp ((K.grpd T).inv (K.resComp (C.comp u a) f P)) (resTriv η u y ψ a)) := by
    dsimp only [resTriv]
    rw [K.resHom_comp, pshGrpd_resHom_inv]
    simp only [(K.grpd T).comp_assoc]
    have ha := pshGrpd_resComp_assoc_eqRes K a u f P
    have ha' : (K.grpd T).comp ((K.grpd T).inv (K.resComp a (C.comp f u) P))
        ((K.grpd T).inv (K.resHom a (K.resComp u f P))) =
        (K.grpd T).comp (K.eqRes (C.comp_assoc f u a).symm P)
          ((K.grpd T).comp ((K.grpd T).inv (K.resComp (C.comp u a) f P))
            ((K.grpd T).inv (K.resComp a u (K.resObj f P)))) := by
      have hm := congrArg (K.grpd T).inv ha
      rw [grpd_inv_comp, grpd_inv_comp, grpd_inv_comp, pshGrpd_eqRes_symm,
          (K.grpd T).comp_assoc] at hm
      exact hm
    rw [← (K.grpd T).comp_assoc ((K.grpd T).inv (K.resComp a (C.comp f u) P)), ha']
    simp only [(K.grpd T).comp_assoc]
  have hEfP := extLocal_res hS EfP u y ψ a
  have hEP := extLocal_res hS EP (C.comp f u) y
    ((K.grpd W).comp ((K.grpd W).inv (K.resComp u f P)) ψ) a
  rw [htrivP] at hEP
  have heqEP := extLocal_eq hS EP (C.comp_assoc f u a).symm (H.resObj a y)
    ((K.grpd T).comp ((K.grpd T).inv (K.resComp (C.comp u a) f P)) (resTriv η u y ψ a))
  apply grpd_cancel_left (S.resHom a (extLocal hS EfP u y ψ))
  apply grpd_cancel_left (Φ.mapRes a y)
  apply grpd_cancel_right (S.resComp (C.comp u a) f EP.obj)
  apply grpd_cancel_right (S.eqRes (C.comp_assoc f u a) EP.obj)
  dsimp only [extMapResLoc]
  rw [S.resHom_comp, S.resHom_comp, pshGrpd_resHom_inv, pshGrpd_resHom_inv]
  simp only [(S.grpd T).comp_assoc]
  rw [← (S.grpd T).comp_assoc (S.resHom a (extLocal hS EfP u y ψ))
        ((S.grpd T).inv (S.resHom a (extLocal hS EfP u y ψ))),
      (S.grpd T).comp_inv, (S.grpd T).id_comp]
  rw [← pshGrpd_resComp_assoc_eqRes S a u f EP.obj]
  rw [← (S.grpd T).comp_assoc ((S.grpd T).inv (S.resHom a (S.resComp u f EP.obj))),
      (S.grpd T).inv_comp, (S.grpd T).id_comp, hEP]
  rw [← (S.grpd T).comp_assoc (S.resHom a (extLocal hS EfP u y ψ)) (S.resComp a u EfP.obj),
      ← (S.grpd T).comp_assoc (Φ.mapRes a y), hEfP]
  rw [← (S.grpd T).comp_assoc (extLocal hS EfP (C.comp u a) _ _)
        ((S.grpd T).inv (extLocal hS EfP (C.comp u a) _ _)),
      (S.grpd T).comp_inv, (S.grpd T).id_comp,
      ← (S.grpd T).comp_assoc ((S.grpd T).inv (S.resComp (C.comp u a) f EP.obj)),
      (S.grpd T).inv_comp, (S.grpd T).id_comp]
  apply grpd_cancel_right (S.eqRes (C.comp_assoc f u a).symm EP.obj)
  rw [heqEP, (S.grpd T).comp_assoc, pshGrpd_eqRes_trans, pshGrpd_eqRes_rfl, (S.grpd T).comp_id]

private theorem extMapResLoc_eq {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P))
    {u₁ u₂ : C.Hom W V} (e : u₁ = u₂) (y : (H.grpd W).Obj)
    (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj u₁ (K.resObj f P))) :
    (S.grpd W).comp (extMapResLoc hS f EP EfP u₂ y ((K.grpd W).comp (K.eqRes e (K.resObj f P)) ψ))
      (S.eqRes e (S.resObj f EP.obj)) =
    (S.grpd W).comp (S.eqRes e EfP.obj) (extMapResLoc hS f EP EfP u₁ y ψ) := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [(K.grpd W).id_comp, (S.grpd W).comp_id, (S.grpd W).id_comp]

/-- Descent morphism for `extMapRes` on `EfP.cov`. -/
private noncomputable def extMapResDescentHom {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P)) :
    DescentHom (descentRestrictionObj S EfP.cov (S.resObj f EP.obj))
      (descentRestrictionObj S EfP.cov EfP.obj) where
  comp i := extMapResLoc hS f EP EfP (EfP.cov.mor i) (EfP.locObj i) (EfP.locIso i)
  compat := by
    intro i j
    dsimp only [descentRestrictionObj]
    let p₁ := C.pbFst (EfP.cov.mor i) (EfP.cov.mor j)
    let p₂ := C.pbSnd (EfP.cov.mor i) (EfP.cov.mor j)
    have hpb : C.comp (EfP.cov.mor i) p₁ = C.comp (EfP.cov.mor j) p₂ :=
      C.pb_comm (EfP.cov.mor i) (EfP.cov.mor j)
    apply grpd_cancel_right (S.resComp p₂ (EfP.cov.mor j) (S.resObj f EP.obj))
    simp only [p₂, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
    rw [extMapResLoc_res]
    rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp (C.pbSnd (EfP.cov.mor i) (EfP.cov.mor j)) (EfP.cov.mor j) EfP.obj)),
        (S.grpd _).inv_comp, (S.grpd _).id_comp]
    rw [← (S.grpd _).comp_assoc (S.resHom (C.pbFst (EfP.cov.mor i) (EfP.cov.mor j)) _), extMapResLoc_res]
    simp only [(S.grpd _).comp_assoc]
    apply congrArg ((S.grpd _).comp (S.resComp p₁ (EfP.cov.mor i) EfP.obj))
    rw [← extMapResLoc_eq hS f EP EfP hpb.symm (H.resObj p₂ (EfP.locObj j))
        (resTriv η (EfP.cov.mor j) (EfP.locObj j) (EfP.locIso j) p₂)]
    apply congrArg (fun u => (S.grpd _).comp u (S.eqRes hpb.symm (S.resObj f EP.obj)))
    exact extMapResLoc_indep hS f EP EfP (C.comp (EfP.cov.mor i) p₁) _ _

/-- Restriction coherence `S.resObj f EP.obj → EfP.obj` of the extended 1-morphism `K → S`. -/
private noncomputable def extMapRes {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P)) :
    (S.grpd V).Hom (S.resObj f EP.obj) EfP.obj :=
  Classical.choose ((hS EfP.cov EfP.isCov).1 (S.resObj f EP.obj) EfP.obj
    (extMapResDescentHom hS f EP EfP))

private theorem extMapRes_spec {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P))
    (i : EfP.cov.Idx) :
    S.resHom (EfP.cov.mor i) (extMapRes hS f EP EfP) =
    extMapResLoc hS f EP EfP (EfP.cov.mor i) (EfP.locObj i) (EfP.locIso i) := by
  have hsp := (Classical.choose_spec ((hS EfP.cov EfP.isCov).1 (S.resObj f EP.obj) EfP.obj
    (extMapResDescentHom hS f EP EfP))).1
  exact congrFun (congrArg DescentHom.comp hsp) i

private theorem extMapRes_char {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V W : C.Obj} {P : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EfP : ExtData η hff Φ (K.resObj f P))
    (u : C.Hom W V) (y : (H.grpd W).Obj)
    (ψ : (K.grpd W).Hom (η.mapObj y) (K.resObj u (K.resObj f P))) :
    S.resHom u (extMapRes hS f EP EfP) = extMapResLoc hS f EP EfP u y ψ := by
  apply stack_hom_uniq hS (pullbackCoverFamily u EfP.cov) (C.isCover_pullback u EfP.cov EfP.isCov)
  intro (i : EfP.cov.Idx)
  dsimp only [pullbackCoverFamily]
  let a := C.pbFst u (EfP.cov.mor i)
  let q := C.pbSnd u (EfP.cov.mor i)
  have hpb : C.comp u a = C.comp (EfP.cov.mor i) q := C.pb_comm u (EfP.cov.mor i)
  apply grpd_cancel_right (S.resComp a u (S.resObj f EP.obj))
  rw [S.resComp_nat a u (extMapRes hS f EP EfP), extMapResLoc_res]
  apply congrArg ((S.grpd _).comp (S.resComp a u EfP.obj))
  have hsp := congrArg (S.resHom q) (extMapRes_spec hS f EP EfP i)
  have hnat := S.resComp_nat q (EfP.cov.mor i) (extMapRes hS f EP EfP)
  rw [hsp, extMapResLoc_res] at hnat
  have hq : S.resHom (C.comp (EfP.cov.mor i) q) (extMapRes hS f EP EfP) =
      extMapResLoc hS f EP EfP (C.comp (EfP.cov.mor i) q) (H.resObj q (EfP.locObj i))
        (resTriv η (EfP.cov.mor i) (EfP.locObj i) (EfP.locIso i) q) := by
    apply grpd_cancel_left (S.resComp q (EfP.cov.mor i) EfP.obj)
    exact hnat.symm
  apply grpd_cancel_right (S.eqRes hpb.symm (S.resObj f EP.obj))
  rw [pshGrpd_eqRes_nat S hpb.symm (extMapRes hS f EP EfP), hq,
      ← extMapResLoc_eq hS f EP EfP hpb.symm (H.resObj q (EfP.locObj i))
        (resTriv η (EfP.cov.mor i) (EfP.locObj i) (EfP.locIso i) q)]
  apply congrArg (fun v => (S.grpd _).comp v (S.eqRes hpb.symm (S.resObj f EP.obj)))
  exact extMapResLoc_indep hS f EP EfP (C.comp u a) _ _

private theorem extMapRes_nat {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {N V : C.Obj} {P Q : (K.grpd N).Obj}
    (f : C.Hom V N) (EP : ExtData η hff Φ P) (EQ : ExtData η hff Φ Q)
    (EfP : ExtData η hff Φ (K.resObj f P)) (EfQ : ExtData η hff Φ (K.resObj f Q))
    (θ : (K.grpd N).Hom P Q) :
    (S.grpd V).comp (extMapHom hS EfP EfQ (K.resHom f θ)) (extMapRes hS f EP EfP) =
    (S.grpd V).comp (extMapRes hS f EQ EfQ) (S.resHom f (extMapHom hS EP EQ θ)) := by
  apply stack_hom_uniq hS EfP.cov EfP.isCov
  intro i
  let u := EfP.cov.mor i
  let y := EfP.locObj i
  let ψ := EfP.locIso i
  rw [S.resHom_comp, S.resHom_comp,
      extMapHom_char hS EfP EfQ (K.resHom f θ) u y ψ,
      extMapRes_spec hS f EP EfP i,
      extMapRes_char hS f EQ EfQ u y ((K.grpd _).comp (K.resHom u (K.resHom f θ)) ψ)]
  dsimp only [extMapHomLoc, extMapResLoc]
  simp only [(S.grpd _).comp_assoc]
  rw [← (S.grpd _).comp_assoc (extLocal hS EfP u y ψ), (S.grpd _).comp_inv, (S.grpd _).id_comp]
  apply grpd_cancel_right (S.resComp u f EP.obj)
  simp only [u, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
  rw [S.resComp_nat (EfP.cov.mor i) f (extMapHom hS EP EQ θ)]
  rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp u f EQ.obj)),
      (S.grpd _).inv_comp, (S.grpd _).id_comp]
  rw [extMapHom_char hS EP EQ θ (C.comp f u) y
      ((K.grpd _).comp ((K.grpd _).inv (K.resComp u f P)) ψ)]
  dsimp only [extMapHomLoc]
  have htriv : (K.grpd _).comp (K.resHom (C.comp f u) θ)
      ((K.grpd _).comp ((K.grpd _).inv (K.resComp u f P)) ψ) =
      (K.grpd _).comp ((K.grpd _).inv (K.resComp u f Q))
        ((K.grpd _).comp (K.resHom u (K.resHom f θ)) ψ) := by
    apply grpd_cancel_left (K.resComp u f Q)
    rw [← (K.grpd _).comp_assoc (K.resComp u f Q) ((K.grpd _).inv (K.resComp u f Q)),
        (K.grpd _).comp_inv, (K.grpd _).id_comp,
        ← (K.grpd _).comp_assoc (K.resComp u f Q), ← K.resComp_nat u f θ]
    rw [(K.grpd _).comp_assoc, ← (K.grpd _).comp_assoc (K.resComp u f P),
        (K.grpd _).comp_inv, (K.grpd _).id_comp]
  rw [htriv]
  rw [← (S.grpd _).comp_assoc (extLocal hS EQ (C.comp f u) y _), (S.grpd _).comp_inv,
      (S.grpd _).id_comp]

private theorem extMapRes_comp {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U V W : C.Obj} {P : (K.grpd U).Obj}
    (f : C.Hom W V) (g : C.Hom V U)
    (EP : ExtData η hff Φ P)
    (EgP : ExtData η hff Φ (K.resObj g P))
    (EfgP : ExtData η hff Φ (K.resObj f (K.resObj g P)))
    (EgfP : ExtData η hff Φ (K.resObj (C.comp g f) P)) :
    (S.grpd W).comp (extMapHom hS EgfP EfgP (K.resComp f g P)) (extMapRes hS (C.comp g f) EP EgfP) =
    (S.grpd W).comp (extMapRes hS f EgP EfgP)
      ((S.grpd W).comp (S.resHom f (extMapRes hS g EP EgP)) (S.resComp f g EP.obj)) := by
  apply stack_hom_uniq hS EgfP.cov EgfP.isCov
  intro i
  let u := EgfP.cov.mor i
  let y := EgfP.locObj i
  let ψ := EgfP.locIso i
  rw [S.resHom_comp, S.resHom_comp, S.resHom_comp,
      extMapHom_char hS EgfP EfgP (K.resComp f g P) u y ψ,
      extMapRes_spec hS (C.comp g f) EP EgfP i,
      extMapRes_char hS f EgP EfgP u y ((K.grpd _).comp (K.resHom u (K.resComp f g P)) ψ)]
  dsimp only [extMapHomLoc, extMapResLoc]
  simp only [(S.grpd _).comp_assoc]
  rw [← (S.grpd _).comp_assoc (extLocal hS EgfP u y ψ), (S.grpd _).comp_inv, (S.grpd _).id_comp]
  apply grpd_cancel_right (S.resComp u (C.comp g f) EP.obj)
  simp only [u, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
  rw [pshGrpd_resComp_assoc_eqRes S (EgfP.cov.mor i) f g EP.obj]
  rw [← (S.grpd _).comp_assoc (S.resHom u (S.resHom f (extMapRes hS g EP EgP))),
      S.resComp_nat u f (extMapRes hS g EP EgP)]
  simp only [(S.grpd _).comp_assoc]
  rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp u f EgP.obj)),
      (S.grpd _).inv_comp, (S.grpd _).id_comp]
  rw [extMapRes_char hS g EP EgP (C.comp f u) y
      ((K.grpd _).comp ((K.grpd _).inv (K.resComp u f (K.resObj g P)))
        ((K.grpd _).comp (K.resHom u (K.resComp f g P)) ψ))]
  dsimp only [extMapResLoc]
  simp only [(S.grpd _).comp_assoc]
  rw [← (S.grpd _).comp_assoc (extLocal hS EgP (C.comp f u) y _), (S.grpd _).comp_inv,
      (S.grpd _).id_comp,
      ← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp (C.comp f u) g EP.obj)),
      (S.grpd _).inv_comp, (S.grpd _).id_comp]
  have htriv : (K.grpd _).comp ((K.grpd _).inv (K.resComp (C.comp f u) g P))
      ((K.grpd _).comp ((K.grpd _).inv (K.resComp u f (K.resObj g P)))
        ((K.grpd _).comp (K.resHom u (K.resComp f g P)) ψ)) =
      (K.grpd _).comp (K.eqRes (C.comp_assoc g f u) P)
        ((K.grpd _).comp ((K.grpd _).inv (K.resComp u (C.comp g f) P)) ψ) := by
    apply grpd_cancel_left (K.resComp (C.comp f u) g P)
    apply grpd_cancel_left (K.resComp u f (K.resObj g P))
    rw [← (K.grpd _).comp_assoc (K.resComp (C.comp f u) g P), (K.grpd _).comp_inv,
        (K.grpd _).id_comp, ← (K.grpd _).comp_assoc (K.resComp u f (K.resObj g P)),
        (K.grpd _).comp_inv, (K.grpd _).id_comp,
        ← (K.grpd _).comp_assoc (K.resComp (C.comp f u) g P),
        ← (K.grpd _).comp_assoc (K.resComp u f (K.resObj g P)),
        ← pshGrpd_resComp_assoc_eqRes K u f g P]
    rw [(K.grpd _).comp_assoc, ← (K.grpd _).comp_assoc (K.resComp u (C.comp g f) P),
        (K.grpd _).comp_inv, (K.grpd _).id_comp]
  rw [htriv, extLocal_eq hS EP (C.comp_assoc g f u) y _]

/-- The extended 1-morphism `Ψ : K → S` constructed from `Φ : H → S`. -/
private noncomputable def extPshGrpdHom {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (hes : ∀ (N : C.Obj) (P : (K.grpd N).Obj),
      ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
        ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
          Nonempty ((K.grpd (𝒰.dom i)).Hom (η.mapObj x) (K.resObj (𝒰.mor i) P)))
    (hS : IsStack S) (Φ : PshGrpdHom H S) : PshGrpdHom K S where
  mapObj P := (chooseExtData η hff hes hS Φ P).obj
  mapHom θ := extMapHom hS (chooseExtData η hff hes hS Φ _) (chooseExtData η hff hes hS Φ _) θ
  mapHom_id P := extMapHom_id hS (chooseExtData η hff hes hS Φ P)
  mapHom_comp θ₂ θ₁ := extMapHom_comp hS _ _ _ θ₂ θ₁
  mapRes f P := extMapRes hS f (chooseExtData η hff hes hS Φ P)
    (chooseExtData η hff hes hS Φ (K.resObj f P))
  mapRes_nat {_ _} f {_ _} θ := extMapRes_nat hS f _ _ _ _ θ
  mapRes_comp f g _ := extMapRes_comp hS f g _ _ _ _

/-- Local piece for `extIsoComp`: given `x : H(U)` and `f : V → U`, build
`S.resObj f Ex.obj → S.resObj f (Φ.mapObj x)` without using `resId`. -/
private noncomputable def extIsoLoc {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U V : C.Obj} {x : (H.grpd U).Obj}
    (Ex : ExtData η hff Φ (η.mapObj x)) (f : C.Hom V U) :
    (S.grpd V).Hom (S.resObj f Ex.obj) (S.resObj f (Φ.mapObj x)) :=
  (S.grpd V).comp ((S.grpd V).inv (Φ.mapRes f x))
    (extLocal hS Ex f (H.resObj f x) ((K.grpd V).inv (η.mapRes f x)))

private theorem extIsoLoc_res {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U V W : C.Obj} {x : (H.grpd U).Obj}
    (Ex : ExtData η hff Φ (η.mapObj x)) (f : C.Hom V U) (a : C.Hom W V) :
    (S.grpd W).comp (S.resHom a (extIsoLoc hS Ex f)) (S.resComp a f Ex.obj) =
    (S.grpd W).comp (S.resComp a f (Φ.mapObj x)) (extIsoLoc hS Ex (C.comp f a)) := by
  have htriv : (K.grpd W).comp (resTriv η f (H.resObj f x) ((K.grpd V).inv (η.mapRes f x)) a)
      (η.mapHom (H.resComp a f x)) = (K.grpd W).inv (η.mapRes (C.comp f a) x) := by
    dsimp only [resTriv]
    rw [pshGrpd_resHom_inv]
    apply grpd_cancel_right (η.mapRes (C.comp f a) x)
    simp only [(K.grpd W).comp_assoc, (K.grpd W).inv_comp]
    rw [η.mapRes_comp a f x]
    rw [← (K.grpd W).comp_assoc ((K.grpd W).inv (η.mapRes a (H.resObj f x))),
        (K.grpd W).inv_comp, (K.grpd W).id_comp,
        ← (K.grpd W).comp_assoc ((K.grpd W).inv (K.resHom a (η.mapRes f x))),
        (K.grpd W).inv_comp, (K.grpd W).id_comp, (K.grpd W).inv_comp]
  apply grpd_cancel_left (S.resHom a (Φ.mapRes f x))
  apply grpd_cancel_left (Φ.mapRes a (H.resObj f x))
  dsimp only [extIsoLoc]
  rw [S.resHom_comp, pshGrpd_resHom_inv]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (S.resHom a (Φ.mapRes f x)), (S.grpd W).comp_inv,
      (S.grpd W).id_comp, extLocal_res hS Ex f (H.resObj f x) ((K.grpd V).inv (η.mapRes f x)) a,
      extLocal_indep_triv hS Ex (C.comp f a) ((K.grpd W).inv (η.mapRes (C.comp f a) x))
        (resTriv η f (H.resObj f x) ((K.grpd V).inv (η.mapRes f x)) a) (H.resComp a f x) htriv]
  rw [← (S.grpd W).comp_assoc (S.resHom a (Φ.mapRes f x)) (S.resComp a f (Φ.mapObj x)),
      ← (S.grpd W).comp_assoc (Φ.mapRes a (H.resObj f x)), ← Φ.mapRes_comp a f x]
  simp only [(S.grpd W).comp_assoc]
  rw [← (S.grpd W).comp_assoc (Φ.mapRes (C.comp f a) x), (S.grpd W).comp_inv, (S.grpd W).id_comp]

private theorem extIsoLoc_eq {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U V : C.Obj} {x : (H.grpd U).Obj}
    (Ex : ExtData η hff Φ (η.mapObj x)) {f₁ f₂ : C.Hom V U} (e : f₁ = f₂) :
    (S.grpd V).comp (extIsoLoc hS Ex f₂) (S.eqRes e Ex.obj) =
    (S.grpd V).comp (S.eqRes e (Φ.mapObj x)) (extIsoLoc hS Ex f₁) := by
  cases e
  dsimp only [PshGrpd.eqRes]
  rw [(S.grpd V).comp_id, (S.grpd V).id_comp]

/-- Descent morphism for `extIsoComp` on `Ex.cov`. -/
private noncomputable def extIsoDescentHom {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U : C.Obj} {x : (H.grpd U).Obj}
    (Ex : ExtData η hff Φ (η.mapObj x)) :
    DescentHom (descentRestrictionObj S Ex.cov Ex.obj)
      (descentRestrictionObj S Ex.cov (Φ.mapObj x)) where
  comp i := extIsoLoc hS Ex (Ex.cov.mor i)
  compat := by
    intro i j
    dsimp only [descentRestrictionObj]
    let p₁ := C.pbFst (Ex.cov.mor i) (Ex.cov.mor j)
    let p₂ := C.pbSnd (Ex.cov.mor i) (Ex.cov.mor j)
    have hpb : C.comp (Ex.cov.mor i) p₁ = C.comp (Ex.cov.mor j) p₂ :=
      C.pb_comm (Ex.cov.mor i) (Ex.cov.mor j)
    apply grpd_cancel_right (S.resComp p₂ (Ex.cov.mor j) Ex.obj)
    simp only [p₂, (S.grpd _).comp_assoc, (S.grpd _).inv_comp, (S.grpd _).comp_id]
    rw [extIsoLoc_res]
    rw [← (S.grpd _).comp_assoc ((S.grpd _).inv (S.resComp (C.pbSnd (Ex.cov.mor i) (Ex.cov.mor j)) (Ex.cov.mor j) (Φ.mapObj x))),
        (S.grpd _).inv_comp, (S.grpd _).id_comp]
    rw [← (S.grpd _).comp_assoc (S.resHom (C.pbFst (Ex.cov.mor i) (Ex.cov.mor j)) _), extIsoLoc_res]
    simp only [(S.grpd _).comp_assoc]
    apply congrArg ((S.grpd _).comp (S.resComp (C.pbFst (Ex.cov.mor i) (Ex.cov.mor j)) (Ex.cov.mor i) (Φ.mapObj x)))
    exact (extIsoLoc_eq hS Ex hpb.symm).symm

/-- Component of the 2-isomorphism `Ψ ∘ η ≃ Φ` obtained by descending `extIsoLoc`. -/
private noncomputable def extIsoComp {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U : C.Obj} {x : (H.grpd U).Obj}
    (Ex : ExtData η hff Φ (η.mapObj x)) :
    (S.grpd U).Hom Ex.obj (Φ.mapObj x) :=
  Classical.choose ((hS Ex.cov Ex.isCov).1 Ex.obj (Φ.mapObj x) (extIsoDescentHom hS Ex))

private theorem extIsoComp_spec {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U : C.Obj} {x : (H.grpd U).Obj}
    (Ex : ExtData η hff Φ (η.mapObj x)) (i : Ex.cov.Idx) :
    S.resHom (Ex.cov.mor i) (extIsoComp hS Ex) = extIsoLoc hS Ex (Ex.cov.mor i) := by
  have hsp := (Classical.choose_spec ((hS Ex.cov Ex.isCov).1 Ex.obj (Φ.mapObj x)
    (extIsoDescentHom hS Ex))).1
  exact congrFun (congrArg DescentHom.comp hsp) i

private theorem extIsoComp_char {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} {η : PshGrpdHom H K}
    {hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ}
    (hS : IsStack S) {Φ : PshGrpdHom H S} {U V : C.Obj} {x : (H.grpd U).Obj}
    (Ex : ExtData η hff Φ (η.mapObj x)) (f : C.Hom V U) :
    S.resHom f (extIsoComp hS Ex) = extIsoLoc hS Ex f := by
  apply stack_hom_uniq hS (pullbackCoverFamily f Ex.cov) (C.isCover_pullback f Ex.cov Ex.isCov)
  intro (i : Ex.cov.Idx)
  dsimp only [pullbackCoverFamily]
  let u := C.pbFst f (Ex.cov.mor i)
  let q := C.pbSnd f (Ex.cov.mor i)
  have hpb : C.comp f u = C.comp (Ex.cov.mor i) q := C.pb_comm f (Ex.cov.mor i)
  apply grpd_cancel_right (S.resComp u f Ex.obj)
  rw [S.resComp_nat u f (extIsoComp hS Ex), extIsoLoc_res]
  apply congrArg ((S.grpd _).comp (S.resComp u f (Φ.mapObj x)))
  have hsp := congrArg (S.resHom q) (extIsoComp_spec hS Ex i)
  have hnat := S.resComp_nat q (Ex.cov.mor i) (extIsoComp hS Ex)
  rw [hsp, extIsoLoc_res] at hnat
  have hq : S.resHom (C.comp (Ex.cov.mor i) q) (extIsoComp hS Ex) =
      extIsoLoc hS Ex (C.comp (Ex.cov.mor i) q) := by
    apply grpd_cancel_left (S.resComp q (Ex.cov.mor i) (Φ.mapObj x))
    exact hnat.symm
  apply grpd_cancel_right (S.eqRes hpb.symm Ex.obj)
  rw [pshGrpd_eqRes_nat S hpb.symm (extIsoComp hS Ex), hq, ← extIsoLoc_eq hS Ex hpb.symm]

/-- The 2-isomorphism `Ψ ∘ η ≃ Φ` witnessing the 1-morphism universal property. -/
private noncomputable def extPshGrpdIso {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    {S : PshGrpd.{w} C} (η : PshGrpdHom H K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (hes : ∀ (N : C.Obj) (P : (K.grpd N).Obj),
      ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
        ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
          Nonempty ((K.grpd (𝒰.dom i)).Hom (η.mapObj x) (K.resObj (𝒰.mor i) P)))
    (hS : IsStack S) (Φ : PshGrpdHom H S) :
    PshGrpdIso ((extPshGrpdHom η hff hes hS Φ).comp η) Φ where
  comp {U} x := extIsoComp hS (chooseExtData η hff hes hS Φ (η.mapObj x))
  natural {U x y} φ := by
    let Ex := chooseExtData η hff hes hS Φ (η.mapObj x)
    let Ey := chooseExtData η hff hes hS Φ (η.mapObj y)
    change (S.grpd U).comp (Φ.mapHom φ) (extIsoComp hS Ex) =
      (S.grpd U).comp (extIsoComp hS Ey) (extMapHom hS Ex Ey (η.mapHom φ))
    apply stack_hom_uniq hS Ex.cov Ex.isCov
    intro i
    let u := Ex.cov.mor i
    rw [S.resHom_comp, S.resHom_comp, extIsoComp_spec hS Ex i, extIsoComp_char hS Ey u,
        extMapHom_char hS Ex Ey (η.mapHom φ) u (H.resObj u x) ((K.grpd _).inv (η.mapRes u x))]
    dsimp only [extIsoLoc, extMapHomLoc]
    apply grpd_cancel_left (Φ.mapRes u y)
    simp only [(S.grpd _).comp_assoc]
    rw [← (S.grpd _).comp_assoc (Φ.mapRes u y) ((S.grpd _).inv (Φ.mapRes u y)),
        (S.grpd _).comp_inv, (S.grpd _).id_comp,
        ← (S.grpd _).comp_assoc (Φ.mapRes u y) (S.resHom u (Φ.mapHom φ)),
        ← Φ.mapRes_nat u φ]
    simp only [(S.grpd _).comp_assoc]
    rw [← (S.grpd _).comp_assoc (Φ.mapRes u x) ((S.grpd _).inv (Φ.mapRes u x)),
        (S.grpd _).comp_inv, (S.grpd _).id_comp]
    have htriv : (K.grpd _).comp ((K.grpd _).inv (η.mapRes u y)) (η.mapHom (H.resHom u φ)) =
        (K.grpd _).comp (K.resHom u (η.mapHom φ)) ((K.grpd _).inv (η.mapRes u x)) := by
      apply grpd_cancel_left (η.mapRes u y)
      apply grpd_cancel_right (η.mapRes u x)
      simp only [(K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).comp_id]
      rw [← (K.grpd _).comp_assoc (η.mapRes u y), (K.grpd _).comp_inv, (K.grpd _).id_comp,
          η.mapRes_nat u φ]
    rw [extLocal_indep_triv hS Ey u _ ((K.grpd _).inv (η.mapRes u y)) (H.resHom u φ) htriv]
    simp only [(S.grpd _).comp_assoc]
    rw [← (S.grpd _).comp_assoc (extLocal hS Ey u (H.resObj u x) _),
        (S.grpd _).comp_inv, (S.grpd _).id_comp]
  compat_res {U V} f x := by
    let Ex := chooseExtData η hff hes hS Φ (η.mapObj x)
    let Efx := chooseExtData η hff hes hS Φ (η.mapObj (H.resObj f x))
    let Erx := chooseExtData η hff hes hS Φ (K.resObj f (η.mapObj x))
    change (S.grpd V).comp (Φ.mapRes f x) (S.resHom f (extIsoComp hS Ex)) =
      (S.grpd V).comp (extIsoComp hS Efx)
        ((S.grpd V).comp (extMapHom hS Erx Efx (η.mapRes f x)) (extMapRes hS f Ex Erx))
    apply stack_hom_uniq hS Efx.cov Efx.isCov
    intro i
    let u := Efx.cov.mor i
    rw [S.resHom_comp, S.resHom_comp, S.resHom_comp, extIsoComp_spec hS Efx i]
    dsimp only [extIsoLoc]
    apply grpd_cancel_left (Φ.mapRes u (H.resObj f x))
    apply grpd_cancel_right (S.resComp u f Ex.obj)
    simp only [(S.grpd _).comp_assoc]
    rw [← (S.grpd _).comp_assoc (Φ.mapRes u (H.resObj f x)) ((S.grpd _).inv (Φ.mapRes u (H.resObj f x))),
        (S.grpd _).comp_inv, (S.grpd _).id_comp]
    -- Simplify LHS using `S.resComp_nat`, `Φ.mapRes_comp`, `extIsoComp_char`:
    rw [S.resComp_nat (Efx.cov.mor i) f (extIsoComp hS Ex)]
    rw [← (S.grpd _).comp_assoc (S.resHom u (Φ.mapRes f x)) (S.resComp u f (Φ.mapObj x)),
        ← (S.grpd _).comp_assoc (Φ.mapRes u (H.resObj f x)), ← Φ.mapRes_comp u f x]
    simp only [(S.grpd _).comp_assoc]
    rw [extIsoComp_char hS Ex (C.comp f u)]
    dsimp only [extIsoLoc]
    rw [← (S.grpd _).comp_assoc (Φ.mapRes (C.comp f u) x) ((S.grpd _).inv (Φ.mapRes (C.comp f u) x)),
        (S.grpd _).comp_inv, (S.grpd _).id_comp]
    -- Simplify RHS using `extMapHom_char` and `extMapRes_char`:
    have htriv : (K.grpd _).comp (K.resHom u (η.mapRes f x))
        ((K.grpd _).comp (K.resComp u f (η.mapObj x)) ((K.grpd _).inv (η.mapRes (C.comp f u) x))) =
        (K.grpd _).comp ((K.grpd _).inv (η.mapRes u (H.resObj f x)))
          (η.mapHom (H.resComp u f x)) := by
      apply grpd_cancel_left (η.mapRes u (H.resObj f x))
      apply grpd_cancel_right (η.mapRes (C.comp f u) x)
      simp only [(K.grpd _).comp_assoc, (K.grpd _).inv_comp, (K.grpd _).comp_id]
      rw [← (K.grpd _).comp_assoc (η.mapRes u (H.resObj f x)) ((K.grpd _).inv (η.mapRes u (H.resObj f x))),
          (K.grpd _).comp_inv, (K.grpd _).id_comp, ← η.mapRes_comp u f x]
    rw [extMapHom_char hS Erx Efx (η.mapRes f x) u (H.resObj (C.comp f u) x)
          ((K.grpd _).comp (K.resComp u f (η.mapObj x)) ((K.grpd _).inv (η.mapRes (C.comp f u) x))),
        extMapRes_char hS f Ex Erx u (H.resObj (C.comp f u) x)
          ((K.grpd _).comp (K.resComp u f (η.mapObj x)) ((K.grpd _).inv (η.mapRes (C.comp f u) x)))]
    dsimp only [extMapHomLoc, extMapResLoc]
    simp only [(S.grpd _).comp_assoc]
    rw [(S.grpd _).inv_comp, (S.grpd _).comp_id,
        ← (S.grpd _).comp_assoc (extLocal hS Erx u _ _), (S.grpd _).comp_inv, (S.grpd _).id_comp]
    rw [extLocal_indep_triv hS Efx u _ ((K.grpd _).inv (η.mapRes u (H.resObj f x)))
          (H.resComp u f x) htriv.symm]
    simp only [(S.grpd _).comp_assoc]
    rw [← (S.grpd _).comp_assoc (extLocal hS Efx u (H.resObj (C.comp f u) x) _),
        (S.grpd _).comp_inv, (S.grpd _).id_comp,
        ← (K.grpd _).comp_assoc ((K.grpd _).inv (K.resComp u f (η.mapObj x))),
        (K.grpd _).inv_comp, (K.grpd _).id_comp]

/-- Abstract 2-categorical stackification theorem: any locally fully faithful and locally
essentially surjective 1-morphism `η : H → K` into a stack `K` is a stackification. -/
private theorem abstract_stackification {C : Site} {H : PshGrpd.{u} C} {K : PshGrpd.{v} C}
    (η : PshGrpdHom H K) (hK : IsStack K)
    (hff : ∀ (U : C.Obj) (x y : (H.grpd U).Obj)
      (φ : (K.grpd U).Hom (η.mapObj x) (η.mapObj y)),
      ∃ ψ : (H.grpd U).Hom x y, η.mapHom ψ = φ ∧ ∀ ψ', η.mapHom ψ' = φ → ψ' = ψ)
    (hes : ∀ (N : C.Obj) (P : (K.grpd N).Obj),
      ∃ 𝒰 : CoverFamily C.toCatWithPB N, C.IsCover 𝒰 ∧
        ∀ i : 𝒰.Idx, ∃ x : (H.grpd (𝒰.dom i)).Obj,
          Nonempty ((K.grpd (𝒰.dom i)).Hom (η.mapObj x) (K.resObj (𝒰.mor i) P))) :
    IsStackification.{u, v, w} H K η :=
  ⟨hK, hff, hes, fun _ hS =>
    ⟨fun Φ => ⟨extPshGrpdHom η hff hes hS Φ, ⟨extPshGrpdIso η hff hes hS Φ⟩⟩,
     fun Ψ₁ Ψ₂ α => abstract_stackification_2iso hff hes hS Ψ₁ Ψ₂ α⟩⟩

/-- Conjunct 5 core: `bunPshGrpd hsub G F A` with `etaStackify hsub G F A` is a stackification of
`actionPshGrpd G F A`. -/
private theorem bunPshGrpd_isStackification {C : Site} (hsub : IsSubcanonical C)
    (G : GroupSheaf C) (F : Sheaf C) (A : PresheafAction G.toGroupPresheaf F.toPresheaf) :
    IsStackification.{0, 1, w} (actionPshGrpd G.toGroupPresheaf F.toPresheaf A)
      (bunPshGrpd hsub G F A) (etaStackify hsub G F A) :=
  abstract_stackification (etaStackify hsub G F A) (bunPshGrpd_isStack hsub G F A)
    (etaStackify_ff hsub G F A) (etaStackify_loc_es hsub G F A)

/-! ## 6. Point Case (`M = 1`) and Discrete vs. Internal Group Comparison -/

/-- Forgetful functor `Bun(N) → BG(N)` when `F = termSheaf C`. -/
private def bunToBgFunctor {C : Site} (hsub : IsSubcanonical C) (G : GroupSheaf C) (N : C.Obj) :
    GrpdFunctor ((bunPshGrpd hsub G (termSheaf C) (termAction G.toGroupPresheaf)).grpd N)
      ((bgPshGrpd hsub G).grpd N) where
  mapObj P := P.bundle
  mapHom φ := ULift.up φ.down.toBundleIso
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The forgetful functor `Bun(N) → BG(N)` for `F = termSheaf C` is an equivalence of groupoids. -/
private theorem bunToBgFunctor_isEquiv {C : Site} (hsub : IsSubcanonical C) (G : GroupSheaf C) (N : C.Obj) :
    IsGrpdEquiv (bunToBgFunctor hsub G N) := by
  constructor
  · intro P Q ψ
    refine ⟨ULift.up { toBundleIso := ψ.down, mapF_compat := fun _ => rfl }, rfl, ?_⟩
    intro φ hφ
    cases φ with
    | up φ =>
      congr 1
      apply equivBundleIso_ext
      intro V p
      exact congrArg (fun x => x.down.toHom.app p) hφ
  · intro P
    let Peq : EquivBundle G (termSheaf C) (termAction G.toGroupPresheaf) N :=
      { bundle := P
        mapF := { app := fun _ => PUnit.unit, natural := fun _ _ => rfl }
        mapF_equivar := fun _ _ => rfl }
    exact ⟨Peq, ⟨((bgPshGrpd hsub G).grpd N).id P⟩⟩

/-- Helper: a natural bijection `φ : y(G) ≃ G₀` preserving `mul` also preserves `one`. -/
private theorem discrete_toFun_one {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (U : C.Obj) :
    (φ U).toFun ((yonedaGroup G).one U) = G₀.one := by
  have h : G₀.mul ((φ U).toFun ((yonedaGroup G).one U)) ((φ U).toFun ((yonedaGroup G).one U)) =
      (φ U).toFun ((yonedaGroup G).one U) := by
    rw [← hmul, (yonedaGroup G).one_mul]
  have h2 := congrArg (G₀.mul (G₀.inv ((φ U).toFun ((yonedaGroup G).one U)))) h
  rw [← G₀.mul_assoc, G₀.inv_mul, G₀.one_mul] at h2
  exact h2

/-- Induced action of the constant group presheaf `G₀` on `y(M)` via `φ⁻¹`. -/
private def discreteAction {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
    (α : InternalAction G M)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (hres : ∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a) :
    PresheafAction (constGroupPresheaf C G₀) (yoneda C M) where
  act {U} g x := (yonedaAction α).act ((φ U).invFun g) x
  one_act {U} x := by
    have hone : (φ U).invFun G₀.one = (yonedaGroup G).one U := by
      rw [← discrete_toFun_one G G₀ φ hmul U]
      exact (φ U).left_inv ((yonedaGroup G).one U)
    change (yonedaAction α).act ((φ U).invFun G₀.one) x = x
    rw [hone]
    exact (yonedaAction α).one_act x
  mul_act {U} g₁ g₂ x := by
    have hm : (φ U).invFun (G₀.mul g₁ g₂) =
        (yonedaGroup G).mul ((φ U).invFun g₁) ((φ U).invFun g₂) := by
      have h1 : (φ U).toFun ((yonedaGroup G).mul ((φ U).invFun g₁) ((φ U).invFun g₂)) =
          G₀.mul g₁ g₂ := by
        have hmul' := hmul U ((φ U).invFun g₁) ((φ U).invFun g₂)
        have hr1 : (φ U).toFun ((φ U).invFun g₁) = g₁ := (φ U).right_inv g₁
        have hr2 : (φ U).toFun ((φ U).invFun g₂) = g₂ := (φ U).right_inv g₂
        rw [hmul', hr1, hr2]
      rw [← h1]
      exact (φ U).left_inv ((yonedaGroup G).mul ((φ U).invFun g₁) ((φ U).invFun g₂))
    change (yonedaAction α).act ((φ U).invFun (G₀.mul g₁ g₂)) x =
      (yonedaAction α).act ((φ U).invFun g₁) ((yonedaAction α).act ((φ U).invFun g₂) x)
    rw [hm]
    exact (yonedaAction α).mul_act ((φ U).invFun g₁) ((φ U).invFun g₂) x
  res_act {U V} f g x := by
    have hr : C.comp ((φ U).invFun g) f = (φ V).invFun g := by
      have h1 : (φ V).toFun (C.comp ((φ U).invFun g) f) = g := by
        rw [hres f ((φ U).invFun g)]
        exact (φ U).right_inv g
      calc C.comp ((φ U).invFun g) f
        _ = (φ V).invFun ((φ V).toFun (C.comp ((φ U).invFun g) f)) := ((φ V).left_inv _).symm
        _ = (φ V).invFun g := congrArg (φ V).invFun h1
    change (yoneda C M).res f ((yonedaAction α).act ((φ U).invFun g) x) =
      (yonedaAction α).act ((φ V).invFun g) ((yoneda C M).res f x)
    rw [(yonedaAction α).res_act f ((φ U).invFun g) x]
    change (yonedaAction α).act (C.comp ((φ U).invFun g) f) ((yoneda C M).res f x) = _
    rw [hr]

/-- Forward map on nerve `n`-simplices from the internal action groupoid to the discrete one. -/
private def discreteNerveToFun {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
    (α : InternalAction G M)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (hres : ∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a)
    (N : C.Obj) (n : Nat)
    (σ : NerveSimplex (actionGroupoid (yonedaGroup G) (yoneda C M) (yonedaAction α) N) n) :
    NerveSimplex (actionGroupoid (constGroupPresheaf C G₀) (yoneda C M)
      (discreteAction G G₀ M α φ hmul hres) N) n where
  verts := σ.verts
  edges i := ⟨(φ N).toFun (σ.edges i).1, by
    change (yonedaAction α).act ((φ N).invFun ((φ N).toFun (σ.edges i).1))
      (σ.verts ⟨i.val, by omega⟩) = σ.verts ⟨i.val + 1, by omega⟩
    have hli : (φ N).invFun ((φ N).toFun (σ.edges i).1) = (σ.edges i).1 :=
      (φ N).left_inv (σ.edges i).1
    rw [hli]
    exact (σ.edges i).2⟩

/-- Inverse map on nerve `n`-simplices from the discrete action groupoid to the internal one. -/
private def discreteNerveInvFun {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
    (α : InternalAction G M)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (hres : ∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a)
    (N : C.Obj) (n : Nat)
    (τ : NerveSimplex (actionGroupoid (constGroupPresheaf C G₀) (yoneda C M)
      (discreteAction G G₀ M α φ hmul hres) N) n) :
    NerveSimplex (actionGroupoid (yonedaGroup G) (yoneda C M) (yonedaAction α) N) n where
  verts := τ.verts
  edges i := ⟨(φ N).invFun (τ.edges i).1, (τ.edges i).2⟩

private theorem discreteNerve_left_inv {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
    (α : InternalAction G M)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (hres : ∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a)
    (N : C.Obj) (n : Nat)
    (σ : NerveSimplex (actionGroupoid (yonedaGroup G) (yoneda C M) (yonedaAction α) N) n) :
    discreteNerveInvFun G G₀ M α φ hmul hres N n
      (discreteNerveToFun G G₀ M α φ hmul hres N n σ) = σ := by
  cases σ with
  | mk verts edges =>
    dsimp only [discreteNerveInvFun, discreteNerveToFun]
    congr
    funext i
    apply Subtype.ext
    exact (φ N).left_inv (edges i).1

private theorem discreteNerve_right_inv {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
    (α : InternalAction G M)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (hres : ∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a)
    (N : C.Obj) (n : Nat)
    (τ : NerveSimplex (actionGroupoid (constGroupPresheaf C G₀) (yoneda C M)
      (discreteAction G G₀ M α φ hmul hres) N) n) :
    discreteNerveToFun G G₀ M α φ hmul hres N n
      (discreteNerveInvFun G G₀ M α φ hmul hres N n τ) = τ := by
  cases τ with
  | mk verts edges =>
    dsimp only [discreteNerveInvFun, discreteNerveToFun]
    congr
    funext i
    apply Subtype.ext
    exact (φ N).right_inv (edges i).1

private theorem actionHom_mpr_val {C : Site} {G : GroupPresheaf C} {F : Presheaf C}
    {A : PresheafAction G F} {N : C.Obj}
    {x₁ y₁ x₂ y₂ : (actionGroupoid G F A N).Obj}
    (h : (actionGroupoid G F A N).Hom x₁ y₁ = (actionGroupoid G F A N).Hom x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e : (actionGroupoid G F A N).Hom x₂ y₂) :
    (h.mpr e).1 = e.1 := by
  subst hx; subst hy; rfl

private theorem actionHom_subst_val {C : Site} {G : GroupPresheaf C} {F : Presheaf C}
    {A : PresheafAction G F} {N : C.Obj} {n : Nat} {a b : Fin (n + 1)} (h : a = b)
    {x : (actionGroupoid G F A N).Obj} {y : Fin (n + 1) → (actionGroupoid G F A N).Obj}
    (e : (actionGroupoid G F A N).Hom x (y a)) :
    (h ▸ e : (actionGroupoid G F A N).Hom x (y b)).1 = e.1 := by
  cases h; rfl

private theorem discreteNerve_map_face {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
    (α : InternalAction G M)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (hres : ∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a)
    (N : C.Obj) {n : Nat} (k : Fin (n + 2))
    (σ : NerveSimplex (actionGroupoid (yonedaGroup G) (yoneda C M) (yonedaAction α) N) (n + 1)) :
    discreteNerveToFun G G₀ M α φ hmul hres N n (nerveFace k σ) =
    nerveFace k (discreteNerveToFun G G₀ M α φ hmul hres N (n + 1) σ) := by
  cases h1 : discreteNerveToFun G G₀ M α φ hmul hres N n (nerveFace k σ) with
  | mk v₁ e₁ =>
    cases h2 : nerveFace k (discreteNerveToFun G G₀ M α φ hmul hres N (n + 1) σ) with
    | mk v₂ e₂ =>
      have hveq : v₁ = v₂ :=
        (congrArg NerveSimplex.verts h1).symm.trans (congrArg NerveSimplex.verts h2)
      subst hveq
      congr
      funext j
      apply Subtype.ext
      have he1 : (e₁ j).1 = ((discreteNerveToFun G G₀ M α φ hmul hres N n (nerveFace k σ)).edges j).1 := by
        rw [h1]
      have he2 : (e₂ j).1 = ((nerveFace k (discreteNerveToFun G G₀ M α φ hmul hres N (n + 1) σ)).edges j).1 := by
        rw [h2]
      rw [he1, he2]
      dsimp only [discreteNerveToFun, nerveFace]
      by_cases hlt1 : j.val < k.val
      · by_cases hlt2 : j.val + 1 < k.val
        · simp only [hlt1, hlt2, ↓reduceDIte]
          refine (congrArg (φ N).toFun (actionHom_mpr_val _ ?_ ?_ _)).trans ?_
          · simp only [hlt1, ↓reduceIte]
          · simp only [hlt2, ↓reduceIte]
          · symm
            exact actionHom_mpr_val (G := constGroupPresheaf C G₀) (F := yoneda C M)
              (A := discreteAction G G₀ M α φ hmul hres) _
              (by simp only [hlt1, ↓reduceIte]; rfl) (by simp only [hlt2, ↓reduceIte]; rfl) _
        · simp only [hlt1, hlt2, ↓reduceDIte]
          refine (congrArg (φ N).toFun (actionHom_mpr_val _ ?_ ?_ _)).trans
            ((hmul N (σ.edges ⟨j.val + 1, by omega⟩).1 (σ.edges ⟨j.val, by omega⟩).1).trans ?_)
          · simp only [hlt1, ↓reduceIte]
          · simp only [hlt2, ↓reduceIte]
          · symm
            exact actionHom_mpr_val (G := constGroupPresheaf C G₀) (F := yoneda C M)
              (A := discreteAction G G₀ M α φ hmul hres) _
              (by simp only [hlt1, ↓reduceIte]; rfl) (by simp only [hlt2, ↓reduceIte]; rfl) _
      · have hlt2 : ¬(j.val + 1 < k.val) := by omega
        simp only [hlt1, ↓reduceDIte]
        refine (congrArg (φ N).toFun (actionHom_mpr_val _ ?_ ?_ _)).trans ?_
        · simp only [hlt1, ↓reduceIte]
        · simp only [hlt2, ↓reduceIte]
        · symm
          exact actionHom_mpr_val (G := constGroupPresheaf C G₀) (F := yoneda C M)
            (A := discreteAction G G₀ M α φ hmul hres) _
            (by simp only [hlt1, ↓reduceIte]; rfl) (by simp only [hlt2, ↓reduceIte]; rfl) _

private theorem discreteNerve_map_degen {C : Site} (G : InternalGroup C) (G₀ : AbstractGroup) (M : C.Obj)
    (α : InternalAction G M)
    (φ : ∀ U, Bijection (C.Hom U G.obj) G₀.Carrier)
    (hmul : ∀ U a b, (φ U).toFun ((yonedaGroup G).mul a b) = G₀.mul ((φ U).toFun a) ((φ U).toFun b))
    (hres : ∀ {U V} (f : C.Hom V U) (a : C.Hom U G.obj), (φ V).toFun (C.comp a f) = (φ U).toFun a)
    (N : C.Obj) {n : Nat} (k : Fin (n + 1))
    (σ : NerveSimplex (actionGroupoid (yonedaGroup G) (yoneda C M) (yonedaAction α) N) n) :
    discreteNerveToFun G G₀ M α φ hmul hres N (n + 1) (nerveDegen k σ) =
    nerveDegen k (discreteNerveToFun G G₀ M α φ hmul hres N n σ) := by
  cases h1 : discreteNerveToFun G G₀ M α φ hmul hres N (n + 1) (nerveDegen k σ) with
  | mk v₁ e₁ =>
    cases h2 : nerveDegen k (discreteNerveToFun G G₀ M α φ hmul hres N n σ) with
    | mk v₂ e₂ =>
      have hveq : v₁ = v₂ :=
        (congrArg NerveSimplex.verts h1).symm.trans (congrArg NerveSimplex.verts h2)
      subst hveq
      congr
      funext j
      apply Subtype.ext
      have he1 : (e₁ j).1 = ((discreteNerveToFun G G₀ M α φ hmul hres N (n + 1) (nerveDegen k σ)).edges j).1 := by
        rw [h1]
      have he2 : (e₂ j).1 = ((nerveDegen k (discreteNerveToFun G G₀ M α φ hmul hres N n σ)).edges j).1 := by
        rw [h2]
      rw [he1, he2]
      dsimp only [discreteNerveToFun, nerveDegen]
      by_cases hle1 : j.val + 1 ≤ k.val
      · have hle0 : j.val ≤ k.val := by omega
        simp only [hle0, hle1, ↓reduceDIte]
        refine (congrArg (φ N).toFun (actionHom_mpr_val _ ?_ ?_ _)).trans ?_
        · simp only [hle0, ↓reduceDIte]
        · simp only [hle1, ↓reduceDIte]
        · symm
          exact actionHom_mpr_val (G := constGroupPresheaf C G₀) (F := yoneda C M)
            (A := discreteAction G G₀ M α φ hmul hres) _
            (by simp only [hle0, ↓reduceDIte]; rfl) (by simp only [hle1, ↓reduceDIte]; rfl) _
      · by_cases heq : j.val = k.val
        · have hle0 : j.val ≤ k.val := by omega
          simp only [hle0, hle1, ↓reduceDIte]
          refine (congrArg (φ N).toFun (actionHom_mpr_val _ ?_ ?_ _)).trans
            ((discrete_toFun_one G G₀ φ hmul N).trans ?_)
          · simp only [hle0, ↓reduceDIte]
          · simp only [hle1, ↓reduceDIte]
          · symm
            exact actionHom_mpr_val (G := constGroupPresheaf C G₀) (F := yoneda C M)
              (A := discreteAction G G₀ M α φ hmul hres) _
              (by simp only [hle0, ↓reduceDIte]; rfl)
              (by simp only [hle1, ↓reduceDIte]; rfl) _
        · have hle0 : ¬(j.val ≤ k.val) := by omega
          simp only [hle0, ↓reduceDIte]
          refine (congrArg (φ N).toFun
            ((actionHom_mpr_val _ ?_ ?_ _).trans
              (actionHom_subst_val (y := σ.verts) _ _))).trans ?_
          · simp only [hle0, ↓reduceDIte]
          · simp only [hle1, ↓reduceDIte]
          · symm
            exact (actionHom_mpr_val (G := constGroupPresheaf C G₀) (F := yoneda C M)
              (A := discreteAction G G₀ M α φ hmul hres) _
              (by simp only [hle0, ↓reduceDIte]; rfl) (by simp only [hle1, ↓reduceDIte]; rfl) _).trans
              (actionHom_subst_val (G := constGroupPresheaf C G₀) (F := yoneda C M)
                (A := discreteAction G G₀ M α φ hmul hres) (y := σ.verts) _ _)

end OMA.P_mo_221326

open OMA.S_mo_221326 OMA.P_mo_221326 in
theorem OMA.solution : type_of% @OMA.S_mo_221326.main :=
  ⟨fun Γ => ⟨nerveSSet Γ, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, nerve_isKan Γ⟩,
   fun C G F A N n => ⟨actionNerveBijection G F A N n⟩,
   fun C G M α N n =>
     ⟨bijComp (actionNerveBijection (yonedaGroup G) (yoneda C M) (yonedaAction α) N n)
       (iterProdBijection C M G.obj N n)⟩,
   ⟨s1Site, s1Site_subcanonical, z2AbstractGroup, z2Sheaf,
     constAction_not_stack, sheafAction_not_stack⟩,
   fun C hsub G F A =>
     ⟨bunPshGrpd hsub G F A, etaStackify hsub G F A,
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩,
      bunPshGrpd_isStackification hsub G F A⟩,
   fun C hsub G =>
     ⟨bunPshGrpd hsub G (termSheaf C) (termAction G.toGroupPresheaf),
      bgPshGrpd hsub G,
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩,
      ⟨fun _ => rfl, fun _ _ _ => rfl⟩,
      bgPshGrpd_isStack hsub G,
      fun N => ⟨bunToBgFunctor hsub G N, bunToBgFunctor_isEquiv hsub G N⟩⟩,
   fun C G G₀ M α φ hmul hres =>
     ⟨discreteAction G G₀ M α φ hmul hres,
      fun U g x => by
        change (yonedaAction α).act ((φ U).invFun ((φ U).toFun g)) x = _
        have hli : (φ U).invFun ((φ U).toFun g) = g := (φ U).left_inv g
        rw [hli],
      fun N =>
        ⟨nerveSSet (actionGroupoid (yonedaGroup G) (yoneda C M) (yonedaAction α) N),
         nerveSSet (actionGroupoid (constGroupPresheaf C G₀) (yoneda C M)
           (discreteAction G G₀ M α φ hmul hres) N),
         fun _ => rfl, fun _ => rfl,
         ⟨{ toFun := discreteNerveToFun G G₀ M α φ hmul hres N
            invFun := discreteNerveInvFun G G₀ M α φ hmul hres N
            left_inv := discreteNerve_left_inv G G₀ M α φ hmul hres N
            right_inv := discreteNerve_right_inv G G₀ M α φ hmul hres N
            map_face := discreteNerve_map_face G G₀ M α φ hmul hres N
            map_degen := discreteNerve_map_degen G G₀ M α φ hmul hres N }⟩⟩⟩⟩
