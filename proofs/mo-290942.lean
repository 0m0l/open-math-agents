import OMAStatements.S_mo_290942
import Mathlib

namespace OMA.W261SS

open CategoryTheory MonoidalCategory Simplicial SSet

abbrev P (m : ℕ) : SSet.{u} := Δ[m] ⊗ Δ[1]

lemma delta_app {n k : ℕ} (j : Fin (n + 2)) (x : (Δ[n] : SSet.{u}) _⦋k⦌) (t : Fin (k + 1)) :
    (stdSimplex.{u}.δ j).app _ x t = j.succAbove (x t) := rfl

lemma map_app {n k l : ℕ} (f : ⦋l⦌ ⟶ ⦋k⦌) (y : (Δ[n] : SSet.{u}) _⦋k⦌) (t : Fin (l + 1)) :
    (Δ[n] : SSet.{u}).map f.op y t = y (f.toOrderHom t) := rfl

/-- vertex value function -/
noncomputable def F {m n : ℕ} (h : P.{u} m ⟶ Δ[n]) (p : Fin (m + 1) × Fin 2) : Fin (n + 1) :=
  h.app _ (prodStdSimplex.objEquiv.symm (OrderHom.const (Fin 1) p)) 0

lemma app_eq {m n k : ℕ} (h : P.{u} m ⟶ Δ[n]) (z : (P.{u} m) _⦋k⦌) (t : Fin (k + 1)) :
    h.app _ z t = F h (prodStdSimplex.objEquiv z t) := by
  have e : prodStdSimplex.objEquiv.symm (OrderHom.const (Fin 1) (prodStdSimplex.objEquiv z t)) =
      (P.{u} m).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ t).op z := by
    apply prodStdSimplex.objEquiv.injective
    ext s <;> rfl
  unfold F
  rw [e]
  rw [NatTrans.naturality_apply]
  rfl


lemma sa_val {n : ℕ} (p : Fin (n + 2)) (a : Fin (n + 1)) :
    (p.succAbove a).val = if a.val < p.val then a.val else a.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

lemma F_zero {m : ℕ} (h : P.{u} m ⟶ Δ[m + 1]) (c : Fin (m + 2))
    (hh : ι₀ ≫ h = stdSimplex.δ c) (a : Fin (m + 1)) : F h (a, 0) = c.succAbove a := by
  have e := app_eq h (ι₀.app _ (stdSimplex.obj₀Equiv.symm a : (Δ[m] : SSet.{u}) _⦋0⦌)) 0
  have e2 : prodStdSimplex.objEquiv (ι₀.app _ (stdSimplex.obj₀Equiv.symm a : (Δ[m] : SSet.{u}) _⦋0⦌)) 0
      = (a, 0) := rfl
  rw [e2, ← NatTrans.comp_app_apply, hh] at e
  rw [← e]
  rfl

lemma F_one {m : ℕ} (h : P.{u} m ⟶ Δ[m + 1]) (c : Fin (m + 2))
    (hh : ι₁ ≫ h = stdSimplex.δ c) (a : Fin (m + 1)) : F h (a, 1) = c.succAbove a := by
  have e := app_eq h (ι₁.app _ (stdSimplex.obj₀Equiv.symm a : (Δ[m] : SSet.{u}) _⦋0⦌)) 0
  have e2 : prodStdSimplex.objEquiv (ι₁.app _ (stdSimplex.obj₀Equiv.symm a : (Δ[m] : SSet.{u}) _⦋0⦌)) 0
      = (a, 1) := rfl
  rw [e2, ← NatTrans.comp_app_apply, hh] at e
  rw [← e]
  rfl


lemma F_eq {m : ℕ} (h : P.{u} m ⟶ Δ[m + 1]) (c0 c1 : Fin (m + 2))
    (h0 : ι₀ ≫ h = stdSimplex.δ c0) (h1 : ι₁ ≫ h = stdSimplex.δ c1) (p : Fin (m + 1) × Fin 2) :
    F h p = if p.2 = 0 then c0.succAbove p.1 else c1.succAbove p.1 := by
  obtain ⟨a, b⟩ := p
  fin_cases b
  · simp [F_zero h c0 h0 a]
  · simp [F_one h c1 h1 a]

def G {m : ℕ} (i j : Fin (m + 2)) (p : Fin (m + 1) × Fin 2) : Fin (m + 2) :=
  if p.2 = 0 then j.succAbove p.1 else i.succAbove p.1

lemma G_mono {m : ℕ} (i j : Fin (m + 2)) (hij : i < j) : Monotone (G i j) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩
  simp only at ha hb
  rw [Fin.le_def] at ha hb ⊢
  rw [Fin.lt_def] at hij
  have hb' := b'.isLt
  unfold G
  simp only [Fin.ext_iff, Fin.val_zero]
  split_ifs with e1 e2 e2 <;> simp only [sa_val] <;> split_ifs <;> omega

noncomputable def H {m : ℕ} (i j : Fin (m + 2)) (hij : i < j) : P.{u} m ⟶ Δ[m + 1] where
  app d := ↾fun x => stdSimplex.objMk (n := ⦋m + 1⦌) (m := d)
    ⟨fun t => G i j (prodStdSimplex.objEquiv (n := d.unop.len) x t),
      (G_mono i j hij).comp (prodStdSimplex.objEquiv (n := d.unop.len) x).monotone⟩
  naturality _ _ _ := rfl

lemma F_H {m : ℕ} (i j : Fin (m + 2)) (hij : i < j) (p : Fin (m + 1) × Fin 2) :
    F (H.{u} i j hij) p = G i j p := rfl

lemma hom_ext' {m : ℕ} (h1 h2 : P.{u} m ⟶ Δ[m + 1]) (e : ∀ p, F h1 p = F h2 p) : h1 = h2 := by
  ext ⟨⟨k⟩⟩ z : 4
  apply SSet.stdSimplex.ext
  intro t
  exact (app_eq h1 z t).trans ((e _).trans (app_eq h2 z t).symm)


lemma H0 {m : ℕ} (i j : Fin (m + 2)) (hij : i < j) :
    ι₀ ≫ H.{u} i j hij = stdSimplex.δ j := by
  ext ⟨⟨k⟩⟩ x : 4
  apply SSet.stdSimplex.ext
  intro t
  rfl

lemma H1 {m : ℕ} (i j : Fin (m + 2)) (hij : i < j) :
    ι₁ ≫ H.{u} i j hij = stdSimplex.δ i := by
  ext ⟨⟨k⟩⟩ x : 4
  apply SSet.stdSimplex.ext
  intro t
  rfl

end OMA.W261SS

open CategoryTheory MonoidalCategory Simplicial OMA.W261SS in
theorem OMA.solution : type_of% @OMA.S_mo_290942.main := by
  intro m i j hij
  refine ⟨?_, ⟨H i j hij, ⟨H0 i j hij, H1 i j hij⟩, ?_⟩, ?_⟩
  · rintro ⟨h, h0, h1⟩
    have hi : i.val < m + 1 := by have := j.isLt; rw [Fin.lt_def] at hij; omega
    let a : Fin (m + 1) := ⟨i.val, hi⟩
    let f : Fin 2 →o Fin (m + 1) × Fin 2 := ⟨fun t => (a, t), fun t t' htt => ⟨le_refl _, htt⟩⟩
    have hm := SSet.stdSimplex.monotone_apply (h.app _ (SSet.prodStdSimplex.objEquiv.symm f))
      (show (0 : Fin 2) ≤ 1 by decide)
    simp only at hm
    rw [app_eq, app_eq, Equiv.apply_symm_apply] at hm
    have e0 : F h (f 0) = i.succAbove a := F_zero h i h0 a
    have e1 : F h (f 1) = j.succAbove a := F_one h j h1 a
    rw [e0, e1, Fin.le_def, sa_val, sa_val] at hm
    rw [Fin.lt_def] at hij
    simp only [a] at hm
    split_ifs at hm <;> omega
  · rintro h ⟨h0, h1⟩
    apply hom_ext'
    intro p
    rw [F_eq h j i h0 h1, F_H]
    rfl
  · intro h h0 h1 k y
    let s : Fin (m + 2) → Fin (m + 1) × Fin 2 := fun v =>
      if hv : v.val < j.val then (⟨v.val, by have := j.isLt; omega⟩, 0)
      else (⟨v.val - 1, by have := v.isLt; omega⟩, 1)
    have hs : Monotone s := by
      intro v v' hv
      rw [Fin.le_def] at hv
      simp only [s]
      split_ifs with e1 e2 e2
      · exact ⟨by rw [Fin.le_def]; simp; omega, le_refl _⟩
      · exact ⟨by rw [Fin.le_def]; simp; omega, show (0 : Fin 2) ≤ 1 by decide⟩
      · omega
      · exact ⟨by rw [Fin.le_def]; simp; omega, le_refl _⟩
    have hFs : ∀ v, F h (s v) = v := by
      intro v
      rw [F_eq h j i h0 h1]
      rw [Fin.lt_def] at hij
      simp only [s]
      split_ifs with e1 e2 e2
      · apply Fin.ext; rw [sa_val]; simp; omega
      · simp at e2
      · simp at e2
      · apply Fin.ext; rw [sa_val]; simp; split_ifs <;> omega
    let g : Fin (k + 1) →o Fin (m + 1) × Fin 2 :=
      ⟨fun t => s (y t), hs.comp (SSet.stdSimplex.monotone_apply y)⟩
    refine ⟨SSet.prodStdSimplex.objEquiv.symm g, ?_⟩
    apply SSet.stdSimplex.ext
    intro t
    rw [app_eq, Equiv.apply_symm_apply]
    exact hFs (y t)
