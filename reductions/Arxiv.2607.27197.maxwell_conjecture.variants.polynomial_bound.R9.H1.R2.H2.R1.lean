import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2

/-! Follow the regular equilibria as the layer spacing increases from zero.
The zero-spacing potential is the axial derivative of the seed potential. -/
namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2_H2_R1
open Arxiv.«2607.27197»
open scoped unitInterval
noncomputable section

/-- Bound finite samples of regular zeros of the limiting axial multipole. -/
def H1 : Prop :=
  ∃ A d : ℕ, ∀ n : ℕ, 0 < n →
    let E := EuclideanSpace ℝ (Fin 3)
    let s := max n 6
    ∀ (q : Fin s → ℝ) (b : Fin s → E), (∑ i, q i) ≠ 0 →
    let M (x : E) := iteratedDeriv n (fun t : ℝ => potential q b (x + EuclideanSpace.single 0 t)) 0
    let Z : Set E := {x | (∀ i, x ≠ b i) ∧ fderiv ℝ M x = 0 ∧ HasNondegenerateHessianAt M x}
    ∀ T : Finset E, (∀ x ∈ T, x ∈ Z) → T.card ≤ A*s^d

/-- Count only final roots without a locally unique regular continuation from zero spacing. -/
def H2 : Prop :=
  ∃ B d : ℕ, ∀ n : ℕ, 0 < n →
    let E := EuclideanSpace ℝ (Fin 3)
    let s := max n 6
    ∀ (q : Fin s → ℝ) (b : Fin s → E), (∑ i, q i) ≠ 0 →
    let idx : Fin ((n+1)*s) → Fin (n+1) × Fin s := finProdFinEquiv.symm
    let w (i : Fin ((n+1)*s)) := (-1 : ℝ)^(idx i).1.val * (n.choose (idx i).1.val : ℝ) * q (idx i).2
    let a (h : ℝ) (i : Fin ((n+1)*s)) := b (idx i).2 + EuclideanSpace.single 0 (((idx i).1.val : ℝ)*h)
    let M (x : E) := iteratedDeriv n (fun t : ℝ => potential q b (x + EuclideanSpace.single 0 t)) 0
    let Z : Set E := {x | (∀ i, x ≠ b i) ∧ fderiv ℝ M x = 0 ∧ HasNondegenerateHessianAt M x}
    let F : Set (ℝ × E) := {z | (z.1 = 0 ∧ z.2 ∈ Z) ∨
      (0 < z.1 ∧ z.2 ∈ nondegenerateEquilibria w (a z.1))}
    let W : Set (ℝ × E) := {z | z ∈ F ∧ ∃ U : Set (ℝ × E), IsOpen U ∧ z ∈ U ∧ Set.InjOn Prod.fst (U ∩ F)}
    ∀ h : ℝ, 0 < h → Function.Injective (a h) → (∀ i, w i ≠ 0) →
    (∀ x ∈ equilibria w (a h), HasNondegenerateHessianAt (potential w (a h)) x) →
    ∀ T : Finset E, (∀ x ∈ T, x ∈ nondegenerateEquilibria w (a h)) →
    (∀ x ∈ T, ¬ ∃ γ : unitInterval → W, Continuous γ ∧
      (∀ t, (γ t).val.1 = (t : ℝ)*h) ∧ (γ 1).val.2 = x) → T.card ≤ B*s^d

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2.H2 := by
  classical
  rintro ⟨A,d,hA⟩ ⟨B,e,hB⟩
  refine ⟨A+B,max d e,?_⟩
  intro n hn
  dsimp only
  intro p a ha hp stack hm T hT
  obtain ⟨h,q,b,hh,hq,hs⟩ := stack
  let E := EuclideanSpace ℝ (Fin 3)
  let s := max n 6
  let idx : Fin ((n+1)*s) → Fin (n+1) × Fin s := finProdFinEquiv.symm
  let w (i : Fin ((n+1)*s)) := (-1 : ℝ)^(idx i).1.val * (n.choose (idx i).1.val : ℝ) * q (idx i).2
  let site (h : ℝ) (i : Fin ((n+1)*s)) := b (idx i).2 + EuclideanSpace.single 0 (((idx i).1.val : ℝ)*h)
  let M (x : E) := iteratedDeriv n (fun t : ℝ => potential q b (x + EuclideanSpace.single 0 t)) 0
  let Z : Set E := {x | (∀ i, x ≠ b i) ∧ fderiv ℝ M x = 0 ∧ HasNondegenerateHessianAt M x}
  let F : Set (ℝ × E) := {z | (z.1 = 0 ∧ z.2 ∈ Z) ∨
    (0 < z.1 ∧ z.2 ∈ nondegenerateEquilibria w (site z.1))}
  let W : Set (ℝ × E) := {z | z ∈ F ∧ ∃ U : Set (ℝ × E), IsOpen U ∧ z ∈ U ∧ Set.InjOn Prod.fst (U ∩ F)}
  let reaches (x y : E) := ∃ γ : unitInterval → W, Continuous γ ∧
    (∀ t, (γ t).val.1 = (t : ℝ)*h) ∧ (γ 0).val.2 = y ∧ (γ 1).val.2 = x
  have pw : p = w := by
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    simpa only [w,idx,s,Equiv.symm_apply_apply] using (hs j k).1
  have aw : a = site h := by
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    simpa only [site,idx,s,Equiv.symm_apply_apply] using (hs j k).2
  subst p
  subst a
  have hloc : IsLocallyInjective (fun z : W => z.val.1) := by
    intro z
    obtain ⟨O,hO,hz,hi⟩ := z.property.2
    refine ⟨Subtype.val ⁻¹' O,hO.preimage continuous_subtype_val,hz,?_⟩
    intro x hx y hy he
    exact Subtype.ext (hi ⟨hx,x.property.1⟩ ⟨hy,y.property.1⟩ he)
  let P (x : E) := ∃ y, reaches x y
  let chooseEnd (x : E) : E := if hx : P x then Classical.choose hx else 0
  have hchoose {x : E} (hx : P x) : reaches x (chooseEnd x) := by
    simpa [chooseEnd,hx] using Classical.choose_spec hx
  let U := T.filter P
  let V := T.filter (fun x => ¬ P x)
  have hinj : Set.InjOn chooseEnd (U : Set E) := by
    intro x hx x' hx' he
    obtain ⟨g,hg,ht,hstart,hend⟩ := hchoose (Finset.mem_filter.mp hx).2
    obtain ⟨g',hg',ht',hstart',hend'⟩ := hchoose (Finset.mem_filter.mp hx').2
    let proj := fun z : W => z.val.1
    have hpaths : g = g' := (T2Space.isSeparatedMap proj).eq_of_comp_eq hloc
      hg hg' (funext fun t => (ht t).trans (ht' t).symm) 0
      (Subtype.ext (Prod.ext ((ht 0).trans (ht' 0).symm) (hstart.trans (he.trans hstart'.symm))))
    exact hend.symm.trans ((congrArg (fun f : unitInterval → W => (f 1).val.2) hpaths).trans hend')
  have hU : U.card ≤ A*(max n 6)^d := by
    rw [← Finset.card_image_of_injOn hinj]
    apply hA n hn q b hq
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨g,_,ht,hstart,_⟩ := hchoose (Finset.mem_filter.mp hx).2
    have h0 : (g 0).val.1 = 0 := by simpa using ht 0
    have hmem := (g 0).property.1
    change (_ ∧ _ ) ∨ (0 < (g 0).val.1 ∧ _) at hmem
    have hz := hmem.resolve_right (fun z => (not_lt_of_ge h0.le) z.1)
    exact hstart ▸ hz.2
  have hV := hB n hn q b hq h hh ha hp hm V (fun x hx => hT x (Finset.mem_filter.mp hx).1)
    (fun _ hx ⟨g,hg,ht,he⟩ => (Finset.mem_filter.mp hx).2
      ⟨(g 0).val.2,g,hg,ht,rfl,he⟩)
  have hcard : U.card + V.card = T.card := Finset.card_filter_add_card_filter_not _
  have hpos : 1 ≤ max n 6 := by omega
  calc
    T.card = U.card + V.card := hcard.symm
    _ ≤ A*(max n 6)^(max d e) + B*(max n 6)^(max d e) := Nat.add_le_add
      (hU.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (le_max_left d e))))
      (hV.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (le_max_right d e))))
    _ = _ := by rw [Nat.add_mul]

end
end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R9_H1_R2_H2_R1
