import OMAStatements.S_mo_497839
import Mathlib

open CategoryTheory Simplicial Opposite

namespace OMA_Helpers

open OMA.S_mo_497839

noncomputable abbrev Bd : SSet.{0} := (SSet.boundary 3).toSSet

noncomputable def Rsq : SimplexCategoryᵒᵖ ⥤ CommAlgCat.{0} ℚ where
  obj n := CommAlgCat.of ℚ (TrivSqZeroExt ℚ (Bd.obj n →₀ ℚ))
  map φ := CommAlgCat.ofHom (TrivSqZeroExt.map (Finsupp.lmapDomain ℚ ℚ (Bd.map φ)))
  map_id n := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro x
    simp
    congr 1
    exact Finsupp.mapDomain_id (M := ℚ) (v := x)
  map_comp f g := by
    apply CommAlgCat.hom_ext
    apply TrivSqZeroExt.algHom_ext
    intro x
    simp
    rw [← Finsupp.mapDomain_comp]
    rfl

noncomputable def pt : Bd ⟶ underlyingSpace Rsq where
  app n := ↾fun x => (TrivSqZeroExt.inr (Finsupp.single x 1) : TrivSqZeroExt ℚ (Bd.obj n →₀ ℚ))
  naturality n n' φ := by
    ext x
    simp [underlyingSpace, Rsq]
    rfl

theorem pt_snd (n : SimplexCategoryᵒᵖ) (x : Bd.obj n) :
    TrivSqZeroExt.snd (show TrivSqZeroExt ℚ (Bd.obj n →₀ ℚ) from pt.app n x) =
      Finsupp.single x 1 := rfl

theorem map_snd (g : Δ[3] ⟶ underlyingSpace Rsq) (n : SimplexCategoryᵒᵖ) (φ : op ⦋3⦌ ⟶ n)
    (y : Δ[3].obj (op ⦋3⦌)) :
    TrivSqZeroExt.snd (show TrivSqZeroExt ℚ (Bd.obj n →₀ ℚ) from g.app n (Δ[3].map φ y)) =
      Finsupp.mapDomain (Bd.map φ)
        (TrivSqZeroExt.snd (show TrivSqZeroExt ℚ (Bd.obj (op ⦋3⦌) →₀ ℚ) from g.app _ y)) := by
  rw [NatTrans.naturality_apply]
  exact TrivSqZeroExt.snd_map _ _

def Wf (a b c : Fin 4) : ℤ :=
  if a = 1 ∧ b = 2 ∧ c = 3 then 1 else if a = 0 ∧ b = 2 ∧ c = 3 then -1 else
  if a = 0 ∧ b = 1 ∧ c = 3 then 1 else if a = 0 ∧ b = 1 ∧ c = 2 then -1 else 0

theorem core : ∀ a b c d : Fin 4, a ≤ b → b ≤ c → c ≤ d →
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ Wf b c d - Wf a c d + Wf a b d - Wf a b c = 0 := by
  decide

noncomputable def W (y : Bd.obj (op ⦋2⦌)) : ℚ := (Wf (y.1 0) (y.1 1) (y.1 2) : ℚ)

noncomputable def yf (i : Fin 4) : Bd.obj (op ⦋2⦌) :=
  ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i), by
    rw [SSet.boundary_obj_eq_univ 2 3]; trivial⟩

noncomputable def top3 : Δ[3].obj (op ⦋3⦌) := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋3⦌)

theorem hkey (x : Bd.obj (op ⦋3⦌)) :
    W (Bd.map (SimplexCategory.δ 0).op x) - W (Bd.map (SimplexCategory.δ 1).op x)
      + W (Bd.map (SimplexCategory.δ 2).op x) - W (Bd.map (SimplexCategory.δ 3).op x) = 0 := by
  have hm := SSet.stdSimplex.monotone_apply x.1
  rcases core (x.1 0) (x.1 1) (x.1 2) (x.1 3) (hm (by decide)) (hm (by decide))
    (hm (by decide)) with h | h
  · exfalso
    apply x.2
    intro k
    obtain ⟨h0, h1, h2, h3⟩ := h
    fin_cases k
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩, ⟨3, h3⟩]
  · have e0 : W (Bd.map (SimplexCategory.δ 0).op x) = Wf (x.1 1) (x.1 2) (x.1 3) := rfl
    have e1 : W (Bd.map (SimplexCategory.δ 1).op x) = Wf (x.1 0) (x.1 2) (x.1 3) := rfl
    have e2 : W (Bd.map (SimplexCategory.δ 2).op x) = Wf (x.1 0) (x.1 1) (x.1 3) := rfl
    have e3 : W (Bd.map (SimplexCategory.δ 3).op x) = Wf (x.1 0) (x.1 1) (x.1 2) := rfl
    rw [e0, e1, e2, e3]
    exact_mod_cast h

theorem not_ext : ¬ SphereExtendsFrom 2 (underlyingSpace Rsq) := by
  intro h
  obtain ⟨g, hg⟩ := h pt
  set s := TrivSqZeroExt.snd (show TrivSqZeroExt ℚ (Bd.obj (op ⦋3⦌) →₀ ℚ) from
    g.app _ top3) with hs
  have hface : ∀ i : Fin 4,
      Finsupp.mapDomain (Bd.map (SimplexCategory.δ i).op) s = Finsupp.single (yf i) 1 := by
    intro i
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋2⦌)) (yf i)
    have h2 := congrArg (fun z => TrivSqZeroExt.snd
      (show TrivSqZeroExt ℚ (Bd.obj (op ⦋2⦌) →₀ ℚ) from z)) this
    simp only at h2
    rw [← pt_snd, ← h2, hs, ← map_snd]
    rfl
  have hL : ∀ i : Fin 4, (Finsupp.single (yf i) (1 : ℚ)).sum (fun y c => c * W y) =
      s.sum (fun x c => c * W (Bd.map (SimplexCategory.δ i).op x)) := by
    intro i
    rw [← hface i, Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  have hW : ∀ i : Fin 4, (Finsupp.single (yf i) (1 : ℚ)).sum (fun y c => c * W y) = W (yf i) := by
    intro i
    rw [Finsupp.sum_single_index (by simp), one_mul]
  have w0 : W (yf 0) = 1 := by
    have : W (yf 0) = (Wf 1 2 3 : ℚ) := rfl
    rw [this, show Wf 1 2 3 = 1 by decide]; norm_num
  have w1 : W (yf 1) = -1 := by
    have : W (yf 1) = (Wf 0 2 3 : ℚ) := rfl
    rw [this, show Wf 0 2 3 = -1 by decide]; norm_num
  have w2 : W (yf 2) = 1 := by
    have : W (yf 2) = (Wf 0 1 3 : ℚ) := rfl
    rw [this, show Wf 0 1 3 = 1 by decide]; norm_num
  have w3 : W (yf 3) = -1 := by
    have : W (yf 3) = (Wf 0 1 2 : ℚ) := rfl
    rw [this, show Wf 0 1 2 = -1 by decide]; norm_num
  have total : W (yf 0) - W (yf 1) + W (yf 2) - W (yf 3) = 0 := by
    rw [← hW 0, ← hW 1, ← hW 2, ← hW 3, hL 0, hL 1, hL 2, hL 3]
    unfold Finsupp.sum
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro x _
    linear_combination (s x) * hkey x
  rw [w0, w1, w2, w3] at total
  norm_num at total

theorem const_ext (A : CommAlgCat.{0} ℚ) (m : ℕ) (hm : 1 ≤ m) :
    SphereExtendsFrom m (underlyingSpace (constAlg A)) := by
  intro f
  have nat : ∀ {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (x : (∂Δ[m+1]).toSSet.obj n),
      f.app n' ((∂Δ[m+1]).toSSet.map φ x) = f.app n x := by
    intro n n' φ x
    rw [NatTrans.naturality_apply]
    rfl
  let v : Fin (m+2) → (∂Δ[m+1]).toSSet.obj (op ⦋0⦌) := fun j =>
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m+1⦌ j), by
      rw [SSet.boundary_obj_eq_univ 0 (m+1)]; trivial⟩
  have hv : ∀ (k : ℕ) (x : (∂Δ[m+1]).toSSet.obj (op ⦋k⦌)) (j : Fin (k+1)),
      f.app _ x = f.app _ (v (x.1 j)) := by
    intro k x j
    rw [← nat (SimplexCategory.const ⦋0⦌ ⦋k⦌ j).op x]
    congr 1
  have hconst : ∀ j, f.app _ (v j) = f.app _ (v 0) := by
    intro j
    let e : (∂Δ[m+1]).toSSet.obj (op ⦋1⦌) :=
      ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 j (by simp)), by
        rw [SSet.boundary_obj_eq_univ 1 (m+1)]; trivial⟩
    have h1 := hv 1 e 1
    have h0 := hv 1 e 0
    have e1 : e.1 1 = j := rfl
    have e0 : e.1 0 = 0 := rfl
    rw [e1] at h1
    rw [e0] at h0
    rw [← h1, h0]
  refine ⟨{ app := fun n => ↾fun _ => f.app (op ⦋0⦌) (v 0), naturality := ?_ }, ?_⟩
  · intro n n' φ
    rfl
  · ext n x
    obtain ⟨k⟩ := n
    induction k using SimplexCategory.rec with
    | _ k =>
      show f.app (op ⦋0⦌) (v 0) = f.app _ x
      rw [hv _ x 0]
      exact (hconst _).symm

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_497839.main := by
  refine ⟨fun h => OMA_Helpers.not_ext (h OMA_Helpers.Rsq 2 le_rfl),
    ⟨OMA_Helpers.Rsq, fun h => OMA_Helpers.not_ext (h 2 (by norm_num))⟩,
    fun A m hm => OMA_Helpers.const_ext A m hm⟩
