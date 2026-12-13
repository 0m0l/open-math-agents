import OMAStatements.S_mo_61234
import Mathlib

namespace OMA.P61234
open OMA.S_mo_61234

theorem extImage {E : Type*} [AddCommGroup E] [Module ℝ E] (T : E ≃ₗ[ℝ] E) {A F : Set E}
    (hA : T '' A = A) (h : IsExtreme ℝ A F) : IsExtreme ℝ A (T '' F) := by
  refine ⟨?_, ?_⟩
  · rw [← hA]; exact Set.image_mono h.subset
  · rintro x1 hx1 x2 hx2 _ ⟨y, hy, rfl⟩ ⟨a, b, ha, hb, hab, hxy⟩
    have h1 : T.symm x1 ∈ A := by
      rw [← hA] at hx1; obtain ⟨c, hc, rfl⟩ := hx1; simpa using hc
    have h2 : T.symm x2 ∈ A := by
      rw [← hA] at hx2; obtain ⟨c, hc, rfl⟩ := hx2; simpa using hc
    have key := h.left_mem_of_mem_openSegment h1 h2 hy ⟨a, b, ha, hb, hab, by
      rw [← map_smul, ← map_smul, ← map_add, hxy]; simp⟩
    exact ⟨_, key, by simp⟩

abbrev M : Fin 2 → ℕ := fun _ => 1
abbrev O : Fin 2 → ℕ := fun _ => 2

def g : Equiv.Perm (Fin 2 → Fin 2) := Equiv.swap ![0, 0] ![0, 1]

def Tl : Behavior M O ≃ₗ[ℝ] Behavior M O where
  toFun f s r := f s (g r)
  invFun f s r := f s (g.symm r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by funext s r; simp
  right_inv f := by funext s r; simp

def ofR (r : Fin 2 → Fin 2) : Strategy M O := fun i _ => r i
def toR (v : Strategy M O) : Fin 2 → Fin 2 := fun i => v i 0

theorem toR_ofR (r : Fin 2 → Fin 2) : toR (ofR r) = r := rfl

def phi (v : Strategy M O) : Strategy M O := ofR (g.symm (toR v))

theorem phi_bij : Function.Surjective phi := by
  intro w
  refine ⟨ofR (g (toR w)), ?_⟩
  funext i j
  have : j = 0 := Subsingleton.elim _ _
  subst this
  simp only [phi, toR_ofR, Equiv.symm_apply_apply]
  rfl

theorem Tvertex (v : Strategy M O) : Tl (vertex v) = vertex (phi v) := by
  funext s r
  show vertex v s (g r) = vertex (phi v) s r
  unfold vertex
  refine if_congr ?_ rfl rfl
  have e1 : (fun i => v i (s i)) = toR v := by
    funext i; simp only [toR]; congr 1; exact Subsingleton.elim _ _
  have e2 : (fun i => phi v i (s i)) = g.symm (toR v) := by
    funext i; rfl
  rw [e1, e2]
  exact (Equiv.eq_symm_apply g).symm

theorem vertex_inj (v w : Strategy M O) (h : vertex v = vertex w) : v = w := by
  have h1 := congrFun (congrFun h (fun _ => 0)) (fun i => v i 0)
  unfold vertex at h1
  rw [if_pos rfl] at h1
  by_cases hc : (fun i => v i 0) = fun i => w i ((fun _ => (0 : Fin 1)) i)
  · funext i j
    have : j = 0 := Subsingleton.elim _ _
    subst this
    exact congrFun hc i
  · rw [if_neg hc] at h1; norm_num at h1

theorem agree (L : Relabeling M O) (v w : Strategy M O) (j : Fin 2) (h : v j 0 = w j 0) :
    L.act v (L.party.symm j) 0 = L.act w (L.party.symm j) 0 := by
  have hv : ∀ k (x : Fin 1), L.party k = j → v (L.party k) x = w (L.party k) x := by
    intro k x hk
    have : x = 0 := Subsingleton.elim _ _
    subst this; rw [hk]; exact h
  show (L.output _ 0).symm (v (L.party (L.party.symm j)) (L.input _ 0)) =
    (L.output _ 0).symm (w (L.party (L.party.symm j)) (L.input _ 0))
  rw [hv _ _ (Equiv.apply_symm_apply _ _)]

theorem bellImage : Tl '' bell M O = bell M O := by
  have hr : Tl '' Set.range (vertex (m := M) (o := O)) = Set.range vertex := by
    rw [← Set.range_comp]
    have : (Tl ∘ vertex (m := M) (o := O)) = vertex ∘ phi := by
      funext v; exact Tvertex v
    rw [this, phi_bij.range_comp]
  unfold bell
  have := LinearMap.image_convexHull (Tl.toLinearMap) (Set.range (vertex (m := M) (o := O)))
  conv_rhs => rw [← hr]
  exact this

end OMA.P61234

open OMA.S_mo_61234 OMA.P61234 in
theorem OMA.solution : type_of% @OMA.S_mo_61234.main := by
  refine ⟨2, M, O, by norm_num, fun i => ⟨by norm_num, by norm_num⟩, Tl.toEquiv, ?_, ?_, ?_⟩
  · simpa using bellImage
  · intro F
    have hA := bellImage
    have hA' : Tl.symm '' bell M O = bell M O := by
      conv_lhs => rw [← hA]
      rw [Set.image_image]; simp
    constructor
    · rintro ⟨hc, he⟩
      exact ⟨hc.linear_image Tl.toLinearMap, extImage Tl hA he⟩
    · rintro ⟨hc, he⟩
      have hF : Tl.symm '' (Tl '' F) = F := by rw [Set.image_image]; simp
      simp only [LinearEquiv.coe_toEquiv] at hc he
      refine ⟨?_, ?_⟩
      · rw [← hF]; exact hc.linear_image Tl.symm.toLinearMap
      · rw [← hF]; exact extImage Tl.symm hA' he
  · intro L
    by_contra hc
    push Not at hc
    have he : ∀ v, phi v = L.act v := fun v => vertex_inj _ _ (by rw [← Tvertex]; exact hc v)
    have := agree L (ofR ![0, 0]) (ofR ![1, 0]) 1 rfl
    rw [← he, ← he] at this
    revert this
    generalize L.party.symm 1 = i
    have h1 : g.symm ![0, 0] = ![0, 1] := by simp [g]
    have h2 : g.symm ![1, 0] = ![1, 0] := by
      simp only [g, Equiv.symm_swap]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    simp only [phi, toR_ofR]
    rw [h1, h2]
    fin_cases i <;> decide
