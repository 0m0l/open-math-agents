import OMAStatements.S_mo_165691
import Mathlib

namespace OMA.H165691
open OMA.S_mo_165691
noncomputable section

variable {ι M : Type} [AddCommGroup M]

lemma prepend_single (i : ι) (w : List ι) (m : M) :
    prepend i (Finsupp.single w m) = Finsupp.single (i :: w) m := by
  simp [prepend, Finsupp.embDomain_single]

def dHom (act : ι → M →+ M) : List ι → (M →+ (List ι →₀ M))
  | [] => 0
  | i :: w => (Finsupp.singleAddHom w).comp (act i) - (prepend i).comp (dHom act w)

lemma dHom_eq (act : ι → M →+ M) : ∀ w m, dHom act w m = differential act w m
  | [], m => by simp [dHom, differential]
  | i :: w, m => by simp [dHom, differential, dHom_eq act w m]

def DD (act : ι → M →+ M) : (List ι →₀ M) →+ (List ι →₀ M) := Finsupp.liftAddHom (dHom act)

lemma DD_single (act : ι → M →+ M) (w : List ι) (m : M) :
    DD act (Finsupp.single w m) = differential act w m := by
  rw [DD, Finsupp.liftAddHom_apply_single, dHom_eq]

def prependList : List ι → (List ι →₀ M) →+ (List ι →₀ M)
  | [] => AddMonoidHom.id _
  | a :: p => (prepend a).comp (prependList p)

lemma prependList_append (j : ι) : ∀ (p : List ι) (z : List ι →₀ M),
    prependList (p ++ [j]) z = prependList p (prepend j z)
  | [], z => by simp [prependList]
  | a :: p, z => by simp [prependList, prependList_append j p z]

lemma face0 {k : Type} [Field k] [Module k M] (act : ι → M →+ M) (j : ι) (s : List ι) (m : M) :
    ∀ p : List ι, lodayFace (fun _ _ => (0 : ι →₀ k)) act j s p m
      = prependList p (Finsupp.single s (act j m))
  | [] => by simp [lodayFace, prependList]
  | a :: p => by simp [lodayFace, prependList, face0 act j s m p]

lemma loday0 {k : Type} [Field k] [Module k M] (act : ι → M →+ M) :
    ∀ (w p : List ι) (m : M), lodayBoundary (fun _ _ => (0 : ι →₀ k)) act p w m
      = prependList p (differential act w m)
  | [], p, m => by rw [lodayBoundary]; simp [differential]
  | j :: s, p, m => by
    rw [lodayBoundary, face0, loday0 act s (p ++ [j]) m, prependList_append, differential,
      map_sub]

lemma mapRange_prepend (f : M →+ M) (j : ι) :
    (Finsupp.mapRange.addMonoidHom f).comp (prepend j)
      = (prepend j).comp (Finsupp.mapRange.addMonoidHom f) := by
  apply Finsupp.addHom_ext
  intro w m
  simp [prepend_single]

lemma diff_act (act : ι → M →+ M) (hc : ∀ i j m, act i (act j m) = act j (act i m)) (i : ι) :
    ∀ (w : List ι) (m : M), differential act w (act i m)
      = Finsupp.mapRange.addMonoidHom (act i) (differential act w m)
  | [], m => by simp [differential]
  | j :: w, m => by
    rw [differential, differential, diff_act act hc i w m, map_sub, hc]
    have := DFunLike.congr_fun (mapRange_prepend (act i) j) (differential act w m)
    simp only [AddMonoidHom.comp_apply] at this
    rw [this]
    simp

lemma homotopy (act : ι → M →+ M) (i : ι) :
    (DD act).comp (prepend i) + (prepend i).comp (DD act) = Finsupp.mapRange.addMonoidHom (act i) := by
  apply Finsupp.addHom_ext
  intro w m
  simp [prepend_single, DD_single, differential]

lemma DD_sq (act : ι → M →+ M) (hc : ∀ i j m, act i (act j m) = act j (act i m)) :
    ∀ (w : List ι) (m : M), DD act (DD act (Finsupp.single w m)) = 0
  | [], m => by simp [DD_single, differential]
  | i :: w, m => by
    have h1 := DFunLike.congr_fun (homotopy act i) (differential act w m)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply] at h1
    have h2 := DD_sq act hc w m
    rw [DD_single] at h2
    rw [h2, map_zero, add_zero] at h1
    rw [DD_single, differential, map_sub, h1, DD_single, diff_act act hc i w m]
    simp

theorem X : type_of% @OMA.S_mo_165691.main := by
  intro k ι M _ _ _ action comm act
  have hc : ∀ i j m, act i (act j m) = act j (act i m) := fun i j m => comm i j m
  refine ⟨DD act, fun w m => DD_single act w m, fun w m => ?_, fun z => ?_, fun i z => ?_⟩
  · rw [DD_single, loday0]; rfl
  · have : (DD act).comp (DD act) = 0 := by
      apply Finsupp.addHom_ext
      intro w m
      simpa using DD_sq act hc w m
    exact DFunLike.congr_fun this z
  · have := DFunLike.congr_fun (homotopy act i) z
    simpa using this
end
end OMA.H165691

theorem OMA.solution : type_of% @OMA.S_mo_165691.main := OMA.H165691.X
