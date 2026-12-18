import OMAStatements.S_mo_403809
import Mathlib

namespace OMA.P403809
open Tropical Filter Topology OMA.S_mo_403809

variable {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
  [Semiring S]

def ext0 (f : A → S) : WithTop A → S
  | ⊤ => 0
  | (a : A) => f a

@[simp] lemma ext0_top (f : A → S) : ext0 f ⊤ = 0 := rfl
@[simp] lemma ext0_coe (f : A → S) (a : A) : ext0 f a = f a := rfl

def homOf (f : A → S) (hf : Admissible f) : Tropical (WithTop A) →+* S where
  toFun x := ext0 f (untrop x)
  map_one' := by
    rw [untrop_one, ← WithTop.coe_zero, ext0_coe]; exact hf.1
  map_mul' x y := by
    rw [untrop_mul]
    induction untrop x using WithTop.recTopCoe with
    | top => simp
    | coe a =>
      induction untrop y using WithTop.recTopCoe with
      | top => simp
      | coe b => rw [← WithTop.coe_add, ext0_coe, ext0_coe, ext0_coe, hf.2.1]
  map_zero' := by rw [untrop_zero, ext0_top]
  map_add' x y := by
    rw [untrop_add]
    induction untrop x using WithTop.recTopCoe with
    | top => simp
    | coe a =>
      induction untrop y using WithTop.recTopCoe with
      | top => simp
      | coe b =>
        rcases le_total a b with h | h
        · rw [min_eq_left (WithTop.coe_le_coe.mpr h)]
          simp only [ext0_coe]
          exact (hf.2.2 a b h).symm
        · rw [min_eq_right (WithTop.coe_le_coe.mpr h)]
          simp only [ext0_coe]
          rw [add_comm]
          exact (hf.2.2 b a h).symm

lemma homOf_trop (f : A → S) (hf : Admissible f) (x : WithTop A) :
    homOf f hf (trop x) = ext0 f x := by
  show ext0 f (untrop (trop x)) = _
  rw [untrop_trop]

lemma uniq (f : A → S) (F G : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) (hG : ∀ a : A, G (trop (a : WithTop A)) = f a) :
    F = G := by
  ext x
  rw [← trop_untrop x]
  induction untrop x using WithTop.recTopCoe with
  | top => rw [trop_top, map_zero, map_zero]
  | coe a => rw [hF, hG]

lemma admissible_of (f : A → S) (F : Tropical (WithTop A) →+* S)
    (hF : ∀ a : A, F (trop (a : WithTop A)) = f a) : Admissible f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hF, WithTop.coe_zero, ← untrop_one, trop_untrop, map_one]
  · intro a b
    rw [← hF, ← hF, ← hF, WithTop.coe_add, trop_add, map_mul]
  · intro a b h
    rw [← hF, ← hF, ← map_add, ← trop_min, min_eq_left (WithTop.coe_le_coe.mpr h)]

end OMA.P403809

open Tropical Filter Topology OMA.P403809 OMA.S_mo_403809 in
theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  constructor
  · constructor
    · intro hf
      refine ⟨homOf f hf, fun a => by rw [homOf_trop, ext0_coe], fun G hG => ?_⟩
      exact uniq f G (homOf f hf) hG (fun a => by rw [homOf_trop, ext0_coe])
    · rintro ⟨F, hF, -⟩
      exact admissible_of f F hF
  · constructor
    · rintro ⟨hf, hc, ht⟩
      refine ⟨homOf f hf, ⟨fun a => by rw [homOf_trop, ext0_coe], ?_⟩, fun G hG => ?_⟩
      · have : (fun x : WithTop A => homOf f hf (trop x)) = ext0 f := by
          funext x; rw [homOf_trop]
        rw [this, continuous_iff_continuousAt]
        intro x
        induction x using WithTop.recTopCoe with
        | top =>
          show Tendsto (ext0 f) (𝓝 ⊤) (𝓝 (ext0 f ⊤))
          intro U hU
          rw [Filter.mem_map]
          have hU0 : U ∈ 𝓝 (0 : S) := by simpa using hU
          obtain ⟨i, hi⟩ := eventually_atTop.mp (ht hU0)
          refine mem_of_superset (isOpen_Ioi.mem_nhds (WithTop.coe_lt_top i)) ?_
          intro y hy
          induction y using WithTop.recTopCoe with
          | top => simpa using mem_of_mem_nhds hU0
          | coe b =>
            have hb : i < b := WithTop.coe_lt_coe.mp hy
            simpa using hi b hb.le
        | coe a =>
          show Tendsto (ext0 f) (𝓝 (a : WithTop A)) (𝓝 (ext0 f a))
          rw [WithTop.nhds_coe, tendsto_map'_iff]
          exact hc.tendsto a
      · exact uniq f G (homOf f hf) hG.1 (fun a => by rw [homOf_trop, ext0_coe])
    · rintro ⟨F, ⟨hF, hc⟩, -⟩
      refine ⟨admissible_of f F hF, ?_, ?_⟩
      · have : f = (fun x : WithTop A => F (trop x)) ∘ (fun a : A => (a : WithTop A)) := by
          funext a; exact (hF a).symm
        rw [this]
        exact hc.comp WithTop.continuous_coe
      · have h0 : F (trop (⊤ : WithTop A)) = 0 := by rw [trop_top, map_zero]
        have := (hc.tendsto ⊤).comp WithTop.tendsto_coe_atTop
        rw [h0] at this
        refine this.congr fun a => ?_
        exact hF a
