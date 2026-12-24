import OMAStatements.S_mo_207975
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Archimedean
-- Credit: @NotAnonymous33

namespace Lifted
open OMA.S_mo_207975 Filter Set TopologicalSpace Topology
open scoped Topology RealInnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H]

lemma composeDeck (m n : ℤ) (p : Lift H) : deck n (deck m p) = deck (m+n) p := by
  by_cases hm : Even m <;> by_cases hn : Even n <;>
    simp [deck,Int.even_add,hm,hn,add_assoc]

lemma pcont : Continuous (project : Lift H → Loops H) := continuous_quot_mk

lemma count [SecondCountableTopology H] : SecondCountableTopology (Loops H) := by
  apply (isQuotientMap_quot_mk (r := related (H := H))).secondCountableTopology
  intro S hs
  let A : Lift H → Prop := fun p => ∃ n : ℤ, deck n p ∈ S
  have hA : ∀ p q, related p q → A p = A q := by
    rintro p _ ⟨m,rfl⟩
    apply propext
    constructor
    · rintro ⟨n,hn⟩
      refine ⟨n-m,?_⟩
      rwa [composeDeck,add_sub_cancel]
    · rintro ⟨n,hn⟩
      exact ⟨m+n,composeDeck m n p ▸ hn⟩
  have he : project ⁻¹' (project '' S) = ⋃ n : ℤ, deck n ⁻¹' S := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨q,hq,hpq⟩
      have hh : A q = A p := congrArg (Quot.lift A hA) hpq
      exact (show A p from hh ▸ (show A q from ⟨0,by simpa [deck] using hq⟩))
    · rintro ⟨n,hn⟩
      exact ⟨deck n p,hn,(Quot.sound (show related p (deck n p) from ⟨n,rfl⟩)).symm⟩
  apply (isQuotientMap_quot_mk (r := related (H := H))).isOpen_preimage.mp
  change IsOpen (project ⁻¹' (project '' S))
  rw [he]
  apply isOpen_iUnion
  intro n
  exact hs.preimage (show Continuous (deck n : Lift H → Lift H) by
    unfold deck; by_cases hn : Even n <;> simp only [hn,if_true,if_false] <;> fun_prop)

lemma reps (p : Lift H) : ∃ q : Lift H, project p = project q ∧ q.1 ∈ Icc 0 1 := by
  refine ⟨deck (-⌊p.1⌋) p,Quot.sound ⟨_,rfl⟩,?_⟩
  simp only [deck,Int.cast_neg,← sub_eq_add_neg]
  exact ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩


variable [InnerProductSpace ℝ H]

lemma normD (u v : H) :
    HasDerivAt (fun t : ℝ => ‖u + t • v‖^2) (2 * ⟪u,v⟫) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u).norm_sq

lemma slope (k : ℤ) (p q : Lift H) :
    HasDerivAt (fun t : ℝ => E k (p + t • q)) (2 * pair (G k p) q) 0 := by
  have du := normD p.2.2.1 q.2.2.1
  have dv := normD p.2.2.2 q.2.2.2
  have dy : HasDerivAt (fun t : ℝ => (p.2.1 + t * q.2.1)^2) (2 * p.2.1 * q.2.1) 0 := by
    simpa [Real.norm_eq_abs,sq_abs,mul_comm q.2.1 p.2.1,mul_assoc] using normD p.2.1 q.2.1
  by_cases hk : Even k
  · have h := ((hasDerivAt_const (0:ℝ) ((k:ℝ)^2)).add du).add dv
    simp [E,G,hk,pair,mul_add] at h ⊢
    exact h
  · have h := ((dy.const_add ((k:ℝ)^2)).add du).add dv
    simp [E,G,hk,pair,mul_add,mul_assoc] at h ⊢
    exact h

end
end Lifted

namespace Lifted
open OMA.S_mo_207975 Filter Set TopologicalSpace Topology
open scoped Topology RealInnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma only {k : ℤ} {c : ℝ} (h : bad H k c) : Even k ∧ c = (k : ℝ)^2 := by
  obtain ⟨u,hx,he,hg,hn⟩ := h
  constructor
  · by_contra hk
    obtain ⟨a,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq
      (x := fun n => (u n).1) hx
    have hrest : Tendsto (fun n => (u n).2) atTop (𝓝 0) := by
      simpa [Function.comp_def,G,hk] using hg.snd_nhds
    have hc : Tendsto (u ∘ φ) atTop (𝓝 (a,0)) :=
      hlim.prodMk_nhds (hrest.comp hφ.tendsto_atTop)
    exact hn ⟨φ,project (a,0),hφ,(pcont.tendsto _).comp hc⟩
  · have ht := (((tendsto_const_nhds (x := (k:ℝ)^2)).add (hg.snd_nhds.fst_nhds.pow 2)).add
      (hg.snd_nhds.snd_nhds.fst_nhds.norm.pow 2)).add (hg.snd_nhds.snd_nhds.snd_nhds.norm.pow 2)
    apply tendsto_nhds_unique he
    simpa [Function.comp_def,E,G] using ht

lemma escape (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℤ} (hk : Even k) : bad H k ((k:ℝ)^2) := by
  let u : ℕ → Lift H := fun n => (0,n,0,0)
  refine ⟨u,fun _ => by simp [u],?_,?_,?_⟩
  · simp [Function.comp_def,E,G,hk,u]
  · simp [Function.comp_def,G,hk,u]
  rintro ⟨φ,q,hφ,ht⟩
  let f : Lift H → ℝ := fun p => |p.2.1|
  have hf : ∀ p q, related p q → f p = f q := by
    rintro p _ ⟨m,rfl⟩
    by_cases hm : Even m <;> simp [deck,hm,f]
  have hc : Continuous (Quot.lift f hf) :=
    continuous_quot_lift _ (by unfold f; fun_prop)
  have hh := (hc.tendsto q).comp ht
  apply not_tendsto_atTop_of_tendsto_nhds hh
  change Tendsto (fun n => |(φ n : ℝ)|) atTop atTop
  simpa [Function.comp_def] using
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop)

end
end Lifted

open Lifted OMA.S_mo_207975 in
theorem OMA.solution : type_of% @OMA.S_mo_207975.main := by
  intro H _ _ _ _
  refine ⟨count, reps, ?_⟩
  intro k
  refine ⟨slope k, ?_⟩
  intro c
  exact ⟨Lifted.only, fun ⟨hk,he⟩ => he.symm ▸ escape H hk⟩
