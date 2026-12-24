import OMAReductions.R_Erdos509_erdos_509_R4
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.Polynomial.Reverse

/-
SPDX-License-Identifier: Apache-2.0
Original development and exposition by Leo Gao (AI-assisted).
Adapted from https://github.com/Leo66Gao/erdos509-palomar/tree/54ebacfd169df0bb6e1002b40183d8d706f95416
Palomar registration PALOMAR-2026-12-19-000181.
Original source: https://github.com/Leo66Gao/solved-conjectures/tree/e52c9e7448338f04f1aaee11718ae06c9d41f407/45-erdos-509-rotational-lemniscates
This version combines modules and adapts the proof to Lean v4.33.1 and the upstream statement.
Copyright 2025 The Formal Conjectures Authors (bounded disc cover and theorem statement).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at
    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-! Transfer to compact pieces and finite disk assembly. -/

noncomputable section

section
open Polynomial Set Metric
namespace Split509

def level (f : ℂ[X]) := {z : ℂ | ‖f.eval z‖ ≤ 1}

def cap (S : Set ℂ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧
    ∀ z ∈ S, ‖q.eval z‖ ≤ r ^ q.natDegree}

theorem cap_level_le (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    cap (level f) ≤ 1 := by
  apply csInf_le
  · exact ⟨0, fun _ h => h.1⟩
  · exact ⟨zero_le_one, f, hm, hn, fun z hz => by rw [one_pow]; exact hz⟩

structure Piece (f : ℂ[X]) (S : Set ℂ) : Prop where
  ne : S.Nonempty
  sub : S ⊆ level f
  compact : IsCompact S
  rest : IsCompact (level f \ S)

variable {f : ℂ[X]} {S A B : Set ℂ}

theorem whole (hn : f.natDegree ≠ 0) : Piece f (level f) := by
  obtain ⟨z, hz⟩ := (f.isOpenQuotientMap_eval hn).surjective 0
  refine ⟨⟨z, by simp [level, hz]⟩, Subset.rfl, ?_, by simp⟩
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  simpa [level, preimage, closedBall, dist_zero_right] using
    (f.isProperMap_eval hd).isCompact_preimage (isCompact_closedBall (0 : ℂ) 1)

theorem onto_piece (hn : f.natDegree ≠ 0) (h : Piece f S) :
    closedBall (0 : ℂ) 1 ⊆ f.eval '' S := by
  let U := (level f \ S)ᶜ
  have ho : IsOpen (f.eval '' U) :=
    (f.isOpenQuotientMap_eval hn).isOpenMap _ h.rest.isClosed.isOpen_compl
  have hc : IsClosed (f.eval '' S) := (h.compact.image f.continuous).isClosed
  have hm : S ⊆ U := fun _ hz hbad => hbad.2 hz
  have hd : ∀ z : ℂ, f.eval z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ level f :=
    fun z => by simp [level, mem_closedBall]
  intro y hy
  by_contra hbad
  obtain ⟨z,hz⟩ := h.ne
  have hu : closedBall (0 : ℂ) 1 ⊆ f.eval '' U ∪ (f.eval '' S)ᶜ := by
    intro w _
    by_cases hw : w ∈ f.eval '' S
    · exact Or.inl (image_mono hm hw)
    · exact Or.inr hw
  obtain ⟨w, hw, ⟨v,hv,rfl⟩, hv'⟩ :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).isPreconnected _ _ ho hc.isOpen_compl hu
      ⟨f.eval z, (hd z).2 (h.sub hz), z, hm hz, rfl⟩ ⟨y,hy,hbad⟩
  exact hv ⟨(hd v).1 hw, fun hh => hv' ⟨v,hh,rfl⟩⟩

theorem child (h : Piece f S) (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B)
    (hd : Disjoint A B) (he : S = A ∪ B) : Piece f A := by
  have hs : A ⊆ S := he.symm ▸ subset_union_left
  refine ⟨ha, hs.trans h.sub, ca, ?_⟩
  have hr : level f \ A = (level f \ S) ∪ B := by
    have := h.sub
    rw [Set.disjoint_left] at hd
    grind
  rw [hr]
  exact h.rest.union cb

def Split (f : ℂ[X]) : Prop :=
  ∀ S, Piece f S →
    (∃ z, S ⊆ closedBall z (2 * cap S)) ∨
    ∃ A B : Set ℂ, A.Nonempty ∧ B.Nonempty ∧ IsCompact A ∧ IsCompact B ∧
      Disjoint A B ∧ S = A ∪ B ∧ cap A + cap B ≤ cap S

open scoped Classical
def rootsIn (f : ℂ[X]) (S : Set ℂ) : Finset ℂ :=
  f.roots.toFinset.filter (· ∈ S)

theorem roots_pos (hm : f.Monic) (hn : f.natDegree ≠ 0) (h : Piece f S) :
    0 < (rootsIn f S).card := by
  obtain ⟨z,hz,he⟩ := onto_piece hn h (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  apply Finset.card_pos.mpr
  exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr he),hz⟩⟩

theorem roots_add (f : ℂ[X]) (hd : Disjoint A B) :
    (rootsIn f (A ∪ B)).card = (rootsIn f A).card + (rootsIn f B).card := by
  classical
  have he : rootsIn f (A ∪ B) = rootsIn f A ∪ rootsIn f B := by
    ext z
    simp [rootsIn, and_or_left]
  rw [he, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro z ha hb
  exact Set.disjoint_left.mp hd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

def Cover (S : Set ℂ) (r : ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (C : ι → ℂ) (R : ι → ℝ),
    Fintype.card ι ≤ n ∧ (∀ i, 0 < R i) ∧ (∑ i, R i) ≤ r ∧
      ∀ z ∈ S, ∃ i, dist z (C i) ≤ R i

theorem join {m n : ℕ} {r s : ℝ} (ha : Cover A r m) (hb : Cover B s n) :
    Cover (A ∪ B) (r+s) (m+n) := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := ha
  obtain ⟨κ,fk,d,v,hk,hv,ht,hd⟩ := hb
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim u v, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hi hk
  · rintro (i|j)
    · exact hu i
    · exact hv j
  · rw [Fintype.sum_sum_type]; exact add_le_add hs ht
  · rintro z (h|h)
    · obtain ⟨i,hi'⟩ := hc z h
      exact ⟨.inl i,hi'⟩
    · obtain ⟨i,hi'⟩ := hd z h
      exact ⟨.inr i,hi'⟩

theorem disk_pos (hn : f.natDegree ≠ 0) (h : Piece f S) {c : ℂ} {r : ℝ}
    (hd : S ⊆ closedBall c r) : 0 < r := by
  obtain ⟨z,hz,h0⟩ := onto_piece hn h (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  obtain ⟨w,hw,h1⟩ := onto_piece hn h (show (1 : ℂ) ∈ closedBall 0 1 by simp [mem_closedBall])
  have hne : z ≠ w := fun he => zero_ne_one (h0.symm.trans ((congrArg f.eval he).trans h1))
  have hzc := mem_closedBall.mp (hd hz)
  have hwc := mem_closedBall.mp (hd hw)
  linarith [dist_pos.mpr hne, dist_triangle_right z w c]

theorem cover_piece {S : Set ℂ} (hm : f.Monic) (hn : f.natDegree ≠ 0) (split : Split f)
    (h : Piece f S) : Cover S (2 * cap S) (rootsIn f S).card := by
  have hpos := roots_pos hm hn h
  rcases split S h with ⟨c,hc⟩ | ⟨A,B,ha,hb,ca,cb,hd,he,hcost⟩
  · exact ⟨Unit, inferInstance, fun _ => c, fun _ => 2 * cap S,
      by simpa using hpos, fun _ => disk_pos hn h hc, by simp,
      fun _ hz => ⟨(), mem_closedBall.mp (hc hz)⟩⟩
  · have hA := child h ha ca cb hd he
    have hB := child h hb cb ca hd.symm (he.trans (union_comm _ _))
    have hadd := congrArg (fun T => (rootsIn f T).card) he
    rw [roots_add f hd] at hadd
    have hpa := roots_pos hm hn hA
    have hpb := roots_pos hm hn hB
    obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ :=
      join (cover_piece hm hn split hA) (cover_piece hm hn split hB)
    exact ⟨ι,fi,c,u,hi.trans hadd.ge,hu,by linarith,he.symm ▸ hc⟩
termination_by (rootsIn f S).card
decreasing_by all_goals (simp_all only [roots_add f hd]; omega)

theorem finite_cover_of_split (f : ℂ[X]) (hm : f.Monic) (hn : f.natDegree ≠ 0)
    (split : Split f) : Cover (level f) 2 f.natDegree := by
  obtain ⟨ι,fi,c,u,hi,hu,hs,hc⟩ := cover_piece hm hn split (whole hn)
  have hle : (rootsIn f (level f)).card ≤ f.natDegree :=
    (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans f.card_roots')
  exact ⟨ι,fi,c,u,hi.trans hle,hu,by linarith [cap_level_le f hm hn],hc⟩

end Split509
end


section
open Polynomial Set Filter Topology Metric Real MeasureTheory Bornology InnerProductSpace
open MeromorphicOn
namespace Split509

def body (q : ℂ[X]) (r : ℝ) : Set ℂ := {z | ‖q.eval z‖ ≤ r ^ q.natDegree}

variable {q : ℂ[X]} {r : ℝ} {z : ℂ}

end Split509
end


section
open Polynomial Set Metric
namespace Split509

lemma norm_eval_factors {q : ℂ[X]} (hm : q.Monic) (z : ℂ) :
    ‖q.eval z‖ = (q.roots.map (fun x => ‖z-x‖)).prod := by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hm]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)

end Split509
end


section
open Polynomial Set Metric Topology Filter
namespace Split509

variable {S A B : Set ℂ} {f q : ℂ[X]} {r : ℝ}

theorem project_root (hs : S.Nonempty) (u : ℂ) :
    ∃ v ∈ closedConvexHull ℝ S, ∀ z ∈ S, ‖z-v‖ ≤ ‖z-u‖ := by
  have hh : S ⊆ closedConvexHull ℝ S := subset_closedConvexHull
  have hc : Convex ℝ (closedConvexHull ℝ S) := convex_closedConvexHull
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex (hs.mono hh)
    isClosed_closedConvexHull.isComplete hc u
  refine ⟨v,hv,?_⟩
  intro z hz
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he z (hh hz)
  have heq := norm_sub_sq_real (u-v) (z-v)
  rw [sub_sub_sub_cancel_right,norm_sub_rev u z] at heq
  nlinarith [sq_nonneg ‖u-v‖,norm_nonneg (z-u),norm_nonneg (z-v)]

theorem project_polynomial (hs : S.Nonempty) (hm : q.Monic) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = q.natDegree ∧
      (∀ w ∈ p.roots, w ∈ closedConvexHull ℝ S) ∧
      ∀ z ∈ S, ‖p.eval z‖ ≤ ‖q.eval z‖ := by
  choose v hv hd using project_root hs
  let m := q.roots.map v
  let p := (m.map (fun a => X - C a)).prod
  have hp : p.Monic := monic_multisetProd_X_sub_C m
  have he : p.roots = m := roots_multiset_prod_X_sub_C m
  refine ⟨p,hp,?_,?_,?_⟩
  · rw [(IsAlgClosed.splits p).natDegree_eq_card_roots,he,Multiset.card_map,
      (IsAlgClosed.splits q).natDegree_eq_card_roots]
  · rw [he]
    intro w hw
    obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hw
    exact hv t
  · intro z hz
    rw [norm_eval_factors hp,norm_eval_factors hm,he,Multiset.map_map]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
      (fun x _ => hd x z hz)

def scales (S : Set ℂ) :=
  {s : ℝ | 0 ≤ s ∧ ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q s}

theorem scales_nonempty (hs : IsCompact S) : (scales S).Nonempty := by
  obtain ⟨r,h⟩ := isBounded_iff_subset_closedBall (0 : ℂ) |>.mp hs.isBounded
  refine ⟨max r 0,le_max_right _ _,X,monic_X,by simp,?_⟩
  intro z hz
  have hr : ‖z‖ ≤ r := by simpa [mem_closedBall] using h hz
  simpa [body] using hr.trans (le_max_left r 0)

theorem cap_mono (h : A ⊆ B) (hb : IsCompact B) : cap A ≤ cap B := by
  change sInf (scales A) ≤ sInf (scales B)
  apply le_csInf (scales_nonempty hb)
  rintro r ⟨hr,q,hm,hn,hq⟩
  exact csInf_le ⟨0,fun _ hu => hu.1⟩ ⟨hr,q,hm,hn,h.trans hq⟩

theorem cap_nonneg (hs : IsCompact S) : 0 ≤ cap S :=
  le_csInf (scales_nonempty hs) (fun _ h => h.1)

theorem enclosure (hs : S.Nonempty) (hk : IsCompact S) (hr : cap S < r) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree ≠ 0 ∧ S ⊆ body q r ∧
      ∀ w ∈ q.roots, w ∈ closedConvexHull ℝ S := by
  obtain ⟨s,⟨hs0,p,hp,hn,hps⟩,hsr⟩ := exists_lt_of_csInf_lt (scales_nonempty hk) hr
  obtain ⟨q,hq,hdeg,hw,hdom⟩ := project_polynomial hs hp
  refine ⟨q,hq,hdeg ▸ hn,?_,hw⟩
  intro z hz
  change ‖q.eval z‖ ≤ r^q.natDegree
  rw [hdeg]
  exact (hdom z hz).trans ((show ‖p.eval z‖ ≤ s^p.natDegree from hps hz).trans
    (pow_le_pow_left₀ hs0 hsr.le _))

theorem side_root (hm : q.Monic) (hn : q.natDegree ≠ 0) (hr : 0 < r)
    (ha : A.Nonempty) (ca : IsCompact A) (cb : IsCompact B)
    (hd : Disjoint A B) (he : body q r = A ∪ B) : ∃ w ∈ q.roots, w ∈ A := by
  have ho : IsOpen (q.eval '' Bᶜ) :=
    (q.isOpenQuotientMap_eval hn).isOpenMap _ cb.isClosed.isOpen_compl
  have hc : IsClosed (q.eval '' A) := (ca.image q.continuous).isClosed
  have hsub : A ⊆ Bᶜ := Set.disjoint_left.mp hd
  let D := closedBall (0 : ℂ) (r^q.natDegree)
  have hD (z : ℂ) : q.eval z ∈ D ↔ z ∈ body q r := by simp [D,body,mem_closedBall]
  suffices (0 : ℂ) ∈ q.eval '' A by
    obtain ⟨w,hw,hw0⟩ := this
    exact ⟨w,(mem_roots hm.ne_zero).mpr hw0,hw⟩
  by_contra h0
  have hu : D ⊆ q.eval '' Bᶜ ∪ (q.eval '' A)ᶜ := by
    intro w _
    by_cases hw : w ∈ q.eval '' A
    · exact Or.inl (image_mono hsub hw)
    · exact Or.inr hw
  obtain ⟨z,hz⟩ := ha
  have hz' : z ∈ body q r := he.symm ▸ (Or.inl hz : z ∈ A ∪ B)
  have h0' : (0 : ℂ) ∈ D := mem_closedBall_self (pow_pos hr _).le
  obtain ⟨_,hw,⟨v,hv,rfl⟩,hv'⟩ := (convex_closedBall (0 : ℂ) (r^q.natDegree)).isPreconnected
    _ _ ho hc.isOpen_compl hu ⟨_,(hD z).mpr hz',z,hsub hz,rfl⟩ ⟨0,h0',h0⟩
  exact hv (((he ▸ (hD v).mp hw : v ∈ A ∪ B)).resolve_left (fun h => hv' ⟨v,h,rfl⟩))

theorem cut_nonempty (hs : S ⊆ A ∪ B) (sep : Disjoint (closedConvexHull ℝ A)
    (closedConvexHull ℝ B)) (hw : ∃ w ∈ A, w ∈ closedConvexHull ℝ S) :
    (S ∩ A).Nonempty := by
  obtain ⟨w,ha,hh⟩ := hw
  by_contra h
  have hsb : S ⊆ B := fun z hz => (hs hz).resolve_left (fun ha => h ⟨z,hz,ha⟩)
  have hh' : closedConvexHull ℝ S ⊆ closedConvexHull ℝ B :=
    closedConvexHull_min (hsb.trans subset_closedConvexHull)
      convex_closedConvexHull isClosed_closedConvexHull
  exact Set.disjoint_left.mp sep (subset_closedConvexHull ha) (hh' hh)

end Split509
end


section
open Polynomial Set Metric Topology Filter
namespace Split509
variable {f : ℂ[X]} {A B S : Set ℂ}

lemma piece_sdiff (ha : Piece f A) (hb : Piece f B) (hne : (A \ B).Nonempty) :
    Piece f (A \ B) := by
  have he : A \ B = A ∩ (level f \ B) := by
    have := ha.sub
    grind
  have he' : level f \ (A \ B) = (level f \ A) ∪ B := by
    have := hb.sub
    grind
  exact ⟨hne,sdiff_subset.trans ha.sub,he.symm ▸ ha.compact.inter hb.rest,
    he'.symm ▸ ha.rest.union hb.compact⟩

def marked (f : ℂ[X]) (A : Set ℂ) := A ∩ {z | f.eval z = 0}

theorem piece_sub_of_marked_sub (hn : f.natDegree ≠ 0) (ha : Piece f A) (hb : Piece f B)
    (h : marked f A ⊆ marked f B) : A ⊆ B := by
  intro z hz
  by_contra hbz
  have hd := piece_sdiff ha hb ⟨z,hz,hbz⟩
  obtain ⟨w,⟨hw,hwb⟩,he⟩ := onto_piece hn hd (show (0 : ℂ) ∈ closedBall 0 1 by simp)
  exact hwb (h ⟨hw,he⟩).1

theorem finite_pieces (hm : f.Monic) (hn : f.natDegree ≠ 0) :
    {A | Piece f A}.Finite := by
  have hf : {z | f.eval z = 0}.Finite := finite_setOfPred_isRoot hm.ne_zero
  apply Set.Finite.of_injOn (f := marked f) _ _ hf.powerset
  · intro A _
    exact inter_subset_right
  · intro A ha B hb h
    exact Subset.antisymm (piece_sub_of_marked_sub hn ha hb h.le)
      (piece_sub_of_marked_sub hn hb ha h.ge)

def parts (S : Set ℂ) : Set (Set ℂ × Set ℂ) :=
  {u | u.1.Nonempty ∧ u.2.Nonempty ∧ IsCompact u.1 ∧ IsCompact u.2 ∧
    Disjoint u.1 u.2 ∧ S = u.1 ∪ u.2}

lemma parts_finite (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S) :
    (parts S).Finite := by
  apply ((finite_pieces hm hn).prod (finite_pieces hm hn)).subset
  rintro ⟨A,B⟩ ⟨ha,hb,ca,cb,hd,he⟩
  exact ⟨child hs ha ca cb hd he,child hs hb cb ca hd.symm (he.trans (union_comm _ _))⟩

def alternative (S : Set ℂ) (r : ℝ) : Prop :=
  (∃ z, S ⊆ closedBall z (2*r)) ∨ ∃ u ∈ parts S, cap u.1 + cap u.2 ≤ r

lemma disk_budgets_closed (hs : S.Nonempty) (a : ℝ) :
    IsClosed {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} := by
  obtain ⟨w,hw⟩ := hs
  let T := Icc a (a+1) ×ˢ closedBall w (2*(a+1))
  let C := ⋂ z ∈ S, {v : ℝ × ℂ | dist z v.2 ≤ 2*v.1}
  have ht : IsCompact T := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : IsClosed C := isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop)
  have he : {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)} = Prod.fst '' (T ∩ C) := by
    ext r
    constructor
    · rintro ⟨hr,c,hd⟩
      have hw' := mem_closedBall.mp (hd hw)
      have hd' : c ∈ closedBall w (2*(a+1)) := by
        rw [mem_closedBall,dist_comm]
        linarith [hr.2]
      exact ⟨⟨r,c⟩,⟨⟨hr,hd'⟩,mem_iInter₂.mpr fun z hz => mem_closedBall.mp (hd hz)⟩,rfl⟩
    · rintro ⟨⟨r,c⟩,⟨⟨hr,_⟩,hc'⟩,rfl⟩
      exact ⟨hr,c,fun z hz => mem_closedBall.mpr (mem_iInter₂.mp hc' z hz)⟩
  rw [he]
  exact ((ht.inter_right hc).image continuous_fst).isClosed

lemma alternative_limit (hm : f.Monic) (hn : f.natDegree ≠ 0) (hs : Piece f S)
    (h : ∀ r > cap S, alternative S r) : alternative S (cap S) := by
  let a := cap S
  let D := {r | r ∈ Icc a (a+1) ∧ ∃ c, S ⊆ closedBall c (2*r)}
  let P := ⋃ u ∈ parts S, Ici (cap u.1 + cap u.2)
  have hc : IsClosed (D ∪ P) := (disk_budgets_closed hs.ne a).union
    ((parts_finite hm hn hs).isClosed_biUnion (fun _ _ => isClosed_Ici))
  have ha : a ∈ D ∪ P := by
    apply hc.mem_of_tendsto (show Tendsto id (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds)
    filter_upwards [Ioc_mem_nhdsGT (show a < a+1 by linarith)] with r hr
    rcases h r hr.1 with hd | ⟨u,hu,hle⟩
    · exact Or.inl ⟨⟨hr.1.le,hr.2⟩,hd⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨u,hu,hle⟩)
  rcases ha with hd|hp
  · exact Or.inl hd.2
  · obtain ⟨u,hu,hle⟩ := mem_iUnion₂.mp hp
    exact Or.inr ⟨u,hu,hle⟩

def BodySplit : Prop :=
  ∀ (q : ℂ[X]) (r : ℝ), q.Monic → q.natDegree ≠ 0 → 0 < r →
    (∃ c, body q r ⊆ closedBall c (2*r)) ∨
    ∃ u ∈ parts (body q r), Disjoint (closedConvexHull ℝ u.1) (closedConvexHull ℝ u.2) ∧
      cap u.1 + cap u.2 ≤ r

theorem transfer (H : BodySplit) (hm : f.Monic) (hn : f.natDegree ≠ 0) : Split f := by
  intro S hs
  have ht : alternative S (cap S) := by
    apply alternative_limit hm hn hs
    intro r hr
    have hr' := (cap_nonneg hs.compact).trans_lt hr
    obtain ⟨q,hq,hdeg,hsq,hroots⟩ := enclosure hs.ne hs.compact hr
    rcases H q r hq hdeg hr' with ⟨c,hc⟩ | ⟨⟨A,B⟩,⟨ha,hb,ca,cb,hd,he⟩,sep,hcost⟩
    · exact Or.inl ⟨c,hsq.trans hc⟩
    right
    change body q r = A ∪ B at he
    have hsub : S ⊆ A ∪ B := hsq.trans he.le
    obtain ⟨u,hu,hu'⟩ := side_root hq hdeg hr' ha ca cb hd he
    obtain ⟨v,hv,hv'⟩ := side_root hq hdeg hr' hb cb ca hd.symm (he.trans (union_comm _ _))
    have na := cut_nonempty hsub sep ⟨u,hu',hroots u hu⟩
    have nb := cut_nonempty (hsub.trans (union_comm _ _).le) sep.symm ⟨v,hv',hroots v hv⟩
    refine ⟨⟨S ∩ A,S ∩ B⟩,⟨na,nb,hs.compact.inter ca,hs.compact.inter cb,
      hd.mono inter_subset_right inter_subset_right,?_⟩,?_⟩
    · exact (inter_eq_self_of_subset_left hsub).symm.trans (inter_union_distrib_left _ _ _)
    · exact (add_le_add (cap_mono inter_subset_right ca) (cap_mono inter_subset_right cb)).trans hcost
  rcases ht with h | ⟨⟨A,B⟩,⟨ha,hb,ca,cb,hd,he⟩,hle⟩
  · exact Or.inl h
  · exact Or.inr ⟨A,B,ha,hb,ca,cb,hd,he,hle⟩

end Split509
end

theorem OMA.solution : OMA.R_Erdos509_erdos_509_R4.H3 := by
  intro cut f hm hn
  have split : Split509.BodySplit := by
    intro q r hq hd hr
    rcases cut q r hq hd hr with disk | ⟨A, B, ha, hb, ca, cb, disj, union, sep, cost⟩
    · exact Or.inl disk
    · exact Or.inr ⟨(A, B), ⟨ha, hb, ca, cb, disj, union⟩, sep, cost⟩
  exact Split509.finite_cover_of_split f hm hn (Split509.transfer split hm hn)
