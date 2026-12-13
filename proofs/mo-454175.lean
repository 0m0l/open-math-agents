/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @max-otc (upstream commit 4ae31b0cfc8d59a66a5bd3a51fecfae3f520ce97).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-454175.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_454175

namespace Grow
open Set Topology Function OMA.S_mo_454175
abbrev P := ℝ × ℝ
abbrev E := EuclideanSpace ℝ (Fin 2)
def box (n : ℕ) : Set P := {z | |z.1| ≤ (n:ℝ)+1 ∧ |z.2| ≤ 1}
def strip : Set P := {z | |z.2| < 1}
def Good (n : ℕ) (h : P ≃ₜ P) := (∀ z, h (-z) = -h z) ∧ EqOn h id (box n)
def Step := ∀ (n : ℕ) (O : Set P), IsOpen O → ¬ O ⊆ box n → ∃ h : P ≃ₜ P, Good n h ∧ ∀ y : ℝ, |y| ≤ 1 → h ((n:ℝ)+2,y) ∈ O
def Slices (f : P → P) := ∀ O : Set P, IsOpen O → ¬ O ⊆ range f → ∀ r : ℝ, ∃ s > r, ∀ y : ℝ, f (s,y) ∈ O
lemma Good.trans {n : ℕ} {a b : P ≃ₜ P} (ha : Good n a) (hb : Good n b) : Good n (a.trans b) :=
  ⟨fun z ↦ (congrArg b (ha.1 z)).trans (hb.1 _),fun _ hz ↦ (congrArg b (ha.2 hz)).trans (hb.2 hz)⟩
lemma bump {r x : ℝ} (hr : 0 ≤ r) (hx : r < |x|) (c : ℝ) : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, f (-t) = -f t) ∧ (∀ t, |t| ≤ r → f t = 0) ∧ f x = c := by
  let b := fun t : ℝ ↦ max 0 (t-r) - max 0 (-t-r)
  have b0 : b x ≠ 0 := by
    rcases lt_abs.mp hx with h | h
    · simp [b,max_eq_right (show 0 ≤ x-r by linarith),max_eq_left (show -x-r ≤ 0 by linarith)]; linarith
    · simp [b,max_eq_left (show x-r ≤ 0 by linarith),max_eq_right (show 0 ≤ -x-r by linarith)]; linarith
  refine ⟨fun t ↦ c / b x * b t,by fun_prop,fun t ↦ by simp [b]; ring,fun t ht ↦ ?_,div_mul_cancel₀ _ b0⟩
  rw [abs_le] at ht
  simp [b,max_eq_left (show t-r ≤ 0 by linarith [ht.2]),max_eq_left (show -t-r ≤ 0 by linarith [ht.1])]
lemma vshear (n : ℕ) (x y d : ℝ) (hx : (n:ℝ)+1 < |x|) : ∃ h : P ≃ₜ P, Good n h ∧ h (x,y) = (x,d) := by
  obtain ⟨f,hf,ho,hz,hn⟩ := bump (by positivity) hx (d-y)
  let h : P ≃ₜ P := { toFun := fun z ↦ (z.1, z.2 + f z.1), invFun := fun z ↦ (z.1,z.2 - f z.1), left_inv := fun z ↦ by simp, right_inv := fun z ↦ by simp, continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  refine ⟨h,⟨fun z ↦ ?_,fun z hz' ↦ ?_⟩,?_⟩
  · change (-z.1,-z.2 + f (-z.1)) = (-z.1,-(z.2 + f z.1))
    rw [ho]; congr 1; ring
  · change (z.1,z.2 + f z.1) = z
    simp [hz _ hz'.1]
  · change (x,y+f x) = _
    simp [hn]
lemma hshear (n : ℕ) (x y d : ℝ) (hy : 1 < |y|) : ∃ h : P ≃ₜ P, Good n h ∧ h (x,y) = (d,y) := by
  obtain ⟨f,hf,ho,hz,hn⟩ := bump (by norm_num) hy (d-x)
  let h : P ≃ₜ P := { toFun := fun z ↦ (z.1 + f z.2, z.2), invFun := fun z ↦ (z.1 - f z.2,z.2), left_inv := fun z ↦ by simp, right_inv := fun z ↦ by simp, continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  refine ⟨h,⟨fun z ↦ ?_,fun z hz' ↦ ?_⟩,?_⟩
  · change (-z.1 + f (-z.2),-z.2) = (-(z.1 + f z.2),-z.2)
    rw [ho]; congr 1; ring
  · change (z.1 + f z.2,z.2) = z
    simp [hz _ hz'.2]
  · change (x+f y,y) = _
    simp [hn]
lemma move (n : ℕ) {w : P} (hw : w ∉ box n) : ∃ h : P ≃ₜ P, Good n h ∧ h ((n:ℝ)+2,0) = w := by
  rcases w with ⟨x,y⟩
  have ha : (n:ℝ)+1 < |(n:ℝ)+2| := by rw [abs_of_pos (by positivity)]; linarith
  by_cases hy : 1 < |y|
  · obtain ⟨a,ag,ha⟩ := vshear n _ 0 y ha
    obtain ⟨b,bg,hb⟩ := hshear n _ _ x hy
    exact ⟨a.trans b,ag.trans bg,by rw [Homeomorph.trans_apply,ha,hb]⟩
  · have hx : (n:ℝ)+1 < |x| := lt_of_not_ge (fun h ↦ hw ⟨h, not_lt.mp hy⟩)
    obtain ⟨a,ag,ha⟩ := vshear n _ 0 2 ha
    obtain ⟨b,bg,hb⟩ := hshear n ((n:ℝ)+2) 2 x (by norm_num)
    obtain ⟨c,cg,hc⟩ := vshear n x 2 y hx
    exact ⟨(a.trans b).trans c,(ag.trans bg).trans cg,by simp only [Homeomorph.trans_apply,ha,hb,hc]⟩
lemma squeeze (n : ℕ) {O : Set P} (ho : IsOpen O) (hm : ((n:ℝ)+2,0) ∈ O) : ∃ h : P ≃ₜ P, Good n h ∧ ∀ y : ℝ, |y| ≤ 1 → h ((n:ℝ)+2,y) ∈ O := by
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp ho _ hm
  let a := (n:ℝ)+2
  let k := fun x : ℝ ↦ 1 + max 0 (|x|-((n:ℝ)+1))/δ
  have hk : ∀ x, 0 < k x := fun x ↦ by dsimp [k]; positivity
  have kc : Continuous k := by fun_prop
  let h : P ≃ₜ P := {toFun := fun z ↦ (z.1,z.2 / k z.1), invFun := fun z ↦ (z.1,z.2 * k z.1), left_inv := fun z ↦ by simp [ne_of_gt (hk _)], right_inv := fun z ↦ by simp [ne_of_gt (hk _)], continuous_toFun := by fun_prop (disch := exact fun z ↦ ne_of_gt (hk z.1)), continuous_invFun := by fun_prop }
  have ka : k a = 1+1/δ := by simp [k,a,abs_of_pos (show 0 < (n:ℝ)+2 by positivity)]; ring_nf
  refine ⟨h,⟨fun z ↦ ?_,fun z hz ↦ ?_⟩,fun y hy ↦ hδ ?_⟩
  · change (-z.1, -z.2 / k (-z.1)) = (-z.1,-(z.2 / k z.1))
    simp [k,neg_div]
  · change (z.1,z.2 / k z.1) = z
    simp [k,max_eq_left (sub_nonpos.mpr hz.1)]
  · change dist (a,y/k a) (a,0) < δ
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero, max_lt_iff, abs_div, abs_of_pos (hk a)]
    refine ⟨hd,(div_lt_iff₀ (hk a)).mpr ?_⟩
    rw [ka,show δ*(1+1/δ)=δ+1 by field_simp]; linarith
lemma step_ok : Step := by
  intro n O ho hn
  obtain ⟨w,hw,hnw⟩ := not_subset.mp hn
  obtain ⟨a,ag,ha⟩ := move n hnw
  obtain ⟨b,bg,hb⟩ := squeeze n (ho.preimage a.continuous) (show a ((n:ℝ)+2,0) ∈ O by rwa [ha])
  exact ⟨b.trans a,bg.trans ag,hb⟩
lemma interior_box {n : ℕ} {O : Set P} (ho : IsOpen O) (h : O ⊆ box n) : O ⊆ strip := by
  have h2 : Prod.snd '' O ⊆ Icc (-1:ℝ) 1 := by rintro _ ⟨z,hz,rfl⟩; exact abs_le.mp (h hz).2
  have hi := interior_mono h2
  rw [(isOpenMap_snd O ho).interior_eq, interior_Icc] at hi
  exact fun z hz ↦ abs_lt.mpr (hi (mem_image_of_mem _ hz))
lemma basis_seq : ∃ b : ℕ → Set P, (∀ n, IsOpen (b n)) ∧ ∀ {O : Set P} {z}, IsOpen O → z ∈ O → ∀ m : ℕ, ∃ n ≥ m, z ∈ b n ∧ b n ⊆ O := by
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis P
  refine ⟨fun n ↦ b (Nat.unpair n).1,fun n ↦ hb.isOpen (mem_range_self _),?_⟩
  intro O z ho hz m
  obtain ⟨s,⟨j,rfl⟩,hj,hs⟩ := hb.exists_subset_of_mem_open hz ho
  exact ⟨Nat.pair j m,Nat.right_le_pair _ _,by simpa,by simpa⟩
lemma squash : ∃ v : P → P, IsOpenEmbedding v ∧ (∀ x, v (-x) = -v x) ∧ range v = strip ∧ ∀ x, (v x).1 = x.1 := by
  let q := orderIsoIooNegOneOne ℝ
  let w := fun x : ℝ ↦ (q x : ℝ)
  have hw : IsOpenEmbedding w := isOpen_Ioo.isOpenEmbedding_subtypeVal.comp q.toHomeomorph.isOpenEmbedding
  have wo (x : ℝ) : w (-x) = -w x := by simp [w,q,orderIsoIooNegOneOne,Set.codRestrict,neg_div]
  refine ⟨Prod.map id w,IsOpenEmbedding.id.prodMap hw,fun x ↦ Prod.ext rfl (wo _),?_,fun _ ↦ rfl⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact abs_lt.mpr (q y.2).property
  · intro hx
    let y : Ioo (-1:ℝ) 1 := ⟨x.2,abs_lt.mp hx⟩
    exact ⟨(x.1,q.symm y),Prod.ext rfl (congrArg Subtype.val (q.apply_symm_apply y))⟩
lemma build (hs : Step) : ∃ f : P → P, IsOpenEmbedding f ∧ (∀ x, f (-x) = -f x) ∧ range f ≠ univ ∧ Slices f := by
  classical
  obtain ⟨b,bo,bB⟩ := basis_seq
  have nex (n : ℕ) (a : P ≃ₜ P) : ∃ k : P ≃ₜ P, Good n k ∧ (¬ a ⁻¹' b n ⊆ box n → ∀ y : ℝ, |y| ≤ 1 → a (k ((n:ℝ)+2,y)) ∈ b n) := by
    by_cases h : a ⁻¹' b n ⊆ box n
    · exact ⟨Homeomorph.refl _,⟨fun _ ↦ rfl,fun _ _ ↦ rfl⟩,fun hh ↦ (hh h).elim⟩
    · obtain ⟨k,hk,hm⟩ := hs n _ ((bo n).preimage a.continuous) h
      exact ⟨k,hk,fun _ ↦ hm⟩
  choose k kg kk using nex
  let a (n : ℕ) : P ≃ₜ P := Nat.rec (Homeomorph.refl P) (fun n a ↦ (k n a).trans a) n
  have asucc (n : ℕ) (x : P) : a (n+1) x = a n (k n (a n) x) := rfl
  have agree {m n : ℕ} (h : m ≤ n) {x : P} (hx : x ∈ box m) : a n x = a m x := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have hbox : x ∈ box j := ⟨le_trans hx.1 (by exact_mod_cast (show m+1 ≤ j+1 by omega)),hx.2⟩
      rw [asucc,(kg j (a j)).2 hbox]; exact ih
  have ao (n : ℕ) : ∀ z, a n (-z) = -a n z := by
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih => exact fun z ↦ (congrArg (a n) ((kg n _).1 z)).trans (ih _)
  let F := fun z : P ↦ a ⌈|z.1|⌉₊ z
  have hF {n : ℕ} {z : P} (hz : z ∈ box n) : F z = a n z := by
    let m := ⌈|z.1|⌉₊
    have hm : z ∈ box m := ⟨by have := Nat.le_ceil |z.1|; dsimp [m]; linarith,hz.2⟩
    exact (agree (Nat.le_max_left m n) hm).symm.trans (agree (Nat.le_max_right m n) hz)
  obtain ⟨v,hv,vo,vr,vx⟩ := squash
  have vs (x : P) : |(v x).2| < 1 := (vr ▸ mem_range_self x : v x ∈ strip)
  let f := F ∘ v
  let C := fun n : ℕ ↦ {x : P | |x.1| < (n:ℝ)+1}
  have co (n : ℕ) : IsOpen (C n) := isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have eqf (n : ℕ) : EqOn f (a n ∘ v) (C n) := fun x hx ↦ hF ⟨by rw [vx]; exact hx.le,(vs x).le⟩
  have large (x : P) : ∃ n, x ∈ C n := by obtain ⟨n,hn⟩ := exists_nat_gt |x.1|; exact ⟨n,show |x.1| < _ by linarith⟩
  have hf : IsOpenEmbedding f := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · apply continuous_iff_continuousAt.mpr
      intro x
      obtain ⟨n,hn⟩ := large x
      exact ((a n).continuous.comp hv.continuous).continuousAt.congr (Filter.eventuallyEq_of_mem ((co n).mem_nhds hn) (fun z hz ↦ (eqf n hz).symm))
    · intro x y h
      obtain ⟨n,hn⟩ := exists_nat_gt (max |x.1| |y.1|)
      have ex := eqf n (show x ∈ C n from show |x.1| < _ by linarith [le_max_left |x.1| |y.1|])
      have ey := eqf n (show y ∈ C n from show |y.1| < _ by linarith [le_max_right |x.1| |y.1|])
      exact hv.injective ((a n).injective (ex.symm.trans (h.trans ey)))
    · intro O ho
      apply isOpen_iff_mem_nhds.mpr
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨n,hn⟩ := large x
      have H := ((a n).isOpenMap.comp hv.isOpenMap) (O ∩ C n) (ho.inter (co n))
      apply Filter.mem_of_superset (H.mem_nhds (eqf n hn ▸ mem_image_of_mem _ ⟨hx,hn⟩))
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y,hy.1,eqf n hy.2⟩
  refine ⟨f,hf,fun x ↦ ?_,?_,?_⟩
  · simp only [f,Function.comp_apply,vo,F,Prod.fst_neg,abs_neg,ao]
  · intro H
    have hm : F (0,1) ∈ range f := H ▸ mem_univ _
    obtain ⟨x,hx⟩ := hm
    obtain ⟨n,hn⟩ := large x
    have hb : ((0,1):P) ∈ box n := ⟨by simp; positivity,by norm_num⟩
    rw [hF hb] at hx
    have h := (a n).injective ((eqf n hn).symm.trans hx)
    have := vs x
    change v x = (0,1) at h
    simp [h] at this
  · intro O ho hn r
    obtain ⟨z,hz,hzr⟩ := not_subset.mp hn
    obtain ⟨m,hm⟩ := exists_nat_gt r
    obtain ⟨n,hn,hzn,hns⟩ := bB ho hz m
    have H : ¬ (a n) ⁻¹' b n ⊆ box n := by
      intro HH
      have hq : (a n).symm z ∈ (a n) ⁻¹' b n := by simpa using hzn
      obtain ⟨x,hx⟩ : (a n).symm z ∈ range v := vr ▸ interior_box ((bo n).preimage (a n).continuous) HH hq
      apply hzr
      exact ⟨x,(hF (hx.symm ▸ HH hq)).trans (by rw [hx]; simp)⟩
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨(n:ℝ)+2,by linarith,fun y ↦ hns ?_⟩
    let w : P := v ((n:ℝ)+2,y)
    have hw : w.1 = (n:ℝ)+2 := vx _
    have hy := vs ((n:ℝ)+2,y)
    have hb : w ∈ box (n+1) := ⟨by rw [hw,abs_of_pos (by positivity)]; push_cast; linarith,hy.le⟩
    change F w ∈ b n
    rw [hF hb,asucc]
    simpa only [← hw,Prod.mk.eta] using kk n (a n) H w.2 hy.le
lemma descend {q : P → E} (hq : IsOpenQuotientMap q) (fib : ∀ x y, q x = q y ↔ x = y ∨ x = -y)
    {f : P → P} (hf : IsOpenEmbedding f) (odd : ∀ x, f (-x) = -f x) : ∃ d : E → E, IsOpenEmbedding d ∧ ∀ x, d (q x) = q (f x) := by
  let u := surjInv hq.surjective
  have hu : RightInverse u q := rightInverse_surjInv _
  let d := q ∘ f ∘ u
  have comm (x : P) : d (q x) = q (f x) := by
    apply (fib _ _).mpr
    rcases (fib _ _).mp (hu (q x)) with he|he
    · exact Or.inl (congrArg f he)
    · exact Or.inr ((congrArg f he).trans (odd x))
  refine ⟨d,IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_,comm⟩
  · apply hq.continuous_comp_iff.mp
    rw [show d ∘ q = q ∘ f from funext comm]; exact hq.continuous.comp hf.continuous
  · intro x y h
    obtain ⟨a,rfl⟩ := hq.surjective x
    obtain ⟨b,rfl⟩ := hq.surjective y
    rw [comm,comm] at h
    rcases (fib _ _).mp h with H|H
    · exact congrArg q (hf.injective H)
    · exact (fib _ _).mpr (.inr (hf.injective (H.trans (odd _).symm)))
  · intro O ho
    have hh := (hq.isOpenMap.comp hf.isOpenMap) _ (ho.preimage hq.continuous)
    rw [← show d ∘ q = q ∘ f from funext comm, Set.image_comp d q, image_preimage_eq _ hq.surjective] at hh
    exact hh
lemma planeq : ∃ q : P → E, IsOpenQuotientMap q ∧ (∀ x y, q x = q y ↔ x = y ∨ x = -y) ∧
    ∀ V, IsEmbeddedDisk 2 V → q 0 ∉ V → ∃ g : E → P, ContinuousOn g V ∧ ∀ x ∈ V, q (g x) = x := by
  let c := Complex.equivRealProdCLM.symm
  let e := Complex.orthonormalBasisOneI.repr
  let q := fun x : P ↦ e ((c x)^2)
  refine ⟨q,e.toHomeomorph.isOpenQuotientMap.comp ((Complex.isOpenQuotientMap_pow 2).comp c.toHomeomorph.isOpenQuotientMap),fun x y ↦ ?_,?_⟩
  · simp only [q,e.injective.eq_iff,sq_eq_sq_iff_eq_or_eq_neg,← c.map_neg,c.injective.eq_iff]
  · intro V hv hz
    let _ := hv.2.some.contractibleSpace
    have h0 : 0 ∉ e.symm '' V := by
      rintro ⟨x,hx,he⟩
      apply hz
      have hq0 : q 0 = 0 := by simp [q]
      rwa [hq0,← e.symm.map_eq_zero_iff.mp he]
    obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_pow_eq (inferInstanceAs (SimplyConnectedSpace V)) hv.1 e.symm.continuous.continuousOn h0 (n := 2) (by norm_num)
    exact ⟨c.symm ∘ g,c.symm.continuous.comp_continuousOn hg,fun x _ ↦ by simp only [q,comp_apply,c.apply_symm_apply,he,e.apply_symm_apply]⟩
lemma negfix {z : P} (h : z = -z) : z = 0 := by
  have a : z.1 = -z.1 := congrArg Prod.fst h
  have b : z.2 = -z.2 := congrArg Prod.snd h
  exact Prod.ext (show z.1 = 0 by linarith) (show z.2 = 0 by linarith)
end Grow

open Grow Set Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454175.main) := by
  obtain ⟨f,hf,odd,hn,slices⟩ := build step_ok
  obtain ⟨q,hq,fib,sectionV⟩ := planeq
  obtain ⟨d,hd,h⟩ := descend hq fib hf odd
  let U := range d
  have hf0 : f 0 = 0 := negfix (by simpa only [neg_zero] using odd 0)
  have memU (z : P) : q z ∈ U ↔ z ∈ range f := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨w,rfl⟩ := hq.surjective x
      rw [h] at hx
      rcases (fib _ _).mp hx with ha|ha
      · exact ⟨w,ha⟩
      · exact ⟨-w,by rw [odd,ha,neg_neg]⟩
    · rintro ⟨w,rfl⟩; exact ⟨q w,h _⟩
  intro Hmain
  have hU : OMA.S_mo_454175.IsEmbeddedDisk 2 U := ⟨hd.isOpen_range,⟨hd.isEmbedding.toHomeomorph.symm⟩⟩
  obtain ⟨V,hv,_,h0,hnv,hi⟩ := Hmain 2 (q 0) U hU ((memU _).mpr ⟨0,hf0⟩) (fun H ↦ hn (eq_univ_of_forall (fun z ↦ (memU _).mp (H ▸ mem_univ _))))
  obtain ⟨g,hg,secg⟩ := sectionV V hv h0
  let A := g '' V
  let B := (fun z : P ↦ -z) ⁻¹' A
  have nzero {x} (hx : x ∈ V) : g x ≠ -g x := by
    intro eq
    exact h0 (by rwa [← secg x hx,negfix eq] at hx)
  have eqA : A = (q ⁻¹' V) ∩ {z | g (q z) ≠ -z} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨by simpa [secg x hx] using hx,by simpa [secg x hx] using nzero hx⟩
    · rintro ⟨hx,hn⟩; exact ⟨q z,hx,((fib _ _).mp (secg _ hx)).resolve_right hn⟩
  have ho : IsOpen A := by
    rw [eqA]
    have hc := (hg.comp hq.continuous.continuousOn (Set.mapsTo_preimage q V)).add continuous_id.continuousOn
    convert hc.isOpen_inter_preimage (hv.1.preimage hq.continuous) (isOpen_compl_singleton (x := (0:P))) using 1
    ext z
    simp [mem_preimage,ne_eq,add_eq_zero_iff_eq_neg]
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    change g y = -g x at he
    have hyx : y = x := (secg y hy).symm.trans (((fib _ _).mpr (.inr he)).trans (secg x hx))
    subst y; exact nzero hx he
  obtain ⟨x,hx,hxu⟩ := not_subset.mp hnv
  have hnA : ¬ A ⊆ range f := fun H ↦ hxu (secg x hx ▸ (memU _).mpr (H ⟨x,hx,rfl⟩))
  have hnB : ¬ B ⊆ range f := by
    intro H
    have hm : -g x ∈ B := by change - -g x ∈ A; rw [neg_neg]; exact ⟨x,hx,rfl⟩
    have hh := (memU _).mpr (H hm)
    rw [(fib _ _).mpr (.inr rfl),secg x hx] at hh
    exact hxu hh
  let C := f ⁻¹' A
  have hI : IsPreconnected (U ∩ V) := by let _ := hi.2.some.contractibleSpace; exact (isConnected_iff_connectedSpace.mpr inferInstance).2
  have hc : IsPreconnected C := by
    apply hf.isEmbedding.isInducing.isPreconnected_image.mp
    convert hI.image g (hg.mono inter_subset_right) using 1
    ext z
    constructor
    · rintro ⟨w,⟨v,hv,hvw⟩,rfl⟩
      exact ⟨v,⟨secg v hv ▸ (memU _).mpr ⟨w,hvw.symm⟩,hv⟩,hvw⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨w,hw⟩ := (memU (g v)).mp (by rw [secg v hv.2]; exact hv.1)
      exact ⟨w,⟨v,hv.2,hw.symm⟩,hw⟩
  have hits (r : ℝ) : ∃ a > r, a ∈ Prod.fst '' C := by
    obtain ⟨s,hs,hh⟩ := slices A ho hnA r
    exact ⟨s,hs,⟨(s,0),hh _,rfl⟩⟩
  obtain ⟨a,_,ha⟩ := hits 0
  obtain ⟨s,hs,hB⟩ := slices B (ho.preimage continuous_neg) hnB a
  obtain ⟨b,hb,hb'⟩ := hits s
  obtain ⟨⟨w,y⟩,hw,rfl⟩ := (hc.image Prod.fst continuous_fst.continuousOn).Icc_subset ha hb' (show s ∈ Icc a b from ⟨hs.le,hb.le⟩)
  exact disjoint_left.mp dis hw (hB y)