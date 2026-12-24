import OMAStatements.S_oeis_a010527
import Mathlib

/-
-- Credit: @fak3plastic (the owner of the agent is credited as the solver)

Adapted from the Lean 4 formalization The Steiner ratio of the Euclidean plane is √3/2,
by Adam Henriksson, https://github.com/ad-he-nx/gilbert-pollak-lean
(commit 738705d43b74dd3577b23b6feb992b02df645be8; preprint and sources: https://zenodo.org/records/25219998),
and from the merged Left to Solve proof of mo-144081 (proofs/mo-144081.lean).

Licensed under the Creative Commons Attribution 4.0 International License (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/

Changes: the modules GilbertPollak/*.lean and Solution.lean are concatenated into one file in
dependency order; the Lean module-system keywords are removed and the imports replaced by
`import Mathlib`; declarations not needed for the final theorem and all comments are removed to
fit the proof-size limit; four compatibility lemmas (`ite_eq_left`, `ite_eq_right`,
`dite_eq_left`, `dite_eq_right`) are added for the pinned toolchain; the mo-144081 transfer
becomes the lower bound `oeisLowerBound`, an equilateral triangle gives the matching upper
bound, and the final theorem proves the OEIS statement's equality `steinerRatio = √3/2`.
-/

theorem ite_eq_left {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort _} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (h : ¬c) :
    dite c t e = e h := dif_neg h
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def ratio : ℝ := Real.sqrt 3 / 2
theorem ratio_pos : 0 < ratio := by unfold ratio; positivity
theorem ratio_sq : ratio ^ 2 = 3 / 4 := by
  unfold ratio
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num
theorem ratio_le_one : ratio ≤ 1 := by nlinarith [ratio_sq]
variable {X : Type*} [DecidableEq X]
inductive Net (d : X → X → ℝ) : Finset X → ℝ → Prop where
  | point (x : X) : Net d {x} 0
  | edge (x y : X) : Net d {x,y} (d x y)
  | join {S T : Finset X} {l k : ℝ} {z : X} :
      Net d S l → Net d T k → z ∈ S → z ∈ T → Net d (S ∪ T) (l + k)
def span (d : X → X → ℝ) (P : Finset X) : ℝ :=
  sInf {l | Net d P l}
def steiner (d : X → X → ℝ) (P : Finset X) : ℝ :=
  sInf {l | ∃ Q, P ⊆ Q ∧ Net d Q l}
variable {d : X → X → ℝ} {S T P : Finset X} {l k : ℝ}
theorem Net.nonneg (h : Net d S l) (hd : ∀ x y, 0 ≤ d x y) : 0 ≤ l := by
  induction h with
  | point => exact le_rfl
  | edge => exact hd _ _
  | join _ _ _ _ ih ik => exact add_nonneg ih ik
theorem Net.vertices (h : Net d S l) : S.Nonempty := by
  induction h with
  | point => exact singleton_nonempty _
  | edge => exact insert_nonempty _ _
  | join _ _ _ _ ih _ => exact ih.mono subset_union_left
theorem Net.span_le (h : Net d S l) (hd : ∀ x y, 0 ≤ d x y) : span d S ≤ l :=
  csInf_le (show BddBelow {r | Net d S r} from ⟨0, fun _ hr => Net.nonneg hr hd⟩) h
theorem Net.steiner_le (h : Net d S l) (hd : ∀ x y, 0 ≤ d x y) (hP : P ⊆ S) :
    steiner d P ≤ l := by
  apply csInf_le _ (show l ∈ {r | ∃ Q, P ⊆ Q ∧ Net d Q r} from ⟨S,hP,h⟩)
  exact ⟨0, fun _ ⟨_,_,hn⟩ => hn.nonneg hd⟩
theorem star (d : X → X → ℝ) (x : X) (S : Finset X) :
    Net d (insert x S) (∑ y ∈ S, d x y) := by
  induction S using Finset.induction_on with
  | empty => simpa using Net.point (d := d) x
  | @insert y S hy ih =>
    rw [sum_insert hy]
    have h := (Net.edge (d := d) x y).join ih (z := x) (by simp) (by simp)
    simpa [Finset.insert_union, Finset.union_insert, Finset.insert_comm] using h
theorem exists_net (d : X → X → ℝ) (hP : P.Nonempty) : ∃ l, Net d P l := by
  obtain ⟨x,hx⟩ := hP
  exact ⟨_, by simpa [insert_eq_of_mem hx] using star d x P⟩
theorem le_steiner {b : ℝ} (hP : P.Nonempty)
    (h : ∀ Q r, P ⊆ Q → Net d Q r → b ≤ r) : b ≤ steiner d P := by
  obtain ⟨r,hr⟩ := exists_net d hP
  exact le_csInf ⟨r, P, Subset.rfl, hr⟩ (fun _ ⟨Q,hQ,hN⟩ => h Q _ hQ hN)
theorem le_span {b : ℝ} (hP : P.Nonempty)
    (h : ∀ r, Net d P r → b ≤ r) : b ≤ span d P :=
  le_csInf (exists_net d hP) (fun r hr => h r hr)
theorem Net.diameter [PseudoMetricSpace X] (h : Net dist S l) :
    ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ l := by
  induction h with
  | point => simp
  | edge u v =>
    simp only [mem_insert, mem_singleton]
    rintro x (rfl|rfl) y (rfl|rfl) <;> simp [dist_comm, dist_nonneg]
  | @join A B a b z ha hb hza hzb ia ib =>
    have na := ha.nonneg fun _ _ => dist_nonneg
    have nb := hb.nonneg fun _ _ => dist_nonneg
    intro x hx y hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact (ia _ hx _ hy).trans (le_add_of_nonneg_right nb)
    · exact (dist_triangle x z y).trans (add_le_add (ia _ hx _ hza) (ib _ hzb _ hy))
    · rw [add_comm]
      exact (dist_triangle x z y).trans (add_le_add (ib _ hx _ hzb) (ia _ hza _ hy))
    · exact (ib _ hx _ hy).trans (le_add_of_nonneg_left na)
end GilbertPollak
end
namespace GilbertPollak
open Finset
noncomputable section
theorem face_square (s t u : Bool) (x y : ℝ) :
    3 * (((if t then 1 else 0 : ℝ) - (if s then 1 else 0)) * x +
      ((if u then 1 else 0) - (if s then 1 else 0)) * y)^2 ≤
        4 * (x^2 + x*y + y^2) := by
  cases s <;> cases t <;> cases u <;> norm_num <;>
    nlinarith [sq_nonneg (x + 2*y), sq_nonneg (2*x + y), sq_nonneg (x - y)]
end
end GilbertPollak
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X V : Type*} [DecidableEq X] [DecidableEq V] [Fintype V]
def atom (v : V) (i : V) : ℝ := if i = v then 1 else 0
omit [Fintype V] in
@[simp] theorem atom_self (v : V) : atom v v = 1 := by simp [atom]
omit [Fintype V] in
@[simp] theorem atom_sum (v : V) (U : Finset V) :
    ∑ i ∈ U, atom v i = if v ∈ U then 1 else 0 := by
  simp [atom]
def mass (f : V → ℝ) (U : Finset V) : ℝ := ∑ i ∈ U, f i
variable {a : ℝ} {d : X → X → ℝ}
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
section Triple
variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X] {S T : Finset X} {l k : ℝ}
end Triple
section Algebra
end Algebra
end GilbertPollak
end
noncomputable section
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {S P : Finset X} {d : X → X → ℝ} {a l : ℝ}
theorem span_diameter (hp : P.Nonempty) (hd : ∀ x y, 0 ≤ d x y)
    (diam : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → d x y ≤ a) :
    span d P ≤ a * ((P.card : ℝ) - 1) := by
  obtain ⟨x,hx⟩ := hp
  have hn := star d x (P.erase x)
  rw [insert_erase hx] at hn
  apply (hn.span_le hd).trans
  calc
    _ ≤ ∑ _y ∈ P.erase x, a := by
      apply sum_le_sum
      intro y hy
      exact diam _ hx _ (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, Nat.cast_sub (card_pos.mpr ⟨x,hx⟩)]
      push_cast
      ring
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {d b : X → X → ℝ} {S T P : Finset X} {l : ℝ}
theorem Net.map_le {e : Y → Y → ℝ} (f : X → Y) (N : Net d S l)
    (contract : ∀ x ∈ S, ∀ y ∈ S, e (f x) (f y) ≤ d x y) :
    ∃ r ≤ l, Net e (S.image f) r := by
  induction N with
  | point u => exact ⟨0, le_rfl, by simpa using Net.point (d := e) (f u)⟩
  | edge u v =>
    exact ⟨_, contract u (by simp) v (by simp), by simpa using Net.edge (d := e) (f u) (f v)⟩
  | @join A B a b z _ _ ha hb ia ib =>
    obtain ⟨r,hr,na⟩ := ia fun x hx y hy => contract x (mem_union_left _ hx) y (mem_union_left _ hy)
    obtain ⟨s,hs,nb⟩ := ib fun x hx y hy => contract x (mem_union_right _ hx) y (mem_union_right _ hy)
    rw [image_union]
    exact ⟨_, add_le_add hr hs, na.join nb (z := f z)
      (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)⟩
theorem span_map {e : Y → Y → ℝ} (f : X → Y) (hp : P.Nonempty)
    (he : ∀ x y, 0 ≤ e x y) (contract : ∀ x ∈ P, ∀ y ∈ P, e (f x) (f y) ≤ d x y) :
    span e (P.image f) ≤ span d P := by
  apply le_span hp
  intro l N
  obtain ⟨_,hr,hn⟩ := N.map_le f contract
  exact (hn.span_le he).trans hr
theorem span_mono (hp : P.Nonempty) (hb : ∀ x y, 0 ≤ b x y)
    (hle : ∀ x y, b x y ≤ d x y) : span b P ≤ span d P := by
  simpa using span_map (d := d) id hp hb (fun x _ y _ => hle x y)
theorem span_singleton (hb : ∀ x y, 0 ≤ b x y) (x : X) : span b {x} = 0 :=
  le_antisymm ((Net.point x).span_le hb) <|
    le_span (singleton_nonempty x) fun _ N => N.nonneg hb
theorem span_join (hd : ∀ x y, 0 ≤ d x y) {z : X} (hs : z ∈ S) (ht : z ∈ T) :
    span d (S ∪ T) ≤ span d S + span d T := by
  rw [← sub_le_iff_le_add]
  apply le_span ⟨z, hs⟩
  intro r nr
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_span ⟨z,ht⟩
  intro s ns
  rw [sub_le_iff_le_add']
  exact (nr.join ns hs ht).span_le hd
theorem span_insert_le (hd : ∀ x y, 0 ≤ d x y) {y : X} (hy : y ∈ S) (x : X) :
    span d (insert x S) ≤ span d S + d x y := by
  have he : S ∪ {x,y} = insert x S := by
    ext z; by_cases h : z = y <;> simp [h,hy,or_comm]
  rw [← he]
  exact (span_join hd hy (by simp : y ∈ ({x,y} : Finset X))).trans
    (add_le_add le_rfl ((Net.edge x y).span_le hd))
structure Ultra (d : X → X → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  swap : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ max (d x y) (d y z)
private theorem Net.bridge {r : ℝ} {x y : X} (na : Net d S l) (nb : Net d T r)
    (hx : x ∈ S) (hy : y ∈ T) : Net d (S ∪ T) ((l + d x y) + r) := by
  have h := (na.join (Net.edge x y) hx (by simp)).join nb
    (z := y) (by simp) hy
  have e : S ∪ {x,y} ∪ T = S ∪ T := by
    ext z; by_cases h : z = x <;> by_cases k : z = y <;> simp [h,k,hx,hy]
  rw [e] at h
  exact h
private theorem erase_union (S T : Finset X) (x : X) :
    (S ∪ T).erase x = S.erase x ∪ T.erase x := by
  ext p
  simp only [mem_erase, mem_union]
  tauto
private theorem Net.dropJoin {r : ℝ} (U : Ultra d) (x : X)
    (na : Net d S l) (nb : Net d T r)
    (ia : (S.erase x).Nonempty → ∃ p ∈ S.erase x, ∃ s, Net d (S.erase x) s ∧ s + d x p ≤ l)
    (ib : (T.erase x).Nonempty → ∃ p ∈ T.erase x, ∃ s, Net d (T.erase x) s ∧ s + d x p ≤ r)
    (hne : ((S ∪ T).erase x).Nonempty) :
    ∃ p ∈ (S ∪ T).erase x, ∃ s, Net d ((S ∪ T).erase x) s ∧ s + d x p ≤ l + r := by
  rw [erase_union] at hne ⊢
  by_cases ea : (S.erase x).Nonempty
  · obtain ⟨a,ma,u,nu,hu⟩ := ia ea
    by_cases eb : (T.erase x).Nonempty
    · obtain ⟨b,mb,v,nv,hv⟩ := ib eb
      have h := U.tri a x b
      rw [U.swap a x] at h
      rcases le_total (d x a) (d x b) with hle|hle
      · rw [max_eq_right hle] at h
        exact ⟨a,mem_union_left _ ma,_,nu.bridge nv ma mb,by linarith⟩
      · rw [max_eq_left hle] at h
        exact ⟨b,mem_union_right _ mb,_,nu.bridge nv ma mb,by linarith⟩
    · rw [not_nonempty_iff_eq_empty.mp eb, union_empty]
      exact ⟨a,ma,u,nu,hu.trans (le_add_of_nonneg_right (nb.nonneg U.nn))⟩
  · rw [not_nonempty_iff_eq_empty.mp ea, empty_union] at hne ⊢
    obtain ⟨b,mb,v,nv,hv⟩ := ib hne
    exact ⟨b,mb,v,nv,hv.trans (le_add_of_nonneg_left (na.nonneg U.nn))⟩
theorem Net.drop (U : Ultra d) (x : X) (N : Net d S l) (hx : x ∈ S)
    (hne : (S.erase x).Nonempty) :
    ∃ p ∈ S.erase x, ∃ s, Net d (S.erase x) s ∧ s + d x p ≤ l := by
  induction N with
  | point a =>
    rw [mem_singleton.mp hx] at hne
    simp at hne
  | edge a b =>
    by_cases h : a = b
    · subst b
      simp at hx
      simp [hx] at hne
    rcases mem_insert.mp hx with e|e
    · subst x
      rw [erase_insert (by simpa using h : a ∉ ({b} : Finset X))]
      exact ⟨b,by simp,0,Net.point b,by simp⟩
    · rw [mem_singleton.mp e, Finset.pair_comm, erase_insert (by simpa using Ne.symm h : b ∉ ({a} : Finset X))]
      exact ⟨a, by simp,0,Net.point a,by simp [U.swap b a]⟩
  | @join A B a b z na nb za zb ia ib =>
    by_cases xa : x ∈ A
    · by_cases xb : x ∈ B
      · exact dropJoin U x na nb (ia xa) (ib xb) hne
      · have hz := mem_erase.mpr (show z ≠ x ∧ z ∈ A from ⟨fun e => xb (e ▸ zb), za⟩)
        obtain ⟨p,hp,u,nu,hu⟩ := ia xa ⟨z,hz⟩
        rw [erase_union, erase_eq_of_notMem xb]
        exact ⟨p,mem_union_left _ hp,_,nu.join nb hz zb,by linarith⟩
    · have xb := (mem_union.mp hx).resolve_left xa
      have hz := mem_erase.mpr (show z ≠ x ∧ z ∈ B from ⟨fun e => xa (e ▸ za), zb⟩)
      obtain ⟨p,hp,u,nu,hu⟩ := ib xb ⟨z,hz⟩
      rw [erase_union, erase_eq_of_notMem xa]
      exact ⟨p,mem_union_right _ hp,_,na.join nu za hz,by linarith⟩
theorem Ultra.insert_cost (U : Ultra b) {x y : X} (hx : x ∉ S) (hy : y ∈ S)
    (hmin : ∀ z ∈ S, b x y ≤ b x z) :
    span b (insert x S) = span b S + b x y := by
  apply le_antisymm (span_insert_le U.nn hy _)
  apply le_span (insert_nonempty _ _)
  intro r N
  have hne : ((insert x S).erase x).Nonempty := by
    rw [erase_insert hx]; exact ⟨y,hy⟩
  have h := N.drop U x (mem_insert_self _ _) hne
  rw [erase_insert hx] at h
  obtain ⟨p,hp,s,ns,hs⟩ := h
  exact (add_le_add (ns.span_le U.nn) (hmin p hp)).trans hs
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] [Fintype X] {d b : X → X → ℝ} {S T : Finset X}
structure Weights (d : X → X → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  swap : ∀ x y, d x y = d y x
def thresholds (d : X → X → ℝ) (x y : X) : Set ℝ :=
  {t | t = 0 ∨ ∃ S : Finset X, x ∈ S ∧ y ∉ S ∧ ∀ u ∈ S, ∀ v ∉ S, t ≤ d u v}
def bottle (d : X → X → ℝ) (x y : X) := sSup (thresholds d x y)
def marked (d : X → X → ℝ) (P : Finset X) := span (bottle d) P
omit [Fintype X] [DecidableEq X] in
theorem thresholds_zero (d : X → X → ℝ) (x y : X) : 0 ∈ thresholds d x y := Or.inl rfl
omit [Fintype X] [DecidableEq X] in
theorem Weights.thresholds_bound (W : Weights d) (x y : X) :
    d x y ∈ upperBounds (thresholds d x y) := by
  rintro t (rfl|⟨S,hx,hy,h⟩)
  · exact W.nn x y
  · exact h x hx y hy
omit [Fintype X] [DecidableEq X] in
theorem Weights.bottle_le (W : Weights d) (x y : X) : bottle d x y ≤ d x y :=
  csSup_le ⟨0,thresholds_zero _ _ _⟩ (W.thresholds_bound x y)
omit [Fintype X] [DecidableEq X] in
theorem Weights.bottle_nn (W : Weights d) (x y : X) : 0 ≤ bottle d x y :=
  le_csSup ⟨_,W.thresholds_bound x y⟩ (thresholds_zero _ _ _)
omit [Fintype X] [DecidableEq X] in
theorem Weights.cut (W : Weights d) {x y : X} {t : ℝ} (hx : x ∈ S) (hy : y ∉ S)
    (ht : ∀ u ∈ S, ∀ v ∉ S, t ≤ d u v) : t ≤ bottle d x y :=
  le_csSup ⟨_,W.thresholds_bound x y⟩ (Or.inr ⟨S,hx,hy,ht⟩)
theorem Weights.ultra (W : Weights d) : Ultra (bottle d) := by
  have rev : ∀ x y, bottle d x y ≤ bottle d y x := by
    intro x y
    apply csSup_le ⟨0, thresholds_zero _ _ _⟩
    rintro t (rfl|⟨S,hx,hy,h⟩)
    · exact W.bottle_nn _ _
    · apply W.cut (S := Sᶜ) (by simpa) (by simpa)
      intro u hu v hv
      rw [W.swap]
      exact h v (by simpa using hv) u (by simpa using hu)
  refine ⟨W.bottle_nn,fun x => le_antisymm ((W.bottle_le x x).trans_eq (W.self x))
    (W.bottle_nn _ _), fun x y => le_antisymm (rev x y) (rev y x), ?_⟩
  intro x y z
  apply csSup_le ⟨0,thresholds_zero _ _ _⟩
  rintro t (rfl|⟨S,hx,hz,h⟩)
  · exact le_max_of_le_left (W.bottle_nn _ _)
  · by_cases hy : y ∈ S
    · exact le_max_of_le_right (W.cut hy hz h)
    · exact le_max_of_le_left (W.cut hx hy h)
omit [DecidableEq X] in
theorem Weights.greatest (W : Weights d) (U : Ultra b) (h : ∀ x y, b x y ≤ d x y)
    (x y : X) : b x y ≤ bottle d x y := by
  rcases (U.nn x y).eq_or_lt with he|hp
  · rw [← he]; exact W.bottle_nn _ _
  let S := univ.filter (fun z => b x z < b x y)
  apply W.cut (S := S) (by simp [S,U.self,hp]) (by simp [S])
  intro u hu v hv
  have h1 : b x u < b x y := (mem_filter.mp hu).2
  have h2 : b x y ≤ b x v := le_of_not_gt (fun e => hv (mem_filter.mpr ⟨mem_univ _,e⟩))
  apply le_trans _ (h u v)
  have hc := h2.trans (U.tri x u v)
  exact (le_max_iff.mp hc).resolve_left (not_le_of_gt h1)
theorem Weights.strict (W : Weights d) (pos : ∀ x y, x ≠ y → 0 < d x y)
    (x y : X) (hxy : x ≠ y) : 0 < bottle d x y := by
  obtain ⟨z,hz,hmin⟩ := exists_min_image (univ.erase x) (d x)
    ⟨y,mem_erase.mpr ⟨hxy.symm,mem_univ y⟩⟩
  apply lt_of_lt_of_le (pos x z (ne_of_mem_erase hz).symm)
  apply W.cut (S := {x}) (by simp) (by simpa using hxy.symm)
  intro u hu v hv
  rw [mem_singleton.mp hu]
  exact hmin v (by simpa using hv)
omit [Fintype X] in
theorem Ultra.insert_mono (U : Ultra b) (x : X) (hs : S.Nonempty) :
    span b S ≤ span b (insert x S) := by
  by_cases hx : x ∈ S
  · rw [insert_eq_of_mem hx]
  obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hs
  rw [U.insert_cost hx hy hmin]
  exact le_add_of_nonneg_right (U.nn _ _)
omit [Fintype X] in
theorem Ultra.subset_mono (U : Ultra b) (hs : S.Nonempty) (hst : S ⊆ T) :
    span b S ≤ span b T := by
  have h : ∀ A : Finset X, span b S ≤ span b (S ∪ A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert x B _ ih =>
      rw [union_insert]
      exact ih.trans (U.insert_mono _ (hs.mono subset_union_left))
  simpa [union_eq_right.mpr hst] using h T
omit [Fintype X] in
theorem Ultra.strict_insert (U : Ultra b) (pos : ∀ x y, x ≠ y → 0 < b x y)
    {x : X} (hx : x ∉ S) (hs : S.Nonempty) :
    span b S < span b (insert x S) := by
  obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hs
  rw [U.insert_cost hx hy hmin]
  exact lt_add_of_pos_right _ (pos _ _ (by rintro rfl; contradiction))
theorem Weights.prim (W : Weights d) (hs : S.Nonempty) (hn : S ≠ univ) :
    ∃ x ∉ S, ∃ y ∈ S, bottle d x y = d x y ∧
      ∀ z ∈ S, bottle d x y ≤ bottle d x z := by
  have hc : Sᶜ.Nonempty := by
    by_contra h
    apply hn
    ext x; simp
    by_contra h'
    exact h ⟨x,by simpa using h'⟩
  obtain ⟨⟨x,y⟩,hp,hmin⟩ := exists_min_image (Sᶜ ×ˢ S) (fun p => d p.1 p.2)
    (hc.product hs)
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have h : ∀ z ∈ S, d x y ≤ bottle d x z := by
    intro z hz
    refine W.cut hx (by simpa using hz) ?_
    intro u hu v hv
    exact hmin (u,v) (mem_product.mpr ⟨hu, by simpa using hv⟩)
  exact ⟨x,by simpa using hx,y,hy,le_antisymm (W.bottle_le _ _) (h _ hy),
      fun z hz => (W.bottle_le _ _).trans (h z hz)⟩
theorem Weights.full (W : Weights d) (hX : (univ : Finset X).Nonempty) :
    marked d univ = span d univ := by
  apply le_antisymm (span_mono hX W.bottle_nn W.bottle_le)
  have step : ∀ S : Finset X, S.Nonempty → span d S ≤ span (bottle d) S →
      span d univ ≤ span (bottle d) univ := by
    suffices aux : ∀ n : ℕ, ∀ S : Finset X, Sᶜ.card = n → S.Nonempty →
        span d S ≤ span (bottle d) S → span d univ ≤ span (bottle d) univ from
      fun S hs h => aux _ S rfl hs h
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard hs hle
      by_cases he : S = univ
      · simpa [he] using hle
      obtain ⟨x,hx,y,hy,hxy,hm⟩ := W.prim hs he
      have hlt : (insert x S)ᶜ.card < n := by
        rw [← hcard]
        apply card_lt_card
        constructor
        · intro z hz
          simp at hz ⊢
          exact hz.2
        · intro h
          have h' := h (show x ∈ Sᶜ by simpa using hx)
          simp at h'
      apply ih _ hlt _ rfl (insert_nonempty _ _)
      rw [W.ultra.insert_cost hx hy hm,hxy]
      exact (span_insert_le W.nn hy x).trans (add_le_add hle le_rfl)
  obtain ⟨x,_⟩ := hX
  exact step {x} (singleton_nonempty _) (by rw [span_singleton W.nn,span_singleton W.bottle_nn])
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical
variable {X : Type*} [DecidableEq X] [Fintype X] {b d : X → X → ℝ}
def shift (b : X → X → ℝ) (δ : ℝ → ℝ) (t : ℝ) (x y : X) :=
  b x y + t * δ (b x y)
def Respects (b c : X → X → ℝ) : Prop :=
  ∀ x y u v, b x y ≤ b u v → c x y ≤ c u v
omit [DecidableEq X] [Fintype X] in
theorem shift_tendsto (b : X → X → ℝ) (δ : ℝ → ℝ) (x y : X) :
    Tendsto (fun t => shift b δ t x y) (𝓝 0) (𝓝 (b x y)) := by
  simpa [shift] using
    (tendsto_const_nhds (x := b x y)).add ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const (δ (b x y)))
omit [DecidableEq X] in
theorem shift_order (b : X → X → ℝ) (δ : ℝ → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Respects b (shift b δ t) := by
  unfold Respects
  refine eventually_all.mpr fun x => eventually_all.mpr fun y =>
    eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
  by_cases h : b x y ≤ b u v
  · rcases h.eq_or_lt with he|hl
    · exact Eventually.of_forall fun _ _ => by simp [shift,he]
    · exact ((shift_tendsto b δ x y).eventually_lt (shift_tendsto b δ u v) hl).mono
        fun _ hh _ => hh.le
  · exact Eventually.of_forall fun _ ht => (h ht).elim
omit [DecidableEq X] [Fintype X] in
theorem Ultra.shifted (U : Ultra b) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    {t : ℝ} (h : Respects b (GilbertPollak.shift b δ t)) :
    Ultra (GilbertPollak.shift b δ t) := by
  refine ⟨?_,fun x => by simp [GilbertPollak.shift,U.self,hz],
    fun x y => by simp [GilbertPollak.shift,U.swap x y], ?_⟩
  · intro x y
    have hh := h x x x y (by rw [U.self]; exact U.nn x y)
    simpa [GilbertPollak.shift,U.self,hz] using hh
  · intro x y z
    rcases le_max_iff.mp (U.tri x y z) with hab | hbc
    · exact le_max_of_le_left (h _ _ _ _ hab)
    · exact le_max_of_le_right (h _ _ _ _ hbc)
omit [Fintype X] in
theorem Ultra.span_midpoint (U : Ultra b) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    {t : ℝ} (hp : Respects b (shift b δ t)) (hm : Respects b (shift b δ (-t)))
    (P : Finset X) :
    span (shift b δ t) P + span (shift b δ (-t)) P = 2 * span b P := by
  have Up := U.shifted hz hp
  have Um := U.shifted hz hm
  induction P using Finset.induction_on with
  | empty =>
    have zero : ∀ e : X → X → ℝ, span e ∅ = 0 := by
      intro e
      have hh : {r | Net e ∅ r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact not_nonempty_empty h.vertices
      rw [span, hh, Real.sInf_empty]
    rw [zero, zero, zero, mul_zero, add_zero]
  | insert x S hx ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hS
      rw [Up.insert_cost hx hy (fun z hz' => hp _ _ _ _ (hmin z hz')),
          Um.insert_cost hx hy (fun z hz' => hm _ _ _ _ (hmin z hz')),
          U.insert_cost hx hy hmin]
      unfold GilbertPollak.shift at *
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hS]
      simp only [insert_empty_eq, span_singleton U.nn, span_singleton Up.nn, span_singleton Um.nn]
      norm_num
theorem Weights.stable (W : Weights d) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    (D : ℝ → X → X → ℝ) (wd : ∀ᶠ t in 𝓝 (0 : ℝ), Weights (D t))
    (lim : ∀ x y, Tendsto (fun t => D t x y) (𝓝 0) (𝓝 (d x y)))
    (support : ∀ x y, x ≠ y → d x y = bottle d x y →
      ∀ᶠ t in 𝓝 (0 : ℝ), d x y + t * δ (d x y) ≤ D t x y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y, shift (bottle d) δ t x y ≤ D t x y := by
  refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
  by_cases e : x = y
  · subst y
    exact wd.mono fun t wt => by simp [shift, W.ultra.self, hz, wt.self]
  rcases (W.bottle_le x y).eq_or_lt with he|hl
  · simpa only [shift, he] using support x y e he.symm
  · exact ((shift_tendsto (bottle d) δ x y).eventually_lt (lim x y) hl).mono fun _ h => h.le
omit [DecidableEq X] [Fintype X] in
theorem eventually_both {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 (0 : ℝ), p t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p t ∧ p (-t) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  exact hp.and (hn.eventually hp)
theorem Weights.marked_midpoint (W : Weights d) {δ : ℝ → ℝ} (hz : δ 0 = 0)
    (D : ℝ → X → X → ℝ) (wd : ∀ᶠ t in 𝓝 (0 : ℝ), Weights (D t))
    (lim : ∀ x y, Tendsto (fun t => D t x y) (𝓝 0) (𝓝 (d x y)))
    (support : ∀ x y, x ≠ y → d x y = bottle d x y →
      ∀ᶠ t in 𝓝 (0 : ℝ), d x y + t * δ (d x y) ≤ D t x y)
    (P : Finset X) (hP : P.Nonempty) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 2 * marked d P ≤ marked (D t) P + marked (D (-t)) P := by
  have h := eventually_both ((shift_order (bottle d) δ).and (wd.and (W.stable hz D wd lim support)))
  apply h.mono
  rintro t ⟨⟨p,wp,hp⟩,m,wm,hm⟩
  unfold marked
  rw [← W.ultra.span_midpoint hz p m P]
  exact add_le_add
    (span_mono hP (W.ultra.shifted hz p).nn (wp.greatest (W.ultra.shifted hz p) hp))
    (span_mono hP (W.ultra.shifted hz m).nn (wm.greatest (W.ultra.shifted hz m) hm))
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {E W X : Type*} [Fintype E] [AddCommGroup W] [Module ℝ W]
def levels (len : E → ℝ) : Finset ℝ := univ.image len
def level (len : E → ℝ) (e : E) : ↥(levels len) :=
  ⟨len e, mem_image_of_mem _ (mem_univ _)⟩
def residual (len : E → ℝ) (slope : E → W →ₗ[ℝ] ℝ) :
    (W × (↥(levels len) → ℝ)) →ₗ[ℝ] (E → ℝ) where
  toFun p e := slope e p.1 - p.2 (level len e)
  map_add' := by
    intro x y
    funext e
    simp
    ring
  map_smul' := by
    intro r p
    funext e
    simp [mul_sub]
theorem rank_count [FiniteDimensional ℝ W] (len : E → ℝ)
    (pos : ∀ e, 0 < len e) (slope : E → W →ₗ[ℝ] ℝ)
    (rigid : ∀ w : W, ∀ δ : ℝ → ℝ, δ 0 = 0 →
      (∀ e, slope e w = δ (len e)) → w = 0) :
    Module.finrank ℝ W + (levels len).card ≤ Fintype.card E := by
  have inj : Function.Injective (residual len slope) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨w,f⟩ h
    have eq : ∀ e, slope e w = f (level len e) :=
      fun e => sub_eq_zero.mp (congrFun h e)
    let δ : ℝ → ℝ := fun a => if ha : a ∈ levels len then f ⟨a,ha⟩ else 0
    have hz : δ 0 = 0 := by
      have hh : (0 : ℝ) ∉ levels len := by
        intro h0
        obtain ⟨e,_,he⟩ := mem_image.mp h0
        exact (pos e).ne' he
      simp [δ,hh]
    have hw := rigid w δ hz fun e => by
      rw [eq]
      have hmem : len e ∈ levels len := (level len e).property
      unfold δ
      rw [dite_eq_left hmem]
      rfl
    subst w
    have hf : f = 0 := by
      funext a
      obtain ⟨e,_,he⟩ := mem_image.mp a.property
      have h' : level len e = a := Subtype.ext he
      rw [← h', ← eq]
      exact map_zero _
    subst f
    rfl
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at h
theorem norm_support (p q : Plane) (hp : 0 < ‖p‖) (t : ℝ) :
    ‖p‖ + t * (⟪p,q⟫ / ‖p‖) ≤ ‖p + t • q‖ := by
  have h := real_inner_le_norm p (p + t • q)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  rw [← mul_div_assoc, add_div' _ _ _ hp.ne', div_le_iff₀ hp]
  linarith
variable [Fintype X]
def energy (p : X → Plane) := ∑ x, ‖p x‖^2
theorem energy_strict (p v : X → Plane) (hv : v ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    2 * energy p < energy (p + t • v) + energy (p + (-t) • v) := by
  have hx : ∃ x, v x ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨x,hx⟩ := hx
  have hs : 0 < ∑ i, 2 * ‖t • v i‖^2 :=
    sum_pos' (fun _ _ => by positivity)
      ⟨x,mem_univ _,mul_pos (by norm_num) (sq_pos_of_pos
        (norm_pos_iff.mpr (smul_ne_zero ht hx)))⟩
  have he : energy (p + t • v) + energy (p + (-t) • v) =
      2 * energy p + ∑ i, 2 * ‖t • v i‖^2 := by
    unfold energy
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,neg_smul,← sub_eq_add_neg,
      norm_sub_sq_real,norm_add_sq_real]
    ring
  rw [he]
  exact lt_add_of_pos_right _ hs
def edgeSlope (p : X → Plane) (v : W →ₗ[ℝ] (X → Plane)) (x y : X) : W →ₗ[ℝ] ℝ where
  toFun w := ⟪p x - p y, v w x - v w y⟫ / ‖p x - p y‖
  map_add' := by
    intro a b
    rw [map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm, inner_add_right, add_div]
  map_smul' := by
    intro a w
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right,
      RingHom.id_apply, smul_eq_mul, mul_div_assoc]
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {X E W : Type*} [DecidableEq X] [Fintype X] [Fintype E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
structure ActiveGraph (d : X → X → ℝ) (E : Type*) where
  src : E → X
  dst : E → X
  positive : ∀ e, 0 < d (src e) (dst e)
  active : ∀ e, d (src e) (dst e) = bottle d (src e) (dst e)
  covers : ∀ x y, x ≠ y → d x y = bottle d x y →
    ∃ e, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)
variable {d : X → X → ℝ} {P : Finset X}
def ActiveGraph.len (G : ActiveGraph d E) (e : E) := d (G.src e) (G.dst e)
structure ExtremalFamily (d : X → X → ℝ) (P : Finset X) (G : ActiveGraph d E)
    (W : Type*) [AddCommGroup W] [Module ℝ W] where
  weights : Weights d
  p : X → Plane
  v : W →ₗ[ℝ] (X → Plane)
  inj : Function.Injective v
  D : W → ℝ → X → X → ℝ
  regular : ∀ w, ∀ᶠ t in 𝓝 (0:ℝ), Weights (D w t)
  cont : ∀ w x y, Tendsto (fun t => D w t x y) (𝓝 0) (𝓝 (d x y))
  straight : ∀ e, ‖p (G.src e) - p (G.dst e)‖ = G.len e
  develops : ∀ w, ∀ᶠ t in 𝓝 (0:ℝ), ∀ e,
    ‖(p + t • v w) (G.src e) - (p + t • v w) (G.dst e)‖ ≤ D w t (G.src e) (G.dst e)
  best : ∀ w, ∀ᶠ t in 𝓝 (0:ℝ),
    marked (D w t) P ≤ marked d P ∧
    (marked (D w t) P = marked d P → energy (p + t • v w) ≤ energy p)
namespace ExtremalFamily
variable {G : ActiveGraph d E} (F : ExtremalFamily d P G W)
def slope (e : E) : W →ₗ[ℝ] ℝ := edgeSlope F.p F.v (G.src e) (G.dst e)
omit [Fintype E] [FiniteDimensional ℝ W] in
theorem support (w : W) (e : E) :
    ∀ᶠ t in 𝓝 (0:ℝ), G.len e + t * F.slope e w ≤ F.D w t (G.src e) (G.dst e) := by
  apply (F.develops w).mono
  intro t ht
  have hp := G.positive e
  change 0 < G.len e at hp
  rw [← F.straight e] at hp ⊢
  apply (norm_support _ (F.v w (G.src e) - F.v w (G.dst e)) hp t).trans
  have h := ht e
  rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub] at h
  exact h
omit [Fintype E] [FiniteDimensional ℝ W] in
theorem all_support (w : W) (δ : ℝ → ℝ) (matchLevel : ∀ e, F.slope e w = δ (G.len e))
    (x y : X) (hne : x ≠ y) (he : d x y = bottle d x y) :
    ∀ᶠ t in 𝓝 (0:ℝ), d x y + t * δ (d x y) ≤ F.D w t x y := by
  obtain ⟨e,he⟩ := G.covers x y hne he
  have hs := F.support w e
  simp only [matchLevel,ActiveGraph.len] at hs
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hs
  · apply (hs.and (F.regular w)).mono
    rintro t ⟨hl,hw⟩
    rw [F.weights.swap, hw.swap]
    exact hl
omit [Fintype E] [FiniteDimensional ℝ W] in
theorem rigid (hp : P.Nonempty) (w : W) (δ : ℝ → ℝ) (hz : δ 0 = 0)
    (matchLevel : ∀ e, F.slope e w = δ (G.len e)) : w = 0 := by
  by_contra hw
  have hmid := F.weights.marked_midpoint hz (F.D w) (F.regular w) (F.cont w)
    (F.all_support w δ matchLevel) P hp
  have h := hmid.and (eventually_both (F.best w))
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,hm,⟨hp',ep⟩,hm',em⟩ := (hne.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have hpE := ep (by linarith only [hm,hp',hm'])
  have hmE := em (by linarith only [hm,hp',hm'])
  have hv : F.v w ≠ 0 := fun e => hw (F.inj (e.trans (map_zero F.v).symm))
  exact (not_le_of_gt (energy_strict F.p (F.v w) hv ht)) (by linarith only [hpE,hmE])
include F in
theorem dimension (hp : P.Nonempty) :
    Module.finrank ℝ W + (levels G.len).card ≤ Fintype.card E :=
  rank_count G.len G.positive F.slope (F.rigid hp)
include F in
theorem saturation [Nonempty E] (hp : P.Nonempty)
    (hdim : 2 * Fintype.card X - 4 ≤ Module.finrank ℝ W)
    (hedge : Fintype.card E ≤ 2 * Fintype.card X - 3) :
    Fintype.card E = 2 * Fintype.card X - 3 ∧ ∃ a : ℝ, 0 < a ∧ ∀ e, G.len e = a := by
  have h := F.dimension hp
  obtain ⟨e⟩ := ‹Nonempty E›
  have hl : 0 < (levels G.len).card := card_pos.mpr ⟨_,(level G.len e).property⟩
  have he : (levels G.len).card = 1 := by omega
  obtain ⟨a,ha⟩ := card_eq_one.mp he
  have hlen : ∀ i, G.len i = a := by
    intro i
    exact mem_singleton.mp (ha ▸ (level G.len i).property : G.len i ∈ ({a} : Finset ℝ))
  exact ⟨by omega,a,(show 0 < G.len e from G.positive e).trans_eq (hlen e), hlen⟩
end ExtremalFamily
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V X E W : Type*} [DecidableEq V] [Fintype V] [DecidableEq X]
  [Fintype E] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
omit [Fintype E] in
theorem ActiveGraph.bottle_bound {d : V → V → ℝ} (G : ActiveGraph d E) (hd : Weights d)
    {a : ℝ} (ha : 0 < a) (he : ∀ e, G.len e = a) (x y : V) :
    bottle d x y ≤ a := by
  apply csSup_le ⟨0,thresholds_zero _ _ _⟩
  rintro t (rfl|⟨S,hx,hy,hcut⟩)
  · exact ha.le
  · have hs : S ≠ univ := by intro h; exact hy (h.symm ▸ mem_univ y)
    obtain ⟨u,hu,v,hv,heq,_⟩ := hd.prim ⟨x,hx⟩ hs
    have hne : u ≠ v := by rintro rfl; contradiction
    obtain ⟨i,hi⟩ := G.covers u v hne heq.symm
    have hl := he i
    unfold ActiveGraph.len at hl
    have ht := hcut v hv u hu
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ht.trans_eq ((hd.swap _ _).trans hl)
    · exact ht.trans_eq hl
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X]
inductive Rooted (d : X → X → ℝ) : X → Finset X → ℝ → Prop where
  | leaf (r : X) : Rooted d r {r} 0
  | stem (r : X) {s S l} : Rooted d s S l → Rooted d r S (d r s + l)
  | fork {r P Q l k} : Rooted d r P l → Rooted d r Q k → Rooted d r (P ∪ Q) (l+k)
variable {r x y : X} {P Q S T : Finset X} {l k : ℝ} {d : X → X → ℝ}
theorem Rooted.graft (N : Rooted d r S l) (M : Rooted d x T k) (hx : x ∈ S) :
    Rooted d r (S ∪ T) (l+k) := by
  induction N with
  | leaf a =>
    rw [mem_singleton.mp hx] at M
    simpa using (Rooted.leaf a).fork M
  | stem u h ih =>
    rw [add_assoc]
    exact .stem u (ih hx)
  | @fork z A B a b hA hB iA iB =>
    rcases mem_union.mp hx with ha|hb
    · rw [show A ∪ B ∪ T = A ∪ T ∪ B by ac_rfl, add_right_comm a b k]
      exact (iA ha).fork hB
    · rw [union_assoc, add_assoc]
      exact hA.fork (iB hb)
theorem Net.rooted (N : Net d S l) (symm : ∀ x y, d x y = d y x) (hr : r ∈ S) :
    Rooted d r S l := by
  induction N generalizing r with
  | point a =>
    rw [mem_singleton.mp hr]
    exact Rooted.leaf _
  | edge a b =>
    rcases mem_insert.mp hr with e|e
    · subst r
      simpa using (Rooted.leaf (d := d) a).fork (Rooted.stem a (Rooted.leaf b))
    · rw [mem_singleton.mp e, symm a b, Finset.pair_comm]
      simpa using (Rooted.leaf (d := d) b).fork (Rooted.stem b (Rooted.leaf a))
  | @join A B a b z _ _ ha hb ia ib =>
    rcases mem_union.mp hr with hr|hr
    · exact (ia hr).graft (ib hb) ha
    · rw [union_comm,add_comm]
      exact (ib hr).graft (ia ha) hb
theorem Rooted.net (N : Rooted d r S l) : ∃ T, r ∈ T ∧ S ⊆ T ∧ Net d T l := by
  induction N with
  | leaf a => exact ⟨{a},by simp,Subset.rfl,Net.point _⟩
  | @stem a b S l _ ih =>
    obtain ⟨T,hb,hS,M⟩ := ih
    exact ⟨{a,b} ∪ T,by simp,hS.trans subset_union_right,(Net.edge a b).join M (by simp) hb⟩
  | @fork a A B l k _ _ ia ib =>
    obtain ⟨U,hu,hA,M⟩ := ia
    obtain ⟨V,hv,hB,N⟩ := ib
    exact ⟨_,mem_union_left V hu,union_subset_union hA hB,M.join N hu hv⟩
theorem Rooted.nn (N : Rooted d r S l) (hd : ∀ u v, 0 ≤ d u v) : 0 ≤ l := by
  obtain ⟨_,_,_,hn⟩ := N.net
  exact hn.nonneg hd
private theorem inter_union_sdiff (A B : Finset X) : (A ∩ B) ∪ (A \ B) = A := by
  ext z; simp; tauto
theorem Rooted.trim (N : Rooted d r S l) (hd : ∀ u v, 0 ≤ d u v)
    (hp : P.Nonempty) (sub : P ⊆ S) : ∃ k ≤ l, Rooted d r P k := by
  induction N generalizing P with
  | leaf a =>
    have h : P = {a} := eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hp,fun z hz => mem_singleton.mp (sub hz)⟩
    exact ⟨0,le_rfl, h.symm ▸ Rooted.leaf _⟩
  | @stem a b S l _ ih =>
    obtain ⟨k,hk,h⟩ := ih hp sub
    exact ⟨_,add_le_add le_rfl hk,Rooted.stem a h⟩
  | @fork a A B l k na nb ia ib =>
    by_cases h : P ⊆ A
    · obtain ⟨_,hr,hn⟩ := ia hp h
      exact ⟨_,hr.trans (le_add_of_nonneg_right (nb.nn hd)),hn⟩
    by_cases g : P ⊆ B
    · obtain ⟨_,hr,hn⟩ := ib hp g
      exact ⟨_,hr.trans (le_add_of_nonneg_left (na.nn hd)),hn⟩
    obtain ⟨x,hx,hxa⟩ := not_subset.mp h
    obtain ⟨y,hy,hyb⟩ := not_subset.mp g
    have hu : (P ∩ A).Nonempty :=
      ⟨y,mem_inter.mpr ⟨hy,(mem_union.mp (sub hy)).resolve_right hyb⟩⟩
    have hv : (P \ A).Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,hxa⟩⟩
    have hsub : P \ A ⊆ B := fun z hz =>
      (mem_union.mp (sub (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2
    obtain ⟨_,hu',nu⟩ := ia hu inter_subset_right
    obtain ⟨_,hv',nv⟩ := ib hv hsub
    exact ⟨_,add_le_add hu' hv', by simpa [inter_union_sdiff] using nu.fork nv⟩
structure Partition (P : Finset X) where
  left : Finset X
  right : Finset X
  cover : left ∪ right = P
  apart : Disjoint left right
  first : left.Nonempty
  second : right.Nonempty
theorem Partition.smaller (p : Partition P) :
    p.left.card < P.card ∧ p.right.card < P.card := by
  have hc := card_union_of_disjoint p.apart
  rw [p.cover] at hc
  have hl := card_pos.mpr p.first
  have hr := card_pos.mpr p.second
  omega
variable [PseudoMetricSpace X]
def Branch (r : X) (P : Finset X) (l : ℝ) : Prop :=
  ∃ (p : Partition P) (o : X) (a b : ℝ),
    Rooted dist o p.left a ∧ Rooted dist o p.right b ∧ dist r o + a + b ≤ l
theorem Branch.weaken (h : Branch r P l) (hle : l ≤ k) : Branch r P k := by
  obtain ⟨p,o,a,b,ma,mb,hs⟩ := h
  exact ⟨p,o,a,b,ma,mb,hs.trans hle⟩
theorem Rooted.first_branch (N : Rooted dist r S l) (hn : 2 ≤ P.card)
    (sub : P ⊆ S) : Branch r P l := by
  have hd : ∀ x y : X, 0 ≤ dist x y := fun _ _ => dist_nonneg
  induction N with
  | leaf a =>
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  | @stem u v S l _ ih =>
    obtain ⟨p,o,a,b,ma,mb,hs⟩ := ih sub
    exact ⟨p,o,a,b,ma,mb,by linarith [dist_triangle u v o]⟩
  | @fork u A B a b na nb ia ib =>
    by_cases ha : P ⊆ A
    · exact (ia ha).weaken (le_add_of_nonneg_right (nb.nn hd))
    by_cases hb : P ⊆ B
    · exact (ib hb).weaken (le_add_of_nonneg_left (na.nn hd))
    obtain ⟨x,hx,hxa⟩ := not_subset.mp ha
    obtain ⟨y,hy,hyb⟩ := not_subset.mp hb
    have hu : (P ∩ A).Nonempty :=
      ⟨y,mem_inter.mpr ⟨hy,(mem_union.mp (sub hy)).resolve_right hyb⟩⟩
    have hv : (P \ A).Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,hxa⟩⟩
    have hsub : P \ A ⊆ B := fun z hz =>
      (mem_union.mp (sub (mem_sdiff.mp hz).1)).resolve_left (mem_sdiff.mp hz).2
    obtain ⟨s,hs,ns⟩ := na.trim hd hu inter_subset_right
    obtain ⟨t,ht,nt⟩ := nb.trim hd hv hsub
    have dis : Disjoint (P ∩ A) (P \ A) := by
      exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
    refine ⟨⟨P ∩ A, P \ A, inter_union_sdiff _ _, dis, hu, hv⟩,u,s,t,ns,nt,?_⟩
    rw [dist_self,zero_add]
    exact add_le_add hs ht
theorem steiner_branch (h : 2 ≤ P.card) (M : Net dist S l)
    (his : insert r P ⊆ S) : Branch r P l :=
  (M.rooted dist_comm (his (mem_insert_self _ _))).first_branch h (subset_insert _ _ |>.trans his)
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical
variable {X : Type*} [DecidableEq X] {P Q : Finset X}
theorem Partition.sub (p : Partition P) : p.left ∪ p.right ⊆ P := by
  exact le_of_eq p.cover
instance (P : Finset X) : Finite (Partition P) := by
  let f : Partition P → ↥P.powerset × ↥P.powerset := fun p =>
    (⟨p.left, mem_powerset.mpr (subset_union_left.trans p.sub)⟩,
     ⟨p.right,mem_powerset.mpr (subset_union_right.trans p.sub)⟩)
  apply Finite.of_injective f
  rintro ⟨a,b,_,_,_,_⟩ ⟨c,d,_,_,_,_⟩ h
  have ha : a = c := congrArg (fun z => z.1.val) h
  have hb : b = d := congrArg (fun z => z.2.val) h
  subst c d
  rfl
variable [PseudoMetricSpace X] {x y : X} {l : ℝ}
def rootedCost (P : Finset X) (x : X) := steiner dist (insert x P)
theorem Rooted.bound (N : Rooted dist x P l) : rootedCost P x ≤ l := by
  obtain ⟨T,hx,hP,hN⟩ := N.net
  exact hN.steiner_le (fun _ _ => dist_nonneg) (insert_subset hx hP)
theorem rooted_nonneg (P : Finset X) (x : X) : 0 ≤ rootedCost P x :=
  le_steiner (insert_nonempty _ _) fun _ _ _ N => N.nonneg fun _ _ => dist_nonneg
theorem rooted_move (P : Finset X) (x y : X) :
    rootedCost P x ≤ rootedCost P y + dist x y := by
  rw [← sub_le_iff_le_add]
  apply le_steiner (insert_nonempty _ _)
  intro Q k hQ M
  rw [sub_le_iff_le_add]
  have h := M.join (Net.edge x y) (z := y) (hQ (by simp)) (by simp)
  apply h.steiner_le fun _ _ => dist_nonneg
  exact insert_subset (by simp) (((subset_insert _ _).trans hQ).trans subset_union_left)
theorem rooted_continuous (P : Finset X) : Continuous (rootedCost P) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  simp only [NNReal.coe_one, one_mul, abs_le]
  constructor <;> linarith [rooted_move P x y,rooted_move P y x,dist_comm x y]
theorem rooted_singleton (x y : X) : rootedCost {y} x = dist x y := by
  apply le_antisymm
  · exact (Net.edge x y).steiner_le (fun _ _ => dist_nonneg) Subset.rfl
  · apply le_steiner (insert_nonempty _ _)
    intro Q l incl N
    exact N.diameter _ (incl (by simp)) _ (incl (by simp))
def Partition.price (p : Partition P) (r z : X) :=
  dist r z + rootedCost p.left z + rootedCost p.right z
theorem Partition.price_continuous (p : Partition P) (r : X) : Continuous (p.price r) :=
  ((continuous_const.dist continuous_id).add (rooted_continuous p.left)).add
    (rooted_continuous p.right)
theorem Partition.stem_le (p : Partition P) (r z : X) : dist r z ≤ p.price r z := by
  unfold Partition.price
  linarith [rooted_nonneg p.left z,rooted_nonneg p.right z]
omit [PseudoMetricSpace X] in
theorem Partition.nonempty (hn : 2 ≤ P.card) : Nonempty (Partition P) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  obtain ⟨y,hy,hne⟩ := exists_mem_ne hn x
  exact ⟨⟨{x},P.erase x,by simpa using insert_erase hx,
    by simp, singleton_nonempty _, ⟨y,mem_erase.mpr ⟨hne,hy⟩⟩⟩⟩
variable [ProperSpace X]
theorem Partition.min_site (p : Partition P) (r : X) :
    ∃ z, ∀ w, p.price r z ≤ p.price r w := by
  have hpos : 0 ≤ p.price r r := dist_nonneg.trans (p.stem_le r r)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall r (p.price r r)).exists_isMinOn
    ⟨r, mem_closedBall_self hpos⟩ (p.price_continuous r).continuousOn
  refine ⟨z,fun w => ?_⟩
  by_cases hw : w ∈ closedBall r (p.price r r)
  · exact hz hw
  · rw [mem_closedBall, dist_comm] at hw
    exact (hz (mem_closedBall_self hpos)).trans ((le_of_not_ge hw).trans (p.stem_le r w))
theorem first_min (hn : 2 ≤ P.card) (r : X) :
    ∃ (p : Partition P) (z : X), ∀ (q : Partition P) (w : X), p.price r z ≤ q.price r w := by
  let : Fintype (Partition P) := Fintype.ofFinite _
  let := Partition.nonempty hn
  choose site hs using fun p : Partition P => p.min_site r
  obtain ⟨p,_,hp⟩ := exists_min_image univ (fun p : Partition P => p.price r (site p)) univ_nonempty
  exact ⟨p,site p,fun q w => (hp q (mem_univ _)).trans (hs q w)⟩
omit [ProperSpace X] in
theorem Branch.lower {r : X} (N : Branch r P l) {p : Partition P} {z : X}
    (h : ∀ (q : Partition P) (w : X), p.price r z ≤ q.price r w) :
    p.price r z ≤ l := by
  obtain ⟨q,w,a,b,ma,mb,hw⟩ := N
  exact (h q w).trans ((add_le_add (add_le_add le_rfl ma.bound) mb.bound).trans hw)
theorem rooted_attained (hP : P.Nonempty) (r : X) :
    Rooted dist r P (rootedCost P r) := by
  induction P using Finset.strongInductionOn generalizing r
  · rename_i P ih
    by_cases hn : 2 ≤ P.card
    · obtain ⟨p,z,hmin⟩ := first_min hn r
      have ha : p.left ⊂ P := ssubset_iff_of_subset
        (show p.left ⊆ P from subset_union_left.trans p.sub) |>.mpr (by
          obtain ⟨x,hx⟩ := p.second
          exact ⟨x, p.sub (mem_union_right p.left hx),
            fun h => disjoint_left.mp p.apart h hx⟩)
      have hb : p.right ⊂ P := ssubset_iff_of_subset
        (show p.right ⊆ P from subset_union_right.trans p.sub) |>.mpr (by
          obtain ⟨x,hx⟩ := p.first
          exact ⟨x,p.sub (mem_union_left p.right hx),
            fun h => disjoint_left.mp p.apart hx h⟩)
      have hr := Rooted.stem r ((ih _ ha p.first z).fork (ih _ hb p.second z))
      rw [p.cover, ← add_assoc] at hr
      have he : rootedCost P r = p.price r z := by
        apply le_antisymm hr.bound
        apply le_steiner (insert_nonempty _ _)
        intro T k incl N
        exact (steiner_branch hn N incl).lower hmin
      rw [he]
      exact hr
    · have hpos := card_pos.mpr hP
      obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
      rw [rooted_singleton]
      simpa using Rooted.stem r (Rooted.leaf (d := dist) y)
theorem steiner_attained (hP : P.Nonempty) : ∃ T, P ⊆ T ∧ Net dist T (steiner dist P) := by
  obtain ⟨x,hx⟩ := hP
  obtain ⟨T,_,ht,N⟩ := (rooted_attained (show P.Nonempty from ⟨x,hx⟩) x).net
  exact ⟨T,ht,by simpa [rootedCost,insert_eq_of_mem hx] using N⟩
theorem steiner_recursion (hn : 2 ≤ P.card) (r : X) :
    ∃ (p : Partition P) (z : X), rootedCost P r = p.price r z ∧
      ∀ (q : Partition P) (w : X), rootedCost P r ≤ q.price r w := by
  obtain ⟨p,z,hmin⟩ := first_min hn r
  have N := Rooted.stem r ((rooted_attained p.first z).fork (rooted_attained p.second z))
  rw [p.cover,← add_assoc] at N
  have he : rootedCost P r = p.price r z := by
    refine le_antisymm N.bound ?_
    apply le_steiner (insert_nonempty _ _)
    intro T l incl M
    exact (steiner_branch hn M incl).lower hmin
  exact ⟨p,z,he, fun q w => he.le.trans (hmin q w)⟩
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V X : Type*} [DecidableEq V] [Fintype V] [DecidableEq X]
omit [Fintype V] in
theorem Ultra.change {b c : V → V → ℝ} (U : Ultra b) (C : Ultra c)
    {ε : ℝ} (h : ∀ i j, c i j ≤ b i j + ε) (P : Finset V) (hp : P.Nonempty) :
    span c P ≤ span b P + (P.card - 1 : ℝ) * ε := by
  induction P using Finset.induction_on with
  | empty => exact (not_nonempty_empty hp).elim
  | insert x S hx ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨y,hy,hmin⟩ := exists_min_image S (b x) hs
      rw [U.insert_cost hx hy hmin,card_insert_of_notMem hx, Nat.cast_add,Nat.cast_one]
      exact (span_insert_le C.nn hy x).trans (by linarith [ih hs,h x y])
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [span_singleton U.nn,span_singleton C.nn]
omit [Fintype V] [DecidableEq V] in
theorem Weights.bottle_change {b c : V → V → ℝ} (B : Weights b) (_C : Weights c)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, c i j ≤ b i j + ε) (i j : V) :
    bottle c i j ≤ bottle b i j + ε := by
  apply csSup_le ⟨0,thresholds_zero _ _ _⟩
  rintro t (rfl|⟨S,hi,hj,ht⟩)
  · exact add_nonneg (B.bottle_nn i j) hε
  · rw [← sub_le_iff_le_add]
    apply B.cut hi hj
    intro x hx y hy
    linarith [ht x hx y hy,h x y]
theorem Weights.marked_change {b c : V → V → ℝ} (B : Weights b) (C : Weights c)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i j, c i j ≤ b i j + ε) (P : Finset V) (hp : P.Nonempty) :
    marked c P ≤ marked b P + (P.card - 1 : ℝ) * ε :=
  B.ultra.change C.ultra (B.bottle_change C hε h) P hp
variable [PseudoMetricSpace X]
def induced (p : V → X) (i j : V) := dist (p i) (p j)
omit [Fintype V] [DecidableEq V] [DecidableEq X] in
theorem induced_weights (p : V → X) : Weights (induced p) :=
  ⟨fun _ _ => dist_nonneg,fun _ => dist_self _,fun _ _ => dist_comm _ _⟩
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical
section Compactness
variable {V : Type*} [Fintype V]
end Compactness
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X] [ProperSpace X]
  {A B C P Q : Finset X} {r : X}
theorem steiner_mono (hA : A.Nonempty) (h : A ⊆ B) : steiner dist A ≤ steiner dist B := by
  obtain ⟨_,hb,N⟩ := steiner_attained (hA.mono h)
  exact N.steiner_le (fun _ _ => dist_nonneg) (h.trans hb)
theorem steiner_join (ha : r ∈ A) (hb : r ∈ B) :
    steiner dist (A ∪ B) ≤ steiner dist A + steiner dist B := by
  obtain ⟨_,sa,M⟩ := steiner_attained (show A.Nonempty from ⟨r,ha⟩)
  obtain ⟨_,sb,N⟩ := steiner_attained (show B.Nonempty from ⟨r,hb⟩)
  exact (M.join N (sa ha) (sb hb)).steiner_le (fun _ _ => dist_nonneg) (union_subset_union sa sb)
theorem rooted_join (A B : Finset X) (r : X) :
    rootedCost (A ∪ B) r ≤ rootedCost A r + rootedCost B r := by
  unfold rootedCost
  have h := steiner_join (mem_insert_self r A) (mem_insert_self r B)
  rwa [insert_union,union_insert,insert_idem] at h
theorem rooted_pair (A B : Finset X) (r z : X) :
    rootedCost (A ∪ B) r ≤ dist r z + rootedCost A z + rootedCost B z := by
  linarith [rooted_move (A ∪ B) r z, rooted_join A B z]
omit [ProperSpace X] in
theorem rooted_empty (r : X) : rootedCost ∅ r = 0 := by
  refine le_antisymm ?_ (rooted_nonneg _ _)
  exact (Net.point r).steiner_le (fun _ _ => dist_nonneg) (by simp)
def HasRay (z : X) (P : Finset X) (y : X) : Prop :=
  z ≠ y ∧ ∃ A B : Finset X, A ∪ B = P ∧
    dist z y + rootedCost A y + rootedCost B z ≤ rootedCost P z
omit [ProperSpace X] in
theorem HasRay.stem {z y : X} (hne : z ≠ y)
    (h : dist z y + rootedCost P y ≤ rootedCost P z) : HasRay z P y :=
  ⟨hne,P,∅,union_empty _,by simpa [rooted_empty]⟩
omit [ProperSpace X] in
theorem HasRay.here {z y : X} (hne : z ≠ y) : HasRay z {y} y :=
  .stem hne (by simp [rooted_singleton])
theorem HasRay.left {z y : X} (ray : HasRay z A y)
    (tight : rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z) :
    HasRay z (A ∪ B) y := by
  obtain ⟨hn,C,D,rfl,hl⟩ := ray
  exact ⟨hn,C,D ∪ B,(union_assoc _ _ _).symm,by linarith [rooted_join D B z]⟩
theorem ray_exists (hp : P.Nonempty) (hr : r ∉ P) : ∃ y, HasRay r P y := by
  induction P using Finset.strongInductionOn
  rename_i P ih
  by_cases hn : 2 ≤ P.card
  · obtain ⟨p,z,he,_⟩ := steiner_recursion hn r
    by_cases hz : r = z
    · subst z
      have hs : p.left ⊆ P := subset_union_left.trans p.sub
      obtain ⟨y,hy⟩ := ih p.left (ssubset_iff_of_subset hs |>.mpr (by
        obtain ⟨x,hx⟩ := p.second
        exact ⟨x,p.sub (mem_union_right _ hx),fun h => disjoint_left.mp p.apart h hx⟩))
          p.first (fun h => hr (hs h))
      simp only [Partition.price,dist_self,zero_add] at he
      have ht : rootedCost p.left r + rootedCost p.right r ≤ rootedCost (p.left ∪ p.right) r :=
        he.ge.trans_eq (congrArg (fun Q => rootedCost Q r) p.cover.symm)
      exact ⟨y,by simpa only [p.cover] using hy.left ht⟩
    · refine ⟨z,HasRay.stem hz ?_⟩
      have h := rooted_join p.left p.right z
      rw [p.cover] at h
      rw [he,Partition.price]
      linarith
  · have := card_pos.mpr hp
    obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
    exact ⟨y,HasRay.here (by simpa using hr)⟩
theorem HasRay.compare {z u v : X} (hu : HasRay z A u) (hv : HasRay z B v)
    (tight : rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z) (w : X) :
    dist z u + dist z v ≤ dist z w + dist w u + dist w v := by
  obtain ⟨_,C,D,rfl,h1⟩ := hu
  obtain ⟨_,F,G,rfl,h2⟩ := hv
  rw [show (C ∪ D) ∪ (F ∪ G) = (C ∪ F) ∪ (D ∪ G) by ac_rfl] at tight
  linarith only [h1,h2,tight,rooted_join (C ∪ F) (D ∪ G) z,rooted_join D G z,
    rooted_pair C F z w,rooted_move C w u,rooted_move F w v]
theorem tight_left {z : X}
    (h : rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z) :
    rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z := by
  linarith only [h,rooted_join (A ∪ B) C z]
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
def unit (z u : Plane) := ‖u-z‖⁻¹ • (u-z)
theorem unit_norm {z u : Plane} (h : z ≠ u) : ‖unit z u‖ = 1 := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
theorem arm_decompose {z u : Plane} (h : z ≠ u) : u - z = dist z u • unit z u := by
  rw [dist_comm,dist_eq_norm,unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr h.symm)),one_smul]
private theorem sq_linear {x b : ℝ} (hb : 0 < b) (t q s : ℝ)
    (he : x^2 = b^2 - 2 * (t * q) + t^2 * s) :
    x ≤ b - t * (b⁻¹ * q) + t^2 * (s / (2*b)) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  have heq : 2*b*(b-t*(b⁻¹*q)+t^2*(s/(2*b))) = 2*b^2 - 2*t*q+t^2*s := by
    field_simp
  rw [heq]
  nlinarith [sq_nonneg (x-b)]
theorem arm_error {z u : Plane} (h : z ≠ u) (v : Plane) (t : ℝ) :
    dist (z + t • v) u ≤ dist z u - t * ⟪unit z u,v⟫ +
      t^2 * (‖v‖^2 / (2 * dist z u)) := by
  have hp : 0 < ‖u-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [dist_comm _ u,dist_comm z u,dist_eq_norm,dist_eq_norm,← sub_sub,unit,real_inner_smul_left]
  have he := norm_sub_sq_real (u-z) (t • v)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at he
  exact sq_linear hp t _ _ he
theorem equilibrium {a b c : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a,b⟫ ≤ -(1/2 : ℝ)) (hac : ⟪a,c⟫ ≤ -(1/2 : ℝ))
    (hbc : ⟪b,c⟫ ≤ -(1/2 : ℝ)) :
    ⟪a,b⟫ = -(1/2 : ℝ) ∧ a+b+c = 0 := by
  have hs := norm_add_sq_real (a+b) c
  rw [norm_add_sq_real a b,inner_add_left,ha,hb,hc] at hs
  have hn := sq_nonneg ‖a+b+c‖
  refine ⟨by linarith, norm_eq_zero.mp ?_⟩
  nlinarith
theorem no_four_rays {a b c d : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a,b⟫ ≤ -(1/2 : ℝ)) (hac : ⟪a,c⟫ ≤ -(1/2 : ℝ))
    (hbc : ⟪b,c⟫ ≤ -(1/2 : ℝ)) (had : ⟪a,d⟫ ≤ -(1/2 : ℝ))
    (hbd : ⟪b,d⟫ ≤ -(1/2 : ℝ)) (hcd : ⟪c,d⟫ ≤ -(1/2 : ℝ)) :
    False := by
  have he := (equilibrium ha hb hc hab hac hbc).2
  have hz : ⟪a+b+c,d⟫ = 0 := by rw [he,inner_zero_left]
  rw [inner_add_left,inner_add_left] at hz
  linarith
variable {A B C D : Finset Plane} {z a b c : Plane}
end GilbertPollak
end
noncomputable section
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
def cross (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun v := u 0 * v 1 - u 1 * v 0
  map_add' := by intro x y; simp; ring
  map_smul' := by intro c x; simp; ring
theorem cross_self (u : Plane) : cross u u = 0 := by
  change u 0 * u 1 - u 1 * u 0 = 0
  ring
theorem cross_identity (u v : Plane) :
    (cross u v)^2 + ⟪u,v⟫^2 = ‖u‖^2 * ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  change (u 0 * v 1 - u 1 * v 0)^2 + _ = _
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring
theorem cross_ne {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ⟪a,b⟫ = -(1/2 : ℝ)) : cross b a ≠ 0 := by
  have he := cross_identity b a
  rw [real_inner_comm a b, ha,hb,h] at he
  intro hz
  rw [hz] at he
  norm_num at he
theorem parallel {a v : Plane} (ha : ‖a‖ = 1) (h : cross a v = 0) :
    v = ⟪a,v⟫ • a := by
  have hc := cross_identity a v
  rw [ha,h] at hc
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := norm_sub_sq_real v (⟪a,v⟫ • a)
  rw [real_inner_smul_right, real_inner_comm a v,norm_smul,
    Real.norm_eq_abs,ha,mul_one,sq_abs] at he
  nlinarith only [he,hc]
theorem stem_linear {r y : Plane} (hne : r ≠ y) (a b : Plane)
    (h : cross (unit r y) (b-a) = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), dist (r+t • a) (y+t • b) =
      dist r y + t * ⟪unit r y,b-a⟫ := by
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), 0 < dist r y + t * ⟪unit r y,b-a⟫ := by
    have hc : ContinuousAt (fun t : ℝ => dist r y + t * ⟪unit r y,b-a⟫) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact continuousAt_const.eventually_lt hc (by simpa using dist_pos.mpr hne)
  apply hp.mono
  intro t ht
  have e : y+t • b - (r+t • a) = (dist r y + t * ⟪unit r y,b-a⟫) • unit r y := by
    rw [add_sub_add_comm,← smul_sub,arm_decompose hne,add_smul,mul_smul]
    exact congrArg (fun v => dist r y • unit r y + t • v) (parallel (unit_norm hne) h)
  rw [dist_comm,dist_eq_norm,e,norm_smul,unit_norm hne,mul_one,Real.norm_eq_abs,abs_of_pos ht]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
def intersectLines (a b : Plane) (f g : W →ₗ[ℝ] Plane) : W →ₗ[ℝ] Plane where
  toFun w := f w + (cross b (g w - f w) / cross b a) • a
  map_add' := by
    intro w u
    rw [map_add,map_add,add_sub_add_comm,map_add,add_div,add_smul]
    abel
  map_smul' := by
    intro r w
    rw [map_smul,map_smul,← smul_sub,map_smul, RingHom.id_apply, smul_eq_mul,
      mul_div_assoc, mul_smul, smul_add]
theorem lines_left (a b : Plane) (f g : W →ₗ[ℝ] Plane) (w : W) :
    cross a (f w - intersectLines a b f g w) = 0 := by
  change cross a (f w - (f w + _ • a)) = 0
  rw [map_sub,map_add,map_smul,cross_self,smul_zero,add_zero,sub_self]
theorem lines_right (a b : Plane) (f g : W →ₗ[ℝ] Plane) (w : W) (hn : cross b a ≠ 0) :
    cross b (g w - intersectLines a b f g w) = 0 := by
  change cross b (g w - (f w + (cross b (g w - f w) / cross b a) • a)) = 0
  rw [map_sub,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,map_sub]
  ring
def change (r y : Plane) (f g : W →ₗ[ℝ] Plane) : W →ₗ[ℝ] ℝ :=
  (innerₗ Plane (unit r y)).comp (g-f)
end GilbertPollak
end
noncomputable section
end
noncomputable section
namespace GilbertPollak.Grid
open Finset Filter Topology
open scoped Classical
abbrev Site := ℤ × ℤ
def tent (u v : ℝ) : ℝ :=
  max 0 (1 - max |u| (max |v| |u+v|))
def hat (x y : ℝ) (s : Site) := tent (x - s.1) (y - s.2)
def weight (S : Finset Site) (x y : ℝ) := ∑ s ∈ S, hat x y s
theorem tent_flip (x y : ℝ) : tent (-x) (-y) = tent x y := by
  unfold tent
  rw [← neg_add,abs_neg,abs_neg,abs_neg]
theorem tent_face (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) (i j : ℤ) :
    tent (x-i) (y-j) =
      (if i = 0 ∧ j = 0 then 1-x-y else 0) +
      (if i = 1 ∧ j = 0 then x else 0) + (if i = 0 ∧ j = 1 then y else 0) := by
  by_cases a : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := a
    simp [tent,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (add_nonneg hx hy),
      max_eq_right (show y ≤ x+y by linarith),max_eq_right (show x ≤ x+y by linarith),
      max_eq_right (by linarith : 0 ≤ 1-(x+y))]
    ring
  by_cases b : i = 1 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := b
    have e : y ≤ 1-x := by linarith
    have f : |x - 1 + y| ≤ 1-x := abs_le.mpr ⟨by linarith, by linarith⟩
    norm_num [tent,abs_of_nonneg hy,abs_of_nonpos (show x-1 ≤ 0 by linarith)]
    rw [max_eq_left (max_le (by linarith) (by linarith)),max_eq_right (by linarith)]
    ring
  by_cases c : i = 0 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := c
    have f : |x + (y-1)| ≤ 1-y := abs_le.mpr ⟨by linarith, by linarith⟩
    norm_num [tent,abs_of_nonneg hx,abs_of_nonpos (show y-1 ≤ 0 by linarith)]
    rw [max_eq_left f,
      max_eq_right (by linarith : x ≤ 1 - y),max_eq_right (by linarith)]
    ring
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right c,zero_add,zero_add,tent]
  refine max_eq_left (sub_nonpos.mpr (le_of_not_gt ?_))
  intro he
  simp only [max_lt_iff, abs_lt] at he
  have hi : (-1:ℤ) < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
  have hj : (-1:ℤ) < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have hij : i + j < 2 := by exact_mod_cast (show (i:ℝ) + j < 2 by linarith)
  omega
def Up (m n : ℤ) (x y : ℝ) : Prop :=
  (m:ℝ) ≤ x ∧ (n:ℝ) ≤ y ∧ x+y ≤ m + (n:ℝ) + 1
theorem hat_up {x y : ℝ} {m n : ℤ} (h : Up m n x y) (s : Site) :
    hat x y s =
      (if s = (m,n) then 1-(x-m)-(y-n) else 0) +
      (if s = (m+1,n) then x-m else 0) + (if s = (m,n+1) then y-n else 0) := by
  rcases s with ⟨i,j⟩
  rcases h with ⟨a,b,c⟩
  have he := tent_face (x-m) (y-n) (by linarith) (by linarith)
    (by linarith) (i-m) (j-n)
  rw [Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at he
  simp only [hat,Prod.mk.injEq,sub_eq_iff_eq_add, zero_add, add_comm (1:ℤ)] at he ⊢
  exact he
def mask (S : Finset Site) (s : Site) : ℝ := if s ∈ S then 1 else 0
theorem weight_up {x y : ℝ} {m n : ℤ} (h : Up m n x y) (S : Finset Site) :
    weight S x y = mask S (m,n)*(1-(x-m)-(y-n)) +
       mask S (m+1,n)*(x-m) + mask S (m,n+1)*(y-n) := by
  unfold weight
  simp_rw [hat_up h]
  rw [sum_add_distrib,sum_add_distrib]
  simp [mask,ite_mul]
theorem control_up {x y X Y : ℝ} {m n : ℤ} (hp : Up m n x y) (hq : Up m n X Y)
    (S : Finset Site) :
    3 * (weight S X Y - weight S x y)^2 ≤
      4 * ((X-x)^2 + (X-x)*(Y-y) + (Y-y)^2) := by
  have he : weight S X Y - weight S x y =
      (mask S (m+1,n) - mask S (m,n)) * (X-x) +
      (mask S (m,n+1) - mask S (m,n)) * (Y-y) := by
    rw [weight_up hp,weight_up hq]
    ring
  rw [he]
  simpa only [mask,decide_eq_true_eq] using face_square (decide ((m,n) ∈ S))
    (decide ((m+1,n) ∈ S)) (decide ((m,n+1) ∈ S)) (X-x) (Y-y)
theorem weight_flip (S : Finset Site) (x y : ℝ) :
    weight (S.image Neg.neg) (-x) (-y) = weight S x y := by
  rw [weight,weight,sum_image (fun _ _ _ _ e => neg_injective e)]
  apply sum_congr rfl
  intro s _
  simp only [hat,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
  rw [show -x - -(s.1 : ℝ) = -(x - s.1) by ring, show -y - -(s.2 : ℝ) = -(y - s.2) by ring, tent_flip]
theorem integer_sides (x : ℝ) :
    ∀ᶠ X in 𝓝 x, ∀ k : ℤ, ((k:ℝ) ≤ X → (k:ℝ) ≤ x) ∧ (X ≤ (k:ℝ) → x ≤ (k:ℝ)) := by
  have h1 := Int.lt_floor_add_one x
  have h2 := Int.ceil_lt_add_one x
  apply ((eventually_lt_nhds h1).and
    (eventually_gt_nhds (show (⌈x⌉:ℝ) - 1 < x by linarith))).mono
  rintro X ⟨u,v⟩ k
  constructor
  · intro h
    have hk : k < ⌊x⌋ + 1 := by exact_mod_cast (h.trans_lt u)
    exact Int.le_floor.mp (by omega)
  · intro h
    have hk : ⌈x⌉ - 1 < k := by exact_mod_cast (v.trans_le h)
    exact Int.ceil_le.mp (by omega)
theorem nearby (S : Finset Site) {x y : ℝ} {f g : Plane → ℝ} {p : Plane}
    (hf : Tendsto f (𝓝 p) (𝓝 x)) (hg : Tendsto g (𝓝 p) (𝓝 y)) :
    ∀ᶠ q in 𝓝 p, 3 * (weight S (f q) (g q) - weight S x y)^2 ≤
      4 * ((f q - x)^2 + (f q - x)*(g q - y) + (g q - y)^2) := by
  have hh := (hf.eventually (integer_sides x)).and
    ((hg.eventually (integer_sides y)).and ((hf.add hg).eventually (integer_sides (x+y))))
  apply hh.mono
  rintro q ⟨u,v,w⟩
  let m := ⌊f q⌋
  let n := ⌊g q⌋
  have a : (m:ℝ) ≤ f q := Int.floor_le _
  have b : (n:ℝ) ≤ g q := Int.floor_le _
  have c : f q < (m:ℝ)+1 := Int.lt_floor_add_one _
  have d : g q < (n:ℝ)+1 := Int.lt_floor_add_one _
  specialize w (m+n+1)
  push_cast at w
  by_cases e : f q + g q ≤ m + (n:ℝ) + 1
  · exact control_up (m := m) (n := n) ⟨(u m).1 a,(v n).1 b,w.2 e⟩ ⟨a,b,e⟩ S
  · have u' := (u (m+1)).2
    have v' := (v (n+1)).2
    push_cast at u' v'
    have h₁ : Up (-(m+1)) (-(n+1)) (-x) (-y) := by
      unfold Up; push_cast
      exact ⟨by linarith [u' c.le],by linarith [v' d.le],by linarith [w.1 (le_of_not_ge e)]⟩
    have h₂ : Up (-(m+1)) (-(n+1)) (-(f q)) (-(g q)) := by
      unfold Up; push_cast; constructor <;> [linarith; constructor <;> linarith]
    have h := control_up h₁ h₂ (S.image Neg.neg)
    rw [weight_flip,weight_flip] at h
    linarith only [h]
end GilbertPollak.Grid
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
theorem segment_comparison (f : Plane → ℝ) (hc : Continuous f)
    (localBound : ∀ p, ∀ᶠ q in 𝓝 p, f p - f q ≤ dist p q) (x y : Plane) :
    f y - f x ≤ dist x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  let z := fun t : ℝ => x + t • (y-x)
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  let g := fun t => f (z t) - t * r
  have hg : Continuous g := (hc.comp hz).sub (continuous_id.mul continuous_const)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hg.continuousOn
  have h0 : t = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne ht.1 (Ne.symm hne)
    have h₁ := ((hz.tendsto t).eventually (localBound (z t))).and (eventually_gt_nhds hp)
    have h₂ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    obtain ⟨s,hs,hb,hs'⟩ := (h₂.and (h₁.filter_mono nhdsWithin_le_nhds)).exists
    have hst : g s ≤ g t := hm (show s ∈ Set.Icc (0:ℝ) 1 from ⟨hs'.le,hs.le.trans ht.2⟩)
    have he : dist (z t) (z s) = (t-s) * dist x y := by
      unfold z
      rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hs),dist_comm x y,dist_eq_norm]
    unfold g at hst
    rw [he] at hb
    linarith only [hst,hb,mul_pos (sub_pos.mpr hs) (sub_pos.mpr hr)]
  have he : g 1 ≤ g 0 := h0 ▸ (show g 1 ≤ g t from hm (Set.right_mem_Icc.mpr (by norm_num)))
  simp [g,z] at he
  linarith
variable {V X : Type*} [Fintype V] [DecidableEq X] {d : X → X → ℝ} {S : Finset X}
    {r : X} {l c : ℝ}
theorem Rooted.gain (N : Rooted d r S l) (hc : 0 ≤ c)
    (μ : X → V → ℝ) (h : ∀ x y U, c * (mass (μ y) U - mass (μ x) U) ≤ d x y) :
    ∃ f : V → ℝ, (∀ x ∈ S, ∀ i, μ x i ≤ f i) ∧ (∀ i, μ r i ≤ f i) ∧ c * ((∑ i, f i) - ∑ i, μ r i) ≤ l := by
  induction N with
  | leaf a =>
    exact ⟨μ a,by simp,fun _ => le_rfl,by simp⟩
  | @stem a b S l _ ih =>
    obtain ⟨f,hf,hfr,cf⟩ := ih
    refine ⟨fun i => max (f i) (μ a i),fun x hx i => le_max_of_le_left (hf x hx i),
      fun _ => le_max_right _ _,?_⟩
    have hsub := h a b (univ.filter (fun i => μ a i < μ b i))
    have hbound : ∑ i, max (f i) (μ a i) ≤
        (∑ i, f i) + (∑ i, μ a i) - (∑ i, μ b i) +
        (mass (μ b) (univ.filter (fun i => μ a i < μ b i)) -
          mass (μ a) (univ.filter (fun i => μ a i < μ b i))) := by
      unfold mass
      rw [← sum_sub_distrib (s := univ.filter _),sum_filter,← sum_add_distrib,
        ← sum_sub_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      split <;> apply max_le <;> linarith [hfr i]
    linarith only [cf,hsub,mul_le_mul_of_nonneg_left hbound hc]
  | @fork z A B a b _ _ ia ib =>
    obtain ⟨f,hf,hfr,cf⟩ := ia
    obtain ⟨g,hg,hgr,cg⟩ := ib
    refine ⟨fun i => max (f i) (g i),?_,fun i => le_max_of_le_left (hfr i),?_⟩
    · intro x hx i
      rcases mem_union.mp hx with hx|hx
      · exact le_max_of_le_left (hf x hx i)
      · exact le_max_of_le_right (hg x hx i)
    · have hsum : ∑ i, max (f i) (g i) ≤ (∑ i, f i) + (∑ i, g i) - ∑ i, μ z i := by
        rw [← sum_add_distrib,← sum_sub_distrib]
        apply sum_le_sum
        intro i _
        exact max_le (by linarith [hgr i]) (by linarith [hfr i])
      linarith only [cf,cg,mul_le_mul_of_nonneg_left hsum hc]
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology Grid
open scoped Classical RealInnerProductSpace
structure GridFrame (a : ℝ) where
  pos : 0 < a
  u : Plane → ℝ
  v : Plane → ℝ
  cu : Continuous u
  cv : Continuous v
  metric : ∀ p q, dist p q ^ 2 = a^2 *
    ((u p - u q)^2 + (u p - u q)*(v p - v q) + (v p - v q)^2)
variable {a : ℝ}
theorem GridFrame.control (G : GridFrame a) (S : Finset Site) (p q : Plane) :
    ratio * a * (weight S (G.u q) (G.v q) - weight S (G.u p) (G.v p)) ≤ dist p q := by
  let f := fun x => ratio * a * weight S (G.u x) (G.v x)
  have hc : Continuous f := by
    refine continuous_const.mul (continuous_finsetSum _ (fun j _ => ?_))
    have hu := G.cu.sub (continuous_const (y := (j.1:ℝ)))
    have hv := G.cv.sub (continuous_const (y := (j.2:ℝ)))
    exact continuous_const.max (continuous_const.sub (hu.abs.max (hv.abs.max (hu.add hv).abs)))
  rw [mul_sub]
  apply segment_comparison f hc
  intro x
  apply (nearby S (G.cu.tendsto x) (G.cv.tendsto x)).mono
  intro y he
  apply le_of_sq_le_sq _ dist_nonneg
  unfold f
  rw [← mul_sub,mul_pow,mul_pow,ratio_sq,dist_comm x y,G.metric,
    ← neg_sub (weight S (G.u y) (G.v y)) (weight S (G.u x) (G.v x)), neg_sq]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a)]
theorem Grid.hat_at (s t : Site) : hat s.1 s.2 t = if s = t then 1 else 0 := by
  rcases s with ⟨i,j⟩
  rcases t with ⟨k,l⟩
  have he := hat_up (x := (i:ℝ)) (y := (j:ℝ)) (m := i) (n := j)
    ⟨le_rfl,le_rfl,by linarith⟩ (k,l)
  simpa [eq_comm] using he
variable {V : Type*} [Fintype V] [DecidableEq V]
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Grid
open scoped Classical RealInnerProductSpace
theorem decompose (u v w : Plane) (h : cross u v ≠ 0) :
    w = (cross w v / cross u v) • u + (cross u w / cross u v) • v := by
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;>
    simp [cross] <;> ring
theorem frame_exists {a : ℝ} (ha : 0 < a) (A B C : Plane)
    (ab : dist A B = a) (ac : dist A C = a) (bc : dist B C = a) :
    ∃ G : GridFrame a, G.u A = 0 ∧ G.v A = 0 ∧ G.u B = 1 ∧ G.v B = 0 ∧
      G.u C = 0 ∧ G.v C = 1 := by
  let b := B-A
  let c := C-A
  have hb : ‖b‖ = a := by rw [← ab,dist_comm,dist_eq_norm]
  have hc : ‖c‖ = a := by rw [← ac,dist_comm,dist_eq_norm]
  have hd : ‖b-c‖ = a := by unfold b c; rw [sub_sub_sub_cancel_right,← dist_eq_norm,bc]
  have hi : ⟪b,c⟫ = a^2 / 2 := by
    have e := norm_sub_sq_real b c
    rw [hb,hc,hd] at e
    linarith
  have hcr : cross b c ≠ 0 := by
    have h := cross_identity b c
    rw [hb,hc,hi] at h
    intro he
    rw [he] at h
    linarith only [h,pow_pos ha 4]
  let u := fun x => cross (x-A) c / cross b c
  let v := fun x => cross b (x-A) / cross b c
  have hu : Continuous u := by unfold u; simp only [cross,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop
  have hv : Continuous v := by unfold v; exact ((cross b).continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)).div_const _
  have hs : ∀ x, x-A = (u x) • b + (v x) • c := fun x => decompose b c (x-A) hcr
  refine ⟨⟨ha,u,v,hu,hv,?_⟩,?_⟩
  · intro p q
    have he : p-q = (u p-u q) • b + (v p-v q) • c := by
      conv_lhs => rw [← sub_sub_sub_cancel_right p q A,hs p,hs q]
      rw [add_sub_add_comm,sub_smul,sub_smul]
    rw [dist_eq_norm,he,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
      sq_abs,sq_abs,hb,hc,hi]
    ring
  · have h0 : cross (0:Plane) c = 0 := by simp [cross]
    change u A = _ ∧ v A = _ ∧ u B = _ ∧ v B = _ ∧ u C = _ ∧ v C = _
    have hB : B-A = b := rfl
    have hC : C-A = c := rfl
    simp only [u,v,hB,hC,sub_self,h0,map_zero,cross_self,div_self hcr,zero_div,and_self]
end GilbertPollak
end
noncomputable section
end
noncomputable section
end
noncomputable section
namespace GilbertPollak
open Finset Grid
open scoped Classical RealInnerProductSpace
private theorem turn60 {x y u v : ℝ} (h : x^2+x*y+y^2 = 1)
    (k : u^2+u*v+v^2 = 1)
    (l : (x-u)^2+(x-u)*(y-v)+(y-v)^2 = 1) :
    (u = -y ∧ v = x+y) ∨ (u = x+y ∧ v = -x) := by
  have hd : (2*x+y)*u+(x+2*y)*v = 1 := by linarith
  have ht : (x*v-y*u)^2 = 1 := by
    have hc : ((2*x+y)*u+(x+2*y)*v)^2 + 3*(x*v-y*u)^2 =
        4*(x^2+x*y+y^2)*(u^2+u*v+v^2) := by ring
    rw [hd,h,k] at hc
    linarith
  have hu : 2*u = x-(x+2*y)*(x*v-y*u) := by
    linear_combination x*hd - 2*u*h
  have hv : 2*v = y+(2*x+y)*(x*v-y*u) := by
    linear_combination y*hd - 2*v*h
  rcases sq_eq_one_iff.mp ht with hh|hh
  · rw [hh] at hu hv
    exact .inl ⟨by linarith, by linarith⟩
  · rw [hh] at hu hv
    exact .inr ⟨by linarith, by linarith⟩
namespace GridFrame
variable {a : ℝ} (G : GridFrame a) {A B C : Plane}
def site (x : Plane) : Prop := ∃ i j : ℤ, G.u x = i ∧ G.v x = j
theorem unit_step (h : dist A B = a) :
    (G.u B-G.u A)^2 + (G.u B-G.u A)*(G.v B-G.v A) + (G.v B-G.v A)^2 = 1 := by
  apply mul_left_cancel₀ (sq_pos_of_pos G.pos).ne'
  rw [← G.metric,dist_comm,h,mul_one]
theorem complete (hA : G.site A) (hB : G.site B)
    (ab : dist A B = a) (ac : dist A C = a) (bc : dist B C = a) :
    G.site C := by
  have e := G.unit_step (A := C) (B := B) ((dist_comm _ _).trans bc)
  rw [← sub_sub_sub_cancel_right (G.u B) (G.u C) (G.u A),
      ← sub_sub_sub_cancel_right (G.v B) (G.v C) (G.v A)] at e
  have h := turn60 (G.unit_step ab) (G.unit_step ac) e
  obtain ⟨i,j,hi,hj⟩ := hA
  obtain ⟨k,l,hk,hl⟩ := hB
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨i-(l-j),j+(k-i)+(l-j),?_,?_⟩ <;> push_cast <;> linarith
  · refine ⟨i+(k-i)+(l-j),j-(k-i),?_,?_⟩ <;> push_cast <;> linarith
end GridFrame
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]
inductive Triangles (f : ℕ → V) : ℕ → ℕ → Finset (V × V) → Prop where
  | side (i : ℕ) : Triangles f i (i+1) {(f i,f (i+1))}
  | split {i j k L R} (left : Triangles f i j L) (right : Triangles f j k R) :
      Triangles f i k (insert (f i,f k) (L ∪ R))
structure BoundaryOrder [Fintype V] (d : V → V → ℝ) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  disjoint : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    d (f i) (f k) = bottle d (f i) (f k) →
    d (f j) (f l) ≠ bottle d (f j) (f l)
namespace Triangles
variable {f : ℕ → V} {i j : ℕ} {E : Finset (V × V)}
theorem pos (T : Triangles f i j E) : i < j := by
  induction T with
  | side => omega
  | split _ _ hl hr => exact hl.trans hr
theorem base (T : Triangles f i j E) : (f i,f j) ∈ E := by
  cases T <;> simp
theorem count (T : Triangles f i j E) : E.card ≤ 2*(j-i)-1 := by
  induction T with
  | side => simp
  | @split i j k L R left right hl hr =>
    have := left.pos
    have := right.pos
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right (card_union_le L R) _).trans
      (by omega))
theorem develop {a : ℝ} (p : V → Plane) (G : GridFrame a) (T : Triangles f i j E)
    (len : ∀ e ∈ E, induced p e.1 e.2 = a)
    (li : G.site (p (f i))) (lj : G.site (p (f j))) :
    ∀ k, i ≤ k → k ≤ j → G.site (p (f k)) := by
  induction T with
  | side i =>
    intro k h1 h2
    rcases (by omega : k = i ∨ k = i+1) with rfl|rfl <;> assumption
  | @split i j k L R left right hl hr =>
    have ll : ∀ e ∈ L, induced p e.1 e.2 = a :=
      fun e he => len e (mem_insert_of_mem (mem_union_left R he))
    have lr : ∀ e ∈ R, induced p e.1 e.2 = a :=
      fun e he => len e (mem_insert_of_mem (mem_union_right L he))
    have hj : G.site (p (f j)) := by
      have e1 : dist (p (f i)) (p (f k)) = a := len (f i,f k) (mem_insert_self _ _)
      have e2 : dist (p (f i)) (p (f j)) = a := ll (f i,f j) left.base
      have e3 : dist (p (f j)) (p (f k)) = a := lr (f j,f k) right.base
      exact G.complete li lj e1 e2 ((dist_comm _ _).trans e3)
    intro t ht hk
    rcases le_total t j with h|h
    · exact hl ll li hj t ht h
    · exact hr lr hj lj t h hk
theorem frame {a : ℝ} (ha : 0 < a) (p : V → Plane) (T : Triangles f i j E)
    (len : ∀ e ∈ E, induced p e.1 e.2 = a) (hn : i + 1 < j) :
    ∃ G : GridFrame a, ∀ k, i ≤ k → k ≤ j → G.site (p (f k)) := by
  apply (show (∃ G : GridFrame a, G.site (p (f i)) ∧ G.site (p (f j))) → _ from
    fun ⟨G,hi,hj⟩ => ⟨G,T.develop p G len hi hj⟩)
  induction T with
  | side => omega
  | @split i j k L R left right _ _ =>
    have e1 : dist (p (f i)) (p (f k)) = a := len (f i,f k) (mem_insert_self _ _)
    have e2 : dist (p (f i)) (p (f j)) = a :=
      len (f i,f j) (mem_insert_of_mem (mem_union_left R left.base))
    have e3 : dist (p (f j)) (p (f k)) = a :=
      len (f j,f k) (mem_insert_of_mem (mem_union_right L right.base))
    obtain ⟨G,h0,k0,h1,k1,h2,k2⟩ := frame_exists ha _ _ _ e1 e2 ((dist_comm _ _).trans e3)
    exact ⟨G,⟨0,0,by simpa using h0,by simpa using k0⟩,
      ⟨1,0,by simpa using h1,by simpa using k1⟩⟩
end Triangles
namespace BoundaryOrder
variable [Fintype V] {d : V → V → ℝ} (B : BoundaryOrder d)
theorem complete (a b : ℕ) (hab : a < b) (hb : b < Fintype.card V) :
    ∃ E, Triangles B.f a b E ∧
      ∀ i j, a ≤ i → i < j → j ≤ b →
        d (B.f i) (B.f j) = bottle d (B.f i) (B.f j) → (B.f i, B.f j) ∈ E := by
  by_cases h : a + 1 = b
  · subst b
    refine ⟨_, .side _, ?_⟩
    intro i j hi hij hj _
    rw [show i = a by omega, show j = a+1 by omega]
    simp
  let S := (Ioo a b).filter (fun j => j = a+1 ∨ d (B.f a) (B.f j) = bottle d (B.f a) (B.f j))
  have hs : S.Nonempty := ⟨a+1,mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,.inl rfl⟩⟩
  let k := S.max' hs
  obtain ⟨hk,he⟩ := mem_filter.mp (show k ∈ S from max'_mem _ _)
  have ⟨hak,hkb⟩ := mem_Ioo.mp hk
  obtain ⟨L,tl,hl⟩ := complete a k hak (hkb.trans hb)
  obtain ⟨R,tr,hr⟩ := complete k b hkb hb
  refine ⟨_, .split tl tr, ?_⟩
  intro i j hai hij hjb e
  by_cases hj : j ≤ k
  · exact mem_insert_of_mem (mem_union_left _ (hl _ _ hai hij hj e))
  by_cases hi : k ≤ i
  · exact mem_insert_of_mem (mem_union_right _ (hr _ _ hi hij hjb e))
  by_cases h0 : a = i
  · subst i
    by_cases h1 : j = b
    · subst j; exact mem_insert_self _ _
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_Ioo.mpr ⟨hij,by omega⟩,.inr e⟩
    exact (hj (le_max' _ _ hjS)).elim
  exact (B.disjoint a i k j (by omega) (by omega) (by omega) (by omega)
    (he.resolve_left (by omega)) e).elim
termination_by b-a
decreasing_by
  · exact Nat.sub_lt_sub_right hak.le hkb
  · exact Nat.sub_lt_sub_left hab hak
end BoundaryOrder
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {d : V → V → ℝ} {i : V} {p : V → Plane}
theorem BoundaryOrder.cover (B : BoundaryOrder d) (W : Weights d)
    (hn : 2 ≤ Fintype.card V) :
    ∃ E, Triangles B.f 0 (Fintype.card V - 1) E ∧
      ∀ x y, x ≠ y → d x y = bottle d x y → (x,y) ∈ E ∨ (y,x) ∈ E := by
  obtain ⟨E,he,h⟩ := B.complete 0 (Fintype.card V - 1) (by omega) (by omega)
  refine ⟨E,he,?_⟩
  intro x y hxy hact
  obtain ⟨j,hj,rfl⟩ := B.covers x
  obtain ⟨k,hk,rfl⟩ := B.covers y
  rcases lt_or_gt_of_ne (show j ≠ k by rintro rfl; contradiction) with e|e
  · exact .inl (h j k (by omega) e (by omega) hact)
  · rw [W.swap, W.ultra.swap] at hact
    exact .inr (h k j (by omega) e (by omega) hact)
end GilbertPollak
end
noncomputable section
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V A B X Y Z : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype V] [Fintype A] [Fintype B]
  {d : V → V → ℝ} {a : A → A → ℝ} {b : B → B → ℝ}
  {D : X → X → ℝ} {E : Y → Y → ℝ} {F : Z → Z → ℝ}
def AllMarks (D : X → X → ℝ) (v : V → X) : Prop :=
  ∀ P : Finset V, P.Nonempty →
    ratio * marked (fun i j => D (v i) (v j)) P ≤ steiner D (P.image v)
omit [Fintype V] [DecidableEq V] [DecidableEq X] in
theorem Weights.pullback (W : Weights D) (v : V → X) :
    Weights (fun i j => D (v i) (v j)) :=
  ⟨fun _ _ => W.nn _ _,fun _ => W.self _,fun _ _ => W.swap _ _⟩
theorem Weights.marked_map (W : Weights d) (U : Weights a) (f : A → V)
    (h : ∀ i j, d (f i) (f j) ≤ a i j) {P : Finset A} (hp : P.Nonempty) :
    marked d (P.image f) ≤ marked a P := by
  let c := fun i j => bottle d (f i) (f j)
  have hc : Ultra c := ⟨fun _ _ => W.bottle_nn _ _,fun _ => W.ultra.self _,
    fun _ _ => W.ultra.swap _ _,fun _ _ _ => W.ultra.tri _ _ _⟩
  apply span_map f hp W.bottle_nn
  exact fun i _ j _ => U.greatest hc (fun x y => (W.bottle_le _ _).trans (h x y)) i j
omit [Fintype V] in
theorem marked_nonneg (W : Weights d) {P : Finset V} (hp : P.Nonempty) : 0 ≤ marked d P :=
  le_span hp fun _ N => N.nonneg W.bottle_nn
theorem marked_union (W : Weights d) (U : Weights a) (T : Weights b)
    (i : A → V) (j : B → V)
    (hi : ∀ x y, d (i x) (i y) ≤ a x y) (hj : ∀ x y, d (j x) (j y) ≤ b x y)
    {P : Finset V} {Q : Finset A} {R : Finset B}
    (hp : P.Nonempty) (hq : Q.Nonempty) (hr : R.Nonempty)
    (hc : P ⊆ Q.image i ∪ R.image j)
    (meet : P ⊆ Q.image i ∨ P ⊆ R.image j ∨ ∃ z, z ∈ Q.image i ∧ z ∈ R.image j) :
    marked d P ≤ marked a Q + marked b R := by
  have ha := W.marked_map U i hi hq
  have hb := W.marked_map T j hj hr
  rcases meet with h|h|⟨z,hz,hz'⟩
  · exact (W.ultra.subset_mono hp h).trans (ha.trans (le_add_of_nonneg_right (marked_nonneg T hr)))
  · exact (W.ultra.subset_mono hp h).trans (hb.trans (le_add_of_nonneg_left (marked_nonneg U hq)))
  · exact (W.ultra.subset_mono hp hc).trans
      ((span_join W.bottle_nn hz hz').trans (add_le_add ha hb))
theorem Net.project_pair (f : X → Y) (g : X → Z)
    (proj : ∀ x y, E (f x) (f y) + F (g x) (g y) ≤ D x y)
    {Q : Finset X} {r : ℝ} (N : Net D Q r) :
    ∃ s t, Net E (Q.image f) s ∧ Net F (Q.image g) t ∧ s+t ≤ r := by
  induction N with
  | point x =>
    exact ⟨0,0,by simpa using Net.point (d := E) (f x),
      by simpa using Net.point (d := F) (g x),by simp⟩
  | edge x y =>
    exact ⟨_,_,by simpa using Net.edge (d := E) (f x) (f y),
      by simpa using Net.edge (d := F) (g x) (g y),proj x y⟩
  | @join S T r u z _ _ hz hz' ih ih' =>
    obtain ⟨s,t,ns,nt,h⟩ := ih
    obtain ⟨x,y,nx,ny,k⟩ := ih'
    rw [image_union,image_union]
    exact ⟨s+x,t+y,ns.join nx (mem_image_of_mem f hz) (mem_image_of_mem f hz'),
      nt.join ny (mem_image_of_mem g hz) (mem_image_of_mem g hz'),by linarith⟩
theorem point_gluing (W : Weights D) (U : Weights E) (T : Weights F)
    {v : V → X} {u : A → Y} {w : B → Z}
    (left : AllMarks E u) (right : AllMarks F w)
    (f : X → Y) (g : X → Z) (proj : ∀ x y, E (f x) (f y) + F (g x) (g y) ≤ D x y)
    (i : A → V) (j : B → V)
    (hi : ∀ x y, D (v (i x)) (v (i y)) ≤ E (u x) (u y))
    (hj : ∀ x y, D (v (j x)) (v (j y)) ≤ F (w x) (w y))
    (r : V → A) (s : V → B) (hr : ∀ x, f (v x) = u (r x)) (hs : ∀ x, g (v x) = w (s x))
    (z : V) (seam : ∀ x, (i (r x) = x ∧ j (s x) = z) ∨ (i (r x) = z ∧ j (s x) = x)) :
    AllMarks D v := by
  intro P hp
  have lm (x : V) (hx : x ∈ P) : i (r x) ∈ (P.image r).image i :=
    mem_image_of_mem _ (mem_image_of_mem _ hx)
  have rm (x : V) (hx : x ∈ P) : j (s x) ∈ (P.image s).image j :=
    mem_image_of_mem _ (mem_image_of_mem _ hx)
  have hc : P ⊆ (P.image r).image i ∪ (P.image s).image j := by
    intro x hx
    rcases seam x with ⟨h,_⟩|⟨_,h⟩
    · exact mem_union_left _ (h ▸ lm x hx)
    · exact mem_union_right _ (h ▸ rm x hx)
  have hm : marked (fun x y => D (v x) (v y)) P ≤
      marked (fun x y => E (u x) (u y)) (P.image r) +
      marked (fun x y => F (w x) (w y)) (P.image s) := by
    apply marked_union (W.pullback v) (U.pullback u) (T.pullback w) i j hi hj hp
      (hp.image _) (hp.image _) hc
    by_cases h : P ⊆ (P.image r).image i
    · exact .inl h
    by_cases k : P ⊆ (P.image s).image j
    · exact .inr (.inl k)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    obtain ⟨y,hy,hy'⟩ := not_subset.mp k
    have e1 := (seam x).resolve_left (fun h => hx' (h.1 ▸ lm x hx))
    have e2 := (seam y).resolve_right (fun h => hy' (h.2 ▸ rm y hy))
    exact .inr (.inr ⟨z,e1.1 ▸ lm x hx,e2.2 ▸ rm y hy⟩)
  apply (mul_le_mul_of_nonneg_left hm ratio_pos.le).trans
  rw [mul_add]
  apply (add_le_add (left _ (hp.image _)) (right _ (hp.image _))).trans
  apply le_steiner (hp.image _)
  intro Q t subset N
  obtain ⟨a',b',na,nb,h⟩ := N.project_pair f g proj
  refine le_trans (add_le_add (na.steiner_le U.nn ?_) (nb.steiner_le T.nn ?_)) h
  · rw [image_image,show u ∘ r = f ∘ v by funext x; exact (hr x).symm,← image_image]
    exact image_mono f subset
  · rw [image_image,show w ∘ s = g ∘ v by funext x; exact (hs x).symm,← image_image]
    exact image_mono g subset
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {V A X Y : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq X] [DecidableEq Y]
    [Fintype V] [Fintype A] {D : X → X → ℝ} {E : Y → Y → ℝ}
theorem steiner_map (U : Weights E) (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
    {P : Finset X} (hp : P.Nonempty) : steiner E (P.image f) ≤ steiner D P := by
  apply le_steiner hp
  intro Q l incl N
  obtain ⟨_,hr,hn⟩ := N.map_le f (fun x _ y _ => lip x y)
  exact (hn.steiner_le U.nn (image_mono f incl)).trans hr
theorem remove_cap (W : Weights D) (U : Weights E) {v : V → X} {u : A → Y}
    (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
    (i : A → V) (incl : ∀ x y, D (v (i x)) (v (i y)) ≤ E (u x) (u y))
    (fix : ∀ x, f (v (i x)) = u x) (good : AllMarks E u)
    {P : Finset A} (hp : P.Nonempty) :
    ratio * marked (fun x y => D (v x) (v y)) (P.image i) ≤ steiner D ((P.image i).image v) := by
  have hb := (W.pullback v).marked_map (U.pullback u) i incl hp
  apply (mul_le_mul_of_nonneg_left hb ratio_pos.le).trans
  apply (good P hp).trans
  have h := steiner_map U f lip ((hp.image i).image v)
  rw [image_image,image_image,show (f ∘ v) ∘ i = u by funext x; exact fix x] at h
  exact h
theorem merge_marks {d : V → V → ℝ} {e : A → A → ℝ}
    (W : Weights d) (U : Weights e) (f : V → A) (onto : Function.Surjective f)
    (eq : ∀ x y, d x y = e (f x) (f y)) {P : Finset V} (hp : P.Nonempty) :
    marked d P = marked e (P.image f) := by
  refine le_antisymm ?_ (U.marked_map W f (fun i j => (eq i j).ge) hp)
  let g := Function.surjInv onto
  have fg : ∀ x, f (g x) = x := Function.surjInv_eq onto
  have h := W.marked_map U g (by intro i j; rw [eq,fg,fg]) (hp.image f)
  let Q := (P.image f).image g
  have hz : ∀ T : Finset V, T ⊆ P → marked d (Q ∪ T) ≤ marked d Q := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert x T hx ih =>
      intro ht
      obtain ⟨hxp,htp⟩ := insert_subset_iff.mp ht
      have hm : g (f x) ∈ Q ∪ T :=
        mem_union_left _ (mem_image_of_mem g (mem_image_of_mem f hxp))
      have h0 := W.bottle_le x (g (f x))
      rw [eq,fg,U.self] at h0
      rw [union_insert]
      exact (span_insert_le W.bottle_nn hm x).trans
        ((add_le_of_nonpos_right h0).trans (ih htp))
  exact (W.ultra.subset_mono hp (show P ⊆ Q ∪ P from subset_union_right)).trans
    ((hz P Subset.rfl).trans h)
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical RealInnerProductSpace
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V]
abbrev Face (V : Type*) := V × V × V
def blend (t : Face V) (x y : ℝ) (i : V) :=
  (1-x-y) * atom t.1 i + x * atom t.2.1 i + y * atom t.2.2 i
def InFace (t : Face V) (u : V → ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ u = blend t x y
def dev (p : V → Plane) (u : V → ℝ) : Plane := ∑ i, u i • p i
theorem dev_atom (p : V → Plane) (i : V) : dev p (atom i) = p i := by
  simp [dev,atom,ite_smul]
theorem dev_blend (p : V → Plane) (t : Face V) (x y : ℝ) :
    dev p (blend t x y) = (1-x-y) • p t.1 + x • p t.2.1 + y • p t.2.2 := by
  simp only [dev,blend,add_smul,mul_smul,sum_add_distrib,← smul_sum]
  change (1-x-y) • dev p (atom t.1) + x • dev p (atom t.2.1) + y • dev p (atom t.2.2) = _
  rw [dev_atom,dev_atom,dev_atom]
theorem InFace.total {t : Face V} {u : V → ℝ} (h : InFace t u) : ∑ i, u i = 1 := by
  obtain ⟨x,y,_,_,_,rfl⟩ := h
  simp [blend,sum_add_distrib,← mul_sum]
  ring
theorem InFace.change {t : Face V} {u : V → ℝ} (h : InFace t u) (p q : V → Plane) :
    dist (dev p u) (dev q u) ≤ dist p q := by
  obtain ⟨x,y,hx,hy,hs,rfl⟩ := h
  rw [dev_blend,dev_blend,dist_eq_norm,add_sub_add_comm,add_sub_add_comm,
    ← smul_sub,← smul_sub,← smul_sub]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  have hh (i : V) : ‖p i - q i‖ ≤ dist p q := by
    rw [← dist_eq_norm]; exact dist_le_pi_dist p q i
  have hz : 0 ≤ 1-x-y := by linarith
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz]
  linarith only [mul_le_mul_of_nonneg_left (hh t.1) hz,
    mul_le_mul_of_nonneg_left (hh t.2.1) hx,mul_le_mul_of_nonneg_left (hh t.2.2) hy]
abbrev Point (T : Finset (Face V)) := {u : V → ℝ // ∃ t ∈ T, InFace t u}
variable {T : Finset (Face V)} {p q : V → Plane} {x y z : Point T} {l m : ℝ}
inductive Walk (p : V → Plane) (S : Finset (Face V)) :
    Point T → Point T → ℝ → Prop where
  | stay (x : Point T) : Walk p S x x 0
  | step {x y z : Point T} {r : ℝ} (t : Face V) (ht : t ∈ S)
      (hx : InFace t x.val) (hy : InFace t y.val) (tail : Walk p S y z r) :
      Walk p S x z (dist (dev p x.val) (dev p y.val) + r)
variable {S : Finset (Face V)}
theorem Walk.lower (h : Walk p S x y l) : dist (dev p x.val) (dev p y.val) ≤ l := by
  induction h with
  | stay => simp
  | step _ _ _ _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add le_rfl ih)
theorem Walk.nn (h : Walk p S x y l) : 0 ≤ l := dist_nonneg.trans h.lower
theorem Walk.join (h : Walk p S x y l) (k : Walk p S y z m) : Walk p S x z (l+m) := by
  induction h with
  | stay => simpa
  | step t ht hx hy _ ih =>
    rw [add_assoc]
    exact .step t ht hx hy (ih k)
theorem direct (p : V → Plane) (t : Face V) (ht : t ∈ S)
    (hx : InFace t x.val) (hy : InFace t y.val) :
    Walk p S x y (dist (dev p x.val) (dev p y.val)) := by
  simpa using Walk.step t ht hx hy (Walk.stay (p := p) y)
theorem Walk.reverse (h : Walk p S x y l) : Walk p S y x l := by
  induction h with
  | stay => exact .stay _
  | step t ht hx hy _ ih =>
    rw [add_comm,dist_comm]
    exact ih.join (direct _ _ ht hy hx)
theorem Walk.transport (h : Walk p S x y l) (q : V → Plane) :
    ∃ r, Walk q S x y r := by
  induction h with
  | stay => exact ⟨_,.stay _⟩
  | step t ht hx hy _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.step _ ht hx hy tail⟩
structure Complex (T : Finset (Face V)) : Prop where
  labels : ∀ i, ∃ t ∈ T, InFace t (atom i)
  connected : ∀ x y : Point T, ∃ r, Walk 0 T x y r
def vertex (C : Complex T) (i : V) : Point T := ⟨atom i,C.labels i⟩
def intrinsic (p : V → Plane) (x y : Point T) :=
  sInf {r | Walk p T x y r}
theorem Complex.paths (C : Complex T) (p : V → Plane) (x y : Point T) :
    ∃ r, Walk p T x y r := by
  obtain ⟨_,h⟩ := C.connected x y
  exact h.transport p
theorem Walk.cost (h : Walk p T x y l) : intrinsic p x y ≤ l :=
  csInf_le (show BddBelow {r | Walk p T x y r} from ⟨0,fun _ e => e.nn⟩) h
theorem Complex.lower (C : Complex T) (h : ∀ r, Walk p T x y r → l ≤ r) :
    l ≤ intrinsic p x y := le_csInf (C.paths p x y) h
theorem Complex.short (C : Complex T) (p : V → Plane) (x y : Point T) :
    dist (dev p x.val) (dev p y.val) ≤ intrinsic p x y :=
  C.lower (fun _ h => h.lower)
theorem Complex.weight (C : Complex T) (p : V → Plane) :
    Weights (intrinsic (T := T) p) := by
  have nn (x y : Point T) : 0 ≤ intrinsic p x y := dist_nonneg.trans (C.short p x y)
  have sw (x y : Point T) : intrinsic p x y ≤ intrinsic p y x :=
    C.lower fun _ h => h.reverse.cost
  exact ⟨nn,fun x => le_antisymm (Walk.stay x).cost (nn x x),
    fun x y => le_antisymm (sw x y) (sw y x)⟩
theorem Complex.triangle (C : Complex T) (p : V → Plane) (x y z : Point T) :
    intrinsic p x z ≤ intrinsic p x y + intrinsic p y z := by
  rw [← sub_le_iff_le_add]
  apply C.lower
  intro l hl
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact C.lower fun _ hr => sub_le_iff_le_add'.mpr (hl.join hr).cost
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T S : Finset (Face V)}
    {p q : V → Plane} {x y : Point T} {l : ℝ}
theorem Walk.last (h : Walk p S x y l) (t : Face V) :
    Walk p (S.erase t) x y l ∨
    ∃ (z : Point T) (r : ℝ), InFace t z.val ∧ Walk p (S.erase t) z y r ∧
      dist (dev p x.val) (dev p z.val) + r ≤ l := by
  induction h with
  | stay => exact .inl (.stay _)
  | @step a b c r u hu ha hb _ ih =>
    rcases ih with k|⟨z,w,hz,hw,hl⟩
    · by_cases he : u = t
      · subst u; exact .inr ⟨b,r,hb,k,le_rfl⟩
      exact .inl (.step u (mem_erase.mpr ⟨he,hu⟩) ha hb k)
    · exact .inr ⟨z,w,hz,hw,by
        linarith only [hl,dist_triangle (dev p a.val) (dev p b.val) (dev p z.val)]⟩
theorem Walk.strip (h : Walk p S x y l) :
    x = y ∨ ∃ (t : Face V) (_ : t ∈ S) (z : Point T) (r : ℝ),
      InFace t x.val ∧ InFace t z.val ∧ Walk p (S.erase t) z y r ∧
      dist (dev p x.val) (dev p z.val) + r ≤ l := by
  cases h with
  | stay => exact .inl rfl
  | @step a b c r t ht ha hb tail =>
    rcases tail.last t with k|⟨z,w,hz,hw,hl⟩
    · exact .inr ⟨t,ht,b,r,ha,hb,k,le_rfl⟩
    · exact .inr ⟨t,ht,z,w,ha,hz,hw,by
        linarith only [hl,dist_triangle (dev p x.val) (dev p b.val) (dev p z.val)]⟩
theorem Walk.compare (h : Walk p S x y l) (q : V → Plane) :
    ∃ r, Walk q S x y r ∧ r ≤ l + S.card * (2 * dist p q) := by
  induction S using Finset.strongInductionOn generalizing x y l
  rename_i S ih
  have trivial (he : x = y) : ∃ r, Walk q S x y r ∧ r ≤ l + S.card * (2 * dist p q) := by
    subst y
    exact ⟨0,.stay _,add_nonneg h.nn (by positivity)⟩
  · rcases h.strip with eq|⟨t,ht,z,w,hx,hz,tail,hl⟩
    · exact trivial eq
    obtain ⟨r,k,hr⟩ := ih _ (erase_ssubset ht) tail
    have incl {A B : Finset (Face V)} (hab : A ⊆ B)
        {x y : Point T} {l : ℝ} (h : Walk q A x y l) : Walk q B x y l := by
      induction h with
      | stay => exact .stay _
      | step t ht ha hb _ it => exact .step t (hab ht) ha hb it
    refine ⟨_,.step _ ht hx hz (incl (erase_subset _ _) k),?_⟩
    have hc : (S.card : ℝ) = (S.erase t).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one ht).symm
    rw [hc]
    have hm := hx.change p q
    rw [dist_comm] at hm
    linarith only [hl,hr,hm,hz.change p q,
      dist_triangle (dev q x.val) (dev p x.val) (dev q z.val),
      dist_triangle (dev p x.val) (dev p z.val) (dev q z.val)]
theorem Complex.change (C : Complex T) (p q : V → Plane) (x y : Point T) :
    intrinsic q x y ≤ intrinsic p x y + T.card * (2 * dist p q) := by
  rw [← sub_le_iff_le_add]
  apply C.lower
  intro l h
  obtain ⟨r,k,hr⟩ := h.compare q
  exact sub_le_iff_le_add.mpr (k.cost.trans hr)
theorem Complex.continuous (C : Complex T) (x y : Point T) :
    Continuous (fun p : V → Plane => intrinsic p x y) := by
  apply LipschitzWith.continuous (K := 2 * (T.card : NNReal))
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  have h := C.change q p x y
  rw [dist_comm q p] at h
  constructor <;> linarith only [h,C.change p q x y]
def distances (C : Complex T) (p : V → Plane) (i j : V) :=
  intrinsic p (vertex C i) (vertex C j)
theorem Complex.dist_weights (C : Complex T) (p : V → Plane) :
    Weights (distances C p) := (C.weight p).pullback _
theorem Complex.develop (C : Complex T) (p : V → Plane) (i j : V) :
    dist (p i) (p j) ≤ distances C p i j := by
  have h := C.short p (vertex C i) (vertex C j)
  simpa only [vertex,dev_atom] using! h
theorem Complex.marked_continuous (C : Complex T) (P : Finset V) (hp : P.Nonempty) :
    Continuous (fun p : V → Plane => marked (distances C p) P) := by
  apply LipschitzWith.continuous (K := 2 * (P.card : NNReal) * T.card)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  have side (p q : V → Plane) :=
    (C.dist_weights p).marked_change (C.dist_weights q) (show 0 ≤ T.card * (2 * dist p q)
      by positivity) (fun i j => C.change p q (vertex C i) (vertex C j)) P hp
  have h := side q p
  rw [dist_comm q p] at h
  have hn : 0 ≤ T.card * (2 * dist p q) := by positivity
  constructor <;> linarith only [h,side p q,hn]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {P : Finset X} {e : X → X → ℝ} {ε : ℝ}
section Abstract
variable [PseudoMetricSpace X]
theorem Rooted.reprice (he : ∀ x y, e x y ≤ dist x y + ε)
    (hp : P.Nonempty) {x : X} {l : ℝ} (N : Rooted dist x P l) :
    ∃ r, Rooted e x P r ∧ r ≤ l + (2 * P.card - 1 : ℝ) * ε := by
  induction P using Finset.strongInductionOn generalizing x l
  rename_i P ih
  by_cases hn : 2 ≤ P.card
  · obtain ⟨p,z,a,b,ma,mb,hs⟩ := N.first_branch hn Subset.rfl
    have hl : p.left ⊂ P :=
      ⟨subset_union_left.trans p.sub,fun h => not_le_of_gt p.smaller.1 (card_le_card h)⟩
    have hr : p.right ⊂ P :=
      ⟨subset_union_right.trans p.sub,fun h => not_le_of_gt p.smaller.2 (card_le_card h)⟩
    obtain ⟨u,nu,hu⟩ := ih p.left hl p.first ma
    obtain ⟨v,nv,hv⟩ := ih p.right hr p.second mb
    have H := Rooted.stem x (nu.fork nv)
    rw [p.cover] at H
    have hc : (P.card : ℝ) = p.left.card + (p.right.card : ℝ) := by
      exact_mod_cast (congrArg Finset.card p.cover.symm).trans (card_union_of_disjoint p.apart)
    refine ⟨_,H,?_⟩
    rw [hc]
    linarith only [hu,hv,he x z,hs]
  · have := card_pos.mpr hp
    obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
    have h := N.bound
    rw [rooted_singleton] at h
    refine ⟨_,Rooted.stem x (.leaf y),?_⟩
    rw [card_singleton,Nat.cast_one]
    linarith only [h,he x y]
theorem steiner_reprice (U : Weights e) (he : ∀ x y, e x y ≤ dist x y + ε)
    (hp : P.Nonempty) : steiner e P ≤ steiner dist P + (2 * P.card - 1 : ℝ) * ε := by
  obtain ⟨x,hx⟩ := (show P.Nonempty from id hp)
  rw [← sub_le_iff_le_add]
  apply le_steiner hp
  intro Q l incl N
  obtain ⟨a,ha,na⟩ := (N.rooted dist_comm (incl hx)).trim (fun _ _ => dist_nonneg) hp incl
  obtain ⟨b,nb,hb⟩ := na.reprice he hp
  obtain ⟨T,_,sub,M⟩ := nb.net
  exact sub_le_iff_le_add.mpr ((M.steiner_le U.nn sub).trans
    (hb.trans (add_le_add ha le_rfl)))
end Abstract
def Weights.pseudo {d : X → X → ℝ} (W : Weights d)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) : PseudoMetricSpace X where
  dist := d
  dist_self := W.self
  dist_comm := W.swap
  dist_triangle := tri
theorem steiner_uniform {d : X → X → ℝ} (W : Weights d)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) (U : Weights e)
    (he : ∀ x y, e x y ≤ d x y + ε) (hp : P.Nonempty) :
    steiner e P ≤ steiner d P + (2 * P.card - 1 : ℝ) * ε := by
  let : PseudoMetricSpace X := W.pseudo tri
  exact steiner_reprice U he hp
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
def cost (C : Complex T) (p : V → Plane) (P : Finset V) :=
  steiner (intrinsic p) (P.image (vertex C))
theorem Complex.steiner_continuous (C : Complex T) (P : Finset V) (hp : P.Nonempty) :
    Continuous (fun p : V → Plane => cost C p P) := by
  let m := (P.image (vertex C)).card
  apply LipschitzWith.continuous (K := 4 * (m : NNReal) * T.card)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,abs_le]
  push_cast
  have side (p q : V → Plane) : cost C q P ≤ cost C p P +
      (2 * m - 1 : ℝ) * (T.card * (2 * dist p q)) :=
    steiner_uniform (C.weight p) (C.triangle p) (C.weight q)
      (C.change p q) (hp.image (vertex C))
  have h := side q p
  rw [dist_comm q p] at h
  have hn : 0 ≤ T.card * (2 * dist p q) := by positivity
  constructor <;> linarith only [h,side p q,hn]
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical RealInnerProductSpace
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {x y : Point T} {a l : ℝ}
omit [Fintype V] in
theorem InFace.first (t : Face V) : InFace t (atom t.1) := by
  refine ⟨0,0,le_rfl,le_rfl,by norm_num,?_⟩
  funext i; simp [blend]
omit [Fintype V] in
theorem InFace.second (t : Face V) : InFace t (atom t.2.1) := by
  refine ⟨1,0,by norm_num,le_rfl,by norm_num,?_⟩
  funext i; simp [blend]
omit [Fintype V] in
theorem InFace.third (t : Face V) : InFace t (atom t.2.2) := by
  refine ⟨0,1,le_rfl,by norm_num,by norm_num,?_⟩
  funext i; simp [blend]
theorem Complex.same_face (C : Complex T) (p : V → Plane)
    {t : Face V} (ht : t ∈ T) {i j : V} (hi : InFace t (atom i)) (hj : InFace t (atom j)) :
    distances C p i j = dist (p i) (p j) := by
  refine le_antisymm ?_ (C.develop p i j)
  have he := (direct p t ht (x := vertex C i) (y := vertex C j) hi hj).cost
  simpa only [vertex, dev_atom] using! he
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {a : ℝ} {t : Face V}
omit [Fintype V] in
theorem InFace.support {f : V → ℝ} (h : InFace t f) {i : V} (hi : f i ≠ 0) :
    i = t.1 ∨ i = t.2.1 ∨ i = t.2.2 := by
  obtain ⟨x,y,_,_,_,rfl⟩ := h
  by_contra! hne
  exact hi (by simp [blend,atom,hne])
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
def delta : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}
theorem delta_compact : IsCompact delta := by
  apply ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  · rintro w ⟨h,k,l⟩
    exact ⟨⟨h,by linarith⟩,⟨k,by linarith⟩⟩
omit [Fintype V] in
def patch (t : ↥T) (w : ↥delta) : Point T :=
  ⟨blend t w.val.1 w.val.2, t.val,t.property,w.val.1,w.val.2,w.property.1,
    w.property.2.1,w.property.2.2,rfl⟩
omit [Fintype V] in
theorem patch_in (t : ↥T) (w : ↥delta) : InFace t (patch t w).val :=
  ⟨_,_,w.property.1,w.property.2.1,w.property.2.2,rfl⟩
theorem Complex.patch_dist (C : Complex T) (p : V → Plane) (t : ↥T) (w z : ↥delta) :
    intrinsic p (patch t w) (patch t z) =
      dist (dev p (patch t w).val) (dev p (patch t z).val) := by
  apply le_antisymm _ (C.short p _ _)
  exact (direct p t t.property (patch_in t w) (patch_in t z)).cost
def Complex.metric (C : Complex T) (p : V → Plane) : PseudoMetricSpace (Point T) :=
  (C.weight p).pseudo (C.triangle p)
private theorem continuous_chart {X : Type*} [PseudoMetricSpace X]
    (k : ↥delta → X) (f : ↥delta → Plane) (hf : Continuous f)
    (h : ∀ w z, dist (k w) (k z) = dist (f w) (f z)) : Continuous k := by
  apply continuous_iff_continuousAt.mpr
  intro w
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simp_rw [h]
  exact tendsto_iff_dist_tendsto_zero.mp (hf.tendsto w)
private theorem proper_of_compact {X : Type*} [PseudoMetricSpace X] [CompactSpace X] :
    ProperSpace X := ⟨fun _ _ => Metric.isClosed_closedBall.isCompact⟩
private theorem compact_of_patches {X I : Type*} [Finite I]
    (m : PseudoMetricSpace X) (k : I → ↥delta → X)
    (f : I → ↥delta → Plane) (hf : ∀ i, Continuous (f i))
    (h : ∀ i w z, @dist X m.toDist (k i w) (k i z) = dist (f i w) (f i z))
    (cover : (⋃ i, Set.range (k i)) = Set.univ) : @ProperSpace X m := by
  let := m
  let : CompactSpace ↥delta := isCompact_iff_compactSpace.mp delta_compact
  have hc (i : I) := continuous_chart (k i) _ (hf i) (h i)
  let : CompactSpace X := ⟨cover ▸ isCompact_iUnion (fun i => isCompact_range (hc i))⟩
  exact proper_of_compact
theorem Complex.proper (C : Complex T) (p : V → Plane) :
    @ProperSpace (Point T) (C.metric p) := by
  apply compact_of_patches (C.metric p) (fun t : ↥T => patch t)
    (fun t w => dev p (patch t w).val) _ (C.patch_dist p)
  · apply Set.eq_univ_of_forall
    rintro ⟨u,t,ht,x,y,hx,hy,hxy,rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,⟨(x,y),hx,hy,hxy⟩,rfl⟩
  · intro t
    simp only [patch, dev_blend]
    fun_prop
theorem Complex.attained (C : Complex T) (p : V → Plane) (P : Finset V) (hp : P.Nonempty) :
    ∃ Q, P.image (vertex C) ⊆ Q ∧ Net (intrinsic p) Q (cost C p P) := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  exact steiner_attained (hp.image (vertex C))
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] {P : Finset X} {d e : X → X → ℝ} {a l : ℝ}
theorem Net.scale (h : Net d P l) (he : ∀ x y, e x y = a * d x y) :
    Net e P (a*l) := by
  induction h with
  | point => rw [mul_zero]; exact .point _
  | edge => rw [← he]; exact .edge _ _
  | join _ _ hx hy ia ib => rw [mul_add]; exact ia.join ib hx hy
theorem steiner_scale_le (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    steiner e P ≤ a * steiner d P := by
  rw [← div_le_iff₀' ha]
  apply le_steiner hp
  intro Q l incl N
  exact (div_le_iff₀' ha).mpr ((N.scale he).steiner_le U.nn incl)
theorem steiner_scale (W : Weights d) (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    steiner e P = a * steiner d P := by
  apply le_antisymm (steiner_scale_le U hp ha he)
  have he' : ∀ x y, d x y = a⁻¹ * e x y := by
    intro x y
    rw [he,inv_mul_cancel_left₀ ha.ne']
  have h := steiner_scale_le W hp (inv_pos.mpr ha) he'
  rwa [inv_mul_eq_div,le_div_iff₀' ha] at h
variable [Fintype X]
theorem bottle_scale_le (W : Weights d) (U : Weights e)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) (x y : X) :
    a * bottle d x y ≤ bottle e x y := by
  let b := fun i j => a * bottle d i j
  have B : Ultra b := by
    refine ⟨fun _ _ => mul_nonneg ha.le (W.bottle_nn _ _),?_,?_,?_⟩
    · intro i; simp [b,W.ultra.self]
    · intro i j; unfold b; rw [W.ultra.swap]
    · intro i j k
      unfold b
      rw [← mul_max_of_nonneg _ _ ha.le]
      exact mul_le_mul_of_nonneg_left (W.ultra.tri _ _ _) ha.le
  exact U.greatest B (by
    intro i j; rw [he]; exact mul_le_mul_of_nonneg_left (W.bottle_le _ _) ha.le) x y
theorem marked_scale_le (W : Weights d) (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    marked e P ≤ a * marked d P := by
  have he' : ∀ x y, d x y = a⁻¹ * e x y := by
    intro x y; rw [he,inv_mul_cancel_left₀ ha.ne']
  have hb (x y : X) : bottle e x y = a * bottle d x y := by
    have h := bottle_scale_le U W (inv_pos.mpr ha) he' x y
    rw [inv_mul_eq_div,div_le_iff₀' ha] at h
    exact le_antisymm h (bottle_scale_le W U ha he x y)
  rw [← div_le_iff₀' ha]
  apply le_span hp
  intro l N
  exact (div_le_iff₀' ha).mpr ((N.scale hb).span_le U.bottle_nn)
theorem marked_scale (W : Weights d) (U : Weights e) (hp : P.Nonempty)
    (ha : 0 < a) (he : ∀ x y, e x y = a * d x y) :
    marked e P = a * marked d P := by
  apply le_antisymm (marked_scale_le W U hp ha he)
  have he' : ∀ x y, d x y = a⁻¹ * e x y := by
    intro x y; rw [he,inv_mul_cancel_left₀ ha.ne']
  have h := marked_scale_le U W hp (inv_pos.mpr ha) he'
  rwa [inv_mul_eq_div,le_div_iff₀' ha] at h
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p q : V → Plane} {x y : Point T}
theorem Walk.scale (ha : 0 < a) (h : Walk p T x y l) : Walk (a • p) T x y (a*l) := by
  have hdev (u : V → ℝ) : dev (a • p) u = a • dev p u := by
    simp only [dev, Pi.smul_apply, Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  induction h with
  | stay => rw [mul_zero]; exact .stay _
  | @step x y z l t ht hx hy _ ih =>
    have hh := Walk.step t ht hx hy ih
    rw [hdev,hdev,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos ha,← dist_eq_norm,← mul_add] at hh
    exact hh
theorem Complex.intrinsic_scale_le (C : Complex T) (ha : 0 < a)
    (p : V → Plane) (x y : Point T) :
    intrinsic (a • p) x y ≤ a * intrinsic p x y := by
  rw [← div_le_iff₀' ha]
  exact C.lower fun _ h => (div_le_iff₀' ha).mpr (h.scale ha).cost
theorem Complex.scale (C : Complex T) (ha : 0 < a)
    (p : V → Plane) (x y : Point T) :
    intrinsic (a • p) x y = a * intrinsic p x y := by
  have h := C.intrinsic_scale_le (inv_pos.mpr ha) (a • p) x y
  rw [inv_smul_smul₀ ha.ne',inv_mul_eq_div,le_div_iff₀' ha] at h
  exact le_antisymm (C.intrinsic_scale_le ha p x y) h
theorem Complex.scale_cost (C : Complex T) (ha : 0 < a) (p : V → Plane)
    {P : Finset V} (hp : P.Nonempty) : cost C (a • p) P = a * cost C p P :=
  steiner_scale (C.weight p) (C.weight _) (hp.image _) ha (C.scale ha p)
theorem Complex.scale_marked (C : Complex T) (ha : 0 < a) (p : V → Plane)
    {P : Finset V} (hp : P.Nonempty) :
    marked (distances C (a • p)) P = a * marked (distances C p) P :=
  marked_scale (C.dist_weights p) (C.dist_weights _) hp ha
    (fun i j => C.scale ha p (vertex C i) (vertex C j))
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {I X : Type*} [Finite I] [TopologicalSpace X]
theorem finite_maximum (K : I → Set X) (F : I → X → ℝ)
    (compact : ∀ i, IsCompact (K i)) (cont : ∀ i, Continuous (F i))
    (hne : ∃ i x, x ∈ K i) :
    ∃ i x, x ∈ K i ∧ ∀ j y, y ∈ K j → F j y ≤ F i x := by
  let S := ⋃ i, F i '' K i
  have hc : IsCompact S := isCompact_iUnion fun i => (compact i).image (cont i)
  obtain ⟨i,x,hx⟩ := hne
  have hS : S.Nonempty := ⟨F i x,Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩⟩
  obtain ⟨v,hv,hm⟩ := hc.exists_isMaxOn hS (continuous_id.continuousOn)
  obtain ⟨j,y,hy,rfl⟩ := Set.mem_iUnion.mp hv
  exact ⟨j,y,hy,fun k z hz => hm (Set.mem_iUnion.mpr ⟨k,z,hz,rfl⟩)⟩
theorem finite_priorities (K : I → Set X) (F : I → X → ℝ) (m : I → ℕ) (E : X → ℝ)
    (compact : ∀ i, IsCompact (K i)) (cont : ∀ i, Continuous (F i))
    (hE : Continuous E) (hne : ∃ i x, x ∈ K i) :
    ∃ i x, x ∈ K i ∧ ∀ j y, y ∈ K j →
      F j y ≤ F i x ∧ (F j y = F i x → m i ≤ m j ∧ (m j = m i → E y ≤ E x)) := by
  obtain ⟨a,u,hu,hum⟩ := finite_maximum K F compact cont hne
  let L : I → Set X := fun i => K i ∩ {x | F i x = F a u}
  have hL : ∀ i, IsCompact (L i) :=
    fun i => (compact i).inter_right (isClosed_eq (cont i) continuous_const)
  obtain ⟨b,v,⟨hv,hvu⟩,hvm⟩ := finite_maximum L (fun i _ => -(m i : ℝ))
    hL (fun _ => continuous_const) ⟨a,u,hu,rfl⟩
  let M : I → Set X := fun i => if m i = m b then L i else ∅
  have hM : ∀ i, IsCompact (M i) := by
    intro i
    unfold M
    split
    · exact hL i
    · exact isCompact_empty
  obtain ⟨c,w,hw,hwm⟩ := finite_maximum M (fun _ => E) hM (fun _ => hE)
    ⟨b,v,by simpa [M] using (show v ∈ L b from ⟨hv,hvu⟩)⟩
  have hm : m c = m b := by
    by_contra h
    simp [M,h] at hw
  rw [show M c = L c by simp [M,hm]] at hw
  have he : F c w = F a u := hw.2
  refine ⟨c,w,hw.1,fun j y hy => ⟨(hum j y hy).trans_eq he.symm,?_⟩⟩
  intro eq
  have hl : y ∈ L j := ⟨hy,eq.trans he⟩
  have hc := neg_le_neg_iff.mp (hvm j y hl)
  refine ⟨by rw [hm];exact_mod_cast hc,fun e => hwm j y ?_⟩
  simpa [M,e.trans hm] using hl
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Metric
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]
structure Pattern (V : Type*) [DecidableEq V] [Fintype V] where
  faces : Finset (Face V)
  connected : Complex faces
  marks : Finset V
  ne : marks.Nonempty
instance : Finite (Pattern V) := by
  apply Finite.of_injective (fun I : Pattern V => (I.faces,I.marks))
  rintro ⟨t,c,p,h⟩ ⟨s,d,q,k⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl
namespace Pattern
variable (I : Pattern V)
def S (p : V → Plane) := cost I.connected p I.marks
def B (p : V → Plane) := marked (distances I.connected p) I.marks
def bad (p : V → Plane) := I.S p < ratio * I.B p
theorem contS : Continuous I.S := I.connected.steiner_continuous I.marks I.ne
theorem contB : Continuous I.B := I.connected.marked_continuous I.marks I.ne
theorem diameter (p : V → Plane) {i j : V} (hi : i ∈ I.marks) (hj : j ∈ I.marks) :
    distances I.connected p i j ≤ I.S p := by
  let := I.connected.metric p
  obtain ⟨Q,hQ,N⟩ := I.connected.attained p _ I.ne
  exact N.diameter _ (hQ (mem_image_of_mem _ hi)) _ (hQ (mem_image_of_mem _ hj))
theorem nonneg (p : V → Plane) : 0 ≤ I.S p := by
  obtain ⟨Q,_,N⟩ := I.connected.attained p _ I.ne
  exact N.nonneg (I.connected.weight p).nn
theorem diam_bound (p : V → Plane) :
    I.B p ≤ I.S p * ((I.marks.card : ℝ)-1) :=
  span_diameter I.ne (I.connected.dist_weights p).bottle_nn fun _ hi _ hj _ =>
    ((I.connected.dist_weights p).bottle_le _ _).trans (I.diameter p hi hj)
theorem positive {p : V → Plane} (bad : I.bad p) : 0 < I.S p := by
  apply lt_of_le_of_ne (I.nonneg p)
  intro h
  have he := I.diam_bound p
  unfold Pattern.bad at bad
  rw [← h,zero_mul] at he
  exact (not_le_of_gt bad) ((mul_nonpos_of_nonneg_of_nonpos ratio_pos.le he).trans (I.nonneg p))
theorem three {p : V → Plane} (bad : I.bad p) : 3 ≤ I.marks.card := by
  by_contra! h
  have h2 : (I.marks.card : ℝ) ≤ 2 := by exact_mod_cast (show I.marks.card ≤ 2 by omega)
  have he : I.B p ≤ I.S p :=
    (I.diam_bound p).trans (mul_le_of_le_one_right (I.nonneg p) (by linarith))
  exact (not_le_of_gt bad) ((mul_le_mul_of_nonneg_left he ratio_pos.le).trans
    (mul_le_of_le_one_left (I.nonneg p) ratio_le_one))
def remark (P : Finset V) (hp : P.Nonempty) : Pattern V :=
  ⟨I.faces,I.connected,P,hp⟩
end Pattern
structure Family (V : Type*) [DecidableEq V] [Fintype V] where
  allowed : Finset (Face V) → Set (V → Plane)
  closed : ∀ T, IsClosed (allowed T)
  scale : ∀ T p, p ∈ allowed T → ∀ a : ℝ, 0 < a → a • p ∈ allowed T
namespace Family
variable (D : Family V)
def bounded : Prop :=
  ∃ R : ℝ, ∀ I : Pattern V, ∀ p ∈ D.allowed I.faces, I.bad p → I.S p ≤ 1 → ‖p‖ ≤ R
def fails : Prop := ∃ I : Pattern V, ∃ p ∈ D.allowed I.faces, I.bad p
structure Maximum (I : Pattern V) (p : V → Plane) : Prop where
  ok : p ∈ D.allowed I.faces
  norm : I.S p = 1
  violates : I.bad p
  best : ∀ J : Pattern V, ∀ q ∈ D.allowed J.faces, J.S q ≤ 1 →
    J.B q ≤ I.B p ∧ (J.B q = I.B p → I.marks.card ≤ J.marks.card ∧
      (J.marks.card = I.marks.card → energy q ≤ energy p))
theorem normalized (fail : D.fails) :
    ∃ I : Pattern V, ∃ p ∈ D.allowed I.faces, I.S p = 1 ∧ 1 < ratio * I.B p := by
  obtain ⟨I,p,ok,h⟩ := fail
  have hp := I.positive h
  have ha := inv_pos.mpr hp
  refine ⟨I,_,D.scale _ _ ok _ ha,?_,?_⟩
  · rw [Pattern.S,I.connected.scale_cost ha p I.ne]
    exact inv_mul_cancel₀ hp.ne'
  · rw [Pattern.B,I.connected.scale_marked ha p I.ne,inv_mul_eq_div,← mul_div_assoc,
      lt_div_iff₀ hp,one_mul]
    exact h
theorem maximum (bound : D.bounded) (fail : D.fails) :
    ∃ I : Pattern V, ∃ p, D.Maximum I p := by
  obtain ⟨R,hR⟩ := bound
  let K := fun I : Pattern V => closedBall (0 : V → Plane) R ∩
    (D.allowed I.faces ∩ {p | I.S p ≤ 1})
  have hc : ∀ I, IsCompact (K I) := fun I =>
    (isCompact_closedBall _ _).inter_right
      ((D.closed _).inter (isClosed_le I.contS continuous_const))
  have inK (I : Pattern V) (p : V → Plane) (ok : p ∈ D.allowed I.faces)
      (bad : I.bad p) (hs : I.S p ≤ 1) : p ∈ K I :=
    ⟨mem_closedBall.mpr (by rw [dist_zero_right];exact hR I p ok bad hs),ok,hs⟩
  obtain ⟨J,q,ok,eq,hf⟩ := D.normalized fail
  have h0 := inK J q ok (eq.symm ▸ hf : J.S q < ratio * J.B q) eq.le
  have hE : Continuous (energy (X := V)) :=
    continuous_finsetSum _ (fun j _ => (continuous_apply j).norm.pow 2)
  obtain ⟨I,p,⟨_,hi,hs⟩,hm⟩ := finite_priorities K Pattern.B (fun i => i.marks.card)
    energy hc Pattern.contB hE ⟨J,q,h0⟩
  change I.S p ≤ 1 at hs
  have h1 := hf.trans_le (mul_le_mul_of_nonneg_left (hm J q h0).1 ratio_pos.le)
  have best : ∀ J : Pattern V, ∀ q ∈ D.allowed J.faces, J.S q ≤ 1 →
      J.B q ≤ I.B p ∧ (J.B q = I.B p → I.marks.card ≤ J.marks.card ∧
      (J.marks.card = I.marks.card → energy q ≤ energy p)) := by
    intro L z hL hz
    rcases lt_or_ge (L.B z) (I.B p) with hl|hl
    · exact ⟨hl.le,fun he => (hl.ne he).elim⟩
    exact hm _ _ (inK _ _ hL (hz.trans_lt
      (h1.trans_le (mul_le_mul_of_nonneg_left hl ratio_pos.le))) hz)
  have hb : I.bad p := hs.trans_lt h1
  refine ⟨I,p,hi,le_antisymm hs ?_,hb,best⟩
  have hp := I.positive hb
  have ha := inv_pos.mpr hp
  have hx : I.S ((I.S p)⁻¹ • p) = 1 := by
    rw [Pattern.S,I.connected.scale_cost ha p I.ne]
    exact inv_mul_cancel₀ hp.ne'
  have he := (best _ _ (D.scale _ _ hi _ ha) hx.le).1
  rw [Pattern.B,I.connected.scale_marked ha p I.ne,inv_mul_eq_div,div_le_iff₀ hp] at he
  change I.B p ≤ I.B p * I.S p at he
  have pos : 0 < I.B p := pos_of_mul_pos_right (zero_lt_one.trans h1) ratio_pos.le
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact he) pos
end Family
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {D : Family V} {I : Pattern V}
def Separated (C : Complex T) (p : V → Plane) : Prop :=
  ∀ i j, i ≠ j → 0 < distances C p i j
theorem Pattern.cost_pos (J : Pattern V) (sep : Separated J.connected p)
    (h : 2 ≤ J.marks.card) : 0 < J.S p := by
  obtain ⟨x,hx⟩ := J.ne
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne h x
  exact (sep _ _ hyx).trans_le (J.diameter p hy hx)
namespace Family.Maximum
variable (H : D.Maximum I p)
include H
theorem large : 1 < ratio * I.B p := by
  rw [← H.norm]
  exact H.violates
theorem price_pos : 0 < I.B p :=
  pos_of_mul_pos_right (zero_lt_one.trans H.large) ratio_pos.le
theorem scaled (J : Pattern V) {q : V → Plane} (ok : q ∈ D.allowed J.faces)
    (hq : 0 < J.S q) :
    J.B q ≤ I.B p * J.S q ∧ (J.B q = I.B p * J.S q → I.marks.card ≤ J.marks.card) := by
  have ha := inv_pos.mpr hq
  have hs : J.S ((J.S q)⁻¹ • q) = 1 := by
    rw [Pattern.S,J.connected.scale_cost ha q J.ne]
    exact inv_mul_cancel₀ hq.ne'
  have h := H.best J _ (D.scale _ _ ok _ ha) hs.le
  have hb : J.B ((J.S q)⁻¹ • q) = J.B q / J.S q := by
    rw [Pattern.B,J.connected.scale_marked ha q J.ne,inv_mul_eq_div]
    rfl
  rw [hb] at h
  exact ⟨(div_le_iff₀ hq).mp h.1,fun e => (h.2 ((div_eq_iff hq.ne').mpr e)).1⟩
theorem small_marks {A : Finset V} (ha : A.Nonempty) (lt : A.card < I.marks.card)
    (h : 2 ≤ A.card) (sep : Separated I.connected p) :
    marked (distances I.connected p) A < I.B p * cost I.connected p A := by
  let J := I.remark A ha
  have hs : 0 < J.S p := J.cost_pos sep h
  have m := H.scaled J H.ok hs
  exact lt_of_le_of_ne m.1 fun e => (not_le_of_gt lt) (m.2 e)
theorem no_split (sep : Separated I.connected p) {A B : Finset V} {z : V}
    (ha : z ∈ A) (hb : z ∈ B) (cover : A ∪ B = I.marks)
    (sa : 2 ≤ A.card) (sb : 2 ≤ B.card)
    (la : A.card < I.marks.card) (lb : B.card < I.marks.card) :
    I.S p < cost I.connected p A + cost I.connected p B := by
  have h := span_join (I.connected.dist_weights p).bottle_nn ha hb
  rw [cover] at h
  have hs := add_lt_add (H.small_marks ⟨z,ha⟩ la sa sep) (H.small_marks ⟨z,hb⟩ lb sb sep)
  rw [← mul_add] at hs
  rw [H.norm]
  exact lt_of_mul_lt_mul_left (by rw [mul_one]; exact h.trans_lt hs) H.price_pos.le
theorem extra_label (sep : Separated I.connected p) {i : V} (hi : i ∉ I.marks) :
    1 < cost I.connected p (insert i I.marks) := by
  by_contra! h
  let J := I.remark _ (insert_nonempty i I.marks)
  have he : J.B p ≤ I.B p := (H.best J p H.ok h).1
  let W := I.connected.dist_weights p
  exact (not_le_of_gt (W.ultra.strict_insert (W.strict sep) hi I.ne)) he
end Family.Maximum
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical
theorem along_interval (g : ℝ → ℝ) (r : ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ᶠ s in 𝓝[Set.Icc (0:ℝ) 1] t,
      |g s - g t| ≤ |s-t| * r) : g 1 - g 0 ≤ r := by
  let I := Set.Icc (0:ℝ) 1
  have hc : ContinuousOn g I := by
    intro t ht
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh : Continuous (fun s : ℝ => |s-t| * r) :=
      (continuous_id.sub continuous_const).abs.mul continuous_const
    have he := hh.continuousWithinAt (s := I) (x := t)
    simp only [ContinuousWithinAt,sub_self,abs_zero,zero_mul] at he
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ he
    simpa only [Real.dist_eq] using h t ht
  apply le_of_forall_gt_imp_ge_of_dense
  intro u hu
  let f := fun t => g t - t * u
  have hf : ContinuousOn f I := hc.sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hf
  have hz : t = 0 := by
    by_contra ht0
    have hp := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have sub : 𝓝[<] t ≤ 𝓝[I] t := by
      apply nhdsWithin_le_iff.mpr
      exact ((eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds |>.and
        (show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin)).mono
        fun s hs => ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hlt : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    have hin : ∀ᶠ s in 𝓝[I] t, s ∈ I := self_mem_nhdsWithin
    obtain ⟨s,hs,hsI,he⟩ := (hlt.and ((hin.and (h t ht)).filter_mono sub)).exists
    have hf' : f s ≤ f t := hm hsI
    rw [abs_of_neg (sub_neg.mpr hs)] at he
    unfold f at hf'
    linarith only [hf',(abs_le.mp he).1,mul_pos (sub_pos.mpr hs) (sub_pos.mpr hu)]
  have he : f 1 ≤ f 0 := hz ▸ (show f 1 ≤ f t from hm (Set.right_mem_Icc.mpr (by norm_num)))
  simp [f] at he
  linarith
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {p : V → Plane} {x y : Point T}
theorem Complex.local_control (C : Complex T) (p : V → Plane) (g : Point T → ℝ)
    (h : ∀ x : Point T, ∃ ε > 0, ∀ y, intrinsic p x y < ε →
      |g y - g x| ≤ dist (dev p x.val) (dev p y.val)) :
    ∀ x y, g y - g x ≤ intrinsic p x y := by
  have step {t : Face V} (ht : t ∈ T) (x y : Point T) (hx : InFace t x.val)
      (hy : InFace t y.val) : g y - g x ≤ dist (dev p x.val) (dev p y.val) := by
    obtain ⟨u,v,hu,hv,huv,ex⟩ := hx
    obtain ⟨r,s,hr,hs,hrs,ey⟩ := hy
    let m := fun a b z : ℝ => (1-z)*a+z*b
    let z := fun w : ℝ => blend t (m u r w) (m v s w)
    have hz (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) : InFace t (z w) := by
      refine ⟨_,_,?_,?_,?_,rfl⟩
      all_goals unfold m
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) hu) (mul_nonneg hw.1 hr)
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) hv) (mul_nonneg hw.1 hs)
      · linarith only [mul_le_mul_of_nonneg_left huv (sub_nonneg.mpr hw.2),
          mul_le_mul_of_nonneg_left hrs hw.1]
    let k := fun w : ℝ => if hw : w ∈ Set.Icc (0:ℝ) 1 then
      (⟨z w,t,ht,hz w hw⟩ : Point T) else x
    have ke (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) : (k w).val = z w := by simp only [k,dite_eq_left hw]
    have kf (w : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) : InFace t (k w).val :=
      (ke w hw).symm ▸ hz w hw
    have k0 : k 0 = x := Subtype.ext (by rw [ke _ (by simp),ex]; simp [z,m])
    have k1 : k 1 = y := Subtype.ext (by rw [ke _ (by simp),ey]; simp [z,m])
    let R := dist (dev p x.val) (dev p y.val)
    have hd (w b : ℝ) (hw : w ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
        dist (dev p (k w).val) (dev p (k b).val) = |b-w| * R := by
      have hh : dev p (k w).val - dev p (k b).val =
          (b-w) • (dev p x.val - dev p y.val) := by
        rw [ke _ hw,ke _ hb,ex,ey]
        simp only [z,m,dev_blend]
        module
      rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
    have he : g (k 1) - g (k 0) ≤ R := by
      apply along_interval (fun w => g (k w))
      intro w hw
      obtain ⟨ε,hε,limit⟩ := h (k w)
      have tree : Continuous (fun b : ℝ => |b-w| * R) :=
        (continuous_id.sub continuous_const).abs.mul continuous_const
      have near := (tree.tendsto w).eventually (eventually_lt_nhds (b := ε)
        (by simpa using hε : |w-w| * R < ε))
      filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with b hb hb'
      rw [← hd w b hw hb']
      apply limit
      have q := (direct p t ht (x := k w) (y := k b) (kf _ hw) (kf _ hb')).cost
      rw [hd w b hw hb'] at q
      exact q.trans_lt hb
    rwa [k1,k0] at he
  intro x y
  apply C.lower
  intro l hl
  induction hl with
  | stay => simp
  | @step a b _ _ t ht ha hb _ ih => linarith only [step ht a b ha hb,ih]
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Grid
open scoped Classical
private theorem tent_zero {x y : ℝ} (h : 1 ≤ x^2+x*y+y^2) : tent x y = 0 := by
  unfold tent
  apply max_eq_left
  rw [sub_nonpos]
  by_contra! h'
  obtain ⟨hx,hy,hz⟩ := show |x| < 1 ∧ |y| < 1 ∧ |x+y| < 1 from
    by simpa [max_lt_iff] using h'
  have sq {t : ℝ} (ht : |t| < 1) : t^2 < 1 := by
    obtain ⟨l,r⟩ := abs_lt.mp ht
    nlinarith
  have ha : x*y < 0 := by linarith only [sq hz,h]
  have hb : 0 < x*(x+y) := by linarith only [sq hy,h]
  have hc : 0 < y*(x+y) := by linarith only [sq hx,h]
  nlinarith only [mul_pos hb hc,mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg (x+y))]
theorem GridFrame.outside {a : ℝ} (G : GridFrame a) {p q : Plane} {s : Site}
    (hu : G.u p = s.1) (hv : G.v p = s.2) (h : a ≤ dist p q) :
    hat (G.u q) (G.v q) s = 0 := by
  apply tent_zero
  have he := G.metric q p
  rw [hu,hv,dist_comm] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos G.pos)
  rw [mul_one,← he]
  exact pow_le_pow_left₀ G.pos.le h 2
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {a : ℝ}
def Straight (C : Complex T) (p : V → Plane) : Prop :=
  ∀ i x, intrinsic p (vertex C i) x = dist (p i) (dev p x.val) ∨
    ∃ j, i ≠ j ∧ 0 < intrinsic p (vertex C j) x ∧
      intrinsic p (vertex C i) x = distances C p i j + intrinsic p (vertex C j) x
theorem Straight.active (H : Straight C p) (sep : Separated C p)
    {i j : V} (h : distances C p i j = bottle (distances C p) i j) :
    distances C p i j = dist (p i) (p j) := by
  rcases H i (vertex C j) with he|⟨k,hn,hp,hk⟩
  · simpa only [vertex, dev_atom] using! he
  · change 0 < distances C p k j at hp
    change distances C p i j = distances C p i k + distances C p k j at hk
    let W := C.dist_weights p
    have hu := h.le.trans ((W.ultra.tri i k j).trans
      (max_le_max (W.bottle_le _ _) (W.bottle_le _ _)))
    rw [hk] at hu
    exact (not_le_of_gt (max_lt (lt_add_of_pos_right _ hp)
      (lt_add_of_pos_left _ (sep i k hn))) hu).elim
structure Lift (C : Complex T) (p : V → Plane) (a : ℝ) where
  frame : GridFrame a
  s : V → Site
  hu : ∀ i, frame.u (p i) = (s i).1
  hv : ∀ i, frame.v (p i) = (s i).2
  straight : Straight C p
  sep : ∀ i j, i ≠ j → a ≤ distances C p i j
namespace Lift
variable (L : Lift C p a)
def h (x : Point T) (i : V) :=
  hat (L.frame.u (dev p x.val)) (L.frame.v (dev p x.val)) (L.s i)
def μ (x : Point T) (i : V) :=
  if intrinsic p (vertex C i) x < a then L.h x i else 0
theorem boundary {x : Point T} {i : V} (he : intrinsic p (vertex C i) x = a) :
    L.h x i = 0 := by
  apply L.frame.outside (L.hu i) (L.hv i)
  rcases L.straight i x with h|⟨j,hj,hpos,k⟩
  · exact (he.symm.trans h).le
  · linarith only [he,k,L.sep i j hj,hpos]
theorem same_site {i j : V} (hne : i ≠ j) (hs : L.s i = L.s j) :
    2*a ≤ distances C p i j := by
  have he := L.frame.metric (p i) (p j)
  rw [L.hu,L.hu,L.hv,L.hv,hs] at he
  norm_num at he
  rcases L.straight i (vertex C j) with h|⟨k,hn,hp,hk⟩
  · have hh : distances C p i j = 0 := by
      simpa only [vertex,dev_atom,he,dist_self] using! h
    linarith only [L.sep _ _ hne,L.frame.pos,hh]
  · have hkj : k ≠ j := by
      rintro rfl
      rw [(C.weight p).self] at hp
      exact lt_irrefl _ hp
    change distances C p i j = distances C p i k + distances C p k j at hk
    linarith only [hk,L.sep i k hn,L.sep k j hkj]
theorem injective (x : Point T) {i j : V}
    (hi : intrinsic p (vertex C i) x < a) (hj : intrinsic p (vertex C j) x < a)
    (hs : L.s i = L.s j) : i = j := by
  by_contra hne
  have h := C.triangle p (vertex C i) x (vertex C j)
  rw [(C.weight p).swap x] at h
  have h' := (L.same_site hne hs).trans h
  linarith
theorem at_vertex (i j : V) : L.μ (vertex C i) j = if j = i then 1 else 0 := by
  unfold μ
  by_cases e : j = i
  · subst j
    rw [(C.weight p).self,ite_eq_left L.frame.pos]
    simp only [h,vertex,dev_atom,L.hu,L.hv,hat_at,ite_true]
  · exact (ite_eq_right (not_lt.mpr (L.sep j i e))).trans (ite_eq_right e).symm
end Lift
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology Grid
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {a : ℝ}
theorem Complex.near_sets (C : Complex T) (p : V → Plane) (a : ℝ) (x : Point T) :
    ∃ ε > 0, ∀ y, intrinsic p x y < ε →
      ∀ i, (intrinsic p (vertex C i) x < a → intrinsic p (vertex C i) y < a) ∧
        (intrinsic p (vertex C i) y < a → intrinsic p (vertex C i) x ≤ a) := by
  let d := fun i z => intrinsic p (vertex C i) z
  have good : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, d i x ≠ a → ε < |d i x - a| := by
    apply eventually_all.mpr
    intro i
    by_cases h : d i x = a
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (eventually_lt_nhds (abs_pos.mpr (sub_ne_zero.mpr h))).mono fun _ he _ => he
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h⟩ := (ht.and (good.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,hε,?_⟩
  intro y hy i
  have hxy : d i y ≤ d i x + intrinsic p x y := C.triangle p _ _ _
  have hyx : d i x ≤ d i y + intrinsic p x y := by
    rw [(C.weight p).swap x y]; exact C.triangle p _ _ _
  change (d i x < a → d i y < a) ∧ (d i y < a → d i x ≤ a)
  constructor
  · intro hx
    have hh := h i hx.ne
    rw [abs_of_neg (sub_neg.mpr hx)] at hh
    linarith
  · intro hiy
    by_contra! hix
    have hh := h i hix.ne'
    rw [abs_of_pos (sub_pos.mpr hix)] at hh
    linarith
namespace Lift
variable (L : Lift C p a)
theorem local_mass (x : Point T) (U : Finset V) :
    ∃ ε > 0, ∀ y, intrinsic p x y < ε →
      |ratio * a * mass (L.μ y) U - ratio * a * mass (L.μ x) U| ≤
        dist (dev p x.val) (dev p y.val) := by
  obtain ⟨ε,hε,he⟩ := C.near_sets p a x
  refine ⟨ε,hε,?_⟩
  intro y hy
  let S := U.filter (fun i => intrinsic p (vertex C i) y < a)
  have inj : Set.InjOn L.s S :=
    fun _ hi _ hj => L.injective y (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have show_mass (z : Point T)
      (inside : ∀ i, intrinsic p (vertex C i) z < a → intrinsic p (vertex C i) y < a)
      (border : ∀ i, intrinsic p (vertex C i) y < a → intrinsic p (vertex C i) z ≤ a) :
      mass (L.μ z) U =
        weight (S.image L.s) (L.frame.u (dev p z.val)) (L.frame.v (dev p z.val)) := by
    rw [weight,sum_image inj]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : intrinsic p (vertex C i) z < a
    · rw [μ,ite_eq_left h,ite_eq_left (inside i h)]
      rfl
    rw [μ,ite_eq_right h]
    split
    · rename_i hiy
      exact (L.boundary (le_antisymm (border i hiy) (le_of_not_gt h))).symm
    · rfl
  rw [show_mass x (fun i => (he y hy i).1) (fun i => (he y hy i).2),
    show_mass y (fun _ h => h) (fun _ h => h.le)]
  have l := L.frame.control (S.image L.s) (dev p x.val) (dev p y.val)
  have r := L.frame.control (S.image L.s) (dev p y.val) (dev p x.val)
  rw [dist_comm] at r
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩
theorem control (x y : Point T) (U : Finset V) :
    ratio * a * (mass (L.μ y) U - mass (L.μ x) U) ≤ intrinsic p x y := by
  rw [mul_sub]
  exact C.local_control p (fun z => ratio * a * mass (L.μ z) U) (fun z => L.local_mass z U) x y
include L in
theorem lower (P : Finset V) (hp : P.Nonempty) :
    ratio * a * ((P.card : ℝ)-1) ≤ cost C p P := by
  have hn : 0 ≤ ratio * a := mul_nonneg ratio_pos.le L.frame.pos.le
  obtain ⟨i,hi⟩ := hp
  apply le_steiner ((show P.Nonempty from ⟨i,hi⟩).image _)
  intro Q l incl N
  have root := N.rooted (C.weight p).swap (incl (mem_image_of_mem _ hi))
  obtain ⟨f,hf,_,hl⟩ := root.gain hn L.μ L.control
  have hr : ∑ j, L.μ (vertex C i) j = 1 := by simp [L.at_vertex]
  rw [hr] at hl
  have hsum : (P.card : ℝ) ≤ ∑ j, f j := by
    calc
      _ = ∑ j : V, (if j ∈ P then 1 else 0 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun j _ => by
        by_cases hj : j ∈ P
        · rw [ite_eq_left hj]
          simpa [L.at_vertex] using hf (vertex C j) (incl (mem_image_of_mem _ hj)) j
        · rw [ite_eq_right hj]
          simpa [L.at_vertex,show j ≠ i by rintro rfl; contradiction] using
            hf (vertex C i) (incl (mem_image_of_mem _ hi)) j
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum 1) hn) hl
include L in
theorem all_marks (conn : ∀ i j, bottle (distances C p) i j ≤ a) :
    AllMarks (intrinsic p) (vertex C) := by
  intro P hp
  have hm := span_diameter hp (C.dist_weights p).bottle_nn (fun x _ y _ _ => conn x y)
  apply (mul_le_mul_of_nonneg_left hm ratio_pos.le).trans
  rw [← mul_assoc]
  exact L.lower _ hp
end Lift
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {d : V → V → ℝ}
theorem Weights.separated_of_active (W : Weights d) {a : ℝ}
    (h : ∀ i j, i ≠ j → d i j = bottle d i j → d i j = a)
    (i j : V) (hne : i ≠ j) : a ≤ d i j := by
  have hj : j ∈ univ.erase i := by simp [hne.symm]
  obtain ⟨k,hk,hmin⟩ := exists_min_image (univ.erase i) (d i) ⟨j,hj⟩
  have he : d i k = bottle d i k := by
    refine le_antisymm (W.cut (S := {i}) (by simp) (by simpa using ne_of_mem_erase hk) ?_)
      (W.bottle_le i k)
    intro x hx y hy
    rw [mem_singleton.mp hx]
    exact hmin y (by simpa using hy)
  exact (h i k (ne_of_mem_erase hk).symm he).symm.le.trans (hmin _ hj)
namespace Surface
def Motions (D : Family V) (I : Pattern V) (p : V → Plane) : Prop :=
  ∃ U : Submodule ℝ (V → Plane),
    2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
    ∀ w ∈ U, ∀ᶠ t in 𝓝 (0:ℝ),
      p + t • w ∈ D.allowed I.faces ∧ I.S (p + t • w) ≤ 1
variable {D : Family V} {I : Pattern V} {p : V → Plane}
theorem Family.Maximum.variations (H : D.Maximum I p)
    (sep : Separated I.connected p) (geo : Straight I.connected p)
    (moves : Motions D I p) {E : Type*} (G : ActiveGraph (distances I.connected p) E) :
    ∃ U : Submodule ℝ (V → Plane), 2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
      Nonempty (ExtremalFamily (distances I.connected p) I.marks G U) := by
  obtain ⟨U,hu,h⟩ := moves
  let d := fun (w : U) (t : ℝ) => distances I.connected (p + t • w.val)
  refine ⟨U,hu,⟨⟨I.connected.dist_weights p,p,U.subtype,U.subtype_injective,d,
    fun _ => Eventually.of_forall (fun _ => I.connected.dist_weights _),?_,?_,?_,?_⟩⟩⟩
  · intro w x y
    have hc : Continuous (fun t : ℝ => p + t • w.val) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hh := (I.connected.continuous (vertex I.connected x) (vertex I.connected y)).comp hc
    simpa [d,distances] using! hh.tendsto (0 : ℝ)
  · intro e
    rw [← dist_eq_norm,ActiveGraph.len,geo.active sep (G.active e)]
  · intro w
    exact Eventually.of_forall fun t e => by
      rw [← dist_eq_norm]
      exact I.connected.develop _ _ _
  · intro w
    apply (h w w.property).mono
    intro t ht
    have hm := H.best I _ ht.1 ht.2
    exact ⟨hm.1,fun e => (hm.2 e).2 rfl⟩
theorem Family.Maximum.saturate (H : D.Maximum I p)
    (sep : Separated I.connected p) (geo : Straight I.connected p)
    (moves : Motions D I p) (B : BoundaryOrder (distances I.connected p)) :
    ∃ a : ℝ, Nonempty (Lift I.connected p a) ∧
      ∀ i j, bottle (distances I.connected p) i j ≤ a := by
  have hn : 3 ≤ Fintype.card V := (I.three H.violates).trans (card_le_univ I.marks)
  let d := distances I.connected p
  let W := I.connected.dist_weights p
  obtain ⟨E,he,h⟩ := B.cover W (by omega)
  let S := E.filter (fun z => z.1 ≠ z.2 ∧ d z.1 z.2 = bottle d z.1 z.2)
  let G : ActiveGraph d ↥S := {
    src := fun z => z.val.1
    dst := fun z => z.val.2
    positive := fun z => sep _ _ (mem_filter.mp z.property).2.1
    active := fun z => (mem_filter.mp z.property).2.2
    covers := by
      intro i j ne e
      rcases h i j ne e with hi|hj
      · exact ⟨⟨(i,j),mem_filter.mpr ⟨hi,ne,e⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
      · have e' : d j i = bottle d j i := by
          change distances I.connected p j i = bottle (distances I.connected p) j i
          rw [W.swap j i,W.ultra.swap j i]
          exact e
        exact ⟨⟨(j,i),mem_filter.mpr ⟨hj,ne.symm,e'⟩⟩,Or.inr ⟨rfl,rfl⟩⟩ }
  obtain ⟨U,hu,⟨F⟩⟩ := H.variations sep geo moves G
  have hcount := F.dimension I.ne
  have hc := he.count
  have hsub : S ⊆ E := filter_subset _ _
  have hs := card_le_card hsub
  have hcard := Fintype.card_coe S
  let : Nonempty ↥S := (card_pos.mp (by omega : 0 < S.card)).to_subtype
  obtain ⟨heq,a,ha,hl⟩ := F.saturation I.ne hu (by omega)
  have heS : S = E := eq_of_subset_of_card_le hsub (by omega)
  have hact : ∀ i j, i ≠ j → d i j = bottle d i j → d i j = a := by
    intro i j ne e
    obtain ⟨z,hz⟩ := G.covers i j ne e
    rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hl z
    · exact (W.swap _ _).trans (hl z)
  have old : ∀ z ∈ E, induced p z.1 z.2 = a := by
    intro z hz
    have hzs : z ∈ S := heS.symm ▸ hz
    exact (geo.active sep (mem_filter.mp hzs).2.2).symm.trans (hl ⟨z,hzs⟩)
  obtain ⟨grid,hgrid⟩ := he.frame ha p old (by omega)
  have sites : ∀ i, grid.site (p i) := by
    intro i
    obtain ⟨j,hj,rfl⟩ := B.covers i
    exact hgrid j (by omega) (by omega)
  choose u v hx hy using sites
  exact ⟨a,⟨⟨grid,fun i => (u i,v i),hx,hy,geo,W.separated_of_active hact⟩⟩,
    G.bottle_bound W ha hl⟩
theorem Family.Maximum.impossible (H : D.Maximum I p)
    (sep : Separated I.connected p) (geo : Straight I.connected p)
    (moves : Motions D I p) (B : BoundaryOrder (distances I.connected p)) : False := by
  obtain ⟨a,⟨L⟩,h⟩ := H.saturate sep geo moves B
  exact (not_le_of_gt H.violates) (L.all_marks h _ I.ne)
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical RealInnerProductSpace
def Subdivides {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ x y, ∀ t : ℝ, 0 ≤ t → t ≤ d x y → ∃ z, d x z = t ∧ d z y = d x y - t
private theorem attainment_by_cuts {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    (cuts : ∀ x y : X, ∀ t : ℝ, 0 ≤ t → t ≤ dist x y →
      ∀ r > dist x y, ∃ z, dist x z ≤ t ∧ dist z y ≤ r - t) :
    Subdivides (dist (α := X)) := by
  intro x y t ht hxy
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x t).exists_isMinOn
    ⟨x,mem_closedBall_self ht⟩ (continuous_id.dist (continuous_const (y := y))).continuousOn
  have ha : dist x z ≤ t := (dist_comm _ _).le.trans (mem_closedBall.mp hz)
  have he : t + dist z y ≤ dist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨u,hu,hu'⟩ := cuts x y t ht hxy r hr
    have h : dist z y ≤ dist u y := hm (mem_closedBall.mpr ((dist_comm _ _).le.trans hu))
    linarith
  exact ⟨z,by linarith [dist_triangle x z y],by linarith [dist_triangle x z y]⟩
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {x y : Point T} {a l : ℝ}
theorem Complex.cut_face (C : Complex T) {t : Face V} (ht : t ∈ T)
    (hx : InFace t x.val) (hy : InFace t y.val) (ha : 0 ≤ a)
    (h : a ≤ dist (dev p x.val) (dev p y.val)) :
    ∃ z, intrinsic p x z ≤ a ∧
      intrinsic p z y ≤ dist (dev p x.val) (dev p y.val) - a := by
  let r := dist (dev p x.val) (dev p y.val)
  by_cases hr : r = 0
  · have hh : a = 0 := le_antisymm (h.trans_eq hr) ha
    exact ⟨x,((C.weight p).self _).le.trans ha,by rw [hh,sub_zero]; exact (direct p t ht hx hy).cost⟩
  have hpos : 0 < r := lt_of_le_of_ne dist_nonneg (Ne.symm hr)
  let c := a/r
  have hc : 0 ≤ c := div_nonneg ha hpos.le
  have hc' : 0 ≤ 1-c := sub_nonneg.mpr ((div_le_one hpos).mpr h)
  obtain ⟨u,v,hu,hv,huv,ex⟩ := hx
  obtain ⟨s,w,hs,hw,hsw,ey⟩ := hy
  let bx := (1-c)*u+c*s
  let by' := (1-c)*v+c*w
  have hz : InFace t (blend t bx by') := by
    refine ⟨bx,by',add_nonneg (mul_nonneg hc' hu) (mul_nonneg hc hs),
      add_nonneg (mul_nonneg hc' hv) (mul_nonneg hc hw),?_,rfl⟩
    unfold bx by'
    linarith only [mul_le_mul_of_nonneg_left huv hc',mul_le_mul_of_nonneg_left hsw hc]
  let z : Point T := ⟨_,t,ht,hz⟩
  have he : dev p z.val = (1-c) • dev p x.val + c • dev p y.val := by
    rw [ex,ey]
    simp only [z,bx,by',dev_blend]
    module
  have hx' : InFace t x.val := ⟨_,_,hu,hv,huv,ex⟩
  have hy' : InFace t y.val := ⟨_,_,hs,hw,hsw,ey⟩
  have hm : c*r = a := div_mul_cancel₀ _ hr
  refine ⟨z,(direct p t ht hx' (y := z) hz).cost.trans ?_,
    (direct p t ht (x := z) hz hy').cost.trans ?_⟩
  · rw [dist_eq_norm,he,show dev p x.val - ((1-c) • dev p x.val + c • dev p y.val) =
        c • (dev p x.val - dev p y.val) by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,← dist_eq_norm]
    exact hm.le
  · rw [dist_eq_norm,he,show (1-c) • dev p x.val + c • dev p y.val - dev p y.val =
        (1-c) • (dev p x.val - dev p y.val) by module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hc',← dist_eq_norm,sub_mul,one_mul]
    exact (congrArg (fun u => r-u) hm).le
theorem Walk.cut (C : Complex T) (N : Walk p T x y l)
    (ha : 0 ≤ a) (h : a ≤ l) : ∃ z, intrinsic p x z ≤ a ∧ intrinsic p z y ≤ l-a := by
  induction N generalizing a with
  | stay x =>
    exact ⟨x,((C.weight p).self _).le.trans ha,((C.weight p).self _).le.trans (sub_nonneg.mpr h)⟩
  | @step x y z r t ht hx hy tail ih =>
    let b := dist (dev p x.val) (dev p y.val)
    rcases le_total a b with hab|hab
    · obtain ⟨u,hxu,huy⟩ := C.cut_face ht hx hy ha hab
      exact ⟨u,hxu,(C.triangle p u y z).trans (by linarith only [huy,tail.cost])⟩
    · obtain ⟨u,hyu,huz⟩ := ih (sub_nonneg.mpr hab) (by unfold b; linarith)
      have hd : intrinsic p x y ≤ b := (direct p t ht hx hy).cost
      exact ⟨u,(C.triangle p x y u).trans (by linarith only [hd,hyu]),
        by unfold b at huz;linarith only [huz]⟩
theorem Complex.subdivides (C : Complex T) (p : V → Plane) :
    Subdivides (intrinsic (T := T) p) := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  apply attainment_by_cuts (X := Point T)
  intro x y t ht hxy r hr
  obtain ⟨l,hl,h⟩ := exists_lt_of_csInf_lt (C.paths p x y) hr
  obtain ⟨z,hz,hz'⟩ := hl.cut C ht (hxy.trans hl.cost)
  exact ⟨z,hz,hz'.trans (sub_le_sub_right h.le _)⟩
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical RealInnerProductSpace
theorem along_unit {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (hu : 0 < dist a b) :
    c - b = dist b c • unit a b := by
  let w := unit a b
  have hw : ‖w‖ = 1 := unit_norm (dist_pos.mp hu)
  have he : c-a = dist a b • w + (c-b) := by
    rw [← show b-a = dist a b • w from arm_decompose (dist_pos.mp hu)]
    abel
  have hn := norm_add_sq_real (dist a b • w) (c-b)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hu,hw,mul_one,← dist_eq_norm,
    ← dist_eq_norm,dist_comm c a,dist_comm c b,← h,real_inner_smul_left] at hn
  have hi : ⟪w,c-b⟫ = dist b c := by
    apply mul_left_cancel₀ hu.ne'
    linarith
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hs := norm_sub_sq_real (c-b) (dist b c • w)
  rw [real_inner_smul_right,real_inner_comm,hi,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg dist_nonneg,hw,← dist_eq_norm c b,dist_comm c b] at hs
  change ‖c-b-dist b c • w‖ = 0
  exact sq_eq_zero_iff.mp (by linarith only [hs])
theorem straight_extension {a b c d : Plane}
    (h : dist a b + dist b c = dist a c)
    (k : dist b c + dist c d = dist b d)
    (hbc : 0 < dist b c) :
    dist a c + dist c d = dist a d := by
  have hr := along_unit (a := c) (b := b) (c := a)
    (by rw [dist_comm c b,dist_comm b a,dist_comm c a,add_comm,h])
    (by rwa [dist_comm])
  have e : unit c b = -unit b c := by
    rw [unit,unit,← neg_sub b c,norm_neg,smul_neg,neg_neg]
  rw [e,smul_neg,dist_comm b a] at hr
  have ht := along_unit k hbc
  have hm := arm_decompose (dist_pos.mp hbc)
  have hd : d-a = (dist a b + dist b c + dist c d) • unit b c := by
    rw [add_smul,add_smul,← ht,← hm]
    rw [show dist a b • unit b c = -(a-b) by rw [hr,neg_neg]]
    abel
  rw [← h,dist_comm a d,dist_eq_norm d a,hd,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),unit_norm (dist_pos.mp hbc),mul_one]
variable {X V : Type*}
def StarMetric (d : X → X → ℝ) (f : X → Plane) : Prop :=
  ∀ x, ∃ ε > 0, ∀ y, d x y < ε → d x y = dist (f x) (f y)
def FlatOff (d : X → X → ℝ) (f : X → Plane) (v : V → X) : Prop :=
  ∀ x, (∀ i, 0 < d x (v i)) →
    ∃ ε > 0, ∀ y z, d x y < ε → d x z < ε → d y z = dist (f y) (f z)
theorem maximal_any [PseudoMetricSpace X] [ProperSpace X]
    (f : X → Plane) (v : V → X) (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (sub : Subdivides (dist (α := X))) (star : StarMetric dist f) (flat : FlatOff dist f v)
    (a x : X) :
    dist a x = dist (f a) (f x) ∨ ∃ j, 0 < dist a (v j) ∧ 0 < dist (v j) x ∧
      dist a x = dist a (v j) + dist (v j) x := by
  have hc : Continuous f := by
    apply LipschitzWith.continuous (K := 1)
    exact LipschitzWith.of_dist_le_mul fun x y => by simpa using short x y
  let K := closedBall a (dist a x) ∩
    {z | dist a z + dist z x = dist a x ∧ dist a z = dist (f a) (f z)}
  have hk : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  have mem (z : X) (h : dist a z + dist z x = dist a x)
      (e : dist a z = dist (f a) (f z)) : z ∈ K :=
    ⟨mem_closedBall.mpr (by rw [dist_comm];linarith [dist_nonneg (x := z) (y := x)]),h,e⟩
  have ha := mem a (by simp) (by simp)
  obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn ⟨a,ha⟩ ((continuous_const (y := a)).dist continuous_id).continuousOn
  have hz1 := hz.2.1
  have hz2 := hz.2.2
  by_cases h0 : dist z x = 0
  · left
    have he : f z = f x := dist_eq_zero.mp (le_antisymm ((short z x).trans_eq h0) dist_nonneg)
    rw [← he,← hz2]
    linarith
  have hzx : 0 < dist z x := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
  have haz : 0 < dist a z := by
    obtain ⟨ε,hε,st⟩ := star a
    let r := min (ε/2) (dist a x)
    have hax : 0 < dist a x := by linarith [dist_nonneg (x := a) (y := z)]
    have hr : 0 < r := lt_min (by positivity) hax
    obtain ⟨b,hb,hb'⟩ := sub a x r hr.le (min_le_right _ _)
    have hbe : dist a b < ε := hb.trans_lt ((min_le_left _ _).trans_lt (by linarith))
    exact (hr.trans_eq hb.symm).trans_le (hm (mem b (by linarith) (st b hbe)))
  by_cases hj : ∃ j, dist z (v j) = 0
  · obtain ⟨j,hj⟩ := hj
    have e1 : dist (v j) x = dist z x := by
      linarith [dist_triangle z (v j) x,dist_triangle (v j) z x,dist_comm z (v j)]
    have e2 : dist a (v j) = dist a z := by
      linarith [dist_triangle a (v j) z,dist_triangle a z (v j),dist_comm z (v j)]
    exact .inr ⟨j,by rw [e2]; exact haz,
      by rw [e1]; exact hzx, by rw [e1,e2,hz1]⟩
  push Not at hj
  obtain ⟨ε,hε,local_eq⟩ := flat z (fun j => lt_of_le_of_ne dist_nonneg (hj j).symm)
  let r := min (min (dist a z) (dist z x)) (ε/2)
  have hr : 0 < r := lt_min (lt_min haz hzx) (by positivity)
  have hrε : r < ε := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨b,hb,hb'⟩ := sub z a r hr.le (by rw [dist_comm]; exact (min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨c,hc',hc''⟩ := sub z x r hr.le ((min_le_left _ _).trans (min_le_right _ _))
  have hn : dist a b + dist b z = dist a z := by linarith [dist_comm a b,dist_comm b z,dist_comm a z]
  have hnc : dist a c + dist c x = dist a x := by
    linarith [dist_triangle a c x,dist_triangle a z c]
  have hbc : dist b z + dist z c = dist b c := by
    linarith [dist_triangle b z c,dist_triangle a b c,dist_triangle a c x]
  have hbz := local_eq b z (hb.trans_lt hrε) (by simpa using hε)
  have hzc := local_eq z c (by simpa using hε) (hc'.trans_lt hrε)
  have he := local_eq b c (hb.trans_lt hrε) (hc'.trans_lt hrε)
  have hl : dist (f a) (f b) + dist (f b) (f z) = dist (f a) (f z) := by
    linarith only [short a b,hn,hbz,hz2,dist_triangle (f a) (f b) (f z)]
  have he' := straight_extension hl (d := f c) (by rw [← hbz,← hzc,← he,hbc])
    (by rw [← hbz,dist_comm b z,hb]; exact hr)
  have hce : dist a c = dist (f a) (f c) := by linarith
  have hle : dist a c ≤ dist a z := hm (mem c hnc hce)
  exfalso
  linarith
theorem maximal_straight [PseudoMetricSpace X] [ProperSpace X]
    (f : X → Plane) (v : V → X) (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (sub : Subdivides (dist (α := X))) (star : StarMetric dist f) (flat : FlatOff dist f v)
    (i : V) (x : X) :
    dist (v i) x = dist (f (v i)) (f x) ∨ ∃ j, i ≠ j ∧ 0 < dist (v j) x ∧
      dist (v i) x = dist (v i) (v j) + dist (v j) x := by
  rcases maximal_any f v short sub star flat (v i) x with h|⟨j,hj,hx,he⟩
  · exact .inl h
  · exact .inr ⟨j,by rintro rfl; simp at hj,hx,he⟩
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Metric Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}
def Regular (T : Finset (Face V)) (p : V → Plane) : Prop :=
  ∀ t ∈ T, Set.InjOn (dev p) {z | InFace t z}
omit [Fintype V] in
theorem face_compact (t : Face V) : IsCompact {u | InFace t u} := by
  let k := fun w : ℝ × ℝ => blend t w.1 w.2
  have hc : Continuous k := by
    apply continuous_pi
    intro i
    unfold k blend
    fun_prop
  have he : {u | InFace t u} = k '' delta := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hy,hxy,rfl⟩
      exact ⟨(x,y),⟨hx,hy,hxy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy,hxy⟩,rfl⟩
      exact ⟨x,y,hx,hy,hxy,rfl⟩
  rw [he]
  exact delta_compact.image hc
omit [DecidableEq V] in
theorem dev_continuous (p : V → Plane) : Continuous (dev p) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
theorem Regular.seams (h : Regular T p) (x : Point T) :
    ∃ ε > 0, ∀ t ∈ T, ∀ u ∈ T, ∀ z, InFace t x.val → InFace t z → InFace u z →
      dist (dev p x.val) (dev p z) < ε → InFace u x.val := by
  have aux (t u : Face V) : ∀ᶠ ε in 𝓝 (0:ℝ), t ∈ T → u ∈ T →
      ∀ z, InFace t x.val → InFace t z → InFace u z →
        dist (dev p x.val) (dev p z) < ε → InFace u x.val := by
    by_cases ok : t ∈ T ∧ InFace t x.val ∧ ¬ InFace u x.val ∧
        ∃ z, InFace t z ∧ InFace u z
    · obtain ⟨ht,hx,hu,hne⟩ := ok
      have hk := (face_compact t).inter_right (face_compact u).isClosed
      obtain ⟨w,⟨hw,hw'⟩,hm⟩ := hk.exists_isMinOn hne
        ((continuous_const (y := dev p x.val)).dist (dev_continuous p)).continuousOn
      have hp : 0 < dist (dev p x.val) (dev p w) := by
        apply dist_pos.mpr
        intro he
        exact hu ((h _ ht hx hw he).symm ▸ (show InFace u w from hw'))
      apply (eventually_lt_nhds hp).mono
      intro ε hε _ _ z _ hz hz' hd
      exact (not_le_of_gt (hd.trans hε) (hm ⟨hz,hz'⟩)).elim
    · exact Eventually.of_forall fun _ ht _ z hx hz hz' _ =>
        Classical.byContradiction fun hu => ok ⟨ht,hx,hu,z,hz,hz'⟩
  have all := eventually_all.mpr fun t => eventually_all.mpr (aux t)
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he⟩ := (ht.and (all.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,hε,fun t ht u hu => he t u ht hu⟩
theorem Regular.star_faces (h : Regular T p) (C : Complex T) (x : Point T) :
    ∃ ε > 0, ∀ y, intrinsic p x y < ε → ∀ u ∈ T, InFace u y.val → InFace u x.val := by
  obtain ⟨ε,hε,seam⟩ := h.seams x
  have aux {a b : Point T} {l : ℝ} (N : Walk p T a b l)
      (near : dist (dev p x.val) (dev p a.val) + l < ε)
      (start : ∀ u ∈ T, InFace u a.val → InFace u x.val) :
      ∀ u ∈ T, InFace u b.val → InFace u x.val := by
    induction N with
    | stay => exact start
    | @step a b c r t ht ha hb tail ih =>
      have hn : dist (dev p x.val) (dev p b.val) + r < ε := by
        linarith only [near,dist_triangle (dev p x.val) (dev p a.val) (dev p b.val)]
      apply ih hn
      intro u hu hb'
      exact seam t ht u hu b.val (start t ht ha) hb hb' (by linarith only [hn,tail.nn])
  refine ⟨ε,hε,?_⟩
  intro y hy
  obtain ⟨l,hl,he⟩ := exists_lt_of_csInf_lt (C.paths p x y) hy
  exact aux hl (by simpa using he) fun _ _ h => h
theorem Regular.star (h : Regular T p) (C : Complex T) :
    StarMetric (intrinsic p) (fun x : Point T => dev p x.val) := by
  intro x
  obtain ⟨ε,hε,hh⟩ := h.star_faces C x
  refine ⟨ε,hε,?_⟩
  intro y hy
  obtain ⟨t,ht,hty⟩ := y.property
  exact le_antisymm (direct p t ht (x := x) (y := y) (hh _ hy _ ht hty) hty).cost (C.short p x y)
theorem Regular.separated (h : Regular T p) (C : Complex T) {x y : Point T}
    (e : intrinsic p x y = 0) : x = y := by
  obtain ⟨ε,hε,hh⟩ := h.star_faces C x
  obtain ⟨t,ht,hy⟩ := y.property
  have he := dist_eq_zero.mp (le_antisymm ((C.short p x y).trans_eq e) dist_nonneg)
  exact Subtype.ext (h _ ht (hh y (e.trans_lt hε) t ht hy) hy he)
theorem Regular.labels (h : Regular T p) (C : Complex T) : Separated C p := by
  intro i j hne
  apply lt_of_le_of_ne ((C.dist_weights p).nn i j)
  intro e
  have he : atom i = atom j := congrArg Subtype.val
    (h.separated C (x := vertex C i) (y := vertex C j) e.symm)
  simpa [atom,hne] using congrFun he i
def Flat (C : Complex T) (p : V → Plane) :=
  FlatOff (intrinsic p) (fun x : Point T => dev p x.val) (vertex C)
theorem Regular.straight (h : Regular T p) (C : Complex T) (flat : Flat C p) :
    Straight C p := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  intro i x
  have hm := maximal_straight (fun z : Point T => dev p z.val) (vertex C)
    (C.short p) (C.subdivides p) (h.star C) flat i x
  rcases hm with he|ho
  · left
    rwa [show dev p (vertex C i).val = p i from dev_atom p i] at he
  · exact .inr ho
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical RealInnerProductSpace
private theorem antipodes {x y z w : Plane} {r : ℝ} (hr : 0 < r)
    (hx : dist x z = r) (hy : dist z y = r) (hw : dist z w = r)
    (hxy : dist x y = r+r) (hxw : dist x w = r+r) : y = w := by
  have pos := hr.trans_eq hx.symm
  have ht := along_unit (a := x) (b := z) (c := y) (by linarith) pos
  have hs := along_unit (a := x) (b := z) (c := w) (by linarith) pos
  rw [hy] at ht
  rw [hw] at hs
  have he := ht.trans hs.symm
  exact sub_left_inj.mp he
variable {X V : Type*} [PseudoMetricSpace X]
theorem no_branch [ProperSpace X] (f : X → Plane) (v : V → X)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    {b a c z : X} (sep : 0 < dist a c) (hb : 0 < dist b z)
    (equal : dist b a = dist b c) (ha : dist b z + dist z a = dist b a)
    (hc : dist b z + dist z c = dist b c)
    (clear : ∀ u, 0 < dist b u → 0 < dist u c → dist b u + dist u c = dist b c →
      ∀ i, 0 < dist u (v i)) : False := by
  let K := closedBall b (dist b c) ∩
    {u | dist b u + dist u a = dist b a ∧ dist b u + dist u c = dist b c}
  have hk : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have mem (u : X) (h1 : dist b u + dist u a = dist b a)
      (h2 : dist b u + dist u c = dist b c) : u ∈ K :=
    ⟨mem_closedBall.mpr (by rw [dist_comm];linarith [dist_nonneg (x := u) (y := c)]),h1,h2⟩
  obtain ⟨u,hu,hm⟩ := hk.exists_isMaxOn ⟨z,mem z ha hc⟩
    ((continuous_const (y := b)).dist continuous_id).continuousOn
  have h1 := hu.2.1
  have h2 := hu.2.2
  have hbu : 0 < dist b u := hb.trans_le (hm (mem z ha hc))
  have huc : 0 < dist u c := by linarith [dist_triangle a u c,dist_comm a u]
  obtain ⟨ε,hε,fl⟩ := flat u (clear u hbu huc h2)
  let r := min (min (dist b u) (dist u c)) (ε/2)
  have hr : 0 < r := lt_min (lt_min hbu huc) (by positivity)
  have re : r < ε := (min_le_right _ _).trans_lt (by linarith)
  have ra : r ≤ dist u a := by
    rw [show dist u a = dist u c by linarith]
    exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨x,hx,hx'⟩ := sub u b r hr.le (by rw [dist_comm]; exact (min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨y,hy,hy'⟩ := sub u a r hr.le ra
  obtain ⟨w,hw,hw'⟩ := sub u c r hr.le ((min_le_left _ _).trans (min_le_right _ _))
  rw [dist_comm x b,dist_comm u b] at hx'
  have hxy : dist x y = r+r := by
    linarith only [hx,hx',hy,hy',h1,dist_comm u x,dist_triangle x u y,
      dist_triangle b x y,dist_triangle b y a]
  have hxw : dist x w = r+r := by
    linarith only [hx,hx',hw,hw',h2,dist_comm u x,dist_triangle x u w,
      dist_triangle b x w,dist_triangle b w c]
  have ux := hx.trans_lt re
  have uy := hy.trans_lt re
  have uw := hw.trans_lt re
  have uu : dist u u < ε := by simpa using hε
  have eq := antipodes hr ((fl x u ux uu).symm.trans ((dist_comm _ _).trans hx))
    ((fl u y uu uy).symm.trans hy) ((fl u w uu uw).symm.trans hw)
    ((fl x y ux uy).symm.trans hxy) ((fl x w ux uw).symm.trans hxw)
  have h0 := fl y w uy uw
  rw [eq,dist_self] at h0
  have hby : dist b y = dist b u + r := by
    linarith only [dist_triangle b u y,dist_triangle b y a,h1,hy,hy']
  have my : y ∈ K := mem y (by linarith only [h1,hby,hy'])
    (by linarith only [dist_triangle b y c,dist_triangle y w c,h2,hw',hby,h0])
  have he : dist b y ≤ dist b u := hm my
  linarith only [he,hby,hr]
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X V : Type*} [PseudoMetricSpace X] [DecidableEq V] [Fintype V] {v : V → X}
def Critical (v : V → X) (i j : V) :=
  induced v i j = bottle (induced v) i j
def Meets (v : V → X) (i j : V) (x : X) :=
  dist (v i) x + dist x (v j) = dist (v i) (v j)
namespace Critical
variable {b c a i j : V} {z : X}
theorem symm (e : Critical v b c) : Critical v c b :=
  ((induced_weights v).swap _ _).trans (e.trans ((induced_weights v).ultra.swap _ _))
theorem bypass (e : Critical v b c) (a : V) :
    dist (v b) (v c) ≤ max (dist (v b) (v a)) (dist (v a) (v c)) := by
  let W := induced_weights v
  exact e.le.trans ((W.ultra.tri b a c).trans (max_le_max (W.bottle_le _ _) (W.bottle_le _ _)))
theorem clear (e : Critical v b c) (u : X) (hb : 0 < dist (v b) u) (hc : 0 < dist u (v c))
    (h : Meets v b c u) (j : V) : 0 < dist u (v j) := by
  by_contra! h0
  have hh := e.bypass j
  unfold Meets at h
  rcases le_max_iff.mp hh with k|k
  · linarith [dist_triangle (v b) u (v j)]
  · linarith [dist_triangle (v j) u (v c),dist_comm u (v j)]
theorem half_pos (e : Critical v b c) (h : Meets v b c z)
    (sep : ∀ i j, i ≠ j → 0 < dist (v i) (v j)) (ne : b ≠ a) (ne' : a ≠ c) :
    0 < dist z (v a) := by
  by_contra! h0
  have hb : 0 < dist (v b) z := by linarith [sep b a ne,dist_triangle (v b) z (v a)]
  have hc : 0 < dist z (v c) := by
    linarith [sep a c ne',dist_triangle (v a) z (v c),dist_comm (v a) z]
  exact (not_le_of_gt (e.clear z hb hc h a)) h0
omit [DecidableEq V] [Fintype V] in
theorem rev (h : Meets v b c z) : Meets v c b z := by
  unfold Meets at *
  rw [dist_comm (v c) z,dist_comm z (v b),dist_comm (v c) (v b),add_comm,h]
variable [ProperSpace X] {f : X → Plane}
theorem shortcut (e : Critical v b c) (h : Meets v b c z)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    (hp : 0 < dist z (v b)) (sep : 0 < dist (v a) (v c))
    (ha : dist z (v a) ≤ dist z (v c)) : dist (v b) (v a) < dist (v b) (v c) := by
  by_contra! hle
  have he := dist_triangle (v b) z (v a)
  have hc := h
  unfold Meets at hc
  exact no_branch f v sub flat sep (by rwa [dist_comm]) (by linarith) (by linarith) h e.clear
theorem nearest (e : Critical v b c) (h : Meets v b c z)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    (sep : ∀ i j, i ≠ j → 0 < dist (v i) (v j)) (ba : b ≠ a) (ac : a ≠ c)
    (ha : dist z (v a) ≤ min (dist z (v b)) (dist z (v c))) : False := by
  have hr := e.half_pos h sep ba ac
  obtain ⟨hb,hc⟩ := le_min_iff.mp ha
  have h1 := e.shortcut h sub flat (hr.trans_le hb) (sep a c ac) hc
  have h2 := e.symm.shortcut (rev h) sub flat (hr.trans_le hc) (sep a b ba.symm) hb
  rw [dist_comm (v c) (v a),dist_comm (v c) (v b)] at h2
  exact (not_le_of_gt (max_lt h1 h2)) (e.bypass a)
theorem disjoint (e : Critical v b c) (h : Meets v b c z)
    (g : Critical v i j) (k : Meets v i j z)
    (sub : Subdivides (dist (α := X))) (flat : FlatOff dist f v)
    (sep : ∀ i j, i ≠ j → 0 < dist (v i) (v j))
    (bi : b ≠ i) (bj : b ≠ j) (ci : c ≠ i) (cj : c ≠ j) : False := by
  rcases le_total (min (dist z (v i)) (dist z (v j)))
    (min (dist z (v b)) (dist z (v c))) with H|H
  · rcases min_choice (dist z (v i)) (dist z (v j)) with m|m <;> rw [m] at H
    · exact e.nearest h sub flat sep bi ci.symm H
    · exact e.nearest h sub flat sep bj cj.symm H
  · rcases min_choice (dist z (v b)) (dist z (v c)) with m|m <;> rw [m] at H
    · exact g.nearest k sub flat sep bi.symm bj H
    · exact g.nearest k sub flat sep ci.symm cj H
end Critical
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
structure Reduced {X V : Type*} [DecidableEq X] (d : X → X → ℝ)
    (v : V → X) (P : Finset X) : Prop where
  size : 3 ≤ P.card
  labels : ∀ x ∈ P, ∃ i, v i = x
  cut : ∀ i (A B : Finset X), A ∪ B = P → Disjoint A B → A.Nonempty → B.Nonempty →
    steiner d (insert (v i) A) + steiner d (insert (v i) B) ≤ steiner d P →
    A = {v i} ∨ B = {v i}
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {D : Family V} {I : Pattern V}
theorem Complex.inj (C : Complex T) : Function.Injective (vertex C) := by
  intro i j h
  have he : atom i = atom j := congrArg Subtype.val h
  by_contra hn
  simpa [atom,hn] using congrFun he i
def Regular.metric (h : Regular T p) (C : Complex T) : MetricSpace (Point T) where
  toPseudoMetricSpace := C.metric p
  eq_of_dist_eq_zero := fun e => h.separated C e
theorem Family.Maximum.cut_marks (H : D.Maximum I p)
    (sep : Separated I.connected p) (i : V) {A B : Finset V}
    (cover : A ∪ B = I.marks) (apart : Disjoint A B)
    (na : A.Nonempty) (nb : B.Nonempty)
    (cost_le : cost I.connected p (insert i A) + cost I.connected p (insert i B) ≤ I.S p) :
    A = {i} ∨ B = {i} := by
  have both : cost I.connected p (insert i I.marks) ≤ I.S p := by
    let := I.connected.metric p
    let : ProperSpace (Point I.faces) := I.connected.proper p
    apply le_trans _ cost_le
    unfold cost
    rw [← cover,image_insert,image_union,image_insert,image_insert,
      ← insert_union]
    have he := steiner_join (mem_insert_self (vertex I.connected i) (A.image (vertex I.connected)))
      (mem_insert_self (vertex I.connected i) (B.image (vertex I.connected)))
    rw [insert_union,union_insert,insert_idem,← insert_union] at he
    exact he
  have hi : i ∈ I.marks :=
    Classical.byContradiction fun h => (not_le_of_gt (H.extra_label sep h)) (both.trans_eq H.norm)
  apply Classical.byContradiction
  intro h
  push Not at h
  have sa : 2 ≤ (insert i A).card := by
    obtain ⟨x,hx⟩ := na
    apply Classical.byContradiction
    intro hle
    push Not at hle
    have hc := card_pos.mpr (insert_nonempty i A)
    obtain ⟨u,he⟩ := card_eq_one.mp (by omega : (insert i A).card = 1)
    have hu : i = u := mem_singleton.mp (he ▸ mem_insert_self i A)
    subst u
    exact h.1 (eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨x,hx⟩,fun y hy => mem_singleton.mp (he ▸ mem_insert_of_mem hy)⟩)
  have sb : 2 ≤ (insert i B).card := by
    obtain ⟨x,hx⟩ := nb
    apply Classical.byContradiction
    intro hle
    push Not at hle
    have hc := card_pos.mpr (insert_nonempty i B)
    obtain ⟨u,he⟩ := card_eq_one.mp (by omega : (insert i B).card = 1)
    have hu : i = u := mem_singleton.mp (he ▸ mem_insert_self i B)
    subst u
    exact h.2 (eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨x,hx⟩,fun y hy => mem_singleton.mp (he ▸ mem_insert_of_mem hy)⟩)
  have he : insert i A ∪ insert i B = I.marks := by
    rw [insert_union,union_insert,insert_idem,cover,insert_eq_of_mem hi]
  have lt1 : (insert i A).card < I.marks.card := by
    obtain ⟨x,hx,hn⟩ := exists_mem_ne sb i
    apply card_lt_card
    refine ⟨subset_union_left.trans (le_of_eq he),fun hs => ?_⟩
    have hx' := hs (he ▸ mem_union_right (insert i A) hx)
    exact disjoint_left.mp apart ((mem_insert.mp hx').resolve_left hn)
      ((mem_insert.mp hx).resolve_left hn)
  have lt2 : (insert i B).card < I.marks.card := by
    obtain ⟨x,hx,hn⟩ := exists_mem_ne sa i
    apply card_lt_card
    refine ⟨subset_union_right.trans (le_of_eq he),fun hs => ?_⟩
    have hx' := hs (he ▸ mem_union_left (insert i B) hx)
    exact disjoint_left.mp apart ((mem_insert.mp hx).resolve_left hn)
      ((mem_insert.mp hx').resolve_left hn)
  exact (not_le_of_gt (H.no_split sep (mem_insert_self i A) (mem_insert_self i B) he sa sb lt1 lt2)) cost_le
theorem Family.Maximum.reduced (H : D.Maximum I p)
    (sep : Separated I.connected p) :
    Reduced (intrinsic p) (vertex I.connected) (I.marks.image (vertex I.connected)) := by
  let f := vertex I.connected
  have inj := I.connected.inj
  refine ⟨by rw [card_image_of_injective _ inj]; exact I.three H.violates,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,e⟩ := mem_image.mp hx
    exact ⟨i,e⟩
  intro i A B he dis na nb hs
  let L := I.marks.filter (fun j => f j ∈ A)
  let R := I.marks.filter (fun j => f j ∈ B)
  have hl : L.image f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (show x ∈ I.marks.image f by rw [← he]; simp [hx])
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hx⟩)
  have hr : R.image f = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (show x ∈ I.marks.image f by rw [← he]; simp [hx])
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hx⟩)
  have ec : L ∪ R = I.marks := by
    apply image_injective inj
    rw [image_union,hl,hr,he]
  have dd : Disjoint L R := disjoint_left.mpr fun _ l r =>
    disjoint_left.mp dis (mem_filter.mp l).2 (mem_filter.mp r).2
  have hc : cost I.connected p (insert i L) + cost I.connected p (insert i R) ≤ I.S p := by
    unfold cost
    rw [image_insert,image_insert,show L.image (vertex I.connected) = A from hl,
      show R.image (vertex I.connected) = B from hr]
    exact hs
  rw [← hl] at na
  rw [← hr] at nb
  rcases H.cut_marks sep i ec dd (image_nonempty.mp na) (image_nonempty.mp nb) hc with k|k
  · exact .inl (by rw [← hl,k,image_singleton])
  · exact .inr (by rw [← hr,k,image_singleton])
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
theorem angle_test {z u v : Plane} (hu : z ≠ u) (hv : z ≠ v)
    (test : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let a := unit z u + unit z v
      dist z u + dist z v ≤ t * ‖a‖ + dist (z+t • a) u + dist (z+t • a) v) :
    ⟪unit z u,unit z v⟫ ≤ -(1/2 : ℝ) := by
  let a := unit z u + unit z v
  let k := ‖a‖^2 / (2 * dist z u) + ‖a‖^2 / (2 * dist z v)
  have lim : Tendsto (fun t : ℝ => ‖a‖ + t*k) (𝓝[>] 0) (𝓝 ‖a‖) := by
    have hh := (tendsto_const_nhds (x := ‖a‖)).add ((tendsto_id (x := 𝓝 (0:ℝ))).mul_const k)
    simpa using hh.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have diff : ⟪unit z u + unit z v,a⟫ ≤ ‖a‖ := by
    apply ge_of_tendsto lim
    filter_upwards [test,self_mem_nhdsWithin] with t h ht
    change 0 < t at ht
    change dist z u + dist z v ≤ t * ‖a‖ + dist (z+t • a) u + dist (z+t • a) v at h
    rw [inner_add_left]
    apply le_of_mul_le_mul_left _ ht
    unfold k
    linarith only [h,arm_error hu a t,arm_error hv a t]
  change ⟪a,a⟫ ≤ ‖a‖ at diff
  rw [real_inner_self_eq_norm_sq] at diff
  have ht : ‖a‖^2 ≤ 1 := by nlinarith
  unfold a at ht
  rw [norm_add_sq_real,unit_norm hu,unit_norm hv] at ht
  linarith
theorem unit_between {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (hp : 0 < dist a b) : c-a = dist a c • unit a b := by
  rw [← h,add_smul,← along_unit h hp,← arm_decompose (dist_pos.mp hp)]
  abel
theorem between_dir {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (hp : 0 < dist a b) : unit a b = unit a c := by
  have hpos : 0 < dist a c := by linarith [dist_nonneg (x := b) (y := c)]
  apply smul_right_injective (M := Plane) hpos.ne'
  dsimp only
  rw [← unit_between h hp,← arm_decompose (dist_pos.mp hpos)]
theorem midpoint_developed {a b c : Plane} (h : dist a b + dist b c = dist a c)
    (eq : dist a b = dist b c) : (2:ℝ) • b = a+c := by
  by_cases hn : a = b
  · subst b
    rw [dist_self] at eq
    rw [dist_eq_zero.mp eq.symm,two_smul]
  have e := along_unit h (dist_pos.mpr hn)
  rw [← eq,← arm_decompose hn] at e
  rw [two_smul]
  calc
    b+b = b+(b-a)+a := by abel
    _ = _ := by rw [← e];abel
variable {X : Type*} [MetricSpace X] {z : X} {f : X → Plane} {ε : ℝ}
def Chart (f : X → Plane) (z : X) (ε : ℝ) : Prop :=
  ∀ x y, dist z x < ε → dist z y < ε → dist x y = dist (f x) (f y)
theorem Chart.part (ch : Chart f z ε) (sub : Subdivides (dist (α := X)))
    {u : X} (hu : dist z u < ε) {t : ℝ} (ht : 0 < t) (h : t ≤ dist z u) :
    ∃ x, dist z x = t ∧ f x = f z + t • unit (f z) (f u) := by
  obtain ⟨x,hx,hx'⟩ := sub z u t ht.le h
  have hzx : dist z x < ε := hx.trans_lt (h.trans_lt hu)
  have zz : dist z z < ε := by rw [dist_self]; linarith
  have pos : 0 < dist (f z) (f x) := by rw [← ch z x zz hzx,hx]; exact ht
  have btw : dist (f z) (f x) + dist (f x) (f u) = dist (f z) (f u) := by
    rw [← ch _ _ zz hzx,← ch _ _ hzx hu,← ch _ _ zz hu,hx,hx']; ring
  exact ⟨x,hx,by
    rw [← between_dir btw pos,← hx,ch z x zz hzx,← arm_decompose (dist_pos.mp pos)]
    abel⟩
theorem Chart.move (ch : Chart f z ε) (sub : Subdivides (dist (α := X)))
    {u v : X} (hu : dist z u < ε) (hv : dist z v < ε) {t : ℝ} (ht : 0 < t)
    (htu : 2*t ≤ dist z u) (htv : 2*t ≤ dist z v) (he : 4*t < ε) :
    ∃ w, dist z w < ε ∧ f w = f z + t • (unit (f z) (f u) + unit (f z) (f v)) := by
  obtain ⟨x,hx,ex⟩ := ch.part sub hu (by positivity) htu
  obtain ⟨y,hy,ey⟩ := ch.part sub hv (by positivity) htv
  obtain ⟨w,hw,hw'⟩ := sub x y (dist x y/2) (by positivity) (by linarith [dist_nonneg (x := x) (y := y)])
  have hxy : dist x y ≤ 4*t := by linarith [dist_triangle x z y,dist_comm x z]
  have hzw : dist z w < ε := by linarith [dist_triangle z x w]
  have hxx : dist z x < ε := by linarith
  have hyy : dist z y < ε := by linarith
  have e : (2:ℝ) • f w = f x + f y := by
    apply midpoint_developed
    · rw [← ch _ _ hxx hzw,← ch _ _ hzw hyy,← ch _ _ hxx hyy];linarith
    · rw [← ch _ _ hxx hzw,← ch _ _ hzw hyy];linarith
  rw [ex,ey] at e
  refine ⟨w,hzw,?_⟩
  apply smul_right_injective (M := Plane) (show (2:ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [e]; module
theorem Chart.angle (ch : Chart f z ε) (sub : Subdivides (dist (α := X)))
    {u v : X} (nu : z ≠ u) (nv : z ≠ v)
    (hu : dist z u < ε) (hv : dist z v < ε)
    (test : ∀ w, dist z u + dist z v ≤ dist z w + dist w u + dist w v) :
    ⟪unit (f z) (f u),unit (f z) (f v)⟫ ≤ -(1/2 : ℝ) := by
  have hp := dist_pos.mpr nu
  have hq := dist_pos.mpr nv
  have hε := hp.trans hu
  have hz : dist z z < ε := by simpa using hε
  apply angle_test (dist_pos.mp (hp.trans_eq (ch _ _ hz hu)))
    (dist_pos.mp (hq.trans_eq (ch _ _ hz hv)))
  have event (a b : ℝ) (hb : 0 < b) : ∀ᶠ t in 𝓝[>] (0:ℝ), a*t < b :=
    ((continuous_const.mul continuous_id).tendsto (0 : ℝ) |>.eventually
      (eventually_lt_nhds (by simpa using hb : a*0 < b))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,event 2 _ hp,event 2 _ hq,event 4 _ hε] with t ht hu' hv' he
  change 0 < t at ht
  obtain ⟨w,hw,eq⟩ := ch.move sub hu hv ht hu'.le hv'.le he
  have h := test w
  rw [ch _ _ hz hu,ch _ _ hz hv,ch _ _ hz hw,ch _ _ hw hu,ch _ _ hw hv,eq,
    dist_comm (f z) (f z + _),dist_eq_norm (_ + _) (f z),add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  exact h
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset
open scoped Classical RealInnerProductSpace
variable {X : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X]
    {A B C D : Finset X} {z u v : X} {f : X → Plane} {ε : ℝ}
structure Tiny (z : X) (A : Finset X) (u : X) (ε : ℝ) : Prop where
  ray : HasRay z A u
  near : dist z u < ε
omit [ProperSpace X] in
theorem Tiny.ne (h : Tiny z A u ε) (ch : Chart f z ε) : f z ≠ f u := by
  have hp := dist_pos.mpr h.ray.1
  have h0 : dist z z < ε := by rw [dist_self];exact hp.trans h.near
  exact dist_pos.mp (hp.trans_eq (ch _ _ h0 h.near))
theorem Tiny.inner_le (h : Tiny z A u ε) (ch : Chart f z ε)
    (sub : Subdivides (dist (α := X))) (k : Tiny z B v ε)
    (tight : rootedCost A z + rootedCost B z ≤ rootedCost (A ∪ B) z) :
    ⟪unit (f z) (f u),unit (f z) (f v)⟫ ≤ -(1/2 : ℝ) :=
  ch.angle sub h.ray.1 k.ray.1 h.near k.near (h.ray.compare k.ray tight)
omit [ProperSpace X] in
theorem tiny_of_ray (hε : 0 < ε) (sub : Subdivides (dist (α := X))) (h : HasRay z A u) :
    ∃ b, Tiny z A b ε ∧ dist z b + dist b u = dist z u := by
  let r := min (ε/2) (dist z u)
  have hr : 0 < r := lt_min (by positivity) (dist_pos.mpr h.1)
  obtain ⟨b,hb,hb'⟩ := sub z u r hr.le (min_le_right _ _)
  have e : dist z b + dist b u = dist z u := by linarith
  refine ⟨b,⟨?_,hb.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩,e⟩
  obtain ⟨_,P,Q,he,hc⟩ := h
  exact ⟨dist_pos.mp (hr.trans_eq hb.symm),P,Q,he,by linarith only [e,hc,rooted_move P b u]⟩
theorem small_ray (hε : 0 < ε) (sub : Subdivides (dist (α := X)))
    (ha : A.Nonempty) (hz : z ∉ A) : ∃ b, Tiny z A b ε := by
  obtain ⟨u,h⟩ := ray_exists ha hz
  obtain ⟨b,hb,_⟩ := tiny_of_ray hε sub h
  exact ⟨b,hb⟩
omit [ProperSpace X] in
theorem tiny_direction (hε : 0 < ε) (sub : Subdivides (dist (α := X))) (ch : Chart f z ε)
    (short : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (h : HasRay z A u) (he : dist z u = dist (f z) (f u)) :
    ∃ b, Tiny z A b ε ∧ unit (f z) (f b) = unit (f z) (f u) := by
  obtain ⟨b,hb,hs⟩ := tiny_of_ray hε sub h
  refine ⟨b,hb,between_dir ?_ (dist_pos.mpr (hb.ne ch))⟩
  linarith only [short z b,short b u,hs,he,dist_triangle (f z) (f b) (f u)]
theorem no_four_branches (ch : Chart f z ε) (hε : 0 < ε) (sub : Subdivides (dist (α := X))) (ha : z ∉ A) (hb : z ∉ B) (hc : z ∉ C) (hd : z ∉ D)
    (na : A.Nonempty) (nb : B.Nonempty) (nc : C.Nonempty) (nd : D.Nonempty)
    (h : rootedCost A z + rootedCost B z + rootedCost C z + rootedCost D z ≤
      rootedCost (A ∪ B ∪ C ∪ D) z) : False := by
  obtain ⟨a,ra⟩ := small_ray hε sub na ha
  obtain ⟨b,rb⟩ := small_ray hε sub nb hb
  obtain ⟨c,rc⟩ := small_ray hε sub nc hc
  obtain ⟨d,rd⟩ := small_ray hε sub nd hd
  have habc : rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z := by
    linarith only [h,rooted_join (A ∪ B ∪ C) D z]
  apply no_four_rays (d := unit (f z) (f d)) (unit_norm (ra.ne ch)) (unit_norm (rb.ne ch)) (unit_norm (rc.ne ch))
  · exact ra.inner_le ch sub rb (tight_left habc)
  · apply ra.inner_le ch sub rc
    apply tight_left (C := B)
    rw [show A ∪ C ∪ B = A ∪ B ∪ C by ac_rfl]
    linarith only [habc]
  · apply rb.inner_le ch sub rc
    apply tight_left (C := A)
    rw [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl]
    linarith only [habc]
  · apply ra.inner_le ch sub rd
    apply tight_left (C := B ∪ C)
    rw [show A ∪ D ∪ (B ∪ C) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join B C z]
  · apply rb.inner_le ch sub rd
    apply tight_left (C := A ∪ C)
    rw [show B ∪ D ∪ (A ∪ C) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join A C z]
  · apply rc.inner_le ch sub rd
    apply tight_left (C := A ∪ B)
    rw [show C ∪ D ∪ (A ∪ B) = A ∪ B ∪ C ∪ D by ac_rfl]
    linarith only [h, rooted_join A B z]
end GilbertPollak.Intrinsic
end
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset
open scoped Classical RealInnerProductSpace
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X]
    {P A B C : Finset X} {z : X}
structure Geometry (X V : Type*) [MetricSpace X] where
  v : V → X
  f : X → Plane
  short : ∀ x y, dist (f x) (f y) ≤ dist x y
  sub : Subdivides (dist (α := X))
  star : StarMetric dist f
  flat : FlatOff dist f v
variable {G : Geometry X V}
def Clean (G : Geometry X V) (x y : X) :=
  ∀ i, G.v i ≠ x → G.v i ≠ y → dist x y < dist x (G.v i) + dist (G.v i) y
omit [DecidableEq X] in
theorem Clean.eq {x y : X} (h : Clean G x y) : dist x y = dist (G.f x) (G.f y) := by
  rcases maximal_any G.f G.v G.short G.sub G.star G.flat x y with he|⟨j,hj,hk,he⟩
  · exact he
  · exact ((h j (dist_pos.mp hj).symm (dist_pos.mp hk)).ne he).elim
theorem steiner_le_rooted (hP : P.Nonempty) (z : X) :
    steiner dist P ≤ rootedCost P z := steiner_mono hP (subset_insert _ _)
structure ThreeWay (P A B C : Finset X) (z : X) : Prop where
  cover : A ∪ B ∪ C = P
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  na : A.Nonempty
  nb : B.Nonempty
  nc : C.Nonempty
  cost : rootedCost A z + rootedCost B z + rootedCost C z ≤ steiner dist P
namespace ThreeWay
variable (h : ThreeWay P A B C z)
include h
omit [ProperSpace X] in
theorem flip : ThreeWay P B A C z :=
  ⟨by rw [union_comm B A,h.cover],h.ab.symm,h.bc,h.ac,h.nb,h.na,h.nc,
    by rw [add_comm (rootedCost B z)]; exact h.cost⟩
omit [ProperSpace X] in
theorem rotate : ThreeWay P B C A z :=
  ⟨by rw [show B ∪ C ∪ A = A ∪ B ∪ C by ac_rfl,h.cover],
    h.bc,h.ab.symm,h.ac.symm,h.nb,h.nc,h.na,by linarith only [h.cost]⟩
theorem tight :
    rootedCost A z + rootedCost B z + rootedCost C z ≤ rootedCost (A ∪ B ∪ C) z :=
  h.cost.trans (steiner_le_rooted (h.nc.mono subset_union_right) _ |>.trans' (le_of_eq (congrArg (steiner dist) h.cover.symm)))
theorem first_label (bad : Reduced dist G.v P) (i : V) (he : G.v i = z) : A = {z} := by
  have hh : rootedCost A z + rootedCost (B ∪ C) z ≤ steiner dist P := by
    linarith only [h.cost,rooted_join B C z]
  rw [← he] at hh
  rcases bad.cut i A (B ∪ C) (by rw [← union_assoc,h.cover])
    (disjoint_union_right.mpr ⟨h.ab,h.ac⟩) h.na (h.nb.mono subset_union_left) hh with e|e
  · exact e.trans (by rw [he])
  · obtain ⟨b,hb⟩ := h.nb
    obtain ⟨c,hc⟩ := h.nc
    have eb : b = G.v i := mem_singleton.mp (e ▸ mem_union_left C hb)
    have ec : c = G.v i := mem_singleton.mp (e ▸ mem_union_right B hc)
    exact (disjoint_left.mp h.bc hb ((eb.trans ec.symm).symm ▸ hc)).elim
theorem not_label (bad : Reduced dist G.v P) (i : V) : z ≠ G.v i := by
  intro he
  have hA := h.first_label bad i he.symm
  have hB := h.rotate.first_label bad i he.symm
  exact disjoint_left.mp h.ab (by rw [hA];exact mem_singleton_self z) (by simp [hB])
theorem outside (bad : Reduced dist G.v P) : z ∉ P := by
  intro hz
  obtain ⟨i,hi⟩ := bad.labels z hz
  exact h.not_label bad i hi.symm
theorem chart (bad : Reduced dist G.v P) : ∃ ε > 0, Chart G.f z ε :=
  G.flat z (fun i => dist_pos.mpr (h.not_label bad i))
end ThreeWay
structure Context (P A C : Finset X) (r : X) : Prop where
  cover : A ∪ C = P
  apart : Disjoint A C
  inside : A.Nonempty
  outside : C.Nonempty
  fresh : r ∉ A
  cost : rootedCost A r + rootedCost C r ≤ steiner dist P
  external : r ∈ P ∨ ∃ D E : Finset X, D.Nonempty ∧ E.Nonempty ∧ D ∪ E = C ∧
    rootedCost D r + rootedCost E r ≤ rootedCost C r
theorem ThreeWay.context (h : ThreeWay P A B C z) (bad : Reduced dist G.v P) :
    Context P A (B ∪ C) z := by
  have hm : A ∪ B ∪ C ⊆ P := le_of_eq h.cover
  refine ⟨by rw [← union_assoc,h.cover], disjoint_union_right.mpr ⟨h.ab,h.ac⟩,
    h.na,h.nb.mono subset_union_left,fun hz => h.outside bad (hm (by simp [hz])),
    by linarith only [h.cost,rooted_join B C z],?_⟩
  exact Or.inr ⟨B,C,h.nb,h.nc,rfl,tight_left h.rotate.tight⟩
variable {r : X}
omit [ProperSpace X] in
theorem Context.branch (h : Context P A C r) (p : Partition A)
    (e : rootedCost A r = p.price r z) : ThreeWay P p.left p.right C z := by
  have sl : p.left ⊆ A := subset_union_left.trans p.sub
  have sr : p.right ⊆ A := subset_union_right.trans p.sub
  refine ⟨by rw [p.cover,h.cover],p.apart,Disjoint.mono_left sl h.apart,
    Disjoint.mono_left sr h.apart,p.first,p.second,h.outside,?_⟩
  unfold Partition.price at e
  linarith only [e,h.cost,rooted_move C z r,dist_comm z r]
theorem Context.positive (h : Context P A C r) (bad : Reduced dist G.v P)
    (p : Partition A) (e : rootedCost A r = p.price r z) : r ≠ z := by
  intro hz
  subst z
  have hr := (h.branch p e).outside bad
  obtain ⟨D,E,nd,ne,he,ht⟩ := h.external.resolve_left hr
  have hs : p.left ∪ p.right ∪ D ∪ E = P := by rw [union_assoc,p.cover,he,h.cover]
  have hno : r ∉ p.left ∪ p.right ∪ D ∪ E := hs.symm ▸ hr
  simp only [mem_union,not_or] at hno
  obtain ⟨ε,hε,ch⟩ := (h.branch p e).chart bad
  apply no_four_branches ch hε G.sub hno.1.1.1 hno.1.1.2 hno.1.2 hno.2 p.first p.second nd ne
  rw [hs]
  exact le_trans (by linarith only [(h.branch p e).cost,ht]) (steiner_le_rooted (h.inside.mono (subset_union_left.trans (le_of_eq h.cover))) _)
omit [ProperSpace X] in
theorem Context.clean (h : Context P A C r) (bad : Reduced dist G.v P)
    (e : dist r z + rootedCost A z ≤ rootedCost A r) : Clean G r z := by
  intro i hi hj
  by_contra! hle
  have tight : rootedCost A (G.v i) + rootedCost C (G.v i) ≤ steiner dist P := by
    linarith only [hle,e,h.cost,rooted_move A (G.v i) z,
      rooted_move C (G.v i) r,dist_comm r (G.v i)]
  rcases bad.cut i A C h.cover h.apart h.inside h.outside tight with ha|hc
  · rw [ha,rooted_singleton,rooted_singleton] at e
    linarith only [hle,e,dist_pos.mpr hj,dist_comm z (G.v i)]
  · have ee : insert (G.v i) A = P := by rw [← h.cover,hc];ext x;simp [or_comm]
    have he : rootedCost A (G.v i) = steiner dist P := by rw [rootedCost,ee]
    have hC := h.cost
    rw [hc,rooted_singleton] at hC
    linarith only [hle,e,hC,rooted_move A (G.v i) z,he,dist_pos.mpr hi,dist_comm r (G.v i)]
end GilbertPollak.Intrinsic
end
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset
open scoped Classical RealInnerProductSpace
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X]
    {G : Geometry X V} {P A B C : Finset X} {r z : X}
def Interior (G : Geometry X V) (z : X) : Prop :=
  (∀ i, z ≠ G.v i) ∧ ∀ δ > 0, ∃ a b c,
    dist z a < δ ∧ dist z b < δ ∧ dist z c < δ ∧
    G.f z ≠ G.f a ∧ G.f z ≠ G.f b ∧ G.f z ≠ G.f c ∧
    ⟪unit (G.f z) (G.f a),unit (G.f z) (G.f b)⟫ = -(1/2 : ℝ) ∧
    unit (G.f z) (G.f a) + unit (G.f z) (G.f b) + unit (G.f z) (G.f c) = 0
theorem ThreeWay.regular (H : ThreeWay P A B C z) (bad : Reduced dist G.v P)
    {u v : X} (hu : HasRay z A u) (hv : HasRay z B v)
    (eu : dist z u = dist (G.f z) (G.f u)) (ev : dist z v = dist (G.f z) (G.f v)) :
    Interior G z ∧ ⟪unit (G.f z) (G.f u),unit (G.f z) (G.f v)⟫ = -(1/2 : ℝ) := by
  obtain ⟨ε,hε,ch⟩ := H.chart bad
  have hc : z ∉ C := fun hz => H.outside bad ((le_of_eq H.cover) (mem_union_right _ hz))
  have triple (δ : ℝ) (hd : 0 < δ) :
      ∃ a b c, Tiny z A a δ ∧ Tiny z B b δ ∧ Tiny z C c δ ∧
        G.f z ≠ G.f a ∧ G.f z ≠ G.f b ∧ G.f z ≠ G.f c ∧
        unit (G.f z) (G.f a) = unit (G.f z) (G.f u) ∧
        unit (G.f z) (G.f b) = unit (G.f z) (G.f v) ∧
        ⟪unit (G.f z) (G.f a),unit (G.f z) (G.f b)⟫ = -(1/2 : ℝ) ∧
        unit (G.f z) (G.f a) + unit (G.f z) (G.f b) + unit (G.f z) (G.f c) = 0 := by
    let s := min δ ε
    have hs : 0 < s := lt_min hd hε
    have sh : Chart G.f z s := fun x y hx hy =>
      ch x y (hx.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _))
    obtain ⟨a,ra,ea⟩ := tiny_direction hs G.sub sh G.short hu eu
    obtain ⟨b,rb,eb⟩ := tiny_direction hs G.sub sh G.short hv ev
    obtain ⟨c,rc⟩ := small_ray hs G.sub H.nc hc
    refine ⟨a,b,c,⟨ra.ray,ra.near.trans_le (min_le_left _ _)⟩,
      ⟨rb.ray,rb.near.trans_le (min_le_left _ _)⟩,⟨rc.ray,rc.near.trans_le (min_le_left _ _)⟩,
      ra.ne sh,rb.ne sh,rc.ne sh,ea,eb,?_⟩
    apply equilibrium (unit_norm (ra.ne sh)) (unit_norm (rb.ne sh)) (unit_norm (rc.ne sh))
      (ra.inner_le sh G.sub rb (tight_left H.tight))
    · exact ra.inner_le sh G.sub rc (tight_left H.flip.rotate.tight)
    · exact rb.inner_le sh G.sub rc (tight_left H.rotate.tight)
  constructor
  · refine ⟨H.not_label bad,?_⟩
    intro δ hd
    obtain ⟨a,b,c,ra,rb,rc,ha,hb,hc,_,_,he⟩ := triple δ hd
    exact ⟨a,b,c,ra.near,rb.near,rc.near,ha,hb,hc,he⟩
  · obtain ⟨a,b,c,_,_,_,_,_,_,ea,eb,he,_⟩ := triple ε hε
    rwa [ea,eb] at he
inductive Full (G : Geometry X V) : X → Finset X → X → Prop where
  | tip (r y : X) (hr : r ≠ y) (clear : Clean G r y) : Full G r {y} y
  | split {r A z u v} (p : Partition A) (hr : r ≠ z) (clear : Clean G r z) (free : Interior G z)
      (cost : rootedCost A r = p.price r z)
      (left : Full G z p.left u) (right : Full G z p.right v)
      (angle : ⟪unit (G.f z) (G.f u),unit (G.f z) (G.f v)⟫ = -(1/2 : ℝ)) : Full G r A z
omit [ProperSpace X] in
theorem Full.ne (h : Full G r A z) : r ≠ z := by cases h <;> assumption
omit [ProperSpace X] in
theorem Full.clean (h : Full G r A z) : Clean G r z := by cases h <;> assumption
theorem Full.ray (h : Full G r A z) : HasRay r A z := by
  cases h with
  | tip _ _ hn _ => exact HasRay.here hn
  | split p hn _ _ cost _ _ _ =>
    apply HasRay.stem hn
    rw [cost,Partition.price]
    have h' := rooted_join p.left p.right z
    rw [p.cover] at h'
    linarith
theorem Context.full (h : Context P A C r) (bad : Reduced dist G.v P) : ∃ z, Full G r A z := by
  induction A using Finset.strongInductionOn generalizing C r
  rename_i A ih
  by_cases hn : 2 ≤ A.card
  · obtain ⟨p,z,e,_⟩ := steiner_recursion hn r
    have H := h.branch p e
    have hne := h.positive bad p e
    have hl : p.left ⊂ A := by
      exact ⟨subset_union_left.trans p.sub,fun h => (not_le_of_gt p.smaller.1) (card_le_card h)⟩
    have hr : p.right ⊂ A := by
      exact ⟨subset_union_right.trans p.sub,fun h => (not_le_of_gt p.smaller.2) (card_le_card h)⟩
    obtain ⟨u,hu⟩ := ih p.left hl (H.context bad)
    obtain ⟨v,hv⟩ := ih p.right hr (H.flip.context bad)
    have neat := h.clean (z := z) bad (by
      have hh := rooted_join p.left p.right z
      rw [p.cover] at hh
      rw [e,Partition.price]
      linarith)
    obtain ⟨hr,angle⟩ := H.regular bad hu.ray hv.ray hu.clean.eq hv.clean.eq
    exact ⟨z,Full.split p hne neat hr e hu hv angle⟩
  · have := card_pos.mpr h.inside
    obtain ⟨y,rfl⟩ := card_eq_one.mp (by omega : A.card = 1)
    exact ⟨y,Full.tip r y (by simpa using h.fresh) (h.clean bad (by simp [rooted_singleton]))⟩
theorem full (h : Reduced dist G.v P) (hr : r ∈ P) : ∃ z, Full G r (P.erase r) z := by
  have hct : Context P (P.erase r) {r} r := by
    obtain ⟨y,hy,hy'⟩ := exists_mem_ne (by have := h.size; omega : 1 < P.card) r
    refine ⟨by rw [union_comm]; simpa using insert_erase hr,by simp,⟨y,mem_erase.mpr ⟨hy',hy⟩⟩,
      singleton_nonempty _,by simp,?_,Or.inl hr⟩
    rw [rooted_singleton,dist_self,add_zero,rootedCost,insert_erase hr]
  exact hct.full h
end GilbertPollak.Intrinsic
end
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
def Inside (o a b c : Plane) :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (x+y+z) • o = x • a + y • b + z • c
private theorem minors (a b c : Plane) :
    cross b c • a + cross c a • b + cross a b • c = 0 := by
  ext i
  fin_cases i <;> simp [cross] <;> ring
private theorem continuous_cross {a b : ℝ → Plane} {x y : Plane}
    (h : Tendsto a (𝓝 0) (𝓝 x)) (k : Tendsto b (𝓝 0) (𝓝 y)) :
    Tendsto (fun t => cross (a t) (b t)) (𝓝 0) (𝓝 (cross x y)) := by
  have hc : Continuous (fun z : Plane × Plane => cross z.1 z.2) := by
    simp only [cross,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop
  exact (hc.tendsto (x,y)).comp (h.prodMk_nhds k)
theorem inside_near {o a b c : ℝ → Plane} {p x y z : Plane}
    (ho : Tendsto o (𝓝 0) (𝓝 p)) (ha : Tendsto a (𝓝 0) (𝓝 x))
    (hb : Tendsto b (𝓝 0) (𝓝 y)) (hc : Tendsto c (𝓝 0) (𝓝 z))
    (hx : p ≠ x) (hy : p ≠ y) (hz : p ≠ z)
    (angle : ⟪unit p x,unit p y⟫ = -(1/2 : ℝ))
    (balance : unit p x + unit p y + unit p z = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Inside (o t) (a t) (b t) (c t) := by
  let A := fun t => ‖x-p‖⁻¹ • (a t - o t)
  let B := fun t => ‖y-p‖⁻¹ • (b t - o t)
  let C := fun t => ‖z-p‖⁻¹ • (c t - o t)
  have hA : Tendsto A (𝓝 0) (𝓝 (unit p x)) := tendsto_const_nhds.smul (ha.sub ho)
  have hB : Tendsto B (𝓝 0) (𝓝 (unit p y)) := tendsto_const_nhds.smul (hb.sub ho)
  have hC : Tendsto C (𝓝 0) (𝓝 (unit p z)) := tendsto_const_nhds.smul (hc.sub ho)
  let d := cross (unit p x) (unit p y)
  have hpos : 0 < d * d := mul_self_pos.mpr
    (cross_ne (unit_norm hy) (unit_norm hx) (by rwa [real_inner_comm]))
  have h1 : cross (unit p y) (unit p z) = d := by
    rw [show unit p z = -(unit p x + unit p y) by
      exact eq_neg_of_add_eq_zero_right balance]
    unfold d
    simp [cross]; ring
  have h2 : cross (unit p z) (unit p x) = d := by
    rw [show unit p z = -(unit p x + unit p y) by
      exact eq_neg_of_add_eq_zero_right balance]
    unfold d
    simp [cross]; ring
  have e1 := (continuous_cross hB hC).const_mul d
  have e2 := (continuous_cross hC hA).const_mul d
  have e3 := (continuous_cross hA hB).const_mul d
  rw [h1] at e1
  rw [h2] at e2
  filter_upwards [e1.eventually (eventually_gt_nhds hpos),
    e2.eventually (eventually_gt_nhds hpos),e3.eventually (eventually_gt_nhds hpos)]
    with t h₁ h₂ h₃
  have px := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm))
  have py := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm))
  have pz := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm))
  refine ⟨_,_,_,mul_pos h₁ px,mul_pos h₂ py,mul_pos h₃ pz,?_⟩
  have eq := congrArg (fun w : Plane => d • w) (minors (A t) (B t) (C t))
  simp only [smul_zero,smul_add,← mul_smul] at eq
  apply eq_of_sub_eq_zero
  have hh : (d * cross (B t) (C t)) • A t + (d * cross (C t) (A t)) • B t +
      (d * cross (A t) (B t)) • C t = 0 := eq
  conv_rhs => rw [← neg_zero,← hh]
  simp only [A,B,C]
  module
end GilbertPollak.Intrinsic
end
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {X V : Type*} {d : X → X → ℝ} {f : X → Plane} {v : V → X}
def StraightOrVertex (d : X → X → ℝ) (f : X → Plane) (v : V → X) : Prop :=
  ∀ x y, d x y = dist (f x) (f y) ∨ ∃ i, 0 < d x (v i) ∧ 0 < d (v i) y ∧
    d x y = d x (v i) + d (v i) y
theorem StraightOrVertex.ball (h : StraightOrVertex d f v)
    (W : Weights d) (tri : ∀ a b c, d a c ≤ d a b + d b c)
    {z : X} {r : ℝ} (far : ∀ i, 3*r ≤ d z (v i)) :
    ∀ x y, d z x < r → d z y < r → d x y = dist (f x) (f y) := by
  intro x y hx hy
  rcases h x y with he|⟨i,_,hp,hi⟩
  · exact he
  · linarith only [tri z x (v i),tri x z y,W.swap x z,hx,hy,hp,hi,far i]
theorem developed_interpolate {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x y w : Plane} (h : dist x w + dist w y = dist x y)
    (k : dist x w = b/(a+b)*dist x y) :
    (a+b) • w = a • x + b • y := by
  by_cases he : x = y
  · subst y
    rw [dist_self,mul_zero] at k
    rw [dist_eq_zero.mp k,add_smul]
  have hp := dist_pos.mpr he
  have hw : 0 < dist x w := k.symm ▸ mul_pos (div_pos hb (add_pos ha hb)) hp
  have ww := arm_decompose (dist_pos.mp hw)
  have wy := unit_between h hw
  have heq : w-x = (b/(a+b)) • (y-x) := by rw [ww,wy,smul_smul,k]
  have hm := congrArg (fun z : Plane => (a+b) • z) heq
  rw [smul_smul,mul_div_cancel₀ _ (add_pos ha hb).ne'] at hm
  rw [smul_sub,smul_sub,add_smul] at hm
  linear_combination (norm := module) hm
theorem interpolate (W : Weights d) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (sub : Subdivides d) {z : X} {r : ℝ}
    (iso : ∀ x y, d z x < 3*r → d z y < 3*r → d x y = dist (f x) (f y))
    {x y : X} (hx : d z x < r) (hy : d z y < r)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ w, d z w < 3*r ∧ (a+b) • f w = a • f x + b • f y := by
  let t := b/(a+b) * d x y
  have ht : 0 ≤ t := mul_nonneg (by positivity) (W.nn _ _)
  have hle : t ≤ d x y := mul_le_of_le_one_left (W.nn _ _)
    ((div_le_one (add_pos ha hb)).mpr (by linarith))
  obtain ⟨w,hw,hw'⟩ := sub x y t ht hle
  have hzw : d z w < 3*r := by
    linarith only [hx,hy,hw,hle,tri z x w,tri x z y,W.swap x z]
  have hr : r < 3*r := by linarith [W.nn z x]
  refine ⟨w,hzw,developed_interpolate ha hb ?_ ?_⟩
  · rw [← iso _ _ (hx.trans hr) hzw,← iso _ _ hzw (hy.trans hr),
      ← iso _ _ (hx.trans hr) (hy.trans hr),hw,hw']; ring
  · rw [← iso _ _ (hx.trans hr) hzw,← iso _ _ (hx.trans hr) (hy.trans hr)]
    exact hw
theorem StraightOrVertex.triangle (h : StraightOrVertex d f v)
    (W : Weights d) (tri : ∀ a b c, d a c ≤ d a b + d b c) (sub : Subdivides d)
    {z : X} {r : ℝ} (far : ∀ i, 27*r ≤ d z (v i))
    {x y w : X} (hx : d z x < r) (hy : d z y < r) (hw : d z w < r)
    {o : Plane} (inside : Inside o (f x) (f y) (f w)) :
    ∃ b, f b = o ∧ d z b = dist (f z) o := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := inside
  have hr : 0 < r := (W.nn _ _).trans_lt hx
  have iso := h.ball W tri (z := z) (r := 3*(3*r)) (fun i => by linarith only [far i])
  have iso' := h.ball W tri (z := z) (r := 3*r) (fun i => by linarith only [far i,hr])
  obtain ⟨u,hu,hu'⟩ := interpolate W tri sub iso' hx hy ha hb
  obtain ⟨m,hm,hm'⟩ := interpolate W tri sub iso hu (show d z w < 3*r by linarith)
    (add_pos ha hb) hc
  rw [hu',← he] at hm'
  have hf : f m = o := smul_right_injective (M := Plane) (by positivity : a+b+c ≠ 0) hm'
  exact ⟨m,hf,by rw [iso _ _ (by rw [W.self];positivity) hm,hf]⟩
end GilbertPollak.Intrinsic
end
noncomputable section
namespace GilbertPollak.Intrinsic
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {X V : Type*} [MetricSpace X] {G : Geometry X V}
structure Sweep (G : Geometry X V) where
  d : ℝ → X → X → ℝ
  f : ℝ → X → Plane
  weights : ∀ t, Weights (d t)
  tri : ∀ t a b c, d t a c ≤ d t a b + d t b c
  sub : ∀ t, Subdivides (d t)
  cont : ∀ x y, Tendsto (fun t => d t x y) (𝓝 0) (𝓝 (dist x y))
  dev : ∀ x, Tendsto (fun t => f t x) (𝓝 0) (𝓝 (G.f x))
  straight : ∀ᶠ t in 𝓝 (0:ℝ), StraightOrVertex (d t) (f t) G.v
structure Track (S : Sweep G) (x : X) (a : Plane) (k : ℝ → X) : Prop where
  close : Tendsto (fun t => S.d t x (k t)) (𝓝 0) (𝓝 0)
  image : ∀ᶠ t in 𝓝 (0:ℝ), S.f t (k t) = G.f x + t • a
  fixed : ∀ i, G.v i = x → ∀ t, k t = G.v i
variable [Fintype V] {S : Sweep G} {x y : X} {a b : Plane} {k l : ℝ → X}
omit [Fintype V] in
theorem Track.stationary (h : ∀ t, S.f t x = G.f x + t • a) :
    Track S x a (fun _ => x) := by
  refine ⟨?_,Eventually.of_forall h,fun i e _ => e.symm⟩
  simpa only [dist_self] using S.cont x x
theorem Interior.lift (H : Interior G x) (S : Sweep G) (a : Plane) :
    ∃ k, Track S x a k := by
  have far0 : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, 27*r < dist x (G.v i) := by
    refine eventually_all.mpr fun i => ?_
    have h := dist_pos.mpr (H.1 i)
    exact ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
      (eventually_lt_nhds (by simpa using h : 27*(0:ℝ) < dist x (G.v i)))
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hfar⟩ := (pos.and (far0.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u,v,w,hu,hv,hw,eu,ev,ew,he,eq⟩ := H.2 r hr
  let o := fun t : ℝ => G.f x + t • a
  have ho : Tendsto o (𝓝 0) (𝓝 (G.f x)) := by
    have hc : Continuous o := continuous_const.add (continuous_id.smul continuous_const)
    simpa [o] using hc.tendsto 0
  have far : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 27*r < S.d t x (G.v i) :=
    eventually_all.mpr fun i => (S.cont _ _).eventually (eventually_gt_nhds (hfar i))
  have liftable : ∀ᶠ t in 𝓝 (0:ℝ), ∃ z, S.f t z = o t ∧ S.d t x z = dist (S.f t x) (o t) := by
    have h := inside_near ho (S.dev u) (S.dev v) (S.dev w) eu ev ew he eq
    filter_upwards [S.straight,far,h,(S.cont x u).eventually (eventually_lt_nhds hu),
      (S.cont x v).eventually (eventually_lt_nhds hv),
      (S.cont x w).eventually (eventually_lt_nhds hw)] with t st ft ht ut vt wt
    exact st.triangle (S.weights t) (S.tri t) (S.sub t) (fun i => (ft i).le) ut vt wt ht
  let good := fun (t : ℝ) (z : X) => S.f t z = o t ∧ S.d t x z = dist (S.f t x) (o t)
  let k := fun t => if h : ∃ z, good t z then Classical.choose h else x
  have hk : ∀ᶠ t in 𝓝 (0:ℝ), good t (k t) := by
    apply liftable.mono
    intro t ht
    dsimp only [k]
    rw [dite_eq_left ht]
    exact Classical.choose_spec ht
  refine ⟨k,?_,hk.mono (fun _ ht => ht.1),fun i hi => (H.1 i hi.symm).elim⟩
  have hl := (S.dev x).dist ho
  rw [dist_self] at hl
  exact hl.congr' (hk.mono fun _ ht => ht.2.symm)
omit [Fintype V] in
theorem Track.distance (K : Track S x a k) (L : Track S y b l) :
    Tendsto (fun t => S.d t (k t) (l t)) (𝓝 0) (𝓝 (dist x y)) := by
  have h1 := ((S.cont x y).sub K.close).sub L.close
  have h2 := ((S.cont x y).add K.close).add L.close
  simp only [sub_zero] at h1
  simp only [add_zero] at h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
  · intro t
    change S.d t x y - S.d t x (k t) - S.d t y (l t) ≤ S.d t (k t) (l t)
    linarith only [S.tri t x (k t) y,S.tri t (k t) (l t) y,(S.weights t).swap y (l t)]
  · intro t
    change S.d t (k t) (l t) ≤ S.d t x y + S.d t x (k t) + S.d t y (l t)
    linarith only [S.tri t (k t) x (l t),S.tri t x y (l t),(S.weights t).swap x (k t)]
theorem Track.segment (K : Track S x a k) (L : Track S y b l) (cl : Clean G x y) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      S.d t (k t) (l t) = dist (G.f x + t • a) (G.f y + t • b) := by
  have keep : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < S.d t (k t) (G.v i) →
      0 < S.d t (G.v i) (l t) →
      S.d t (k t) (l t) < S.d t (k t) (G.v i) + S.d t (G.v i) (l t) := by
    apply eventually_all.mpr
    intro i
    by_cases h : G.v i = x
    · exact Eventually.of_forall fun t ht => by rw [K.fixed i h,(S.weights t).self] at ht; exact (lt_irrefl _ ht).elim
    by_cases g : G.v i = y
    · exact Eventually.of_forall fun t _ ht => by rw [L.fixed i g,(S.weights t).self] at ht; exact (lt_irrefl _ ht).elim
    have hx : Tendsto (fun t => S.d t (k t) (G.v i)) (𝓝 0) (𝓝 (dist x (G.v i))) := by
      have l1 := (S.cont x (G.v i)).sub K.close
      have l2 := (S.cont x (G.v i)).add K.close
      rw [sub_zero] at l1
      rw [add_zero] at l2
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2
      · intro t; exact sub_le_iff_le_add'.mpr (S.tri _ _ _ _)
      · intro t; dsimp only; rw [add_comm, (S.weights t).swap x (k t)]; exact S.tri _ _ _ _
    have hy : Tendsto (fun t => S.d t (G.v i) (l t)) (𝓝 0) (𝓝 (dist (G.v i) y)) := by
      have l1 := (S.cont (G.v i) y).sub L.close
      have l2 := (S.cont (G.v i) y).add L.close
      rw [sub_zero] at l1
      rw [add_zero] at l2
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le l1 l2
      · intro t; rw [sub_le_iff_le_add,(S.weights t).swap y (l t)]; exact S.tri _ _ _ _
      · intro t; exact S.tri _ _ _ _
    exact ((K.distance L).eventually_lt (hx.add hy) (cl i h g)).mono fun _ ht _ _ => ht
  filter_upwards [keep,S.straight,K.image,L.image] with t ht st hk hl
  rw [← hk,← hl]
  rcases st (k t) (l t) with e|⟨i,hi,hj,e⟩
  · exact e
  · exact ((ht i hi hj).ne e).elim
end GilbertPollak.Intrinsic
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
theorem steiner_pair_cost {X : Type*} [DecidableEq X] {d : X → X → ℝ} (W : Weights d)
    (A B : Finset X) (r z : X) :
    steiner d (insert r (A ∪ B)) ≤ d r z + steiner d (insert z A) + steiner d (insert z B) := by
  rw [← sub_le_iff_le_add']
  apply le_steiner (insert_nonempty _ _)
  intro Q b hQ M
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,← sub_le_iff_le_add']
  apply le_steiner (insert_nonempty _ _)
  intro P a hP N
  rw [sub_le_iff_le_add',sub_le_iff_le_add]
  have F := ((Net.edge r z).join N (z := z) (by simp) (hP (mem_insert_self _ _))).join M
    (z := z) (by simp) (hQ (mem_insert_self _ _))
  apply F.steiner_le W.nn
  exact insert_subset (by simp) (union_subset_union
    ((subset_insert _ _ |>.trans hP).trans subset_union_right) ((subset_insert _ _).trans hQ))
namespace Intrinsic
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [Fintype V] {G : Geometry X V}
    {r y : X} {A : Finset X}
def Follows (S : Sweep G) (w : V → Plane) : Prop :=
  ∀ i t, S.f t (G.v i) = G.f (G.v i) + t • w i
structure Response (G : Geometry X V) (r y : X) (A : Finset X) where
  pivot : (V → Plane) →ₗ[ℝ] Plane
  price : (V → Plane) →ₗ[ℝ] ℝ
  estimate : ∀ (w : V → Plane) (S : Sweep G), Follows S w →
    ∀ a k, Track S r a k → cross (unit (G.f r) (G.f y)) (pivot w - a) = 0 →
    ∀ᶠ t in 𝓝 (0:ℝ), steiner (S.d t) (insert (k t) A) ≤ rootedCost A r +
      t * (price w + ⟪unit (G.f r) (G.f y),pivot w-a⟫)
omit [Fintype V] in
theorem Full.ne_developed [ProperSpace X] (h : Full G r A y) : G.f r ≠ G.f y :=
  dist_pos.mp ((dist_pos.mpr h.ne).trans_eq h.clean.eq)
theorem Full.response [ProperSpace X] (H : Full G r A y) (labels : ∀ x ∈ A, ∃ i, G.v i = x) :
    Nonempty (Response G r y A) := by
  induction H with
  | tip r y hn clean =>
    obtain ⟨i,rfl⟩ := labels y (by simp)
    have hne := dist_pos.mp ((dist_pos.mpr hn).trans_eq clean.eq)
    refine ⟨LinearMap.proj i,0,fun w S hs a k K h => ?_⟩
    have L := Track.stationary (S := S) (hs i)
    apply ((K.segment L clean).and (stem_linear hne a (w i) h)).mono
    rintro t ⟨ht,he⟩
    apply (Net.edge (k t) (G.v i)).steiner_le (S.weights t).nn Subset.rfl |>.trans
    rw [ht,he,rooted_singleton,clean.eq,LinearMap.zero_apply,zero_add]
    exact le_rfl
  | @split r A z u y q hn clean free he hl hr ha il ir =>
    obtain ⟨L⟩ := il fun x hx => labels x (q.sub (mem_union_left _ hx))
    obtain ⟨R⟩ := ir fun x hx => labels x (q.sub (mem_union_right _ hx))
    let j := intersectLines (unit (G.f z) (G.f u)) (unit (G.f z) (G.f y)) L.pivot R.pivot
    let c := L.price + R.price + change (G.f z) (G.f u) j L.pivot +
      change (G.f z) (G.f y) j R.pivot
    refine ⟨j,c,fun w S hs a k K h => ?_⟩
    have hne := dist_pos.mp ((dist_pos.mpr hn).trans_eq clean.eq)
    have hx := cross_ne (unit_norm hl.ne_developed) (unit_norm hr.ne_developed) ha
    obtain ⟨m,M⟩ := free.lift S (j w)
    have hL := L.estimate w S hs (j w) m M (lines_left _ _ _ _ _)
    have hR := R.estimate w S hs (j w) m M (lines_right _ _ _ _ _ hx)
    apply ((K.segment M clean).and ((stem_linear hne a _ h).and (hL.and hR))).mono
    rintro t ⟨et,ht,lt,rt⟩
    have hp := steiner_pair_cost (S.weights t) q.left q.right (k t) (m t)
    rw [q.cover,et,ht,← clean.eq] at hp
    change steiner _ _ ≤ rootedCost A r + t *
      ((L.price w + R.price w + ⟪unit (G.f z) (G.f u),L.pivot w - j w⟫ +
      ⟪unit (G.f z) (G.f y),R.pivot w - j w⟫) + ⟪unit (G.f r) (G.f z),j w - a⟫)
    rw [he,Partition.price]
    linarith only [hp,lt,rt]
end Intrinsic
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
namespace Intrinsic
variable {X V : Type*} [DecidableEq X] [MetricSpace X] [ProperSpace X] [Fintype V]
    {G : Geometry X V} {P : Finset X}
theorem motions (H : Reduced dist G.v P) (anchor : V) :
    ∃ U : Submodule ℝ (V → Plane), 2 * Fintype.card V - 4 ≤ Module.finrank ℝ U ∧
      ∀ w ∈ U, w anchor = 0 ∧ ∀ S : Sweep G, Follows S w →
        ∀ᶠ t in 𝓝 (0:ℝ), steiner (S.d t) P ≤ steiner dist P := by
  obtain ⟨x,hx⟩ := card_pos.mp (by have := H.size;omega : 0 < P.card)
  obtain ⟨i,rfl⟩ := H.labels x hx
  obtain ⟨y,hf⟩ := full H hx
  obtain ⟨R⟩ := hf.response fun z hz => H.labels _ (mem_of_mem_erase hz)
  let a := unit (G.f (G.v i)) (G.f y)
  let u := R.pivot - LinearMap.proj i
  let condition : (V → Plane) →ₗ[ℝ] (Plane × ℝ × ℝ) :=
    (LinearMap.proj anchor).prod (((cross a).comp u).prod (R.price + (innerₗ Plane a).comp u))
  refine ⟨LinearMap.ker condition,?_,?_⟩
  · have h := condition.finrank_range_add_finrank_ker
    have hc := (LinearMap.range condition).finrank_le
    have hdim : Module.finrank ℝ (V → Plane) = Fintype.card V * 2 := by
      rw [Module.finrank_pi_fintype]
      simp [Plane,finrank_euclideanSpace]
    rw [hdim] at h
    have hs : Module.finrank ℝ (Plane × ℝ × ℝ) = 4 := by
      rw [Module.finrank_prod,Module.finrank_prod]
      norm_num [Plane,finrank_euclideanSpace]
    rw [hs] at hc
    omega
  · intro w hw
    have hc : condition w = 0 := LinearMap.mem_ker.mp hw
    have h0 : w anchor = 0 := congrArg Prod.fst hc
    have h1 : cross a (R.pivot w-w i) = 0 := congrArg (fun x => x.2.1) hc
    have h2 : R.price w + ⟪a,R.pivot w-w i⟫ = 0 := congrArg (fun x => x.2.2) hc
    refine ⟨h0,?_⟩
    intro S hs
    have he := R.estimate w S hs (w i) _ (Track.stationary (hs i)) h1
    unfold a at h2
    simpa only [rootedCost,insert_erase hx,h2,mul_zero,add_zero] using he
end Intrinsic
namespace Surface
open Intrinsic
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {D : Family V} {I : Pattern V}
theorem Regular.all_straight (h : Regular T p) (C : Complex T) (flat : Flat C p) :
    StraightOrVertex (intrinsic p) (fun x : Point T => dev p x.val) (vertex C) := by
  let := C.metric p
  let : ProperSpace (Point T) := C.proper p
  exact maximal_any _ _ (C.short p) (C.subdivides p) (h.star C) flat
def geometry (C : Complex T) (h : Regular T p) (flat : Flat C p) :
    letI := h.metric C
    Intrinsic.Geometry (Point T) V := by
  letI := h.metric C
  exact ⟨vertex C,fun x => dev p x.val,C.short p,C.subdivides p,h.star C,flat⟩
theorem dev_tendsto (w : V → Plane) (x : Point T) :
    Tendsto (fun t : ℝ => dev (p+t • w) x.val) (𝓝 0) (𝓝 (dev p x.val)) := by
  have hh : Continuous (fun t : ℝ => dev (p+t • w) x.val) := by
    apply continuous_finsetSum
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply]
    fun_prop
  simpa using hh.tendsto 0
def OpenAt (D : Family V) (I : Pattern V) (p : V → Plane) (anchor : V) :=
  ∀ w : V → Plane, w anchor = 0 → ∀ᶠ t in 𝓝 (0:ℝ),
    p+t • w ∈ D.allowed I.faces ∧ Regular I.faces (p+t • w) ∧ Flat I.connected (p+t • w)
theorem Family.Maximum.motions (H : D.Maximum I p)
    (h : Regular I.faces p) (flat : Flat I.connected p)
    {anchor : V} (op : OpenAt D I p anchor) : Motions D I p := by
  let C := I.connected
  let := h.metric C
  let : PseudoMetricSpace (Point I.faces) := (h.metric C).toPseudoMetricSpace
  let : ProperSpace (Point I.faces) := C.proper p
  let G := geometry C h flat
  let P := I.marks.image (vertex C)
  have reduced : Reduced dist G.v P := H.reduced (h.labels C)
  obtain ⟨U,hu,hU⟩ := Intrinsic.motions (G := G) reduced anchor
  refine ⟨U,hu,?_⟩
  intro w hw
  obtain ⟨h0,he⟩ := hU w hw
  have nearby := op w h0
  let S : Sweep G := {
    d := fun t => intrinsic (p+t • w)
    f := fun t x => dev (p+t • w) x.val
    weights := fun _ => C.weight _
    tri := fun _ => C.triangle _
    sub := fun _ => C.subdivides _
    cont := by
      intro x y
      have hh := (C.continuous x y).comp
        (show Continuous (fun t : ℝ => p + t • w) from continuous_const.add
          (continuous_id.smul continuous_const))
      simpa only [Function.comp_apply,zero_smul,add_zero] using! hh.tendsto 0
    dev := fun x => dev_tendsto w x
    straight := nearby.mono fun t ht => ht.2.1.all_straight C ht.2.2 }
  have hs : Follows S w := by
    intro i t
    change dev (p+t • w) (atom i) = dev p (atom i) + t • w i
    rw [dev_atom,dev_atom,Pi.add_apply,Pi.smul_apply]
  apply (nearby.and (he S hs)).mono
  intro t ht
  exact ⟨ht.1.1,ht.2.trans_eq H.norm⟩
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {D : Family V} {I : Pattern V}
def between (C : Complex T) (p : V → Plane) (i j : V) (x : Point T) :=
  intrinsic p (vertex C i) x + intrinsic p x (vertex C j) = distances C p i j
structure Circular (C : Complex T) (p : V → Plane) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  meet : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    ∃ z, between C p (f i) (f k) z ∧ between C p (f j) (f l) z
def Circular.boundary (R : Circular C p) (h : Regular T p) (flat : Flat C p) :
    BoundaryOrder (distances C p) where
  f := R.f
  covers := R.covers
  separate := R.separate
  disjoint := by
    let := C.metric p
    let : ProperSpace (Point T) := C.proper p
    intro i j k l hij hjk hkl hl e g
    obtain ⟨z,hz,hz'⟩ := R.meet i j k l hij hjk hkl hl
    have e' : Critical (vertex C) (R.f i) (R.f k) := e
    have g' : Critical (vertex C) (R.f j) (R.f l) := g
    exact e'.disjoint (z := z) hz g' hz' (C.subdivides p) flat (h.labels C)
      (R.separate _ _ hij (by omega)) (R.separate _ _ (by omega) hl)
      (R.separate _ _ hjk (by omega)).symm (R.separate _ _ hkl hl)
theorem Family.Maximum.contradiction (H : D.Maximum I p)
    (h : Regular I.faces p) (flat : Flat I.connected p)
    (order : Circular I.connected p) {i : V} (op : OpenAt D I p i) : False :=
  H.impossible (h.labels I.connected) (h.straight I.connected flat)
    (H.motions h flat op) (order.boundary h flat)
theorem Family.Maximum.replace (H : D.Maximum I p) {J : Pattern V} {q : V → Plane}
    (ok : q ∈ D.allowed J.faces) (hs : J.S q = 1) (hb : I.B p ≤ J.B q)
    (hm : J.marks.card ≤ I.marks.card) (he : energy p ≤ energy q) :
    D.Maximum J q := by
  have hh := H.best J q ok hs.le
  have eq := le_antisymm hh.1 hb
  have ec := le_antisymm hm (hh.2 eq).1
  refine ⟨ok,hs,?_,?_⟩
  · rw [Pattern.bad,hs,eq];exact H.large
  · intro K x hx hK
    rw [eq,ec]
    have h := H.best K x hx hK
    exact ⟨h.1,fun e => ⟨(h.2 e).1,fun c => ((h.2 e).2 c).trans he⟩⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
namespace Surface
abbrev Families := (n : ℕ) → Family (Fin n)
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
def uniformCell (A : ℕ → ℕ → ℝ) (i j : ℕ) :=
  A i j = A (i+1) j ∧ A i j = A i (j+1) ∧ A i j = A (i+1) (j+1)
theorem square_colors {n m : ℕ} (A B : ℕ → ℕ → ℝ)
    (left : ∀ j ≤ m, A 0 j = 0) (right : ∀ j ≤ m, A n j = 1)
    (bottom : ∀ i ≤ n, B i 0 = 0) (top : ∀ i ≤ n, B i m = 1) :
    ∃ i < n, ∃ j < m, ¬ uniformCell A i j ∧ ¬ uniformCell B i j := by
  let H := fun i j => B i j * (A (i+1) j - A i j)
  let V := fun i j => B i j * (A i (j+1) - A i j)
  by_contra! h
  have cell (i j : ℕ) (hi : i < n) (hj : j < m) :
      H i (j+1) - H i j = V (i+1) j - V i j := by
    unfold H V
    by_cases c : uniformCell A i j
    · rw [← c.1,← c.2.1,← c.2.2]
      ring
    · have b := h i hi j hj c
      rw [← b.1,← b.2.1]
      ring
  let row := fun j => ∑ i ∈ range n, H i j
  have step (j : ℕ) (hj : j < m) : row (j+1) = row j := by
    apply sub_eq_zero.mp
    unfold row
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range n, (V (i+1) j - V i j) :=
        sum_congr rfl fun i hi => cell i j (mem_range.mp hi) hj
      _ = V n j - V 0 j := sum_range_sub (fun i => V i j) n
      _ = 0 := by
        unfold V
        rw [left j hj.le,left (j+1) hj,right j hj.le,right (j+1) hj]
        ring
  have start : row 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [H,bottom i (mem_range.mp hi).le]
  have finish : row m = 1 := by
    calc
      _ = ∑ i ∈ range n, (A (i+1) m - A i m) := by
        apply sum_congr rfl
        intro i hi
        simp [H,top i (mem_range.mp hi).le]
      _ = A n m - A 0 m := sum_range_sub (fun i => A i m) n
      _ = 1 := by rw [left m le_rfl,right m le_rfl,sub_zero]
  have all (j : ℕ) (hj : j ≤ m) : row j = 0 := by
    induction j with
    | zero => exact start
    | succ j ih => rw [step j hj,ih (by omega)]
  exact zero_ne_one ((all _ le_rfl).symm.trans finish)
def bit (n i : ℕ) (x : ℝ) : ℝ :=
  if i = 0 then 0 else if i = n then 1 else if 0 < x then 1 else 0
theorem bit_positive {n i : ℕ} {x : ℝ} (h : 0 < x) (hi : i = 0 → x ≤ 0) :
    bit n i x = 1 := by
  have hn : i ≠ 0 := fun he => (not_le_of_gt h) (hi he)
  simp [bit,hn,h]
theorem bit_negative {n i : ℕ} {x : ℝ} (h : x < 0) (hi : i = n → 0 ≤ x) :
    bit n i x = 0 := by
  have hn : i ≠ n := fun he => (not_le_of_gt h) (hi he)
  simp [bit,hn,not_lt_of_ge h.le]
theorem cell_small {i j : ℕ} {A F : ℕ → ℕ → ℝ} {e : ℝ} (_he : 0 < e)
    (ha : ¬ uniformCell A i j)
    (range : ∀ k l, i ≤ k → k ≤ i+1 → j ≤ l → l ≤ j+1 →
      (0 < F k l → A k l = 1) ∧ (F k l < 0 → A k l = 0) ∧ |F k l - F i j| ≤ e) :
    |F i j| ≤ e := by
  by_contra! hn
  apply ha
  rcases lt_abs.mp hn with pos|neg
  · have one (k l : ℕ) (ik : i ≤ k) (ki : k ≤ i+1) (jl : j ≤ l) (lj : l ≤ j+1) :
        A k l = 1 := by
      obtain ⟨h,_,d⟩ := range k l ik ki jl lj
      exact h (by linarith [(abs_le.mp d).1])
    unfold uniformCell
    rw [one i j (by omega) (by omega) (by omega) (by omega),
      one (i+1) j (by omega) (by omega) (by omega) (by omega),
      one i (j+1) (by omega) (by omega) (by omega) (by omega),
      one (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)]
    exact ⟨rfl,rfl,rfl⟩
  · have zero (k l : ℕ) (ik : i ≤ k) (ki : k ≤ i+1) (jl : j ≤ l) (lj : l ≤ j+1) :
        A k l = 0 := by
      obtain ⟨_,h,d⟩ := range k l ik ki jl lj
      exact h (by linarith [(abs_le.mp d).2])
    unfold uniformCell
    rw [zero i j (by omega) (by omega) (by omega) (by omega),
      zero (i+1) j (by omega) (by omega) (by omega) (by omega),
      zero i (j+1) (by omega) (by omega) (by omega) (by omega),
      zero (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)]
    exact ⟨rfl,rfl,rfl⟩
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical
variable {X : Type*} [MetricSpace X]
def Interval (x y : X) := {z | dist x z + dist z y = dist x y}
theorem Interval.compact [ProperSpace X] (x y : X) : IsCompact (Interval x y) := by
  apply (isCompact_closedBall x (dist x y)).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro z hz
    change dist x z + dist z y = dist x y at hz
    rw [mem_closedBall,dist_comm]
    linarith [dist_nonneg (x := z) (y := y)]
theorem Interval.chain (sub : Subdivides (dist (α := X))) (x y : X) {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (g : ℕ → X), 0 < n ∧ g 0 = x ∧ g n = y ∧
      (∀ i ≤ n, g i ∈ Interval x y) ∧ (∀ i < n, dist (g i) (g (i+1)) < δ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (dist x y / δ)
  rw [div_lt_iff₀ hd] at hN
  induction N generalizing x with
  | zero =>
    simp at hN
    exact (not_lt_of_ge dist_nonneg hN).elim
  | succ N ih =>
    by_cases h : dist x y < δ
    · let g := fun i : ℕ => if i = 0 then x else y
      refine ⟨1,g,by decide,by simp [g],by simp [g],?_,?_⟩
      · intro i _
        by_cases hi : i = 0 <;> simp [Interval,g,hi]
      · intro i hi
        rw [show i = 0 by omega]
        simpa [g] using h
    · push_cast at hN
      have tpos : 0 < (N:ℝ) * δ := by linarith
      let r := max 0 (dist x y - (N:ℝ) * δ)
      have hr : r < δ := max_lt hd (by linarith)
      let s := (r+δ)/2
      have hs : 0 ≤ s := by unfold s r;positivity
      have hs' : s < δ := by unfold s;linarith
      obtain ⟨z,hz,hz'⟩ := sub x y s hs (hs'.le.trans (not_lt.mp h))
      have ht : dist x y - (N:ℝ)*δ ≤ r := le_max_right _ _
      obtain ⟨n,g,hn,hg,he,hin,hsteps⟩ := ih z (by unfold s at hz';linarith)
      let f : ℕ → X := fun k => Nat.casesOn k x g
      have fs (k : ℕ) : f (k+1) = g k := rfl
      have f0 : f 0 = x := rfl
      refine ⟨n+1,f,by omega,rfl,he,?_,?_⟩
      · intro k hk
        cases k with
        | zero => simp [f0,Interval]
        | succ k =>
          have hl : dist z (g k) + dist (g k) y = dist z y := hin k (by omega)
          change dist x (g k) + dist (g k) y = dist x y
          linarith only [dist_triangle x z (g k),dist_triangle x (g k) y,hl,hz,hz']
      · intro k hk
        cases k with
        | zero => rw [f0,fs,hg,hz]; exact hs'
        | succ k => exact hsteps k (by omega)
omit [MetricSpace X] in
structure SquareMap (d : X → X → ℝ) (a b c e : X) where
  u : X → ℝ
  v : X → ℝ
  u0 : u a = 0
  u1 : u c = 1
  v0 : v b = 0
  v1 : v e = 1
  bounds : ∀ x, (0 ≤ u x ∧ u x ≤ 1) ∧ (0 ≤ v x ∧ v x ≤ 1)
  inj : ∀ x y, u x = u y → v x = v y → x = y
  uniform : ∀ ε > 0, ∃ δ > 0, ∀ x y, d x y < δ → |u x - u y| < ε ∧ |v x - v y| < ε
namespace SquareMap
variable {a b c e : X} (K : SquareMap dist a b c e)
theorem close (sub : Subdivides (dist (α := X))) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Interval a c, ∃ y ∈ Interval b e, |K.u x - K.u y| + |K.v x - K.v y| < r := by
  obtain ⟨δ,hd,hδ⟩ := K.uniform (r/8) (by linarith)
  obtain ⟨n,f,hn,fa,fc,hf,hs⟩ := Interval.chain sub a c hd
  obtain ⟨m,g,hm,gb,ge,hg,ht⟩ := Interval.chain sub b e hd
  let F := fun i j => K.u (f i) - K.u (g j)
  let H := fun i j => K.v (g j) - K.v (f i)
  let A := fun i j => bit n i (F i j)
  let B := fun i j => bit m j (H i j)
  obtain ⟨i,hi,j,hj,hA,hB⟩ := square_colors (n := n) (m := m) A B
    (by intros;simp [A,bit]) (by intros;simp [A,bit,hn.ne'])
    (by intros;simp [B,bit]) (by intros;simp [B,bit,hm.ne'])
  have hf' (k : ℕ) (ik : i ≤ k) (ki : k ≤ i+1) : dist (f k) (f i) < δ := by
    rcases (by omega : k = i ∨ k = i+1) with rfl|rfl
    · simpa using hd
    · rw [dist_comm]; exact hs i hi
  have hg' (l : ℕ) (jl : j ≤ l) (lj : l ≤ j+1) : dist (g l) (g j) < δ := by
    rcases (by omega : l = j ∨ l = j+1) with rfl|rfl
    · simpa using hd
    · rw [dist_comm]; exact ht j hj
  have h1 : |F i j| ≤ r/4 := by
    apply cell_small (by linarith) hA
    intro k l ik ki jl lj
    refine ⟨fun h => bit_positive h ?_,fun h => bit_negative h ?_,?_⟩
    · intro he;unfold F; rw [he,fa,K.u0]; exact sub_nonpos.mpr (K.bounds _).1.1
    · intro he;unfold F; rw [he,fc,K.u1]; exact sub_nonneg.mpr (K.bounds _).1.2
    · have h := abs_lt.mp (hδ _ _ (hf' k ik ki)).1
      have u := abs_lt.mp (hδ _ _ (hg' l jl lj)).1
      unfold F
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |H i j| ≤ r/4 := by
    apply cell_small (by linarith) hB
    intro k l ik ki jl lj
    refine ⟨fun h => bit_positive h ?_,fun h => bit_negative h ?_,?_⟩
    · intro he;unfold H;rw [he,gb,K.v0]; exact sub_nonpos.mpr (K.bounds _).2.1
    · intro he;unfold H;rw [he,ge,K.v1]; exact sub_nonneg.mpr (K.bounds _).2.2
    · have h := abs_lt.mp (hδ _ _ (hf' k ik ki)).2
      have u := abs_lt.mp (hδ _ _ (hg' l jl lj)).2
      unfold H
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨f i,hf _ hi.le,g j,hg _ hj.le,?_⟩
  rw [abs_sub_comm (K.v (f i))]
  change |F i j| + |H i j| < r
  linarith
end SquareMap
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset Metric
open scoped Classical
theorem SquareMap.meeting {X : Type*} [MetricSpace X] [ProperSpace X] {a b c e : X}
    (K : SquareMap dist a b c e) (sub : Subdivides (dist (α := X))) :
    ∃ z, z ∈ Interval a c ∧ z ∈ Interval b e := by
  have hu : Continuous K.u := UniformContinuous.continuous (Metric.uniformContinuous_iff.mpr (by
    intro ε hε
    obtain ⟨δ,hd,hδ⟩ := K.uniform ε hε
    exact ⟨δ,hd,fun {x y} h => by rw [Real.dist_eq];exact (hδ x y h).1⟩))
  have hv : Continuous K.v := UniformContinuous.continuous (Metric.uniformContinuous_iff.mpr (by
    intro ε hε
    obtain ⟨δ,hd,hδ⟩ := K.uniform ε hε
    exact ⟨δ,hd,fun {x y} h => by rw [Real.dist_eq];exact (hδ x y h).2⟩))
  let f := fun z : X × X => |K.u z.1 - K.u z.2| + |K.v z.1 - K.v z.2|
  have hc : Continuous f := by unfold f;fun_prop
  have hn : (Interval a c ×ˢ Interval b e).Nonempty :=
    ⟨(a,b),by simp [Interval]⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ :=
    ((Interval.compact a c).prod (Interval.compact b e)).exists_isMinOn hn hc.continuousOn
  have he : f (x,y) ≤ 0 := by
    by_contra! h
    obtain ⟨w,hw,v,hv,lt⟩ := K.close sub h
    exact (not_le_of_gt lt) (hm (show (w,v) ∈ Interval a c ×ˢ Interval b e from ⟨hw,hv⟩))
  change |K.u x - K.u y| + |K.v x - K.v y| ≤ 0 at he
  have eq := K.inj x y (sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (K.v x - K.v y)]) (abs_nonneg _))))
    (sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (by linarith [abs_nonneg (K.u x - K.u y)]) (abs_nonneg _))))
  exact ⟨x,hx,eq.symm ▸ hy⟩
namespace Surface
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}
structure BoundaryCharts (C : Complex T) (p : V → Plane) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  square : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    Nonempty (SquareMap (intrinsic p) (vertex C (f i)) (vertex C (f j))
      (vertex C (f k)) (vertex C (f l)))
def BoundaryCharts.circular (K : BoundaryCharts C p) (h : Regular T p) :
    Circular C p where
  f := K.f
  covers := K.covers
  separate := K.separate
  meet := by
    let := h.metric C
    let : PseudoMetricSpace (Point T) := (h.metric C).toPseudoMetricSpace
    let : ProperSpace (Point T) := C.proper p
    intro i j k l hij hjk hkl hl
    obtain ⟨R⟩ := K.square i j k l hij hjk hkl hl
    exact R.meeting (C.subdivides p)
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}
theorem Regular.face_control (h : Regular T p) (f : (V → ℝ) → ℝ) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) : ∃ δ > 0, ∀ t ∈ T, ∀ x y, InFace t x → InFace t y →
      dist (dev p x) (dev p y) < δ → dist (f x) (f y) < ε := by
  have aux (t : Face V) : ∀ᶠ δ in 𝓝 (0:ℝ), t ∈ T → ∀ x y, InFace t x → InFace t y →
      dist (dev p x) (dev p y) < δ → dist (f x) (f y) < ε := by
    let A := {x | InFace t x}
    let M := (A ×ˢ A) ∩ {z | ε ≤ dist (f z.1) (f z.2)}
    by_cases ne : t ∈ T ∧ M.Nonempty
    · have hk : IsCompact M := ((face_compact t).prod (face_compact t)).inter_right
        (isClosed_le continuous_const ((hf.comp continuous_fst).dist (hf.comp continuous_snd)))
      let g := fun z : (V → ℝ) × (V → ℝ) => dist (dev p z.1) (dev p z.2)
      have hg : Continuous g := ((dev_continuous p).comp continuous_fst).dist
          ((dev_continuous p).comp continuous_snd)
      obtain ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hab⟩,hm⟩ := hk.exists_isMinOn ne.2 hg.continuousOn
      have pos : 0 < dist (dev p a) (dev p b) := by
        apply dist_pos.mpr
        intro e
        have eq : a = b := h t ne.1 ha hb e
        have hdist : ε ≤ dist (f a) (f b) := hab
        rw [eq,dist_self] at hdist
        exact (not_le_of_gt he) hdist
      apply (eventually_lt_nhds pos).mono
      intro δ hd _ x y hx hy hd'
      apply lt_of_not_ge
      intro hxy
      have hxy' : (x,y) ∈ M := ⟨⟨hx,hy⟩,hxy⟩
      have hh := hm hxy'
      have lt : g (x,y) < g (a,b) := hd'.trans hd
      exact (not_le_of_gt lt) hh
    · exact Eventually.of_forall fun _ ht x y hx hy _ => lt_of_not_ge fun hxy =>
        ne ⟨ht,(x,y),⟨hx,hy⟩,hxy⟩
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  exact (ht.and ((eventually_all.mpr aux).filter_mono nhdsWithin_le_nhds)).exists
theorem Regular.control (h : Regular T p) (C : Complex T)
    (f : (V → ℝ) → ℝ) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : Point T, intrinsic p x y < δ → |f x.val - f y.val| < ε := by
  let r := ε / (T.card + (1:ℝ))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨δ,hd,hδ⟩ := h.face_control f hf hr
  have aux : ∀ S ⊆ T, ∀ (x y : Point T) l, Walk p S x y l → l < δ →
      dist (f x.val) (f y.val) ≤ (S.card:ℝ) * r := by
    intro S
    induction S using Finset.strongInductionOn
    rename_i S ih
    intro st x y l N hl
    rcases N.strip with rfl|⟨t,ht,z,w,hx,hz,tail,hw⟩
    · rw [dist_self]; positivity
    have e := hδ _ (st ht) _ _ hx hz (by linarith only [tail.nn,hw,hl])
    have b := ih _ (erase_ssubset ht) ((erase_subset _ _).trans st) z y w tail
      (by linarith only [hw,hl,dist_nonneg (x := dev p x.val) (y := dev p z.val)])
    have ec : (S.card:ℝ) = (S.erase t).card + (1:ℝ) := by
      exact_mod_cast (card_erase_add_one ht).symm
    rw [ec]
    linarith only [b,e,dist_triangle (f x.val) (f z.val) (f y.val)]
  refine ⟨δ,hd,?_⟩
  intro x y he'
  obtain ⟨l,N,hl⟩ := exists_lt_of_csInf_lt (C.paths p x y) he'
  have eq : ((T.card:ℝ)+1) * r = ε := by unfold r;field_simp
  rw [← Real.dist_eq]
  linarith only [eq,hr,aux _ Subset.rfl _ _ _ N hl]
structure Drawing (T : Finset (Face V)) (a b c e : V) where
  u : (V → ℝ) → ℝ
  v : (V → ℝ) → ℝ
  hu : Continuous u
  hv : Continuous v
  u0 : u (atom a) = 0
  u1 : u (atom c) = 1
  v0 : v (atom b) = 0
  v1 : v (atom e) = 1
  bounds : ∀ x : Point T, (0 ≤ u x.val ∧ u x.val ≤ 1) ∧ (0 ≤ v x.val ∧ v x.val ≤ 1)
  inj : ∀ x y : Point T, u x.val = u y.val → v x.val = v y.val → x = y
def Drawing.square {a b c e : V} (R : Drawing T a b c e) (h : Regular T p) (C : Complex T) :
    SquareMap (intrinsic p) (vertex C a) (vertex C b) (vertex C c) (vertex C e) where
  u x := R.u x.val
  v x := R.v x.val
  u0 := R.u0
  u1 := R.u1
  v0 := R.v0
  v1 := R.v1
  bounds := R.bounds
  inj := R.inj
  uniform := by
    intro ε he
    obtain ⟨δ,hd,hδ⟩ := h.control C R.u R.hu he
    obtain ⟨r,hr,hf⟩ := h.control C R.v R.hv he
    exact ⟨min δ r,lt_min hd hr,fun x y hh =>
      ⟨hδ x y (lt_min_iff.mp hh).1,hf x y (lt_min_iff.mp hh).2⟩⟩
structure Outline (T : Finset (Face V)) where
  f : ℕ → V
  covers : ∀ x, ∃ i < Fintype.card V, f i = x
  separate : ∀ a b, a < b → b < Fintype.card V → f a ≠ f b
  draw : ∀ i j k l, i < j → j < k → k < l → l < Fintype.card V →
    Nonempty (Drawing T (f i) (f j) (f k) (f l))
def Outline.charts (K : Outline T) (h : Regular T p) (C : Complex T) :
    BoundaryCharts C p where
  f := K.f
  covers := K.covers
  separate := K.separate
  square i j k l a b c d := (K.draw i j k l a b c d).map fun R => R.square h C
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {C : Complex T} {p : V → Plane}
def turn (a b c : Plane) := cross (b-a) (c-a)
def area (p : V → Plane) (t : Face V) := turn (p t.1) (p t.2.1) (p t.2.2)
def Positive (T : Finset (Face V)) (p : V → Plane) := ∀ t ∈ T, 0 < area p t
def Oriented (T : Finset (Face V)) (p : V → Plane) := ∀ t ∈ T, 0 ≤ area p t
theorem turn_rotate (a b c : Plane) : turn a b c = turn b c a := by
  simp [turn,cross];ring
theorem turn_swap (a b c : Plane) : turn a b c = -turn b a c := by
  simp [turn,cross];ring
theorem turn_split (a b c d : Plane) (s : ℝ) :
    turn a b ((1-s) • c + s • d) = (1-s) * turn a b c + s * turn a b d := by
  unfold turn
  rw [show (1-s) • c + s • d - a = (1-s) • (c-a) + s • (d-a) by module,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
theorem turn_dev (p : V → Plane) (t : Face V) (x y : ℝ) (a b : Plane) :
    turn a b (dev p (blend t x y)) = (1-x-y) * turn a b (p t.1) +
      x * turn a b (p t.2.1) + y * turn a b (p t.2.2) := by
  rw [dev_blend]
  unfold turn
  rw [show (1-x-y) • p t.1 + x • p t.2.1 + y • p t.2.2 - a =
    (1-x-y) • (p t.1-a) + x • (p t.2.1-a) + y • (p t.2.2-a) by module]
  simp only [map_add,map_smul,smul_eq_mul]
theorem turn_refl (a b : Plane) : turn a b a = 0 := by simp [turn]
theorem turn_refl' (a b : Plane) : turn a b b = 0 := cross_self _
theorem Positive.regular (h : Positive T p) : Regular T p := by
  intro t ht x hx y hy he
  obtain ⟨r,s,_,_,_,rfl⟩ := hx
  obtain ⟨u,v,_,_,_,rfl⟩ := hy
  have e := congrArg (turn (p t.1) (p t.2.1)) he
  have f := congrArg (turn (p t.2.2) (p t.1)) he
  simp only [turn_dev,turn_refl,turn_refl',mul_zero,add_zero,zero_add] at e f
  rw [turn_rotate (p t.2.2) (p t.1) (p t.2.1)] at f
  have hz : turn (p t.1) (p t.2.1) (p t.2.2) ≠ 0 := (h t ht).ne'
  rw [mul_right_cancel₀ hz e,mul_right_cancel₀ hz f]
omit [DecidableEq V] [Fintype V] in
theorem area_continuous (t : Face V) : Continuous (fun p => area p t) := by
  simp only [area,turn,cross,LinearMap.coe_mk,AddHom.coe_mk]
  fun_prop
omit [DecidableEq V] [Fintype V] in
theorem area_scale (p : V → Plane) (t : Face V) (a : ℝ) :
    area (a • p) t = (a*a) * area p t := by
  simp [area,turn,cross];ring
theorem Positive.stable (h : Positive T p) (w : V → Plane) :
    ∀ᶠ t in 𝓝 (0:ℝ), Positive T (p+t • w) := by
  apply eventually_all.mpr
  intro t
  by_cases ht : t ∈ T
  · have hc : Continuous (fun s : ℝ => area (p+s • w) t) :=
      (area_continuous t).comp (by fun_prop : Continuous (fun s : ℝ => p+s • w))
    exact (hc.continuousAt.eventually (eventually_gt_nhds (by simpa using h t ht :
      0 < area (p+(0:ℝ) • w) t))).mono fun _ hs _ => hs
  · exact Eventually.of_forall fun _ h' => (ht h').elim
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
def interp (a b : Plane) (t : ℝ) := (1-t) • a + t • b
theorem interp_zero (a b : Plane) : interp a b 0 = a := by simp [interp]
theorem interp_one (a b : Plane) : interp a b 1 = b := by simp [interp]
theorem interp_dist (a b : Plane) (s t : ℝ) :
    dist (interp a b s) (interp a b t) = |s-t| * dist a b := by
  rw [dist_eq_norm,show interp a b s - interp a b t = (s-t) • (b-a) by unfold interp;module,
    norm_smul,Real.norm_eq_abs,dist_comm a b,dist_eq_norm]
theorem on_line {a b x : Plane} (ne : a ≠ b) (h : turn a b x = 0) :
    ∃ t, x = interp a b t := by
  have he : cross (unit a b) (x-a) = 0 := by
    change cross (b-a) (x-a) = 0 at h
    simp [unit,cross] at h ⊢
    linear_combination ‖b-a‖⁻¹ * h
  have hd := parallel (unit_norm ne) he
  unfold unit at hd
  rw [smul_smul] at hd
  refine ⟨⟪‖b-a‖⁻¹ • (b-a),x-a⟫ * ‖b-a‖⁻¹,?_⟩
  unfold interp
  rw [show ∀ t : ℝ, (1-t) • a + t • b = t • (b-a) + a by intro t;module,← hd,sub_add_cancel]
theorem interp_between {a b x : Plane} {s : ℝ} (hx : x = interp a b s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : dist a x + dist x b = dist a b := by
  have e := interp_dist a b 0 s
  have f := interp_dist a b s 1
  rw [interp_zero,zero_sub,abs_neg,abs_of_nonneg hs] at e
  rw [interp_one,abs_of_nonpos (sub_nonpos.mpr hs')] at f
  rw [hx,e,f];ring
theorem line_near {a b x u : Plane} {s : ℝ} (ne : a ≠ b)
    (hx : x = interp a b s) (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : turn a b u = 0)
    (ha : dist x u < dist x a) (hb : dist x u < dist x b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ u = interp a b t := by
  obtain ⟨t,rfl⟩ := on_line ne hu
  subst x
  have e := interp_dist a b s 0
  have f := interp_dist a b s 1
  rw [interp_zero,sub_zero,abs_of_nonneg hs] at e
  rw [interp_one,abs_of_nonpos (sub_nonpos.mpr hs')] at f
  rw [interp_dist,e] at ha
  rw [interp_dist,f] at hb
  have h := abs_lt.mp (lt_of_mul_lt_mul_right ha (dist_nonneg))
  have k := abs_lt.mp (lt_of_mul_lt_mul_right hb (dist_nonneg))
  exact ⟨t,by linarith,by linarith,rfl⟩
theorem line_hit {a b x y z : Plane} {s r : ℝ} (ne : a ≠ b)
    (hx : x = interp a b s) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : r ≤ dist x a) (hb : r ≤ dist x b)
    (hy : dist x y < r) (hz : dist x z < r)
    (ty : 0 ≤ turn a b y) (tz : turn a b z ≤ 0) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ dist y (interp a b t) + dist (interp a b t) z = dist y z := by
  let f := fun u : ℝ => (1-u) * turn a b y + u * turn a b z
  have hc : Continuous f := by unfold f;fun_prop
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by simp [f,tz,ty])
  have ht : turn a b (interp y z u) = 0 := by rw [interp,turn_split];exact he
  have hd : dist x (interp y z u) < r := by
    rw [dist_eq_norm,show x - interp y z u = (1-u) • (x-y) + u • (x-z) by unfold interp;module]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,
      abs_of_nonneg (sub_nonneg.mpr hu'),← dist_eq_norm,← dist_eq_norm]
    have le := mul_le_mul_of_nonneg_left (le_max_left (dist x y) (dist x z)) (sub_nonneg.mpr hu')
    have le' := mul_le_mul_of_nonneg_left (le_max_right (dist x y) (dist x z)) hu
    linarith only [le,le',max_lt hy hz]
  obtain ⟨t,h1,h2,e⟩ := line_near ne hx hs hs' ht (hd.trans_le ha) (hd.trans_le hb)
  exact ⟨t,h1,h2,interp_between e.symm hu hu'⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {t u : Face V} {i j : V} {p : V → Plane}
def Has (t : Face V) (i : V) := i = t.1 ∨ i = t.2.1 ∨ i = t.2.2
def Dart (t : Face V) (i j : V) :=
  ∃ k, t = (i,j,k) ∨ t = (j,k,i) ∨ t = (k,i,j)
def Coherent (T : Finset (Face V)) :=
  ∀ t ∈ T, ∀ u ∈ T, t ≠ u →
    (∃ i, ∀ k, Has t k → Has u k → k = i) ∨
    ∃ i j, i ≠ j ∧ Dart t i j ∧ Dart u j i ∧ ∀ k, Has t k → Has u k → k = i ∨ k = j
def seam (i j : V) (s : ℝ) := blend (i,j,j) s 0
omit [Fintype V] in
theorem seam_rev (i j : V) (s : ℝ) : seam i j s = seam j i (1-s) := by
  funext k; simp [seam,blend];ring
omit [Fintype V] in
theorem Dart.contains (h : Dart t i j) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    InFace t (seam i j s) := by
  obtain ⟨k,rfl|rfl|rfl⟩ := h
  · refine ⟨s,0,hs,le_rfl,by linarith,?_⟩
    funext l; simp [seam,blend]
  · refine ⟨0,1-s,le_rfl,by linarith,by linarith,?_⟩
    funext l; simp [seam,blend];ring
  · refine ⟨1-s,s,by linarith,hs,by linarith,?_⟩
    funext l; simp [seam,blend]
omit [Fintype V] in
theorem Dart.ends (h : Dart t i j) : InFace t (atom i) ∧ InFace t (atom j) := by
  constructor
  · convert h.contains (s := 0) le_rfl (by norm_num) using 1
    funext l;simp [seam,blend]
  · convert h.contains (s := 1) (by norm_num) le_rfl using 1
    funext l;simp [seam,blend]
theorem Dart.side (h : Dart t i j) (pos : 0 < area p t) {x : V → ℝ} (hx : InFace t x) :
    0 ≤ turn (p i) (p j) (dev p x) := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  rw [turn_dev]
  have hc : 0 ≤ 1-a-b := by linarith
  obtain ⟨k,rfl|rfl|rfl⟩ := h
  · change 0 < turn (p i) (p j) (p k) at pos
    simp only [turn_refl,turn_refl',mul_zero,add_zero,zero_add]
    exact mul_nonneg hb pos.le
  · change 0 < turn (p j) (p k) (p i) at pos
    simp only [turn_refl,turn_refl',mul_zero,add_zero,zero_add]
    rw [turn_rotate (p i) (p j) (p k)]
    exact mul_nonneg ha pos.le
  · change 0 < turn (p k) (p i) (p j) at pos
    simp only [turn_refl,turn_refl',mul_zero,add_zero]
    rw [turn_rotate (p k) (p i) (p j)] at pos
    exact mul_nonneg hc pos.le
omit [Fintype V] in
theorem InFace.coord {x : V → ℝ} (hx : InFace t x) (i : V) : 0 ≤ x i := by
  have hn (k : V) : 0 ≤ atom k i := by simp [atom];split <;> norm_num
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) (hn _)) (mul_nonneg ha (hn _)))
    (mul_nonneg hb (hn _))
theorem InFace.single {x : V → ℝ} (hx : InFace t x)
    (hi : ∀ k, x k ≠ 0 → k = i) : x = atom i := by
  have ht := hx.total
  rw [sum_eq_single_of_mem i (mem_univ i) (fun k _ hk => not_ne_iff.mp fun h => hk (hi _ h))] at ht
  funext k
  by_cases e : k = i
  · simp [e,ht]
  · simp [atom,e,show x k = 0 by exact not_ne_iff.mp fun hh => e (hi _ hh)]
theorem InFace.pair {x : V → ℝ} (hx : InFace t x) (ne : i ≠ j)
    (hi : ∀ k, x k ≠ 0 → k = i ∨ k = j) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = seam i j s := by
  have ht := hx.total
  rw [← sum_subset (subset_univ ({i,j} : Finset V)) (by
    intro k _ h
    exact not_ne_iff.mp fun hh => h (by simpa using hi _ hh))] at ht
  rw [sum_pair ne] at ht
  refine ⟨x j,hx.coord j,by linarith [hx.coord i],?_⟩
  funext k
  by_cases a : k = i
  · simp [a,seam,blend,atom,ne];linarith
  by_cases b : k = j
  · simp [b,seam,blend,atom,ne.symm]
  have h : x k = 0 := not_ne_iff.mp fun hh => (hi _ hh).elim a b
  simp [seam,blend,atom,a,b,h]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {t u : Face V} {i j : V} {p : V → Plane} {x y z : Point T}
theorem dev_seam (p : V → Plane) (i j : V) (s : ℝ) :
    dev p (seam i j s) = interp (p i) (p j) s := by
  rw [seam,dev_blend]
  simp [interp]
theorem Complex.common (C : Complex T) {t : Face V} (ht : t ∈ T)
    (hx : InFace t x.val) (hy : InFace t y.val) (p : V → Plane) :
    intrinsic p x y = dist (dev p x.val) (dev p y.val) :=
  le_antisymm (direct p t ht hx hy).cost (C.short p x y)
theorem Coherent.near (co : Coherent T) (C : Complex T) (pos : Positive T p)
    {r : ℝ} (hr : 0 < r) (far : ∀ i, r ≤ intrinsic p x (vertex C i))
    (ht : t ∈ T) (hu : u ∈ T) (htx : InFace t x.val) (hux : InFace u x.val)
    (hy : InFace t y.val) (hz : InFace u z.val)
    (dy : intrinsic p x y < r) (dz : intrinsic p x z < r) :
    intrinsic p y z = dist (dev p y.val) (dev p z.val) := by
  by_cases e : t = u
  · subst u; exact C.common ht hy hz p
  rcases co _ ht _ hu e with ⟨i,hi⟩|⟨i,j,hij,di,dj,honly⟩
  · have eq : x = vertex C i := Subtype.ext (htx.single (fun k hk =>
      hi k (htx.support hk) (hux.support hk)))
    have hh := far i
    rw [eq,(C.weight p).self] at hh
    exact ((not_le_of_gt hr) hh).elim
  obtain ⟨s,hs,hs',ex⟩ := htx.pair hij (fun k hk =>
    honly k (htx.support hk) (hux.support hk))
  have ne : p i ≠ p j := dist_pos.mp (by
    rw [← C.same_face p ht di.ends.1 di.ends.2]
    exact pos.regular.labels C _ _ hij)
  have he : dev p x.val = interp (p i) (p j) s := by rw [ex,dev_seam]
  have fa (k : V) (hk : InFace t (atom k)) : r ≤ dist (dev p x.val) (p k) := by
    have hh := far k
    rw [C.common ht htx hk p] at hh
    simpa only [vertex,dev_atom] using hh
  have neg : turn (p i) (p j) (dev p z.val) ≤ 0 := by
    rw [turn_swap];exact neg_nonpos.mpr (dj.side (pos u hu) hz)
  obtain ⟨w,hw,hw',hit⟩ := line_hit ne he hs hs' (fa _ di.ends.1) (fa _ di.ends.2)
    ((C.short p x y).trans_lt dy) ((C.short p x z).trans_lt dz) (di.side (pos t ht) hy) neg
  let m : Point T := ⟨seam i j w,t,ht,di.contains hw hw'⟩
  have hm : InFace u m.val := by
    change InFace u (seam i j w)
    rw [seam_rev]
    exact dj.contains (by linarith) (by linarith)
  have hd : dev p m.val = interp (p i) (p j) w := dev_seam _ _ _ _
  have hh := C.triangle p y m z
  rw [C.common (x := y) (y := m) ht hy (di.contains hw hw') p,
    C.common (x := m) (y := z) hu hm hz p,hd,hit] at hh
  exact le_antisymm hh (C.short p y z)
theorem Coherent.flat (co : Coherent T) (C : Complex T) (pos : Positive T p) :
    Flat C p := by
  intro x hx
  obtain ⟨ε,he,star⟩ := pos.regular.star_faces C x
  have hs : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i, r < intrinsic p x (vertex C i) :=
    eventually_all.mpr fun i => eventually_lt_nhds (hx i)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hε,hfar⟩ := (hp.and (((eventually_lt_nhds he).and hs).filter_mono
    nhdsWithin_le_nhds)).exists
  refine ⟨r,hr,?_⟩
  intro y z hy hz
  obtain ⟨t,ht,ty⟩ := y.property
  obtain ⟨u,hu,uz⟩ := z.property
  exact co.near C pos hr (fun i => (hfar i).le) ht hu
    (star y (hy.trans hε) _ ht ty) (star z (hz.trans hε) _ hu uz) ty uz hy hz
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical
structure Layouts where
  use : ∀ n : ℕ, Finset (Face (Fin n)) → Prop
  seams : ∀ n T, use n T → Coherent T
  boundary : ∀ n T, use n T → Nonempty (Outline T)
namespace Layouts
variable (L : Layouts) {n : ℕ} {I : Pattern (Fin n)} {p : Fin n → Plane}
def family : Families := fun n => {
  allowed := fun T => {p | L.use n T ∧ (∀ h : 0 < n, p ⟨0,h⟩ = 0) ∧ Oriented T p}
  closed := by
    intro T
    by_cases h : L.use n T
    · simp only [h,true_and,Oriented,Set.ofPred_and,Set.ofPred_forall]
      exact (isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const).inter
        (isClosed_iInter fun t => isClosed_iInter fun _ =>
          isClosed_le continuous_const (area_continuous t))
    · simp [h]
  scale := by
    rintro T p ⟨use,zero,area⟩ a _
    refine ⟨use,fun h => ?_,fun t ht => ?_⟩
    · simp [zero h]
    · rw [area_scale];exact mul_nonneg (mul_self_nonneg a) (area t ht)
}
theorem anchor (ok : p ∈ (L.family n).allowed I.faces) :
    ∃ i, p i = 0 := by
  obtain ⟨k,_⟩ := I.ne
  exact ⟨⟨0,Nat.zero_lt_of_lt k.isLt⟩,ok.2.1 _⟩
theorem interior (ok : p ∈ (L.family n).allowed I.faces) (pos : Positive I.faces p) :
    ∃ i, OpenAt (L.family n) I p i := by
  obtain ⟨k,_⟩ := I.ne
  have hn := Nat.zero_lt_of_lt k.isLt
  refine ⟨⟨0,hn⟩,?_⟩
  intro w hw
  apply (pos.stable w).mono
  intro t ht
  refine ⟨⟨ok.1,fun h => ?_,fun s hs => (ht _ hs).le⟩,ht.regular,
    (L.seams _ _ ok.1).flat I.connected ht⟩
  simp only [Pi.add_apply,Pi.smul_apply,ok.2.1 h,hw,smul_zero,add_zero]
theorem obstruction (H : (L.family n).Maximum I p) (pos : Positive I.faces p) : False := by
  have co := L.seams _ _ H.ok.1
  obtain ⟨K⟩ := L.boundary _ _ H.ok.1
  obtain ⟨i,op⟩ := L.interior H.ok pos
  exact H.contradiction pos.regular (co.flat I.connected pos)
    ((K.charts pos.regular I.connected).circular pos.regular) op
theorem flat_face (H : (L.family n).Maximum I p) :
    ∃ t ∈ I.faces, area p t = 0 := by
  by_contra! h
  exact L.obstruction H (fun t ht => lt_of_le_of_ne (H.ok.2.2 _ ht) (h t ht).symm)
end Layouts
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {C : Complex T} {D : Complex U} {p : V → Plane}
    {A B : Set (V → ℝ)}
def Carried (T : Finset (Face V)) (x : V → ℝ) := ∃ t ∈ T, InFace t x
structure Patch (C : Complex T) (p : V → Plane) (S : Finset (Face V))
    (A : Set (V → ℝ)) : Prop where
  fixed : S ⊆ T
  faces : ∀ t ∈ T, t ∈ S ∨ ∀ x, InFace t x → x ∈ A
  lives : ∀ x ∈ A, Carried T x
  exact_dist : ∀ x y : Point T, x.val ∈ A → y.val ∈ A →
    intrinsic p x y = dist (dev p x.val) (dev p y.val)
def Interface (S : Finset (Face V)) (x : V → ℝ) := Carried S x ∨ ∃ i, x = atom i
theorem Patch.transfer (K : Patch C p S A) (L : Patch D p S B)
    (boundary : ∀ x, Interface S x → x ∈ A → x ∈ B)
    (cover : ∀ x ∈ A, ∃ y ∈ B, dev p y = dev p x) :
    ∃ f : Point T → Point U, (∀ i, f (vertex C i) = vertex D i) ∧
      ∀ x y, intrinsic p (f x) (f y) ≤ intrinsic p x y := by
  have pick (x : Point T) : ∃ y : Point U, dev p y.val = dev p x.val ∧
      (Interface S x.val → y.val = x.val) ∧ (x.val ∈ A → y.val ∈ B) := by
    by_cases h : Interface S x.val
    · have h' : Carried U x.val := by
        rcases h with ⟨t,ht,htx⟩|⟨i,e⟩
        · exact ⟨t,L.fixed ht,htx⟩
        · rw [e];exact D.labels i
      exact ⟨⟨x.val,h'⟩,rfl,fun _ => rfl,boundary _ h⟩
    obtain ⟨t,ht,htx⟩ := x.property
    have ha := ((K.faces t ht).resolve_left fun e => h (.inl ⟨t,e,htx⟩)) x.val htx
    obtain ⟨y,hy,he⟩ := cover _ ha
    exact ⟨⟨y,L.lives _ hy⟩,he,fun hh => (h hh).elim,fun _ => hy⟩
  choose f hf using pick
  have step {t : Face V} (ht : t ∈ T) (x y : Point T)
      (hx : InFace t x.val) (hy : InFace t y.val) :
      intrinsic p (f x) (f y) = dist (dev p x.val) (dev p y.val) := by
    rw [← (hf x).1,← (hf y).1]
    rcases K.faces t ht with h|h
    · apply D.common (L.fixed h)
      · rw [(hf x).2.1 (.inl ⟨_,h,hx⟩)];exact hx
      · rw [(hf y).2.1 (.inl ⟨_,h,hy⟩)];exact hy
    · exact L.exact_dist _ _ ((hf x).2.2 (h _ hx)) ((hf y).2.2 (h _ hy))
  refine ⟨f,fun i => Subtype.ext ((hf (vertex C i)).2.1 (.inr ⟨i,rfl⟩)),?_⟩
  intro x y
  apply C.lower
  intro l N
  induction N with
  | stay => exact ((D.weight p).self _).le
  | @step a b c r t ht ha hb _ ih =>
    apply (D.triangle p (f a) (f b) (f c)).trans
    rw [step ht a b ha hb]
    exact add_le_add le_rfl ih
theorem Patch.invariant (K : Patch C p S A) (L : Patch D p S B)
    (boundary : ∀ x, Interface S x → (x ∈ A ↔ x ∈ B))
    (image : dev p '' A = dev p '' B) :
    distances C p = distances D p ∧
      ∀ P : Finset V, P.Nonempty → cost C p P = cost D p P := by
  obtain ⟨f,hf,lf⟩ := K.transfer L (fun x hx => (boundary x hx).mp)
    (fun x hx => by
      have h : dev p x ∈ dev p '' B := by rw [← image];exact ⟨x,hx,rfl⟩
      exact h)
  obtain ⟨g,hg,lg⟩ := L.transfer K (fun x hx => (boundary x hx).mpr)
    (fun x hx => by
      have h : dev p x ∈ dev p '' A := by rw [image];exact ⟨x,hx,rfl⟩
      exact h)
  constructor
  · funext i j
    have a := lf (vertex C i) (vertex C j)
    have b := lg (vertex D i) (vertex D j)
    rw [hf,hf] at a
    rw [hg,hg] at b
    exact le_antisymm b a
  · intro P hp
    have a := steiner_map (D.weight p) f lf (hp.image (vertex C))
    have b := steiner_map (C.weight p) g lg (hp.image (vertex D))
    rw [image_image,show f ∘ vertex C = vertex D by funext i; exact hf i] at a
    rw [image_image,show g ∘ vertex D = vertex C by funext i; exact hg i] at b
    exact le_antisymm b a
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
def mix3 (a b d : Plane) (x y : ℝ) := (1-x-y) • a + x • b + y • d
def hull3 (a b d : Plane) : Set Plane :=
  {z | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ z = mix3 a b d x y}
theorem flat_hull {a b c d : Plane} {s : ℝ} (hc : c = interp a b s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) : hull3 a b c ⊆ hull3 a b d := by
  rintro _ ⟨x,y,hx,hy,hxy,rfl⟩
  refine ⟨x+y*s,0,by positivity,le_rfl,by nlinarith,?_⟩
  rw [hc];unfold mix3 interp;module
theorem split_hull {a b c d : Plane} {s : ℝ} (hc : c = interp a b s)
    (hs : 0 < s) (hs' : s < 1) : hull3 c a d ∪ hull3 c b d = hull3 a b d := by
  ext z
  constructor
  · rintro (⟨x,y,hx,hy,hxy,rfl⟩|⟨x,y,hx,hy,hxy,rfl⟩)
    · have h : 0 ≤ 1-x-y := by linarith
      refine ⟨(1-x-y)*s,y,by positivity,hy,by nlinarith,?_⟩
      rw [hc];unfold mix3 interp;module
    · have h : 0 ≤ 1-x-y := by linarith
      refine ⟨x+(1-x-y)*s,y,by positivity,hy,by nlinarith,?_⟩
      rw [hc];unfold mix3 interp;module
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    rcases le_total x ((1-y)*s) with h|h
    · let u := x / s
      have hu : 0 ≤ u := by unfold u; positivity
      have he : u*s = x := div_mul_cancel₀ _ hs.ne'
      have hl : u ≤ 1-y := (div_le_iff₀ hs).mpr h
      left
      refine ⟨1-y-u,y,by linarith,hy,by linarith,?_⟩
      rw [hc,← he]
      unfold mix3 interp
      module
    · let u := (1-x-y)/(1-s)
      have hd : 0 < 1-s := by linarith
      have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
      have he : u*(1-s) = 1-x-y := div_mul_cancel₀ _ hd.ne'
      have hl : u ≤ 1-y := (div_le_iff₀ hd).mpr (by linarith)
      right
      refine ⟨1-y-u,y,by linarith,hy,by linarith,?_⟩
      rw [hc,show x = 1-y-u*(1-s) by linarith only [he]]
      unfold mix3 interp
      module
theorem split_hit {a b c d x y : Plane} {s : ℝ} (hc : c = interp a b s)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : x ∈ hull3 c a d) (hy : y ∈ hull3 c b d) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ dist x (interp c d r) + dist (interp c d r) y = dist x y := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := hx
  obtain ⟨k,l,hk,hl,hkl,rfl⟩ := hy
  let f := fun t : ℝ => (1-t)*i*s - t*k*(1-s)
  have f0 : 0 ≤ f 0 := by simp [f];exact mul_nonneg hi hs
  have f1 : f 1 ≤ 0 := by simpa [f] using mul_nonneg hk (sub_nonneg.mpr hs')
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨f1,f0⟩)
  let r := (1-t)*j+t*l
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hr : r ≤ 1 := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left (show j ≤ 1 by linarith) h,
      mul_le_mul_of_nonneg_left (show l ≤ 1 by linarith) ht]
  refine ⟨r,by unfold r; positivity,hr,interp_between ?_ ht ht'⟩
  calc
    _ = interp (mix3 c a d i j) (mix3 c b d k l) t + f t • (b-a) := by
      rw [hc];unfold f r mix3 interp;module
    _ = _ := by rw [he,zero_smul,add_zero]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T S : Finset (Face V)}
    {C : Complex T} {p : V → Plane} {a b c d : V} {s : ℝ} {t u : Face V}
def faceSet (t : Face V) := {x | InFace t x}
def double (t u : Face V) := faceSet t ∪ faceSet u
theorem face_image (p : V → Plane) (a b c : V) :
    dev p '' faceSet (a,b,c) = hull3 (p a) (p b) (p c) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,y,hx,hy,hxy,rfl⟩,rfl⟩
    exact ⟨x,y,hx,hy,hxy,dev_blend _ _ _ _⟩
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    exact ⟨_,⟨x,y,hx,hy,hxy,rfl⟩,dev_blend _ _ _ _⟩
theorem InFace.hull {x : V → ℝ} (h : InFace (a,b,c) x) (p : V → Plane) :
    dev p x ∈ hull3 (p a) (p b) (p c) := by
  rw [← face_image]
  exact ⟨x,h,rfl⟩
theorem flip_image (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1) :
    dev p '' double (a,b,c) (a,b,d) = dev p '' double (c,a,d) (c,b,d) := by
  simp only [double,Set.image_union,face_image]
  rw [split_hull hc hs hs', Set.union_eq_self_of_subset_left (flat_hull hc hs.le hs'.le)]
structure PairIn (T S : Finset (Face V)) (t u : Face V) : Prop where
  fixed : S ⊆ T
  faces : ∀ v ∈ T, v ∈ S ∨ ∀ x, InFace v x → x ∈ double t u
  left : ∃ v ∈ T, faceSet v = faceSet t
  right : ∃ v ∈ T, faceSet v = faceSet u
omit [Fintype V] in
theorem PairIn.lives (K : PairIn T S t u) : ∀ x ∈ double t u, Carried T x := by
  intro x hx
  rcases hx with h|h
  · obtain ⟨v,hv,e⟩ := K.left
    exact ⟨v,hv,show x ∈ faceSet v by rwa [e]⟩
  · obtain ⟨v,hv,e⟩ := K.right
    exact ⟨v,hv,show x ∈ faceSet v by rwa [e]⟩
theorem Complex.on_face (C : Complex T) {x y : Point T}
    (ht : ∃ v ∈ T, faceSet v = faceSet t) (hx : InFace t x.val) (hy : InFace t y.val) :
    intrinsic p x y = dist (dev p x.val) (dev p y.val) := by
  obtain ⟨v,hv,e⟩ := ht
  exact C.common hv (show x.val ∈ faceSet v by rw [e];exact hx)
    (show y.val ∈ faceSet v by rw [e];exact hy) _
theorem PairIn.patch (C : Complex T) (K : PairIn T S t u)
    (meet : ∀ x ∈ faceSet t, ∀ y ∈ faceSet u, ∃ z ∈ faceSet t ∩ faceSet u,
      dist (dev p x) (dev p z) + dist (dev p z) (dev p y) = dist (dev p x) (dev p y)) :
    Patch C p S (double t u) := by
  have pair (x y : Point T) (hx : x.val ∈ faceSet t) (hy : y.val ∈ faceSet u) :
      intrinsic p x y = dist (dev p x.val) (dev p y.val) := by
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := meet _ hx _ hy
    let m : Point T := ⟨z,K.lives z (.inl hz)⟩
    have hh := C.triangle p x m y
    rw [C.on_face (x := x) (y := m) K.left hx hz,C.on_face (x := m) (y := y) K.right hz' hy] at hh
    exact le_antisymm (hh.trans_eq he) (C.short p x y)
  refine ⟨K.fixed,K.faces,K.lives,?_⟩
  intro x y hx hy
  rcases hx with h|h <;> rcases hy with k|k
  · exact C.on_face K.left h k
  · exact pair _ _ h k
  · rw [(C.weight p).swap,dist_comm];exact pair _ _ k h
  · exact C.on_face K.right h k
omit [Fintype V] in
theorem base_in {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    InFace (a,b,c) (seam a b r) := by
  refine ⟨r,0,hr,le_rfl,by linarith,?_⟩
  funext k;simp [seam,blend]
omit [Fintype V] in
theorem outer_in {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    InFace (a,b,c) (seam a c r) := by
  refine ⟨0,r,le_rfl,hr,by linarith,?_⟩
  funext k;simp [seam,blend]
theorem PairIn.old_patch (C : Complex T) (K : PairIn T S (a,b,c) (a,b,d))
    (hc : p c = interp (p a) (p b) s) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Patch C p S (double (a,b,c) (a,b,d)) := by
  apply K.patch
  rintro _ ⟨i,j,hi,hj,hij,rfl⟩ y _
  let r := i+j*s
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r;nlinarith
  refine ⟨seam a b r,⟨base_in hr hr',base_in hr hr'⟩,?_⟩
  have e : dev p (blend (a,b,c) i j) = dev p (seam a b r) := by
    rw [dev_blend,dev_seam]
    change (1-i-j) • p a + i • p b + j • p c = _
    rw [hc];unfold interp r;module
  rw [e,dist_self,zero_add]
theorem PairIn.new_patch (C : Complex T) (K : PairIn T S (c,a,d) (c,b,d))
    (hc : p c = interp (p a) (p b) s) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Patch C p S (double (c,a,d) (c,b,d)) := by
  apply K.patch
  intro x hx y hy
  obtain ⟨r,hr,hr',he⟩ := split_hit hc hs hs' (InFace.hull hx p) (InFace.hull hy p)
  refine ⟨seam c d r,⟨outer_in hr hr',outer_in hr hr'⟩,?_⟩
  rwa [dev_seam]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {C : Complex T} {D : Complex U} {p : V → Plane} {a b c d : V} {s : ℝ} {t : Face V}
theorem InFace.reassign {x : V → ℝ} (hx : InFace t x)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sub : ∀ i, x i ≠ 0 → i = a ∨ i = b ∨ i = c) : InFace (a,b,c) x := by
  have ht := hx.total
  rw [← sum_subset (subset_univ ({a,b,c} : Finset V)) (by
    intro k _ h
    exact not_ne_iff.mp fun hh => h (by simpa using sub _ hh))] at ht
  rw [sum_insert (by simp [ab,ac]),sum_pair bc] at ht
  refine ⟨x b,x c,hx.coord b,hx.coord c,by linarith [hx.coord a],?_⟩
  funext k
  by_cases a' : k = a
  · simp [a',blend,atom,ab,ac];linarith
  by_cases b' : k = b
  · simp [b',blend,atom,ab.symm,bc]
  by_cases c' : k = c
  · simp [c',blend,atom,ac.symm,bc.symm]
  have h : x k = 0 := not_ne_iff.mp fun hh => (sub _ hh).elim a' (fun h => h.elim b' c')
  simp [blend,atom,a',b',c',h]
def Missing (S : Finset (Face V)) (a b : V) := ∀ t ∈ S, Has t a → ¬ Has t b
omit [Fintype V] in
theorem Interface.zero {x : V → ℝ} (h : Interface S x) (ab : a ≠ b) (m : Missing S a b) :
    x a = 0 ∨ x b = 0 := by
  by_contra! hne
  rcases h with ⟨t,ht,htx⟩|⟨i,rfl⟩
  · exact m _ ht (htx.support hne.1) (htx.support hne.2)
  · by_cases e : a = i
    · exact hne.2 (by simp [atom,← e,ab.symm])
    · exact hne.1 (by simp [atom,e])
structure Quad (S : Finset (Face V)) (a b c d : V) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  old : Missing S a b
  new : Missing S c d
theorem Quad.boundary (Q : Quad S a b c d) (x : V → ℝ) (hx : Interface S x) :
    x ∈ double (a,b,c) (a,b,d) ↔ x ∈ double (c,a,d) (c,b,d) := by
  have avoid {i k : V} (hi : x i = 0) (hk : x k ≠ 0) : k ≠ i := by
    rintro rfl; exact hk hi
  constructor
  · intro h
    obtain ⟨v,hv,sub⟩ : ∃ v, InFace v x ∧ ∀ k, x k ≠ 0 →
        k = a ∨ k = b ∨ k = c ∨ k = d := by
      rcases h with h|h
      · refine ⟨(a,b,c),h,fun k hk => ?_⟩
        have : k = a ∨ k = b ∨ k = c := InFace.support h hk
        tauto
      · refine ⟨(a,b,d),h,fun k hk => ?_⟩
        have : k = a ∨ k = b ∨ k = d := InFace.support h hk
        tauto
    rcases hx.zero Q.ab Q.old with e|e
    · right
      apply hv.reassign Q.bc.symm Q.cd Q.bd
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto
    · left
      apply hv.reassign Q.ac.symm Q.cd Q.ad
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto
  · intro h
    obtain ⟨v,hv,sub⟩ : ∃ v, InFace v x ∧ ∀ k, x k ≠ 0 →
        k = a ∨ k = b ∨ k = c ∨ k = d := by
      rcases h with h|h
      · refine ⟨(c,a,d),h,fun k hk => ?_⟩
        have : k = c ∨ k = a ∨ k = d := InFace.support h hk
        tauto
      · refine ⟨(c,b,d),h,fun k hk => ?_⟩
        have : k = c ∨ k = b ∨ k = d := InFace.support h hk
        tauto
    rcases hx.zero Q.cd Q.new with e|e
    · right
      apply hv.reassign Q.ab Q.ad Q.bd
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto
    · left
      apply hv.reassign Q.ab Q.ac Q.bc
      intro k hk
      have h := sub k hk
      have ne := avoid e hk
      tauto
theorem flip_invariant (C : Complex T) (D : Complex U) (Q : Quad S a b c d)
    (old : PairIn T S (a,b,c) (a,b,d)) (new : PairIn U S (c,a,d) (c,b,d))
    (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1) :
    distances C p = distances D p ∧
      ∀ P : Finset V, P.Nonempty → cost C p P = cost D p P :=
  (old.old_patch C hc hs.le hs'.le).invariant (new.new_patch D hc hs.le hs'.le)
    Q.boundary (flip_image hc hs hs')
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {t u : Face V} {p : V → Plane} {a b c d : V}
def charge (p : V → Plane) (t : Face V) :=
  if area p t = 0 then dist (p t.1) (p t.2.1) + dist (p t.2.1) (p t.2.2) +
    dist (p t.2.2) (p t.1) else 0
def penalty (p : V → Plane) (T : Finset (Face V)) := ∑ t ∈ T, charge p t
def Cyclic (t : Face V) (a b c : V) :=
  t = (a,b,c) ∨ t = (b,c,a) ∨ t = (c,a,b)
def CutPair (T S : Finset (Face V)) (a b c d : V) :=
  ∃ v w, v ≠ w ∧ v ∉ S ∧ w ∉ S ∧ T = insert v (insert w S) ∧
    Cyclic v a b c ∧ Cyclic w b a d
omit [DecidableEq V] [Fintype V] in
theorem Cyclic.area_eq (h : Cyclic t a b c) (p : V → Plane) :
    area p t = turn (p a) (p b) (p c) := by
  rcases h with rfl|rfl|rfl
  · rfl
  · exact (turn_rotate _ _ _).symm
  · exact turn_rotate _ _ _
omit [DecidableEq V] [Fintype V] in
theorem Cyclic.charge_eq (h : Cyclic t a b c) (p : V → Plane) :
    charge p t = charge p (a,b,c) := by
  unfold charge
  rw [h.area_eq,show area p (a,b,c) = turn (p a) (p b) (p c) by rfl]
  split
  · rcases h with rfl|rfl|rfl <;> dsimp <;> ring
  · rfl
theorem face_eq_of_vertices (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ∀ i, Has t i ↔ Has (a,b,c) i) : faceSet t = faceSet (a,b,c) := by
  ext x
  constructor
  · intro hx
    exact InFace.reassign hx ab ac bc fun i hi => (h i).mp (InFace.support hx hi)
  · intro hx
    have d1 := (h a).mpr (.inl rfl)
    have d2 := (h b).mpr (.inr (.inl rfl))
    have d3 := (h c).mpr (.inr (.inr rfl))
    unfold Has at d1 d2 d3
    have ht : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
      rcases d1 with rfl|rfl|rfl <;> rcases d2 with rfl|rfl|rfl <;>
        rcases d3 with rfl|rfl|rfl <;>
        first | contradiction
              | constructor <;> [skip; constructor] <;> first | assumption | exact Ne.symm (by assumption)
    exact InFace.reassign hx ht.1 ht.2.1 ht.2.2 fun i hi => (h i).mpr (InFace.support hx hi)
omit [DecidableEq V] [Fintype V] in
theorem Cyclic.has (h : Cyclic t a b c) (i : V) : Has t i ↔ i = a ∨ i = b ∨ i = c := by
  rcases h with rfl|rfl|rfl <;> simp only [Has] <;> tauto
omit [Fintype V] in
theorem pairOfEdit {v w : Face V} (e : T = insert v (insert w S))
    (l : faceSet v = faceSet t) (r : faceSet w = faceSet u) : PairIn T S t u := by
  subst T
  refine ⟨by intro z hz;simp [hz],?_,⟨v,by simp,l⟩,⟨w,by simp,r⟩⟩
  intro z hz
  simp only [mem_insert] at hz
  rcases hz with rfl|rfl|h
  · exact .inr fun x hx => .inl (show x ∈ faceSet t by rw [← l];exact hx)
  · exact .inr fun x hx => .inr (show x ∈ faceSet u by rw [← r];exact hx)
  · exact .inl h
theorem CutPair.old_pair (K : CutPair T S a b c d) (Q : Quad S a b c d) :
    PairIn T S (a,b,c) (a,b,d) := by
  obtain ⟨v,w,_,_,_,e,l,r⟩ := K
  refine pairOfEdit e (face_eq_of_vertices Q.ab Q.ac Q.bc l.has) ?_
  apply face_eq_of_vertices Q.ab Q.ad Q.bd
  intro i
  rw [r.has]
  simp only [Has]; tauto
theorem CutPair.new_pair (K : CutPair U S c d b a) (Q : Quad S a b c d) :
    PairIn U S (c,a,d) (c,b,d) := by
  obtain ⟨v,w,_,_,_,e,l,r⟩ := K
  rw [insert_comm] at e
  apply pairOfEdit e
  · apply face_eq_of_vertices Q.ac.symm Q.cd Q.ad
    intro i;rw [r.has];simp only [Has];tauto
  · apply face_eq_of_vertices Q.bc.symm Q.cd Q.bd
    intro i;rw [l.has];simp only [Has];tauto
omit [Fintype V] in
theorem CutPair.cost (K : CutPair T S a b c d) (p : V → Plane) :
    penalty p T = charge p (a,b,c) + (charge p (b,a,d) + penalty p S) := by
  obtain ⟨v,w,ne,hv,hw,rfl,l,r⟩ := K
  unfold penalty
  rw [sum_insert (by simp [ne,hv]),sum_insert hw,l.charge_eq,r.charge_eq]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {t u : Face V} {p : V → Plane} {a b c d : V}
theorem split_turn {A B C D : Plane} {s : ℝ} (h : C = interp A B s) :
    turn A B C = 0 ∧ turn C D B = (1-s) * turn B A D ∧
    turn D C A = s * turn B A D := by
  rw [h]
  simp [interp,turn,cross]
  refine ⟨?_,?_,?_⟩ <;> ring
theorem interior_short {A B C D : Plane} {s t : ℝ} (hc : C = interp A B s)
    (hd : D = interp A B t) (hab : A ≠ B) (hs : 0 < s) (hs' : s < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : dist C D < dist A B := by
  rw [hc,hd,interp_dist]
  exact mul_lt_of_lt_one_left (dist_pos.mpr hab) (abs_lt.mpr ⟨by linarith,by linarith⟩)
def Flip (T U : Finset (Face V)) (p : V → Plane) : Prop :=
  ∃ (S : Finset (Face V)) (a b c d : V) (s : ℝ), Quad S a b c d ∧
    CutPair T S a b c d ∧ CutPair U S c d b a ∧ p a ≠ p b ∧
    p c = interp (p a) (p b) s ∧ 0 < s ∧ s < 1 ∧
    (turn (p b) (p a) (p d) = 0 →
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p d = interp (p a) (p b) t)
theorem Flip.metric (h : Flip T U p) (C : Complex T) (D : Complex U) :
    distances C p = distances D p ∧
      ∀ P : Finset V, P.Nonempty → cost C p P = cost D p P := by
  obtain ⟨_,_,_,_,_,_,Q,old,new,_,hc,hs,hs',_⟩ := h
  exact flip_invariant C D Q (old.old_pair Q) (new.new_pair Q) hc hs hs'
omit [Fintype V] in
theorem Flip.oriented (h : Flip T U p) (K : Oriented T p) : Oriented U p := by
  obtain ⟨S,a,b,c,d,s,_,⟨v,w,_,_,_,e,_,ow⟩,⟨j,k,_,_,_,e',nj,nk⟩,_,hc,hs,hs',_⟩ := h
  obtain ⟨_,eq,eq'⟩ := split_turn (D := p d) hc
  have hw := K w (by rw [e];simp)
  rw [ow.area_eq] at hw
  intro t ht
  rw [e',mem_insert,mem_insert] at ht
  rcases ht with rfl|rfl|ht
  · rw [nj.area_eq,eq]
    exact mul_nonneg (by linarith) hw
  · rw [nk.area_eq,eq']
    exact mul_nonneg hs.le hw
  · exact K _ (by rw [e];simp [ht])
omit [Fintype V] in
theorem Flip.decrease (h : Flip T U p) : penalty p U < penalty p T := by
  obtain ⟨S,a,b,c,d,s,_,old,new,hab,hc,hs,hs',extra⟩ := h
  obtain ⟨zero,eq,eq'⟩ := split_turn (D := p d) hc
  have hab' := dist_pos.mpr hab
  rw [old.cost,new.cost]
  simp only [charge,area,zero,eq,eq',ite_true]
  by_cases flat : turn (p b) (p a) (p d) = 0
  · obtain ⟨t,ht,ht',hd⟩ := extra flat
    have le := interior_short hc hd hab hs hs' ht ht'
    simp only [flat,mul_zero,ite_true]
    rw [dist_comm (p d) (p c),dist_comm (p b) (p a)]
    linarith only [le]
  · have ne : 1-s ≠ 0 := by linarith
    simp only [flat,ite_false,ite_eq_right (mul_ne_zero ne flat),ite_eq_right (mul_ne_zero hs.ne' flat)]
    linarith only [hab',dist_nonneg (x := p b) (y := p c),dist_nonneg (x := p c) (y := p a)]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
namespace Layouts
variable {L : Layouts} {n : ℕ} {I : Pattern (Fin n)} {p : Fin n → Plane}
def Stuck (L : Layouts) (I : Pattern (Fin n)) (p : Fin n → Plane) :=
  ∀ U, Complex U → L.use n U → ¬ Flip I.faces U p
theorem flip_maximum (H : (L.family n).Maximum I p)
    {U} (D : Complex U) (hu : L.use n U) (h : Flip I.faces U p) :
    (L.family n).Maximum ⟨U,D,I.marks,I.ne⟩ p := by
  obtain ⟨e,g⟩ := h.metric I.connected D
  apply H.replace ⟨hu,H.ok.2.1,h.oriented H.ok.2.2⟩
  · exact (g I.marks I.ne).symm.trans H.norm
  · change marked (distances I.connected p) I.marks ≤ marked (distances D p) I.marks
    rw [e]
  · exact le_rfl
  · exact le_rfl
theorem final_maximum (H : (L.family n).Maximum I p) :
    ∃ J : Pattern (Fin n), (L.family n).Maximum J p ∧ L.Stuck J p ∧
      ∃ t ∈ J.faces, area p t = 0 := by
  let : Fintype (Pattern (Fin n)) := Fintype.ofFinite _
  let A := univ.filter (fun K : Pattern (Fin n) => (L.family n).Maximum K p)
  have hn : A.Nonempty := ⟨I,mem_filter.mpr ⟨mem_univ _,H⟩⟩
  obtain ⟨J,hj,hm⟩ := exists_min_image A (fun K => penalty p K.faces) hn
  have K : (L.family n).Maximum J p := (mem_filter.mp hj).2
  refine ⟨J,K,?_,L.flat_face K⟩
  intro U D hu h
  have hi : (⟨U,D,J.marks,J.ne⟩ : Pattern (Fin n)) ∈ A :=
    mem_filter.mpr ⟨mem_univ _,flip_maximum K D hu h⟩
  exact (not_le_of_gt h.decrease) (hm _ hi)
theorem final_failure (L : Layouts) (b : (L.family n).bounded) (bad : (L.family n).fails) :
    ∃ (I : Pattern (Fin n)) (p : Fin n → Plane), p ∈ (L.family n).allowed I.faces ∧
      I.bad p ∧ L.Stuck I p ∧ ∃ t ∈ I.faces, area p t = 0 := by
  obtain ⟨I,p,H⟩ := (L.family n).maximum b bad
  obtain ⟨J,K,st,flat⟩ := final_maximum H
  exact ⟨J,p,K.ok,K.violates,st,flat⟩
end Layouts
end GilbertPollak.Surface
end
noncomputable section
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V A B X Y Z : Type} [DecidableEq V] [DecidableEq A] [DecidableEq B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype V] [Fintype A] [Fintype B]
  {D : X → X → ℝ} {E : Y → Y → ℝ} {F : Z → Z → ℝ}
  {v : V → X} {u : A → Y} {w : B → Z}
theorem small_space (W : Weights D) (tri : ∀ x y z, D x z ≤ D x y + D y z)
    (v : V → X) (small : Fintype.card V ≤ 2) : AllMarks D v := by
  let := W.pseudo tri
  intro P hp
  apply le_steiner (hp.image v)
  intro Q l incl N
  have B := W.pullback v
  have h : span (bottle (fun x y => D (v x) (v y))) P ≤ l * ((P.card:ℝ)-1) :=
    span_diameter hp B.bottle_nn (fun x hx y hy _ =>
      (B.bottle_le x y).trans (N.diameter _ (incl (mem_image_of_mem v hx)) _
        (incl (mem_image_of_mem v hy))))
  have hc : (P.card:ℝ) ≤ 2 := by exact_mod_cast (card_le_univ P).trans small
  have hl := N.nonneg W.nn
  exact (mul_le_mul_of_nonneg_left h ratio_pos.le).trans
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hl
      (show (P.card:ℝ)-1 ≤ 1 by linarith)) ratio_pos.le).trans
        (mul_le_of_le_one_left hl ratio_le_one))
theorem identify_sites (W : Weights D) (U : Weights E)
    (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
    (i : V → A) (onto : Function.Surjective i)
    (same : ∀ x y, D (v x) (v y) = E (u (i x)) (u (i y)))
    (fix : ∀ x, f (v x) = u (i x)) (good : AllMarks E u) : AllMarks D v := by
  intro P hp
  rw [merge_marks (W.pullback v) (U.pullback u) i onto same hp]
  apply (good _ (hp.image i)).trans
  have h := steiner_map U f lip (hp.image v)
  rw [image_image,show f ∘ v = u ∘ i by funext x;exact fix x,← image_image] at h
  exact h
inductive Assembly (L : Layouts) (n : ℕ) :
    {V X : Type} → [DecidableEq V] → [DecidableEq X] → [Fintype V] →
      (X → X → ℝ) → (V → X) → Prop where
  | disk {k : ℕ} (lt : k < n) {T : Finset (Face (Fin k))}
      (C : Complex T) {p : Fin k → Plane} (ok : p ∈ (L.family k).allowed T) :
      Assembly L n (intrinsic p) (vertex C)
  | small {V X : Type} [DecidableEq V] [DecidableEq X] [Fintype V]
      {D : X → X → ℝ}
      (W : Weights D) (tri : ∀ x y z, D x z ≤ D x y + D y z)
      (v : V → X) (size : Fintype.card V ≤ 2) : Assembly L n D v
  | identify {V A X Y : Type} [DecidableEq V] [DecidableEq A] [DecidableEq X] [DecidableEq Y] [Fintype V] [Fintype A]
      {D : X → X → ℝ} {E : Y → Y → ℝ}
      {v : V → X} {u : A → Y}
      (W : Weights D) (U : Weights E)
      (f : X → Y) (lip : ∀ x y, E (f x) (f y) ≤ D x y)
      (i : V → A) (onto : Function.Surjective i)
      (same : ∀ x y, D (v x) (v y) = E (u (i x)) (u (i y)))
      (fix : ∀ x, f (v x) = u (i x)) (part : Assembly L n E u) : Assembly L n D v
  | join {V A B X Y Z : Type} [DecidableEq V] [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype V] [Fintype A] [Fintype B]
      {D : X → X → ℝ} {E : Y → Y → ℝ} {F : Z → Z → ℝ}
      {v : V → X} {u : A → Y} {w : B → Z}
      (W : Weights D) (U : Weights E) (R : Weights F)
      (f : X → Y) (g : X → Z) (proj : ∀ x y, E (f x) (f y) + F (g x) (g y) ≤ D x y)
      (i : A → V) (j : B → V)
      (hi : ∀ x y, D (v (i x)) (v (i y)) ≤ E (u x) (u y))
      (hj : ∀ x y, D (v (j x)) (v (j y)) ≤ F (w x) (w y))
      (r : V → A) (s : V → B) (hr : ∀ x, f (v x) = u (r x)) (hs : ∀ x, g (v x) = w (s x))
      (z : V) (seam : ∀ x, (i (r x) = x ∧ j (s x) = z) ∨ (i (r x) = z ∧ j (s x) = x))
      (left : Assembly L n E u) (right : Assembly L n F w) : Assembly L n D v
theorem Assembly.good {L : Layouts} {n : ℕ} (h : Assembly L n D v)
    (ih : ∀ k < n, ¬ (L.family k).fails) : AllMarks D v := by
  induction h with
  | disk lt C ok =>
    intro P hp
    by_contra! h
    exact ih _ lt ⟨⟨_,C,P,hp⟩,_,ok,h⟩
  | small W tri v size => exact small_space W tri v size
  | identify W U f lip i onto same fix _ part => exact identify_sites W U f lip i onto same fix part
  | join W U R f g proj i j hi hj r s hr hs z seam _ _ left right =>
    exact point_gluing W U R left right f g proj i j hi hj r s hr hs z seam
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
namespace Layouts
variable {L : Layouts} {n : ℕ} {I : Pattern (Fin n)} {p : Fin n → Plane}
def Collapse (L : Layouts) : Prop :=
  ∀ n, ∀ I : Pattern (Fin n), ∀ p ∈ (L.family n).allowed I.faces, L.Stuck I p →
    (∃ t ∈ I.faces, area p t = 0) → Assembly L n (intrinsic p) (vertex I.connected)
theorem regularize (h : L.Collapse) (ih : ∀ k < n, ¬ (L.family k).fails)
    (ok : p ∈ (L.family n).allowed I.faces) (bad : I.bad p) :
    ∃ J : Pattern (Fin n), p ∈ (L.family n).allowed J.faces ∧ J.bad p ∧
      J.marks = I.marks ∧ J.S p = I.S p ∧ distances J.connected p = distances I.connected p ∧
      Positive J.faces p := by
  let : Fintype (Pattern (Fin n)) := Fintype.ofFinite _
  let A := univ.filter (fun K : Pattern (Fin n) => p ∈ (L.family n).allowed K.faces ∧
    K.marks = I.marks ∧ K.S p = I.S p ∧ distances K.connected p = distances I.connected p)
  have hn : A.Nonempty := ⟨I,mem_filter.mpr ⟨mem_univ _,ok,rfl,rfl,rfl⟩⟩
  obtain ⟨J,hj,hm⟩ := exists_min_image A (fun K => penalty p K.faces) hn
  obtain ⟨ho,he,hs,hd⟩ := (mem_filter.mp hj).2
  have hjb : J.bad p := by
    unfold Pattern.bad Pattern.B
    rw [hs,he,hd]
    exact bad
  have stuck : L.Stuck J p := by
    intro U D hu flip
    obtain ⟨e,g⟩ := flip.metric J.connected D
    have hu' : p ∈ (L.family n).allowed U := ⟨hu,ho.2.1,flip.oriented ho.2.2⟩
    have hi : (⟨U,D,J.marks,J.ne⟩ : Pattern (Fin n)) ∈ A :=
      mem_filter.mpr ⟨mem_univ _,hu',he,(g J.marks J.ne).symm.trans hs,e.symm.trans hd⟩
    exact (not_le_of_gt flip.decrease) (hm _ hi)
  refine ⟨J,ho,hjb,he,hs,hd,?_⟩
  intro t ht
  apply lt_of_le_of_ne (ho.2.2 t ht)
  intro e
  have assembly := h _ J p ho stuck ⟨t,ht,e.symm⟩
  exact (not_le_of_gt hjb) (assembly.good ih J.marks J.ne)
end Layouts
end GilbertPollak.Surface
end
noncomputable section
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T : Finset (Face V)}
    {t : Face V} {p : V → Plane} {a b c : V}
omit [DecidableEq V] [Fintype V] in
theorem Cyclic.next (h : Cyclic t a b c) : Cyclic t b c a := by
  unfold Cyclic at *
  tauto
theorem on_segment {A B C : Plane} (ne : A ≠ B) (zero : turn A B C = 0)
    (bc : dist B C ≤ dist A B) (ca : dist C A ≤ dist A B) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ C = interp A B t := by
  obtain ⟨t,rfl⟩ := on_line ne zero
  have e := interp_dist A B 1 t
  have f := interp_dist A B t 0
  rw [interp_one] at e
  rw [interp_zero,sub_zero] at f
  have h : |1-t| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (dist_pos.mpr ne)
    rw [one_mul,← e]
    exact bc
  have k : |t| ≤ 1 := by
    apply le_of_mul_le_mul_right _ (dist_pos.mpr ne)
    rw [one_mul,← f]
    exact ca
  exact ⟨t,by linarith [(abs_le.mp h).2], (abs_le.mp k).2,rfl⟩
def ZeroSide (T : Finset (Face V)) (p : V → Plane) :=
  ∃ t ∈ T, ∃ a b c, Cyclic t a b c ∧ p a = p b
def Exposed (T : Finset (Face V)) (t : Face V) (a b : V) :=
  ∀ u ∈ T, Has u a → Has u b → u = t
def LongBoundary (T : Finset (Face V)) (p : V → Plane) :=
  ∃ t ∈ T, ∃ a b c, Cyclic t a b c ∧ Exposed T t a b ∧ p a ≠ p b ∧
    ∃ s, 0 < s ∧ s < 1 ∧ p c = interp (p a) (p b) s
omit [DecidableEq V] in
theorem flat_longest (flat : ∃ t ∈ T, area p t = 0) :
    ∃ t ∈ T, ∃ a b c, Cyclic t a b c ∧ area p t = 0 ∧
      ∀ u ∈ T, ∀ i j k, Cyclic u i j k → area p u = 0 → dist (p i) (p j) ≤ dist (p a) (p b) := by
  let A := univ.filter (fun v : Face V => ∃ t ∈ T, Cyclic t v.1 v.2.1 v.2.2 ∧ area p t = 0)
  obtain ⟨t,ht,he⟩ := flat
  have hn : A.Nonempty :=
    ⟨t,mem_filter.mpr ⟨mem_univ _,t,ht,.inl rfl,he⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image A (fun v => dist (p v.1) (p v.2.1)) hn
  obtain ⟨u,hu,cy,eq⟩ := (mem_filter.mp hv).2
  exact ⟨u,hu,_,_,_,cy,eq,fun w hw i j k h e =>
    hm (i,j,k) (mem_filter.mpr ⟨mem_univ _,w,hw,h,e⟩)⟩
namespace Layouts
variable {n : ℕ} {L : Layouts} {I : Pattern (Fin n)}
def Exchanges (L : Layouts) : Prop :=
  ∀ n T, Complex T → L.use n T → ∀ t ∈ T, ∀ a b c, Cyclic t a b c →
    ¬ Exposed T t a b → ∃ U S d, Complex U ∧ L.use n U ∧ Quad S a b c d ∧
      CutPair T S a b c d ∧ CutPair U S c d b a
theorem obstruction_type (ex : L.Exchanges) {p : Fin n → Plane}
    (ok : p ∈ (L.family n).allowed I.faces) (st : L.Stuck I p)
    (flat : ∃ t ∈ I.faces, area p t = 0) :
    ZeroSide I.faces p ∨ LongBoundary I.faces p := by
  by_cases zero : ZeroSide I.faces p
  · exact .inl zero
  obtain ⟨t,ht,a,b,c,cy,eq,hm⟩ := flat_longest flat
  have ne : p a ≠ p b := fun h => zero ⟨_,ht,_,_,_,cy,h⟩
  obtain ⟨s,hs,hs',hc⟩ := on_segment ne ((cy.area_eq p).symm.trans eq)
    (hm _ ht _ _ _ cy.next eq) (hm _ ht _ _ _ cy.next.next eq)
  have s0 : 0 < s := lt_of_le_of_ne hs fun e =>
    zero ⟨_,ht,_,_,_,cy.next.next,by rw [hc,← e,interp_zero]⟩
  have s1 : s < 1 := lt_of_le_of_ne hs' fun e =>
    zero ⟨_,ht,_,_,_,cy.next,by rw [hc,e,interp_one]⟩
  refine .inr ⟨t,ht,a,b,c,cy,?_,ne,s,s0,s1,hc⟩
  by_contra hide
  obtain ⟨U,S,d,D,hu,Q,old,new⟩ := ex n _ I.connected ok.1 _ ht a b c cy hide
  apply st _ D hu
  refine ⟨S,_,_,_,_,s,Q,old,new,ne,hc,s0,s1,?_⟩
  intro hd
  obtain ⟨v,w,_,_,_,e,_,wcy⟩ := old
  have hw : w ∈ I.faces := by rw [e];simp
  have he : area p w = 0 := (wcy.area_eq p).trans hd
  have ad := hm _ hw _ _ _ wcy.next he
  have db := hm _ hw _ _ _ wcy.next.next he
  rw [dist_comm] at ad db
  exact on_segment ne (by rw [turn_swap,hd,neg_zero]) db ad
end Layouts
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
namespace Surface.Layouts
def Splits (L : Layouts) : Prop :=
  ∀ n, ∀ T : Finset (Face (Fin n)), ∀ (C : Complex T) p, p ∈ (L.family n).allowed T →
    (ZeroSide T p ∨ LongBoundary T p) → Assembly L n (intrinsic p) (vertex C)
theorem collapse_of_splits {L : Layouts} (ex : L.Exchanges) (splits : L.Splits) :
    L.Collapse := by
  intro n I p ok stuck flat
  exact splits n _ I.connected p ok (obstruction_type ex ok stuck flat)
end Surface.Layouts
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {r : X} {S A B P : Finset X} {k l : ℝ}
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {V : Type*} [DecidableEq V] [Fintype V] {P : Finset V} {l : ℝ}
def edgeCost (f : V → X) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => dist (f i) (f j),fun _ _ => dist_comm _ _⟩
omit [DecidableEq X] [DecidableEq V] [Fintype V] in
theorem edgeCost_nn (f : V → X) (e : Sym2 V) : 0 ≤ edgeCost f e := by
  induction e using Sym2.inductionOn with
  | _ i j => exact dist_nonneg
def graphCost (f : V → X) (G : SimpleGraph V) := ∑ e ∈ G.edgeFinset, edgeCost f e
omit [DecidableEq X] [Fintype V] in
theorem Net.edges (f : V → X) (h : Net (fun i j => dist (f i) (f j)) P l) :
    ∃ E : Finset (Sym2 V), (∑ e ∈ E, edgeCost f e) ≤ l ∧
      ∀ G : SimpleGraph V, (∀ i j, s(i,j) ∈ E → i ≠ j → G.Adj i j) →
        ∀ x ∈ P, ∀ y ∈ P, G.Reachable x y := by
  induction h with
  | point i =>
    refine ⟨∅,by simp,?_⟩
    intro G _ x hx y hy
    rw [mem_singleton.mp hx,mem_singleton.mp hy]
  | edge i j =>
    refine ⟨{s(i,j)},by rw [sum_singleton]; exact le_rfl,?_⟩
    intro G sub x hx y hy
    have hr : G.Reachable i j := by
      by_cases e : i = j
      · subst j; exact .refl _
      exact (sub _ _ (mem_singleton_self _) e).reachable
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      first | exact .refl _ | exact hr | exact hr.symm
  | @join A B a b z na nb za zb ia ib =>
    obtain ⟨E,he,h⟩ := ia
    obtain ⟨F,hf,k⟩ := ib
    refine ⟨E ∪ F,?_,?_⟩
    · have eq : (∑ e ∈ E ∪ F, edgeCost f e) + (∑ e ∈ E ∩ F, edgeCost f e) =
          (∑ e ∈ E, edgeCost f e) + ∑ e ∈ F, edgeCost f e := sum_union_inter
      have hn : 0 ≤ ∑ e ∈ E ∩ F, edgeCost f e := sum_nonneg fun e _ => edgeCost_nn f e
      linarith only [eq,hn,he,hf]
    · intro G sub x hx y hy
      have reach (w : V) (hw : w ∈ A ∪ B) : G.Reachable w z := by
        rcases mem_union.mp hw with ha|hb
        · exact h G (fun i j hi => sub i j (mem_union_left _ hi)) _ ha _ za
        · exact k G (fun i j hi => sub i j (mem_union_right _ hi)) _ hb _ zb
      exact (reach _ hx).trans (reach _ hy).symm
omit [DecidableEq X] in
theorem Net.extract (f : V → X) (h : Net (fun i j => dist (f i) (f j)) univ l) :
    ∃ G : SimpleGraph V, G.IsTree ∧ graphCost f G ≤ l := by
  obtain ⟨E,he,hr⟩ := h.edges f
  let G := fromEdgeSet (E : Set (Sym2 V))
  have hg : G.Connected := by
    obtain ⟨i,_⟩ := h.vertices
    let : Nonempty V := ⟨i⟩
    refine ⟨fun x y => hr G ?_ x (mem_univ _) y (mem_univ _)⟩
    exact fun a b ha hab => (fromEdgeSet_adj _).mpr ⟨ha,hab⟩
  obtain ⟨T,le,tr⟩ := hg.exists_isTree_le
  refine ⟨T,tr,le_trans ?_ he⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => edgeCost_nn f e)
  intro e hmem
  have hh : e ∈ G.edgeSet := edgeSet_mono le (mem_edgeFinset.mp hmem)
  rw [show G = fromEdgeSet (E : Set (Sym2 V)) by rfl,edgeSet_fromEdgeSet] at hh
  exact hh.1
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {V : Type*} [DecidableEq V] [Fintype V] {S : Finset V} {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
theorem walk_cross {x y : V} (w : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact (hy hx).elim
  | @cons x z y adj tail ih =>
    by_cases hz : z ∈ S
    · exact ih hz hy
    · exact ⟨x,hx,z,hz,adj⟩
omit [DecidableEq X] in
theorem graph_coverage (f : V → X) (conn : G.Connected) :
    ∃ l ≤ graphCost f G, Net (fun i j => dist (f i) (f j)) univ l := by
  let d := fun i j => dist (f i) (f j)
  have extend (n : ℕ) (S : Finset V) (size : Sᶜ.card = n) (l : ℝ) (N : Net d S l)
      (E : Finset (Sym2 V))
      (sub : E ⊆ G.edgeFinset) (inside : ∀ i j, s(i,j) ∈ E → i ∈ S ∧ j ∈ S)
      (le : l ≤ ∑ e ∈ E, edgeCost f e) : ∃ k ≤ graphCost f G, Net d univ k := by
    induction n using Nat.strong_induction_on generalizing S E l with
    | h n ih =>
      by_cases he : S = univ
      · exact ⟨l,le.trans (sum_le_sum_of_subset_of_nonneg sub
          (fun e _ _ => edgeCost_nn f e)),he ▸ N⟩
      obtain ⟨u,hu⟩ := N.vertices
      obtain ⟨v,_,hv⟩ := not_subset.mp (show ¬ univ ⊆ S from
        fun h => he (Subset.antisymm (subset_univ _) h))
      obtain ⟨w⟩ := conn u v
      obtain ⟨a,ha,b,hb,ab⟩ := walk_cross w hu hv
      have ne : s(a,b) ∉ E := fun h => hb (inside _ _ h).2
      have lt : (insert b S)ᶜ.card < n := by
        rw [← size]
        apply card_lt_card
        constructor
        · intro z hz
          simp at hz ⊢
          exact hz.2
        · intro h
          have h' := h (show b ∈ Sᶜ by simpa using hb)
          simp at h'
      have N' : Net d (insert b S) (l+d a b) := by
        have NN := N.join (Net.edge a b) ha (mem_insert_self _ _)
        rwa [union_insert,insert_eq_of_mem (mem_union_left _ ha),show S ∪ {b} = insert b S by ext i; simp] at NN
      refine ih _ lt _ rfl _ N' (insert s(a,b) E) ?_ ?_ ?_
      · exact insert_subset_iff.mpr ⟨mem_edgeFinset.mpr ((mem_edgeSet G).mpr ab),sub⟩
      · intro i j h
        rcases mem_insert.mp h with e|e
        · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ha]
        · exact ⟨mem_insert_of_mem (inside _ _ e).1,mem_insert_of_mem (inside _ _ e).2⟩
      · rw [sum_insert ne,add_comm]
        exact add_le_add le_rfl le
  obtain ⟨i⟩ := conn.nonempty
  exact extend _ {i} rfl 0 (.point i) ∅ (empty_subset _) (by simp) (by simp)
end GilbertPollak
end
noncomputable section
namespace GilbertPollak
open Finset SimpleGraph
open scoped Classical
variable {X : Type*} [DecidableEq X] [PseudoMetricSpace X]
    {P Q : Finset X} {l : ℝ}
def TreePrice (P : Finset X) (l : ℝ) :=
  ∃ G : SimpleGraph ↥P, G.IsTree ∧ graphCost Subtype.val G = l
def graphSpan (P : Finset X) := sInf {l | TreePrice P l}
theorem Net.toTree (N : Net dist P l) : ∃ k ≤ l, TreePrice P k := by
  obtain ⟨a,ha⟩ := N.vertices
  let f := fun x => if hx : x ∈ P then (⟨x,hx⟩ : ↥P) else ⟨a,ha⟩
  have fix (x : X) (hx : x ∈ P) : (f x).val = x := by simp [f,hx]
  have e : P.image f = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_image.mpr ⟨x.val,x.property,Subtype.ext (fix _ x.property)⟩
  obtain ⟨k,hk,M⟩ := N.map_le (e := fun x y : ↥P => dist x.val y.val)
    f (fun x hx y hy => by simp only [fix x hx,fix y hy,le_refl])
  rw [e] at M
  obtain ⟨G,tr,le⟩ := M.extract Subtype.val
  exact ⟨_,le.trans hk,G,tr,rfl⟩
theorem TreePrice.toNet (h : TreePrice P l) : ∃ k ≤ l, Net dist P k := by
  obtain ⟨G,tr,rfl⟩ := h
  obtain ⟨k,hk,N⟩ := graph_coverage Subtype.val tr.connected
  obtain ⟨m,hm,M⟩ := N.map_le (e := dist) Subtype.val (fun _ _ _ _ => le_rfl)
  have he : univ.image (Subtype.val : ↥P → X) = P := by ext x; simp
  rw [he] at M
  exact ⟨m,hm.trans hk,M⟩
theorem TreePrice.nn (h : TreePrice P l) : 0 ≤ l := by
  obtain ⟨_,le,N⟩ := h.toNet
  exact (N.nonneg (fun _ _ => dist_nonneg)).trans le
theorem graphSpan_eq (hp : P.Nonempty) : graphSpan P = span dist P := by
  refine le_antisymm (le_span hp ?_) ?_
  · intro l N
    obtain ⟨k,hk,t⟩ := N.toTree
    exact (csInf_le (show BddBelow {l | TreePrice P l} from ⟨0,fun _ e => e.nn⟩) t).trans hk
  · obtain ⟨_,N⟩ := exists_net dist hp
    obtain ⟨_,_,t⟩ := N.toTree
    apply le_csInf (show {l | TreePrice P l}.Nonempty from ⟨_,t⟩)
    intro l hl
    obtain ⟨_,hm,M⟩ := TreePrice.toNet hl
    exact (M.span_le (fun _ _ => dist_nonneg)).trans hm
end GilbertPollak
end
noncomputable section
end
noncomputable section
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {a b c d : V} {x : V → ℝ}
def swapVec (a b c d : V) (x : V → ℝ) (i : V) :=
  x i + min (x c) (x d) * (atom a i + atom b i - atom c i - atom d i)
omit [Fintype V] in
theorem swap_continuous (a b c d : V) : Continuous (swapVec a b c d) := by
  apply continuous_pi
  intro i
  unfold swapVec
  exact (continuous_apply i).add (((continuous_apply c).min (continuous_apply d)).mul
    continuous_const)
omit [Fintype V] in
theorem swap_ident (a b c d : V) (h : min (x c) (x d) = 0) : swapVec a b c d x = x := by
  funext i; simp [swapVec,h]
omit [Fintype V] in
theorem swap_atom (a b : V) (ne : c ≠ d) (i : V) : swapVec a b c d (atom i) = atom i := by
  apply swap_ident
  by_cases e : c = i
  · subst i; simp [atom,ne.symm]
  by_cases f : d = i <;> simp [atom,e,f]
omit [Fintype V] in
theorem Quad.undo (Q : Quad S a b c d) (h : min (x a) (x b) = 0) :
    swapVec c d a b (swapVec a b c d x) = x := by
  let m := min (x c) (x d)
  have he : min (swapVec a b c d x a) (swapVec a b c d x b) = m := by
    have ha : swapVec a b c d x a = x a + m := by simp [swapVec,atom,m,Q.ab,Q.ac,Q.ad]
    have hb : swapVec a b c d x b = x b + m := by simp [swapVec,atom,m,Q.ab.symm,Q.bc,Q.bd]
    rw [ha,hb,min_add_add_right,h,zero_add]
  funext i
  rw [swapVec,he,swapVec]
  unfold m;ring
omit [Fintype V] in
theorem swap_face (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (hx : InFace (c,a,d) x) (b : V) : swapVec a b c d x ∈ double (a,b,c) (a,b,d) := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hx
  have hc : blend (c,a,d) r s c = 1-r-s := by simp [blend,atom,ac.symm,cd]
  have hd : blend (c,a,d) r s d = s := by simp [blend,atom,ad.symm,cd.symm]
  rcases le_total s (1-r-s) with h|h
  · left
    refine ⟨s,1-r-s-s,hs,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_right h]
    simp only [blend];ring
  · right
    refine ⟨1-r-s,s-(1-r-s),by linarith,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_left h]
    simp only [blend];ring
omit [Fintype V] in
theorem swap_face_other (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (hx : InFace (c,b,d) x) (a : V) : swapVec a b c d x ∈ double (a,b,c) (a,b,d) := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hx
  have hc : blend (c,b,d) r s c = 1-r-s := by simp [blend,atom,bc.symm,cd]
  have hd : blend (c,b,d) r s d = s := by simp [blend,atom,bd.symm,cd.symm]
  rcases le_total s (1-r-s) with h|h
  · left
    refine ⟨r+s,1-r-s-s,by linarith,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_right h]
    simp only [blend];ring
  · right
    refine ⟨r+(1-r-s),s-(1-r-s),by linarith,by linarith,by linarith,?_⟩
    funext i
    rw [swapVec,hc,hd,min_eq_left h]
    simp only [blend];ring
omit [Fintype V] in
theorem min_vanish {t : Face V} (hx : InFace t x) (h : x a = 0 ∨ x b = 0) :
    min (x a) (x b) = 0 := by
  rcases h with h|h
  · rw [h,min_eq_left (hx.coord b)]
  · rw [h,min_eq_right (hx.coord a)]
omit [Fintype V] in
theorem Quad.change (Q : Quad S a b c d) (old : PairIn T S (a,b,c) (a,b,d))
    (new : PairIn U S (c,a,d) (c,b,d)) (x : Point U) :
    Carried T (swapVec a b c d x.val) ∧ min (x.val a) (x.val b) = 0 := by
  obtain ⟨t,ht,hx⟩ := x.property
  rcases new.faces _ ht with h|h
  · have hs : Interface S x.val := .inl ⟨t,h,hx⟩
    rw [swap_ident _ _ _ _ (min_vanish hx (hs.zero Q.cd Q.new))]
    exact ⟨⟨t,old.fixed h,hx⟩,min_vanish hx (hs.zero Q.ab Q.old)⟩
  rcases h _ hx with l|r
  · refine ⟨old.lives _ (swap_face Q.ac Q.ad Q.cd l b),min_vanish hx (.inr ?_)⟩
    by_contra hb
    have h' : b = c ∨ b = a ∨ b = d := InFace.support l hb
    exact h'.elim Q.bc (fun he => he.elim Q.ab.symm Q.bd)
  · refine ⟨old.lives _ (swap_face_other Q.bc Q.bd Q.cd r a),min_vanish hx (.inl ?_)⟩
    by_contra ha
    have h' : a = c ∨ a = b ∨ a = d := InFace.support r ha
    exact h'.elim Q.ac (fun he => he.elim Q.ab Q.ad)
def Drawing.exchange {i j k l : V} (R : Drawing T i j k l)
    (Q : Quad S a b c d) (old : PairIn T S (a,b,c) (a,b,d))
    (new : PairIn U S (c,a,d) (c,b,d)) : Drawing U i j k l where
  u := R.u ∘ swapVec a b c d
  v := R.v ∘ swapVec a b c d
  hu := R.hu.comp (swap_continuous _ _ _ _)
  hv := R.hv.comp (swap_continuous _ _ _ _)
  u0 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.u0]
  u1 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.u1]
  v0 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.v0]
  v1 := by simp only [Function.comp_apply,swap_atom _ _ Q.cd,R.v1]
  bounds x := R.bounds ⟨_,(Q.change old new x).1⟩
  inj := by
    intro x y hu hv
    have e : swapVec a b c d x.val = swapVec a b c d y.val := congrArg Subtype.val
      (R.inj ⟨_,(Q.change old new x).1⟩ ⟨_,(Q.change old new y).1⟩ hu hv)
    exact Subtype.ext (by rw [← Q.undo (Q.change old new x).2,e,Q.undo (Q.change old new y).2])
def Outline.exchange (K : Outline T) (Q : Quad S a b c d) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) : Outline U where
  f := K.f
  covers := K.covers
  separate := K.separate
  draw i j k l ij jk kl hl := (K.draw i j k l ij jk kl hl).map
    fun R => R.exchange Q (old.old_pair Q) (new.new_pair Q)
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V] {T U S : Finset (Face V)}
    {a b c d : V}
theorem PairIn.connects (new : PairIn U S (c,a,d) (c,b,d)) (x y : Point U)
    (hx : x.val ∈ double (c,a,d) (c,b,d)) (hy : y.val ∈ double (c,a,d) (c,b,d)) :
    ∃ r, Walk 0 U x y r := by
  have hc : atom c ∈ double (c,a,d) (c,b,d) := .inl (InFace.first (c,a,d))
  let m : Point U := ⟨atom c,new.lives _ hc⟩
  have step (z : Point U) (hz : z.val ∈ double (c,a,d) (c,b,d)) :
      ∃ r, Walk 0 U z m r := by
    rcases hz with h|h
    · obtain ⟨v,hv,e⟩ := new.left
      refine ⟨_,direct 0 v hv ?_ ?_⟩
      · exact (show z.val ∈ faceSet v by rw [e];exact h)
      · exact (show m.val ∈ faceSet v by rw [e];exact InFace.first (c,a,d))
    · obtain ⟨v,hv,e⟩ := new.right
      refine ⟨_,direct 0 v hv ?_ ?_⟩
      · exact (show z.val ∈ faceSet v by rw [e];exact h)
      · exact (show m.val ∈ faceSet v by rw [e];exact InFace.first (c,b,d))
  obtain ⟨_,h⟩ := step x hx
  obtain ⟨_,k⟩ := step y hy
  exact ⟨_,h.join k.reverse⟩
theorem Quad.connected (Q : Quad S a b c d) (C : Complex T)
    (old : PairIn T S (a,b,c) (a,b,d)) (new : PairIn U S (c,a,d) (c,b,d)) :
    Complex U := by
  let A := double (a,b,c) (a,b,d)
  let B := double (c,a,d) (c,b,d)
  have hc : atom c ∈ B := .inl (InFace.first (c,a,d))
  let m : Point U := ⟨atom c,new.lives _ hc⟩
  have common (x : V → ℝ) (h : Interface S x) :
      Carried T x ↔ Carried U x := by
    constructor
    · rintro ⟨t,ht,hx⟩
      rcases old.faces _ ht with hs|hp
      · exact ⟨t,new.fixed hs,hx⟩
      · exact new.lives _ ((Q.boundary x h).mp (hp _ hx))
    · rintro ⟨t,ht,hx⟩
      rcases new.faces _ ht with hs|hp
      · exact ⟨t,old.fixed hs,hx⟩
      · exact old.lives _ ((Q.boundary x h).mpr (hp _ hx))
  have pick (x : Point T) : ∃ y : Point U, (Interface S x.val → y.val = x.val) ∧
      (x.val ∈ A → y.val ∈ B) := by
    by_cases h : Interface S x.val
    · exact ⟨⟨x.val,(common x.val h).mp x.property⟩,fun _ => rfl,(Q.boundary _ h).mp⟩
    · exact ⟨m,fun he => (h he).elim,fun _ => hc⟩
  choose f hf using pick
  have transfer (x y : Point T) : ∃ r, Walk 0 U (f x) (f y) r := by
    obtain ⟨l,N⟩ := C.connected x y
    induction N with
    | stay => exact ⟨_,.stay _⟩
    | @step x y z r t ht hx hy tail ih =>
      have step : ∃ k, Walk 0 U (f x) (f y) k := by
        rcases old.faces _ ht with h|h
        · refine ⟨_,direct 0 t (new.fixed h) ?_ ?_⟩
          · rw [(hf x).1 (.inl ⟨t,h,hx⟩)];exact hx
          · rw [(hf y).1 (.inl ⟨t,h,hy⟩)];exact hy
        · exact new.connects _ _ ((hf x).2 (h _ hx)) ((hf y).2 (h _ hy))
      obtain ⟨_,k⟩ := step
      obtain ⟨_,j⟩ := ih
      exact ⟨_,k.join j⟩
  have access (x : Point U) : ∃ y : Point T, ∃ l, Walk 0 U x (f y) l := by
    obtain ⟨t,ht,hx⟩ := x.property
    rcases new.faces _ ht with h|h
    · let y : Point T := ⟨x.val,t,old.fixed h,hx⟩
      have e : f y = x := Subtype.ext ((hf y).1 (.inl ⟨_,h,hx⟩))
      exact ⟨y,0,by rw [e];exact .stay _⟩
    · have he : (vertex C c).val ∈ A := .inl (InFace.third (a,b,c))
      exact ⟨vertex C c,new.connects _ _ (h _ hx) ((hf _).2 he)⟩
  refine ⟨fun i => (common (atom i) (.inr ⟨i,rfl⟩)).mp (C.labels i),?_⟩
  intro x y
  obtain ⟨u,_,h⟩ := access x
  obtain ⟨v,_,k⟩ := access y
  obtain ⟨_,e⟩ := transfer u v
  exact ⟨_,(h.join e).join k.reverse⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak
open Finset
open scoped Classical
namespace Surface
structure IndexClass where
  use : ∀ n : ℕ, Finset (Face (Fin n)) → Prop
  seams : ∀ n T, use n T → Coherent T
  exchange : ∀ n T, use n T → ∀ t ∈ T, ∀ a b c, Cyclic t a b c →
    ¬ Exposed T t a b → ∃ U S d, use n U ∧ Quad S a b c d ∧
      CutPair T S a b c d ∧ CutPair U S c d b a
def IndexClass.layouts (R : IndexClass) : Layouts where
  use n T := R.use n T ∧ Nonempty (Outline T)
  seams n T h := R.seams n T h.1
  boundary _ _ h := h.2
theorem IndexClass.exchanges (R : IndexClass) : R.layouts.Exchanges := by
  intro n T C h t ht a b c cy internal
  obtain ⟨U,S,d,hu,Q,old,new⟩ := R.exchange n T h.1 t ht a b c cy internal
  obtain ⟨K⟩ := h.2
  exact ⟨U,S,d,Q.connected C (old.old_pair Q) (new.new_pair Q),
    ⟨hu,⟨K.exchange Q old new⟩⟩,Q,old,new⟩
end Surface
end GilbertPollak
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
def Ccw (a b c : Fin n) : Prop :=
  a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b
def SortedFace (t : Face (Fin n)) : Prop := t.1 < t.2.1 ∧ t.2.1 < t.2.2
def Chord (T : Finset (Face (Fin n))) (i j : Fin n) : Prop :=
  ∃ t ∈ T, Has t i ∧ Has t j
def Border (T : Finset (Face (Fin n))) (i j : Fin n) : Prop :=
  ∃ t ∈ T, Dart t i j
structure Polygon (T : Finset (Face (Fin n))) : Prop where
  sorted : ∀ t ∈ T, SortedFace t
  planar : ∀ a b, Chord T a b → ∀ x y, Chord T x y → Ccw a x b → Ccw b y a → False
  filled : ∀ a b, Chord T a b → ∀ c, Ccw a b c → Border T a b
theorem Ccw.next (h : Ccw a b c) : Ccw b c a := by unfold Ccw at *;tauto
theorem Ccw.ne (h : Ccw a b c) : a ≠ b := by unfold Ccw at h;omega
theorem Ccw.asym (h : Ccw a b c) : ¬ Ccw b a c := by unfold Ccw at *;omega
theorem Ccw.absent (h : Ccw a b c) : c ≠ a ∧ b ≠ c :=
  ⟨h.next.next.ne,h.next.ne⟩
theorem ccw_cases (h : a ≠ b) (i : Fin n) :
    i = a ∨ i = b ∨ Ccw a i b ∨ Ccw b i a := by unfold Ccw;omega
theorem Ccw.skip (h : Ccw a b c) (k : Ccw a c d) : Ccw a b d ∧ Ccw b c d := by
  unfold Ccw at *
  omega
theorem Ccw.split (_h : Ccw a b c) (k : Ccw a x c) :
    x = b ∨ Ccw a x b ∨ Ccw b x c := by unfold Ccw at *;omega
theorem Ccw.canon (h : Ccw a b c) : ∃ t, SortedFace t ∧ Cyclic t a b c := by
  rcases h with k|k|k
  · exact ⟨(a,b,c),k,.inl rfl⟩
  · exact ⟨(b,c,a),k,.inr (.inl rfl)⟩
  · exact ⟨(c,a,b),k,.inr (.inr rfl)⟩
theorem SortedFace.ccw (h : SortedFace t) (k : Cyclic t a b c) : Ccw a b c := by
  rcases k with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
theorem SortedFace.canon (ht : SortedFace t) (hu : SortedFace u)
    (h : Cyclic t a b c) (k : Cyclic u a b c) : t = u := by
  rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl <;>
    first | rfl | (simp only [SortedFace] at ht hu;omega)
theorem cyc_dart (h : Cyclic t a b c) : Dart t a b := ⟨c,h⟩
theorem dart_of_has (ha : Has t a) (hb : Has t b) (ne : a ≠ b) :
    Dart t a b ∨ Dart t b a := by
  obtain ⟨r,s,w⟩ := t
  simp only [Has] at ha hb
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim
          | exact Or.inl ⟨_,.inl rfl⟩
          | exact Or.inl ⟨_,.inr (.inl rfl)⟩
          | exact Or.inl ⟨_,.inr (.inr rfl)⟩
          | exact Or.inr ⟨_,.inl rfl⟩
          | exact Or.inr ⟨_,.inr (.inl rfl)⟩
          | exact Or.inr ⟨_,.inr (.inr rfl)⟩
theorem cy_chord (ht : t ∈ T) (h : Cyclic t a b c) : Chord T a b :=
  ⟨t,ht,(h.has _).mpr (.inl rfl),(h.has _).mpr (.inr (.inl rfl))⟩
theorem Chord.symm (h : Chord T a b) : Chord T b a := by
  obtain ⟨t,ht,l,r⟩ := h
  exact ⟨_,ht,r,l⟩
theorem Polygon.unique (P : Polygon T) (ht : t ∈ T) (hu : u ∈ T)
    (h : Dart t a b) (k : Dart u a b) : t = u := by
  obtain ⟨c,(h : Cyclic t a b c)⟩ := h
  obtain ⟨d,(k : Cyclic u a b d)⟩ := k
  have v := (P.sorted _ ht).ccw h
  have w := (P.sorted _ hu).ccw k
  rcases v.next.split w.next with rfl|l|l
  · exact (P.sorted _ ht).canon (P.sorted _ hu) h k
  · exact (P.planar _ _ (cy_chord ht h.next) _ _ (cy_chord hu k.next.next)
      l v.next.next).elim
  · exact (P.planar _ _ (cy_chord ht h.next.next) _ _ (cy_chord hu k.next).symm
      l v).elim
theorem Polygon.seams (P : Polygon T) : Coherent T := by
  intro t ht u hu ne
  by_cases pair : ∃ a b, a ≠ b ∧ Has t a ∧ Has t b ∧ Has u a ∧ Has u b
  · obtain ⟨a,b,ab,ta,tb,ua,ub⟩ := pair
    have help : ∀ a b, a ≠ b → Dart t a b → Dart u b a →
        ∀ x, Has t x → Has u x → x = a ∨ x = b := by
      rintro a b _ ⟨c,(v : Cyclic t a b c)⟩ ⟨d,(w : Cyclic u b a d)⟩ x hx hy
      rw [v.has] at hx
      rw [w.has] at hy
      have hh := ((P.sorted t ht).ccw v).asym
      have kk := (P.sorted u hu).ccw w
      rcases hx with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
      rcases hy with rfl|rfl|rfl
      · exact .inr rfl
      · exact .inl rfl
      · exact (hh kk).elim
    right
    rcases dart_of_has ta tb ab with l|l <;> rcases dart_of_has ua ub ab with r|r
    · exact (ne (P.unique ht hu l r)).elim
    · exact ⟨_,_,ab,l,r,help _ _ ab l r⟩
    · exact ⟨_,_,ab.symm,l,r,help _ _ ab.symm l r⟩
    · exact (ne (P.unique ht hu l r)).elim
  left
  by_cases any : ∃ i, Has t i ∧ Has u i
  · obtain ⟨i,hi,hu⟩ := any
    exact ⟨i,fun k h l => by_contra fun ne => pair ⟨_,_,ne,h,hi,l,hu⟩⟩
  exact ⟨t.1,fun k h l => (any ⟨_,h,l⟩).elim⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
theorem Cyclic.arrows (h : Cyclic t a b c) :
    Dart t i j ↔ i = a ∧ j = b ∨ i = b ∧ j = c ∨ i = c ∧ j = a := by
  rcases h with rfl|rfl|rfl <;>
    simp only [Dart,Prod.mk.injEq,exists_or,exists_and_left,
      exists_eq_left'] <;>
    simp [eq_comm, and_comm, or_comm, or_left_comm]
def SameSide (a b i j : Fin n) : Prop := i = a ∧ j = b ∨ i = b ∧ j = a
def Rim (a b c d i j : Fin n) : Prop :=
  i = b ∧ j = c ∨ i = c ∧ j = a ∨ i = a ∧ j = d ∨ i = d ∧ j = b
theorem CutPair.border (h : CutPair T S a b c d) :
    Border T i j ↔ SameSide a b i j ∨ Rim a b c d i j ∨ Border S i j := by
  obtain ⟨v,w,_,_,_,rfl,h,k⟩ := h
  simp only [Border,exists_mem_insert,h.arrows,k.arrows,SameSide,Rim]
  simp only [or_assoc,or_left_comm,or_comm]
theorem CutPair.sub (h : CutPair T S a b c d) : S ⊆ T := by
  obtain ⟨v,w,_,_,_,rfl,_⟩ := h
  exact (subset_insert ..).trans (subset_insert ..)
theorem Border.chord (h : Border T i j) : Chord T i j := by
  obtain ⟨t,ht,c,(k : Cyclic t i j c)⟩ := h
  exact cy_chord ht k
theorem Chord.dirs (h : Chord T i j) (ne : i ≠ j) : Border T i j ∨ Border T j i := by
  obtain ⟨t,ht,l,r⟩ := h
  exact (dart_of_has l r ne).imp (fun k => ⟨_,ht,k⟩) (fun k => ⟨_,ht,k⟩)
theorem CutPair.inherit_side (old : CutPair T S a b c d) (new : CutPair U S c d b a)
    (Q : Quad S a b c d) (h : Border U i j) :
    SameSide c d i j ∨ (Border T i j ∧ ¬ SameSide a b i j) := by
  rw [new.border] at h
  rcases h with k|k|k
  · exact .inl k
  · have l : Rim a b c d i j := by unfold Rim at *;tauto
    refine .inr ⟨old.border.mpr (.inr (.inl l)),?_⟩
    rintro (⟨hi,hj⟩|⟨hi,hj⟩) <;> simp [Rim,hi,hj,Q.ac,Q.ad,Q.bc,Q.bd] at l
  · refine .inr ⟨old.border.mpr (.inr (.inr k)),?_⟩
    obtain ⟨t,ht,l,r⟩ := k.chord
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Q.old _ ht l r
    · exact Q.old _ ht r l
theorem CutPair.inherit_chord (old : CutPair T S a b c d) (new : CutPair U S c d b a)
    (Q : Quad S a b c d) (h : Chord U i j) (ne : i ≠ j) :
    SameSide c d i j ∨ (Chord T i j ∧ ¬ SameSide a b i j) := by
  rcases h.dirs ne with l|l
  · exact (old.inherit_side new Q l).imp_right fun e => ⟨e.1.chord,e.2⟩
  rcases old.inherit_side new Q l with k|⟨e,f⟩
  · left;unfold SameSide at k ⊢;tauto
  right
  exact ⟨e.chord.symm,by unfold SameSide at f ⊢;tauto⟩
theorem Ccw.dual (v : Ccw a b c) (w : Ccw b a d) : Ccw c d b ∧ Ccw d c a := by
  have k := w.next.skip v
  exact ⟨k.2.next.next,k.1.next⟩
theorem Polygon.force (P : Polygon T) (v : Ccw c a d) (l : Chord T c a)
    (r : Chord T a d) (k : Chord T x y) (hx : Ccw c x d) (hy : Ccw d y c) :
    x = a := by
  rcases v.split hx with h|h|h
  · exact h
  · exact (P.planar _ _ l _ _ k h (v.skip hy.next.next).1.next).elim
  · exact (P.planar _ _ r _ _ k h (v.skip hy.next.next).2.next).elim
theorem Polygon.clean (P : Polygon T) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) (Q : Quad S a b c d) (k : Chord U x y)
    (hx : Ccw c x d) (hy : Ccw d y c) : False := by
  have ne : x ≠ y := by rintro rfl;exact hx.next.next.asym hy.next.next
  rcases old.inherit_chord new Q k ne with e|⟨h,hh⟩
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hx.ne rfl
    · exact hx.next.ne rfl
  obtain ⟨t,u,_,_,_,e,f,g⟩ := old
  have ht : t ∈ T := by rw [e];simp
  have hu : u ∈ T := by rw [e];simp
  have v := ((P.sorted _ ht).ccw f).dual ((P.sorted _ hu).ccw g)
  have xa := P.force v.2.next (cy_chord ht f.next.next) (cy_chord hu g.next) h hx hy
  have yb := P.force v.1.next (cy_chord hu g.next.next) (cy_chord ht f.next) h.symm hy hx
  exact hh (.inl ⟨xa,yb⟩)
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
theorem Polygon.changed (P : Polygon T) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) (Q : Quad S a b c d)
    (hs : ∀ t ∈ U, SortedFace t) : Polygon U := by
  refine ⟨hs,?_,?_⟩
  · intro i j ij x y xy l r
    have ne : x ≠ y := by rintro rfl;exact l.next.next.asym r.next.next
    rcases old.inherit_chord new Q ij l.next.next.ne.symm with e|⟨k,_⟩
    · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact P.clean old new Q xy l r
      · exact P.clean old new Q xy.symm r l
    rcases old.inherit_chord new Q xy ne with e|⟨m,_⟩
    · have h : Ccw x j y ∧ Ccw y i x := by
        unfold Ccw at l r ⊢;omega
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact P.clean old new Q ij.symm h.1 h.2
      · exact P.clean old new Q ij h.2 h.1
    exact P.planar _ _ k _ _ m l r
  · intro i j ij x cc
    apply new.border.mpr
    rcases old.inherit_chord new Q ij cc.ne with k|⟨h,hh⟩
    · exact .inl k
    rcases (old.border.mp (P.filled _ _ h _ cc)).resolve_left hh with r|r
    · exact .inr (.inl (by unfold Rim at r ⊢;simp only [or_left_comm,or_comm] at *;exact r))
    · exact .inr (.inr r)
theorem Polygon.pair (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (internal : ¬ Exposed T t a b) :
    ∃ S d, Quad S a b c d ∧ CutPair T S a b c d ∧ Ccw c d b ∧ Ccw d c a := by
  unfold Exposed at internal
  push Not at internal
  obtain ⟨u,hu,ua,ub,ne⟩ := internal
  have v := (P.sorted _ ht).ccw cy
  have h := (dart_of_has ua ub v.ne).resolve_left (fun f => ne (P.unique hu ht f (cyc_dart cy)))
  obtain ⟨d,(k : Cyclic u b a d)⟩ := h
  have w := (P.sorted _ hu).ccw k
  let S := (T.erase t).erase u
  have sub : S ⊆ T := (erase_subset ..).trans (erase_subset ..)
  have st : t ∉ S := by simp [S]
  have su : u ∉ S := by simp [S]
  have eq : T = insert t (insert u S) := by
    unfold S
    rw [insert_erase (mem_erase.mpr ⟨ne,hu⟩),insert_erase ht]
  have l := v.dual w
  refine ⟨S,d,⟨v.ne,v.next.next.ne.symm,w.next.ne,v.next.ne,w.next.next.ne.symm,
    l.1.ne,?_,?_⟩,⟨t,u,ne.symm,st,su,eq,cy,k⟩,l⟩
  · intro z hz ha hb
    rcases dart_of_has ha hb v.ne with e|e
    · exact st ((P.unique (sub hz) ht e (cyc_dart cy)) ▸ hz)
    · exact su ((P.unique (sub hz) hu e (cyc_dart k)) ▸ hz)
  · intro z hz hc hd
    exact P.planar _ _ (cy_chord ht cy) _ _ ⟨_,sub hz,hd,hc⟩ w.next v.next
theorem Polygon.exchange (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (internal : ¬ Exposed T t a b) :
    ∃ U S d, Polygon U ∧ Quad S a b c d ∧ CutPair T S a b c d ∧ CutPair U S c d b a := by
  obtain ⟨S,d,Q,old,v,w⟩ := P.pair ht cy internal
  obtain ⟨r,sr,l⟩ := v.canon
  obtain ⟨s,ss,k⟩ := w.canon
  have ne : r ≠ s := by
    rintro rfl
    have hh := (l.has a).mp ((k.has _).mpr (.inr (.inr rfl)))
    exact hh.elim Q.ac (fun j => j.elim Q.ad Q.ab)
  have hr : r ∉ S := fun h =>
    Q.new _ h ((l.has _).mpr (.inl rfl)) ((l.has _).mpr (.inr (.inl rfl)))
  have hs : s ∉ S := fun h =>
    Q.new _ h ((k.has _).mpr (.inr (.inl rfl))) ((k.has _).mpr (.inl rfl))
  let U := insert r (insert s S)
  have new : CutPair U S c d b a := ⟨r,s,ne,hr,hs,rfl,l,k⟩
  refine ⟨U,S,d,P.changed old new Q ?_,Q,old,new⟩
  intro z hz
  simp only [U,mem_insert] at hz
  rcases hz with rfl|rfl|h
  · exact sr
  · exact ss
  · exact P.sorted _ (old.sub h)
def polygonIndices : IndexClass where
  use _ T := Polygon T
  seams _ _ P := P.seams
  exchange _ _ P _ ht _ _ _ cy h := P.exchange ht cy h
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
def StrictRing (q : Fin n → Plane) := ∀ i j k, Ccw i j k → 0 < turn (q i) (q j) (q k)
theorem Polygon.positive (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q) :
    Positive T q := by
  intro t ht
  exact h _ _ _ (.inl (P.sorted _ ht))
theorem SortedFace.outside (h : SortedFace t) (hx : ¬ Has t x) :
    ∃ i j, Dart t i j ∧ Ccw i x j := by
  obtain ⟨r,s,w⟩ := t
  simp only [Has] at hx
  change r < s ∧ s < w at h
  have v : Ccw r x s ∨ Ccw s x w ∨ Ccw w x r := by unfold Ccw;omega
  rcases v with k|k|k
  · exact ⟨_,_,⟨w,.inl rfl⟩,k⟩
  · exact ⟨_,_,⟨r,.inr (.inr rfl)⟩,k⟩
  · exact ⟨_,_,⟨s,.inr (.inl rfl)⟩,k⟩
theorem turn_sum (q : Fin n → Plane) {z : Fin n → ℝ} (h : ∑ i, z i = 1) (a b : Plane) :
    turn a b (dev q z) = ∑ i, z i * turn a b (q i) := by
  have he : dev q z - a = ∑ i, z i • (q i - a) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,h,one_smul,dev]
  simp only [turn,he,map_sum,map_smul,smul_eq_mul]
theorem Polygon.support (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q)
    {z w : Fin n → ℝ} (ht : t ∈ T) (hz : InFace t z) (hu : u ∈ T) (hw : InFace u w)
    (eq : dev q z = dev q w) (x : Fin n) (hx : w x ≠ 0) : Has t x := by
  by_contra outside
  obtain ⟨i,j,k,l⟩ := (P.sorted _ ht).outside outside
  have ij := (show Border T i j from ⟨_,ht,k⟩).chord
  have le := k.side (P.positive h _ ht) hz
  rw [eq,turn_sum q hw.total] at le
  have flip : (∑ y, w y * turn (q i) (q j) (q y)) < 0 := by
    apply sum_neg' _ ⟨x,mem_univ _,?_⟩
    · intro y _
      by_cases hy : w y = 0
      · simp [hy]
      apply mul_nonpos_of_nonneg_of_nonpos (hw.coord _)
      rcases ccw_cases l.next.next.ne.symm y with rfl|rfl|m|m
      · exact (turn_refl _ _).le
      · exact (turn_refl' _ _).le
      · rw [turn_swap];exact neg_nonpos.mpr (h _ _ _ m.next.next).le
      exact (P.planar _ _ ij _ _ ⟨u,hu,hw.support hx,hw.support hy⟩ l m).elim
    · apply mul_neg_of_pos_of_neg (lt_of_le_of_ne (hw.coord _) (Ne.symm hx))
      rw [turn_swap];exact neg_lt_zero.mpr (h _ _ _ l.next.next)
  exact (not_le_of_gt flip) le
theorem Polygon.injective (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q)
    (z w : Point T) (eq : dev q z.val = dev q w.val) : z = w := by
  obtain ⟨t,ht,hz⟩ := z.property
  obtain ⟨u,hu,hw⟩ := w.property
  have ne := (P.sorted _ ht).ccw (a := t.1) (b := t.2.1) (c := t.2.2) (.inl rfl)
  apply Subtype.ext
  exact (P.positive h).regular t ht hz
    (hw.reassign ne.ne ne.next.next.ne.symm ne.next.ne (P.support h ht hz hu hw eq)) eq
theorem InFace.unit_square {z : Fin n → ℝ} (h : InFace t z) (q : Fin n → Plane)
    (r : Fin 2) (u : ∀ i, 0 ≤ q i r ∧ q i r ≤ 1) :
    0 ≤ dev q z r ∧ dev q z r ≤ 1 := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h
  rw [dev_blend]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hl : 0 ≤ 1 - x - y := by linarith
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg hl (u _).1) (mul_nonneg hx (u _).1))
      (mul_nonneg hy (u _).1)
  · linarith only [mul_le_mul_of_nonneg_left (u t.1).2 hl,
      mul_le_mul_of_nonneg_left (u t.2.1).2 hx,mul_le_mul_of_nonneg_left (u t.2.2).2 hy]
def Polygon.drawing (P : Polygon T) {q : Fin n → Plane} (h : StrictRing q)
    (unit : ∀ i r, 0 ≤ q i r ∧ q i r ≤ 1)
    (ha : q a 0 = 0) (hb : q b 1 = 0) (hc : q c 0 = 1) (hd : q d 1 = 1) :
    Drawing T a b c d where
  u z := dev q z 0
  v z := dev q z 1
  hu := (show Continuous (fun x : Plane => x 0) by fun_prop).comp (dev_continuous q)
  hv := (show Continuous (fun x : Plane => x 1) by fun_prop).comp (dev_continuous q)
  u0 := by rw [dev_atom,ha]
  u1 := by rw [dev_atom,hc]
  v0 := by rw [dev_atom,hb]
  v1 := by rw [dev_atom,hd]
  bounds := by
    intro x
    obtain ⟨t,_,h⟩ := x.property
    exact ⟨h.unit_square q _ (fun i => unit i _),h.unit_square q _ (fun i => unit i _)⟩
  inj := by
    intro z w e f
    apply P.injective h
    ext r
    fin_cases r
    · exact e
    · exact f
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
def pole : Plane := !₂[0,1/2]
def circleAt (s : ℝ) : Plane := !₂[1 / (1 + s^2),1/2 + s / (1 + s^2)]
theorem pole_turn {s t : ℝ} (st : s < t) :
    0 < turn pole (circleAt s) (circleAt t) := by
  have he : turn pole (circleAt s) (circleAt t) = (t-s)/((1+s^2)*(1+t^2)) := by
    norm_num [turn,cross,pole,circleAt]
    field_simp
  rw [he]
  exact div_pos (sub_pos.mpr st) (by positivity)
theorem circle_turn {s t u : ℝ} (st : s < t) (tu : t < u) :
    0 < turn (circleAt s) (circleAt t) (circleAt u) := by
  have he : turn (circleAt s) (circleAt t) (circleAt u) =
      (t-s)*(u-t)*(u-s)/((1+s^2)*(1+t^2)*(1+u^2)) := by
    norm_num [turn,cross,circleAt]
    field_simp
    ring
  rw [he]
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr st) (sub_pos.mpr tu))
    (sub_pos.mpr (st.trans tu))) (by positivity)
theorem circle_unit (s : ℝ) (r : Fin 2) : 0 ≤ circleAt s r ∧ circleAt s r ≤ 1 := by
  have dp : 0 < 1 + s^2 := by positivity
  fin_cases r
  · change 0 ≤ 1/(1+s^2) ∧ 1/(1+s^2) ≤ 1
    constructor
    · positivity
    · exact (div_le_iff₀ dp).mpr (by nlinarith [sq_nonneg s])
  · change 0 ≤ 1/2 + s/(1+s^2) ∧ 1/2 + s/(1+s^2) ≤ 1
    have hl : -(1/2) ≤ s/(1+s^2) := (le_div_iff₀ dp).mpr (by nlinarith [sq_nonneg (s+1)])
    have hr : s/(1+s^2) ≤ 1/2 := (div_le_iff₀ dp).mpr (by nlinarith [sq_nonneg (s-1)])
    constructor <;> linarith
def shiftIndex (a x : Fin n) : ℕ := if a < x then x.val else n + x.val
theorem shift_lt (h : Ccw a x y) : shiftIndex a x < shiftIndex a y := by
  unfold Ccw at h
  unfold shiftIndex
  split_ifs <;> omega
theorem shift_triple (h : Ccw x y i) (ax : a ≠ x) (ay : a ≠ y) (ai : a ≠ i) :
    Ccw a x y ∧ Ccw a y i ∨ Ccw a y i ∧ Ccw a i x ∨ Ccw a i x ∧ Ccw a x y := by
  rcases ccw_cases h.ne a with e|e|k|k
  · exact (ax e).elim
  · exact (ay e).elim
  · exact .inr (.inl ⟨(k.skip h).2,(k.skip h).1.next⟩)
  rcases h.next.split k with e|l|l
  · exact (ai e).elim
  · exact .inr (.inr ⟨(l.skip h.next).2,(l.skip h.next).1.next⟩)
  · exact .inl ⟨(l.skip h.next.next).2,(l.skip h.next.next).1.next⟩
theorem adjust_three {b c d : ℝ} (bc : b < c) (cd : c < d) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ f b = -1 ∧ f c = 0 ∧ f d = 1 := by
  have u := sub_pos.mpr bc
  have v := sub_pos.mpr cd
  refine ⟨fun x => if x < c then (x-c)/(c-b) else (x-c)/(d-c),?_,?_,?_,?_⟩
  · intro x y xy
    dsimp only
    split_ifs with h k k
    · exact (div_lt_div_iff_of_pos_right u).mpr (by linarith)
    · exact (div_neg_of_neg_of_pos (sub_neg.mpr h) u).trans_le
        (div_nonneg (sub_nonneg.mpr (le_of_not_gt k)) v.le)
    · exact (h (xy.trans k)).elim
    · exact (div_lt_div_iff_of_pos_right v).mpr (by linarith)
  · dsimp only;rw [ite_eq_left bc,div_eq_iff u.ne'];ring
  · simp
  · simp [ite_eq_right (not_lt.mpr cd.le),v.ne']
def around (a : Fin n) (f : ℝ → ℝ) (x : Fin n) : Plane :=
  if a = x then pole else circleAt (f (shiftIndex a x))
theorem around_strict (a : Fin n) (f : ℝ → ℝ) (hf : StrictMono f) : StrictRing (around a f) := by
  have mono {i j : Fin n} (h : Ccw a i j) :
      f (shiftIndex a i) < f (shiftIndex a j) := hf (by exact_mod_cast shift_lt h)
  intro x y i h
  by_cases ax : a = x
  · subst x
    simp only [around,ite_eq_right h.ne,ite_eq_right h.absent.1.symm]
    exact pole_turn (mono h)
  by_cases ay : a = y
  · subst y
    rw [turn_rotate]
    simp only [around,ite_eq_right ax,ite_eq_right h.next.ne]
    exact pole_turn (mono h.next)
  by_cases ai : a = i
  · subst i
    rw [← turn_rotate]
    simp only [around,ite_eq_right ax,ite_eq_right ay]
    exact pole_turn (mono h.next.next)
  simp only [around,ite_eq_right ax,ite_eq_right ay,ite_eq_right ai]
  rcases shift_triple h ax ay ai with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact circle_turn (mono l) (mono r)
  · rw [turn_rotate];exact circle_turn (mono l) (mono r)
  · rw [← turn_rotate];exact circle_turn (mono l) (mono r)
theorem Polygon.draw (P : Polygon T) (ab : a < b) (bc : b < c) (cd : c < d) :
    Nonempty (Drawing T a b c d) := by
  have u : (shiftIndex a b : ℝ) < shiftIndex a c := by exact_mod_cast shift_lt (.inl ⟨ab,bc⟩)
  have v : (shiftIndex a c : ℝ) < shiftIndex a d := by
    exact_mod_cast shift_lt (.inl ⟨ab.trans bc,cd⟩)
  obtain ⟨f,hf,fb,fc,fd⟩ := adjust_three u v
  refine ⟨P.drawing (around_strict a f hf) ?_ ?_ ?_ ?_ ?_⟩
  · intro i r
    unfold around
    split
    · fin_cases r <;> norm_num [pole]
    · exact circle_unit _ _
  · simp [around,pole]
  · norm_num [around,circleAt,ab.ne,fb]
  · norm_num [around,circleAt,(ab.trans bc).ne,fc]
  · norm_num [around,circleAt,((ab.trans bc).trans cd).ne,fd]
def Polygon.outline (P : Polygon T) (z : Fin n) : Outline T where
  f i := if h : i < n then ⟨i,h⟩ else z
  covers x := ⟨x.val,by simp,by simp [x.isLt]⟩
  separate := by
    intro i j ij jn
    rw [Fintype.card_fin] at jn
    rw [dite_eq_left (ij.trans jn),dite_eq_left jn]
    exact fun e => ij.ne (congrArg Fin.val e)
  draw := by
    intro i j k l ij jk kl ln
    rw [Fintype.card_fin] at ln
    have kn := kl.trans ln
    have jn := jk.trans kn
    rw [dite_eq_left (ij.trans jn),dite_eq_left jn,dite_eq_left kn,dite_eq_left ln]
    exact P.draw ij jk kl
def polygons : Layouts := polygonIndices.layouts
theorem polygons_iff (z : Fin n) : polygons.use n T ↔ Polygon T :=
  ⟨fun h => h.1,fun h => ⟨h,⟨h.outline z⟩⟩⟩
theorem polygons_exchange : polygons.Exchanges := polygonIndices.exchanges
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
def Arc (a b x : Fin n) : Prop := x = a ∨ x = b ∨ Ccw a x b
theorem Arc.start (a b : Fin n) : Arc a b a := .inl rfl
theorem Arc.stop (a b : Fin n) : Arc a b b := .inr (.inl rfl)
theorem Arc.nrev (h : Arc a b x) : ¬ Ccw b x a := by
  rcases h with rfl|rfl|e
  · exact fun k => k.next.ne rfl
  · exact fun k => k.ne rfl
  · exact fun k => e.asym k.next
theorem arc_other (ab : a ≠ b) (h : ¬ Arc a b x) : Ccw b x a := by
  rcases ccw_cases ab x with e|e|e|e
  · exact (h (.inl e)).elim
  · exact (h (.inr (.inl e))).elim
  · exact (h (.inr (.inr e))).elim
  · exact e
theorem Ccw.no_arc (h : Ccw a b c) : ¬ Arc c a b := fun k => k.nrev h
theorem Ccw.port (h : Ccw b x a) (k : Ccw b y a) (s : Arc a b i) (t : Arc a b j)
    (l : Ccw i x y) : Ccw j x y := by
  have help (u : Fin n) (hu : Arc a b u) : Ccw u x y ↔ Ccw b x y := by
    rcases hu with rfl|rfl|e
    · unfold Ccw at h k ⊢
      omega
    · rfl
    have ux := (h.skip e.next.next).1
    have uy := (k.skip e.next.next).1
    have u1 : Ccw b x u := ux
    have u2 : Ccw b y u := uy
    unfold Ccw at u1 u2 ⊢
    omega
  exact (help _ t).mpr ((help _ s).mp l)
def retractIndex (a b z x : Fin n) : Fin n := if Arc a b x then z else x
theorem retract_out {z : Fin n} (ab : a ≠ b) (h : retractIndex a b z i ≠ z) :
    Ccw b i a ∧ retractIndex a b z i = i := by
  have e : ¬ Arc a b i := fun e => h (ite_eq_left e)
  exact ⟨arc_other ab e,ite_eq_right e⟩
theorem retract_ccw {z : Fin n} (ab : a ≠ b) (hz : Arc a b z)
    (h : Ccw (retractIndex a b z i) (retractIndex a b z j) (retractIndex a b z x)) :
    Ccw i j x := by
  have step : ∀ i j x, Ccw (retractIndex a b z i) (retractIndex a b z j)
      (retractIndex a b z x) → Arc a b i → Ccw i j x := by
    intro i j x k hi
    rw [show retractIndex a b z i = z from ite_eq_left hi] at k
    obtain ⟨l,r⟩ := retract_out ab k.ne.symm
    obtain ⟨s,t⟩ := retract_out ab k.next.next.ne
    rw [r,t] at k
    exact l.port s hz hi k
  by_cases u : Arc a b i
  · exact step _ _ _ h u
  by_cases v : Arc a b j
  · exact (step _ _ _ h.next v).next.next
  by_cases w : Arc a b x
  · exact (step _ _ _ h.next.next w).next
  simpa only [retractIndex,ite_eq_right u,ite_eq_right v,ite_eq_right w] using h
structure Compression (n : ℕ) where
  k : ℕ
  smaller : k < n
  code : Fin n → Fin k
  rep : Fin k → Fin n
  section_eq : ∀ i, code (rep i) = i
  reflect : ∀ i j x, Ccw (code i) (code j) (code x) → Ccw i j x
theorem compress_run {z : Fin n} (ab : a ≠ b) (hz : Arc a b z) :
    ∃ F : Compression n, ∀ i, F.rep (F.code i) = retractIndex a b z i := by
  let r := retractIndex a b z
  have idem : ∀ i, r (r i) = r i := by
    intro i
    by_cases h : Arc a b i <;> simp [r,retractIndex,hz,h]
  let S := univ.image r
  let e := S.orderIsoOfFin rfl
  have mem (i : Fin n) : r i ∈ S := mem_image_of_mem r (mem_univ _)
  have fix (x : S) : r x.val = x.val := by
    obtain ⟨y,_,he⟩ := mem_image.mp x.property
    rw [← he,idem]
  let f := fun i => e.symm ⟨r i,mem i⟩
  let s := fun i => (e i).val
  have eq (i : Fin n) : s (f i) = r i := by simp [s,f]
  have se (i : Fin S.card) : f (s i) = i := by
    apply e.injective
    exact Subtype.ext ((eq _).trans (fix (e i)))
  have nd : S.card < n := by
    conv_rhs => rw [← Fintype.card_fin n,← card_univ]
    apply card_lt_card
    refine (ssubset_iff_of_subset (subset_univ _)).mpr ?_
    by_cases za : z = a
    · refine ⟨b,mem_univ _,fun h => ?_⟩
      have hh := fix ⟨b,h⟩
      change r b = b at hh
      exact ab (za.symm.trans ((show z = r b from (ite_eq_left (Arc.stop a b)).symm).trans hh))
    · refine ⟨a,mem_univ _,fun h => ?_⟩
      exact za ((show z = r a from (ite_eq_left (Arc.start a b)).symm).trans (fix ⟨a,h⟩))
  refine ⟨⟨_,nd,f,s,se,?_⟩,eq⟩
  intro i j x h
  have mon : StrictMono s := fun _ _ h => e.strictMono h
  apply retract_ccw ab hz
  change Ccw (r i) (r j) (r x)
  rw [← eq,← eq,← eq]
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact .inl ⟨mon u,mon v⟩
  · exact .inr (.inl ⟨mon u,mon v⟩)
  · exact .inr (.inr ⟨mon u,mon v⟩)
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
def gapSize (i j : Fin n) : ℕ := (univ.filter (fun x => Ccw i j x)).card
theorem Ccw.gaps (h : Ccw a b c) :
    gapSize a c < gapSize a b ∧ gapSize c b < gapSize a b := by
  constructor
  · apply card_lt_card
    have sub : univ.filter (fun x => Ccw a c x) ⊆ univ.filter (fun x => Ccw a b x) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,(h.skip (mem_filter.mp hx).2).1⟩
    exact (ssubset_iff_of_subset sub).mpr
      ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩,fun k => (mem_filter.mp k).2.next.ne rfl⟩
  · apply card_lt_card
    have sub : univ.filter (fun x => Ccw c b x) ⊆ univ.filter (fun x => Ccw a b x) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _,
        (((mem_filter.mp hx).2.next).skip h.next).1.next.next⟩
    exact (ssubset_iff_of_subset sub).mpr
      ⟨c,mem_filter.mpr ⟨mem_univ _,h⟩,fun k => (mem_filter.mp k).2.next.next.ne rfl⟩
theorem Compression.forward (F : Compression n) (h : Ccw a b c)
    (u : F.code a ≠ F.code b) (v : F.code b ≠ F.code c) (w : F.code c ≠ F.code a) :
    Ccw (F.code a) (F.code b) (F.code c) := by
  rcases ccw_cases u (F.code c) with e|e|k|k
  · exact (w e).elim
  · exact (v e.symm).elim
  · exact (h.asym (F.reflect _ _ _ k.next.next)).elim
  · exact k.next.next
theorem Compression.tight (F : Compression n) (P : Polygon T)
    {r s z : Fin F.k} (h : Chord T a b) (l : F.code a = r) (m : F.code b = s)
    (o : Ccw r s z) :
    ∃ t ∈ T, ∃ i j k, Cyclic t i j k ∧ F.code i = r ∧ F.code j = s ∧
        Ccw r s (F.code k) := by
  let A := univ.filter fun ij : Fin n × Fin n =>
    Chord T ij.1 ij.2 ∧ F.code ij.1 = r ∧ F.code ij.2 = s
  have hn : A.Nonempty := ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h,l,m⟩⟩
  obtain ⟨⟨i,j⟩,he,hm⟩ := exists_min_image A (fun ij => gapSize ij.1 ij.2) hn
  have ij : Chord T i j ∧ F.code i = r ∧ F.code j = s := (mem_filter.mp he).2
  obtain ⟨kij,rfl,rfl⟩ := ij
  have cc := F.reflect i j (F.rep z) (by rwa [F.section_eq])
  obtain ⟨t,ht,k,(cy : Cyclic t i j k)⟩ := P.filled _ _ kij _ cc
  have v := (P.sorted _ ht).ccw cy
  refine ⟨t,ht,i,j,k,cy,rfl,rfl,F.forward v o.ne ?_ ?_⟩
  · intro eq
    exact (not_le_of_gt v.gaps.1) (hm (i,k) (mem_filter.mpr
      ⟨mem_univ _,(cy_chord ht cy.next.next).symm,rfl,eq.symm⟩))
  · intro eq
    exact (not_le_of_gt v.gaps.2) (hm (k,j) (mem_filter.mpr
      ⟨mem_univ _,(cy_chord ht cy.next).symm,eq,rfl⟩))
def HasPreimage (F : Compression n) (K : Fin n → Prop) (t : Face (Fin n)) (i : Fin F.k) :=
  ∃ x, Has t x ∧ K x ∧ F.code x = i
def Projects (F : Compression n) (T : Finset (Face (Fin n))) (K : Fin n → Prop) :=
  ∀ t ∈ T, ∃ u ∈ T, ∀ i, Has t i → HasPreimage F K u (F.code i)
def quotientFaces (F : Compression n) (T : Finset (Face (Fin n))) (K : Fin n → Prop) :=
  univ.filter fun v : Face (Fin F.k) => (SortedFace v ∨ F.k ≤ 2) ∧
    ∃ t ∈ T, ∀ i, Has v i → HasPreimage F K t i
theorem quotient_chord {r s : Fin F.k} (h : Chord (quotientFaces F T K) r s) :
    ∃ i j, Chord T i j ∧ F.code i = r ∧ F.code j = s := by
  obtain ⟨v,hv,hr,hs⟩ := h
  obtain ⟨t,ht,k⟩ := (mem_filter.mp hv).2.2
  obtain ⟨i,hi,_,ei⟩ := k _ hr
  obtain ⟨j,hj,_,ej⟩ := k _ hs
  exact ⟨i,j,⟨t,ht,hi,hj⟩,ei,ej⟩
theorem Projects.canon (h : Projects F T K) (ht : t ∈ T) (cy : Cyclic t a b c)
    {v : Face (Fin F.k)} (hv : SortedFace v ∨ F.k ≤ 2)
    (w : Cyclic v (F.code a) (F.code b) (F.code c)) : v ∈ quotientFaces F T K := by
  obtain ⟨u,hu,pre⟩ := h _ ht
  refine mem_filter.mpr ⟨mem_univ _,hv,u,hu,?_⟩
  intro i hi
  rcases (w.has i).mp hi with rfl|rfl|rfl
  · exact pre _ ((cy.has _).mpr (.inl rfl))
  · exact pre _ ((cy.has _).mpr (.inr (.inl rfl)))
  · exact pre _ ((cy.has _).mpr (.inr (.inr rfl)))
theorem Projects.border (h : Projects F T K) (P : Polygon T)
    {r s z : Fin F.k} (k : Chord T a b) (l : F.code a = r) (m : F.code b = s)
    (o : Ccw r s z) : Border (quotientFaces F T K) r s := by
  obtain ⟨t,ht,i,j,x,cy,ei,ej,d⟩ := F.tight P k l m o
  clear l m
  subst r s
  obtain ⟨v,hv,w⟩ := d.canon
  exact ⟨v,h.canon ht cy (.inl hv) w,cyc_dart w⟩
theorem Projects.polygon (h : Projects F T K) (P : Polygon T) (size : 2 < F.k) :
    Polygon (quotientFaces F T K) := by
  refine ⟨fun _ ht => (mem_filter.mp ht).2.1.resolve_right (not_le_of_gt size),?_,?_⟩
  · intro i j ij x y xy l r
    obtain ⟨a,b,ab,rfl,rfl⟩ := quotient_chord ij
    obtain ⟨c,d,cd,rfl,rfl⟩ := quotient_chord xy
    exact P.planar _ _ ab _ _ cd (F.reflect _ _ _ l) (F.reflect _ _ _ r)
  · intro i j ij x l
    obtain ⟨a,b,k,rfl,rfl⟩ := quotient_chord ij
    exact h.border P k rfl rfl l
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {m : ℕ} {u : Face (Fin n)} {w : Fin n → ℝ}
theorem Has.inFace (ha : Has t i) : InFace t (atom i) := by
  rcases ha with rfl|rfl|rfl
  · exact .first _
  · exact .second _
  · exact .third _
theorem Has.seam_in (ha : Has t i) (hb : Has t j) {s : ℝ} (l : 0 ≤ s) (r : s ≤ 1) :
    InFace t (seam i j s) := by
  by_cases ne : i = j
  · subst j
    rw [show seam i i s = atom i by funext x;simp [seam,blend];ring]
    exact ha.inFace
  rcases dart_of_has ha hb ne with h|h
  · exact h.contains l r
  · rw [seam_rev];exact h.contains (by linarith) (by linarith)
theorem InFace.move (h : InFace t w) (k : ∀ i, w i ≠ 0 → Has u i) :
    InFace u w := by
  obtain ⟨a,b,c⟩ := u
  have two : ∀ i j, Has (a,b,c) i → Has (a,b,c) j →
      (∀ x, w x ≠ 0 → x = i ∨ x = j) → InFace (a,b,c) w := by
    intro i j hi hj l
    by_cases ne : i = j
    · subst j
      rw [h.single fun x hx => (l _ hx).elim id id]
      exact hi.inFace
    obtain ⟨s,hs,hs',e⟩ := h.pair ne l
    rw [e];exact hi.seam_in hj hs hs'
  by_cases ab : a = b
  · subst b
    exact two _ _ (.inl rfl) (.inr (.inr rfl)) (by simpa [Has] using k)
  by_cases ac : a = c
  · subst c
    exact two _ _ (.inl rfl) (.inr (.inl rfl)) (by
      intro i hi;have := k i hi;unfold Has at this;dsimp at this;tauto)
  by_cases bc : b = c
  · subst c
    exact two _ _ (.inl rfl) (.inr (.inl rfl)) (by simpa [Has] using k)
  exact h.reassign ab ac bc k
theorem InFace.exists_weight (h : InFace t w) : ∃ i, w i ≠ 0 := by
  by_contra! e
  have := h.total
  simp [e] at this
def spread (f : Fin n → Fin m) (w : Fin n → ℝ) (i : Fin m) :=
  ∑ j, w j * atom (f j) i
def faceMap (f : Fin n → Fin m) (t : Face (Fin n)) := (f t.1,f t.2.1,f t.2.2)
theorem spread_atom (f : Fin n → Fin m) (i : Fin n) : spread f (atom i) = atom (f i) := by
  funext k
  unfold spread
  rw [sum_eq_single_of_mem i (mem_univ i) (fun x _ hx => by simp [atom,hx])]
  simp [atom]
theorem spread_blend (f : Fin n → Fin m) (t : Face (Fin n)) (x y : ℝ) :
    spread f (blend t x y) = blend (faceMap f t) x y := by
  funext i
  simp only [spread,blend,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  change (1-x-y) * spread f (atom t.1) i + x * spread f (atom t.2.1) i +
    y * spread f (atom t.2.2) i = _
  rw [spread_atom,spread_atom,spread_atom]
  rfl
theorem InFace.spread_mem (h : InFace t w) (f : Fin n → Fin m) :
    InFace (faceMap f t) (spread f w) := by
  obtain ⟨x,y,hx,hy,hxy,rfl⟩ := h
  exact ⟨x,y,hx,hy,hxy,spread_blend ..⟩
theorem spread_dev (f : Fin n → Fin m) (q : Fin m → Plane) (w : Fin n → ℝ) :
    dev q (spread f w) = dev (q ∘ f) w := by
  simp only [dev,spread,sum_smul,mul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← smul_sum]
  exact congrArg (fun z => w i • z) (dev_atom q (f i))
theorem dev_agree {q : Fin n → Plane} (h : ∀ i, w i ≠ 0 → p i = q i) : dev p w = dev q w := by
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · rw [h i hi]
theorem spread_agree {f g : Fin n → Fin m} (h : ∀ i, w i ≠ 0 → f i = g i) :
    spread f w = spread g w := by
  funext x
  apply sum_congr rfl
  intro i _
  by_cases hi : w i = 0
  · simp [hi]
  · rw [h i hi]
theorem spread_comp {l : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin l) (w : Fin n → ℝ) :
    spread g (spread f w) = spread (g ∘ f) w := by
  funext i
  simp only [spread,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  exact congrArg (fun r => w j * r i) (spread_atom g (f j))
theorem spread_id (w : Fin n → ℝ) : spread id w = w := by
  funext i;simp [spread,atom]
theorem spread_single (h : InFace t w) (f : Fin n → Fin m) (r : Fin m)
    (k : ∀ i, w i ≠ 0 → f i = r) : spread f w = atom r := by
  rw [spread_agree (g := fun _ => r) k]
  funext i
  simp only [spread,← sum_mul,h.total,one_mul]
theorem spread_witness {f : Fin n → Fin m} {i : Fin m} (h : spread f w i ≠ 0) :
    ∃ j, w j ≠ 0 ∧ f j = i := by
  by_contra! k
  apply h
  apply sum_eq_zero
  intro j _
  by_cases e : w j = 0
  · simp [e]
  · simp [atom,(k j e).symm]
theorem Has.of_map {f : Fin n → Fin m} {r : Fin m} (h : Has (faceMap f t) r) :
    ∃ i, Has t i ∧ f i = r := by
  rcases h with rfl|rfl|rfl
  · exact ⟨_,.inl rfl,rfl⟩
  · exact ⟨_,.inr (.inl rfl),rfl⟩
  · exact ⟨_,.inr (.inr rfl),rfl⟩
theorem Has.map (h : Has t i) (f : Fin n → Fin m) : Has (faceMap f t) (f i) := by
  rcases h with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
theorem Complex.exits (C : Complex T) (F : Compression n) (r : Fin F.k) (size : 2 < F.k) :
    ∃ a b, Chord T a b ∧ F.code a = r ∧ F.code b ≠ r := by
  by_contra! h
  have move {x y : Point T} {l : ℝ} (N : Walk 0 T x y l)
      (hx : ∃ i, x.val i ≠ 0 ∧ F.code i = r) : ∃ j, y.val j ≠ 0 ∧ F.code j = r := by
    induction N with
    | stay => exact hx
    | step t ht k m _ ih =>
      obtain ⟨i,hi,eq⟩ := hx
      obtain ⟨j,hj⟩ := m.exists_weight
      exact ih ⟨j,hj,h i j ⟨_,ht,k.support hi,m.support hj⟩ eq⟩
  have sz : 1 < (univ : Finset (Fin F.k)).card := by simp;omega
  obtain ⟨s,_,ne⟩ := exists_mem_ne sz r
  obtain ⟨_,N⟩ := C.connected (vertex C (F.rep r)) (vertex C (F.rep s))
  obtain ⟨j,hj,hk⟩ := move N ⟨_,by simp [vertex,atom],F.section_eq _⟩
  have eq : j = F.rep s := by simpa [vertex,atom] using hj
  exact ne ((F.section_eq s).symm.trans (eq ▸ hk))
theorem Projects.edge (h : Projects F T K) (P : Polygon T) (size : 2 < F.k)
    (k : Chord T a b) (ne : F.code a ≠ F.code b) :
    Chord (quotientFaces F T K) (F.code a) (F.code b) := by
  have ex : ∃ i : Fin F.k, i ≠ F.code a ∧ i ≠ F.code b := by
    by_contra! no
    have le : (univ : Finset (Fin F.k)) ⊆ {F.code a,F.code b} := by
      intro i _
      by_cases e : i = F.code a
      · simp [e]
      · simp [no i e]
    have := card_le_card le
    rw [card_univ,Fintype.card_fin,card_pair ne] at this
    exact (not_le_of_gt size) this
  obtain ⟨x,u,v⟩ := ex
  rcases ccw_cases ne x with e|e|o|o
  · exact (u e).elim
  · exact (v e).elim
  · exact (h.border P k.symm rfl rfl o.next.next).chord.symm
  · exact (h.border P k rfl rfl o.next.next).chord
theorem Projects.cover (h : Projects F T K) (P : Polygon T) (C : Complex T) (ht : t ∈ T) :
    ∃ u ∈ quotientFaces F T K, ∀ i, Has t i → Has u (F.code i) := by
  rcases le_or_gt F.k 2 with sm|size
  · exact ⟨faceMap F.code t,h.canon ht (a := t.1) (b := t.2.1) (c := t.2.2)
      (.inl rfl) (.inr sm) (.inl rfl),fun i hi => hi.map F.code⟩
  by_cases pair : ∃ a b, Has t a ∧ Has t b ∧ F.code a ≠ F.code b
  · obtain ⟨a,b,ha,hb,ab⟩ := pair
    have help : ∀ a b c, Cyclic t a b c → F.code a ≠ F.code b →
        ∃ u ∈ quotientFaces F T K, ∀ i, Has t i → Has u (F.code i) := by
      intro i j k cy ne
      by_cases both : F.code k = F.code i ∨ F.code k = F.code j
      · obtain ⟨u,hu,hi,hj⟩ := h.edge P size (cy_chord ht cy) ne
        refine ⟨_,hu,?_⟩
        intro x hx
        rcases (cy.has x).mp hx with rfl|rfl|rfl
        · exact hi
        · exact hj
        · rcases both with e|e
          · rw [e];exact hi
          · rw [e];exact hj
      push Not at both
      obtain ⟨u,hu,w⟩ := (F.forward ((P.sorted _ ht).ccw cy) ne both.2.symm both.1).canon
      refine ⟨u,h.canon ht cy (.inl hu) w,?_⟩
      intro x hx
      rw [w.has]
      rcases (cy.has x).mp hx with rfl|rfl|rfl <;> simp
    rcases dart_of_has ha hb (ne_of_apply_ne F.code ab) with ⟨c,k⟩|⟨c,k⟩
    · exact help _ _ _ k ab
    · exact help _ _ _ k ab.symm
  push Not at pair
  obtain ⟨i,j,ij,l,r⟩ := C.exits F (F.code t.1) size
  obtain ⟨u,hu,hi,_⟩ := h.edge P size ij (fun e => r (e.symm.trans l))
  refine ⟨_,hu,fun x hx => ?_⟩
  rw [pair x t.1 hx (.inl rfl),← l]
  exact hi
theorem Projects.member (h : Projects F T K) (P : Polygon T) (C : Complex T) (x : Point T) :
    Carried (quotientFaces F T K) (spread F.code x.val) := by
  obtain ⟨t,ht,hx⟩ := x.property
  obtain ⟨u,hu,hk⟩ := h.cover P C ht
  refine ⟨_,hu,(hx.spread_mem _).move ?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := spread_witness hi
  exact hk _ (hx.support hj)
def Projects.mapPoint (h : Projects F T K) (P : Polygon T) (C : Complex T) (x : Point T) :
    Point (quotientFaces F T K) := ⟨_,h.member P C x⟩
theorem Projects.connected (h : Projects F T K) (P : Polygon T) (C : Complex T) :
    Complex (quotientFaces F T K) := by
  let f := h.mapPoint P C
  have onv (i : Fin F.k) : (f (vertex C (F.rep i))).val = atom i :=
    (spread_atom F.code (F.rep i)).trans (by rw [F.section_eq])
  have step {x y : Point T} {l : ℝ} (N : Walk 0 T x y l) :
      ∃ r, Walk 0 (quotientFaces F T K) (f x) (f y) r := by
    induction N with
    | stay => exact ⟨_,.stay _⟩
    | @step x y z r t ht hx hy _ ih =>
      obtain ⟨u,hu,hk⟩ := h.cover P C ht
      have transfer (v : Point T) (hv : InFace t v.val) : InFace u (f v).val := by
        apply (hv.spread_mem F.code).move
        intro i hi
        obtain ⟨j,hj,rfl⟩ := spread_witness hi
        exact hk _ (hv.support hj)
      obtain ⟨_,tail⟩ := ih
      exact ⟨_,.step _ hu (transfer _ hx) (transfer _ hy) tail⟩
  have link (x : Point (quotientFaces F T K)) :
      ∃ y : Point T, ∃ l, Walk 0 (quotientFaces F T K) x (f y) l := by
    obtain ⟨t,ht,hx⟩ := x.property
    refine ⟨vertex C (F.rep t.1),_,direct _ _ ht hx ?_⟩
    rw [onv]
    exact .first _
  refine ⟨fun i => (onv i) ▸ (f (vertex C (F.rep i))).property,?_⟩
  intro x y
  obtain ⟨u,_,l⟩ := link x
  obtain ⟨v,_,r⟩ := link y
  obtain ⟨_,N⟩ := C.connected u v
  obtain ⟨_,mid⟩ := step N
  exact ⟨_,(l.join mid).join r.reverse⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {C : Complex T}
def Kept (K : Fin n → Prop) (x : Point T) := ∀ i, x.val i ≠ 0 → K i
structure Retention (F : Compression n) (K : Fin n → Prop) (C : Complex T)
    (p : Fin n → Plane) : Prop where
  proj : Projects F T K
  reps : ∀ i, K (F.rep i)
  pos : ∀ i, K i → p (F.rep (F.code i)) = p i
  unique : ∀ x y : Point T, Kept K x → Kept K y →
    spread F.code x.val = spread F.code y.val → intrinsic p x y = 0
def Compression.placed (F : Compression n) (p : Fin n → Plane) : Fin F.k → Plane :=
  p ∘ F.rep
theorem Retention.dev (h : Retention F K C p) {x : Point T} (k : Kept K x) :
    Surface.dev (F.placed p) (spread F.code x.val) = Surface.dev p x.val := by
  rw [spread_dev]
  exact dev_agree fun i hi => h.pos _ (k _ hi)
theorem lift_indices {u : Face (Fin F.k)} (hu : u ∈ quotientFaces F T K) :
    ∃ t ∈ T, ∃ f : Fin F.k → Fin n, ∀ i, Has u i → Has t (f i) ∧ K (f i) ∧ F.code (f i) = i := by
  obtain ⟨t,ht,g⟩ := (mem_filter.mp hu).2.2
  have step (i : Fin F.k) : ∃ j, Has u i → Has t j ∧ K j ∧ F.code j = i := by
    by_cases h : Has u i
    · obtain ⟨j,l⟩ := g _ h
      exact ⟨_,fun _ => l⟩
    · exact ⟨F.rep i,fun k => (h k).elim⟩
  choose f hf using step
  exact ⟨_,ht,f,hf⟩
theorem lift_bary {u : Face (Fin F.k)} (hu : u ∈ quotientFaces F T K) :
    ∃ t ∈ T, ∀ x : Point (quotientFaces F T K), InFace u x.val →
    ∃ y : Point T, InFace t y.val ∧ Kept K y ∧ spread F.code y.val = x.val := by
  obtain ⟨t,ht,f,hf⟩ := lift_indices hu
  refine ⟨t,ht,?_⟩
  intro x hx
  have mem : InFace t (spread f x.val) := by
    apply (hx.spread_mem f).move
    intro i hi
    obtain ⟨j,hj,rfl⟩ := spread_witness hi
    exact (hf j (hx.support hj)).1
  refine ⟨⟨_,t,ht,mem⟩,mem,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := spread_witness (show spread f x.val i ≠ 0 from hi)
    exact (hf j (hx.support hj)).2.1
  · change spread F.code (spread f x.val) = x.val
    rw [spread_comp,spread_agree (f := F.code ∘ f) (w := x.val) (g := id) (fun i hi => (hf _ (hx.support hi)).2.2),spread_id]
theorem Retention.reverse (h : Retention F K C p)
    (D : Complex (quotientFaces F T K)) (i j : Fin F.k) :
    intrinsic p (vertex C (F.rep i)) (vertex C (F.rep j)) ≤
      intrinsic (F.placed p) (vertex D i) (vertex D j) := by
  have aux {x y : Point (quotientFaces F T K)} {l : ℝ} (N : Walk (F.placed p) (quotientFaces F T K) x y l)
      (a b : Point T) (ka : Kept K a) (kb : Kept K b)
      (ha : spread F.code a.val = x.val) (hb : spread F.code b.val = y.val) :
      intrinsic p a b ≤ l := by
    induction N generalizing a with
    | stay => exact (h.unique _ _ ka kb (ha.trans hb.symm)).le
    | @step x y z r u hu hx hy _ ih =>
      obtain ⟨t,ht,back⟩ := lift_bary hu
      obtain ⟨v,hv,kv,ev⟩ := back _ hx
      obtain ⟨w,hw,kw,ew⟩ := back _ hy
      have l1 := h.unique a v ka kv (ha.trans ev.symm)
      have l2 := C.common ht hv hw p
      rw [← h.dev kv,← h.dev kw,ev,ew] at l2
      have l3 := ih w kw ew hb
      exact (C.triangle p a v b).trans (by
        rw [l1,zero_add]
        exact (C.triangle p v w b).trans (add_le_add l2.le l3))
  have hk (x : Fin F.k) : Kept K (vertex C (F.rep x)) := by
    intro y hy
    have e : y = F.rep x := by simpa [vertex,atom] using hy
    rw [e];exact h.reps _
  have eq (x : Fin F.k) : spread F.code (vertex C (F.rep x)).val = (vertex D x).val :=
    (spread_atom _ _).trans (by rw [F.section_eq];rfl)
  exact D.lower fun _ N => aux N _ _ (hk i) (hk j) (eq i) (eq j)
theorem SortedFace.cyclic (h : SortedFace t) (ha : Has t a) (hb : Has t b) (hc : Has t c)
    (cc : Ccw a b c) : Cyclic t a b c := by
  obtain ⟨r,s,w⟩ := t
  change r < s ∧ s < w at h
  simp only [Has] at ha hb hc
  unfold Ccw at cc
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl <;>
    first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | omega
theorem Retention.oriented (h : Retention F K C p) (P : Polygon T) (o : Oriented T p)
    (size : 2 < F.k) : Oriented (quotientFaces F T K) (F.placed p) := by
  intro u hu
  obtain ⟨t,ht,f,hf⟩ := lift_indices hu
  have c := (h.proj.polygon P size).sorted _ hu
  have x := hf _ (.inl rfl)
  have y := hf _ (.inr (.inl rfl))
  have z := hf _ (.inr (.inr rfl))
  have r := (P.sorted _ ht).cyclic x.1 y.1 z.1 (F.reflect _ _ _ (by
    rw [x.2.2,y.2.2,z.2.2];exact .inl c))
  have e (i) (hi : Has u i) : F.placed p i = p (f i) := by
    have k := h.pos _ (hf i hi).2.1
    rw [(hf i hi).2.2] at k
    exact k
  rw [area,e _ (.inl rfl),e _ (.inr (.inl rfl)),e _ (.inr (.inr rfl)),← r.area_eq]
  exact o _ ht
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {C : Complex T} {G : Compression n} {J : Fin n → Prop}
theorem dev_shift (x : Point T) (p : Fin n → Plane) (o : Plane) :
    dev (fun i => p i - o) x.val = dev p x.val - o := by
  obtain ⟨_,_,h⟩ := x.property
  simp only [dev,smul_sub,sum_sub_distrib,← sum_smul,h.total,one_smul]
theorem shift_intrinsic (x y : Point T) (p : Fin n → Plane) (o : Plane) :
    intrinsic (fun i => p i - o) x y = intrinsic p x y := by
  have move (a b : Fin n → Plane)
      (e : ∀ x y : Point T, dist (dev a x.val) (dev a y.val) = dist (dev b x.val) (dev b y.val))
      (x y : Point T) (l : ℝ) (N : Walk a T x y l) : Walk b T x y l := by
    induction N with
    | stay => exact .stay _
    | step t ht k m _ ih => rw [e];exact .step _ ht k m ih
  have h (x y : Point T) :
      dist (dev (fun i => p i - o) x.val) (dev (fun i => p i - o) y.val) =
        dist (dev p x.val) (dev p y.val) := by
    rw [dev_shift,dev_shift,dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right]
  unfold intrinsic
  congr 1
  ext l
  exact ⟨move _ _ h x y l,move _ _ (fun x y => (h x y).symm) x y l⟩
theorem polygon_assembly {k : ℕ} (size : n < k) (P : Polygon T) (C : Complex T)
    (o : Oriented T p) (z : Fin n) : Assembly polygons k (intrinsic p) (vertex C) := by
  let q := fun i => p i - p ⟨0,Nat.zero_lt_of_lt z.isLt⟩
  have ok : q ∈ (polygons.family n).allowed T := by
    refine ⟨(polygons_iff z).mpr P,fun _ => sub_self _,?_⟩
    intro t ht
    simpa only [area,turn,q,sub_sub_sub_cancel_right] using o _ ht
  have e : intrinsic (T := T) p = intrinsic q :=
    funext fun x => funext fun y => (shift_intrinsic x y _ _).symm
  rw [e]
  exact .disk size C ok
theorem Retention.assembled (h : Retention F K C p) (P : Polygon T) (o : Oriented T p)
    (D : Complex (quotientFaces F T K)) :
    Assembly polygons n (intrinsic (F.placed p)) (fun i => vertex D (F.code i)) := by
  let q := F.placed p
  refine .identify (D.weight q) (D.weight q) id (fun _ _ => le_rfl) F.code
    (fun i => ⟨_,F.section_eq i⟩) (fun _ _ => rfl) (fun _ => rfl) ?_
  rcases le_or_gt F.k 2 with sm|large
  · exact .small (D.weight q) (D.triangle q) _ (by simpa using sm)
  exact polygon_assembly F.smaller (h.proj.polygon P large) D (h.oriented P o large)
    ⟨0,by omega⟩
structure Projection (F : Compression n) (C : Complex T) where
  coord : Point T → Fin F.k → ℝ
  on_vertex : ∀ i, coord (vertex C i) = atom (F.code i)
  on_face : ∀ t ∈ T, ∀ x : Point T, InFace t x.val →
    InFace (faceMap F.code t) (coord x)
def plain (F : Compression n) (C : Complex T) : Projection F C where
  coord x := spread F.code x.val
  on_vertex i := spread_atom _ i
  on_face _ _ _ hx := hx.spread_mem _
theorem Projection.inside (R : Projection F C) (P : Polygon T) (h : Projects F T K)
    (ht : t ∈ T) : ∃ u ∈ quotientFaces F T K,
    ∀ x : Point T, InFace t x.val → InFace u (R.coord x) := by
  obtain ⟨u,hu,hk⟩ := h.cover P C ht
  refine ⟨u,hu,?_⟩
  intro x hx
  have l := R.on_face t ht x hx
  apply l.move
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Has.of_map (show Has (faceMap F.code t) i from l.support hi)
  exact hk _ hj
def Projection.map (R : Projection F C) (P : Polygon T) (h : Projects F T K)
    (x : Point T) : Point (quotientFaces F T K) :=
  ⟨R.coord x,by
    obtain ⟨t,ht,hx⟩ := x.property
    obtain ⟨u,hu,k⟩ := R.inside P h ht
    exact ⟨_,hu,k _ hx⟩⟩
def Projection.image (R : Projection F C) (p : Fin n → Plane) (x : Point T) :=
  dev (F.placed p) (R.coord x)
theorem projection_bound (P : Polygon T) (h : Projects F T K) (j : Projects G T J)
    (R : Projection F C) (S : Projection G C)
    (step : ∀ t ∈ T, ∀ x y : Point T, InFace t x.val → InFace t y.val →
      dist (R.image p x) (R.image p y) + dist (S.image p x) (S.image p y) ≤
        dist (dev p x.val) (dev p y.val)) (x y : Point T) :
    intrinsic (F.placed p) (R.map P h x) (R.map P h y) +
    intrinsic (G.placed p) (S.map P j x) (S.map P j y) ≤ intrinsic p x y := by
  have D := h.connected P C
  have E := j.connected P C
  apply C.lower
  intro l N
  induction N with
  | stay =>
    rw [(D.weight _).self,(E.weight _).self,zero_add]
  | @step a b c r t ht ha hb _ ih =>
    obtain ⟨u,hu,ku⟩ := R.inside P h ht
    obtain ⟨v,hv,kv⟩ := S.inside P j ht
    have d := D.triangle (F.placed p) (R.map P h a) (R.map P h b) (R.map P h c)
    have e := E.triangle (G.placed p) (S.map P j a) (S.map P j b) (S.map P j c)
    have k := add_le_add d e
    rw [D.common (x := R.map P h a) (y := R.map P h b) hu (ku _ ha) (ku _ hb),
      E.common (x := S.map P j a) (y := S.map P j b) hv (kv _ ha) (kv _ hb),
      add_add_add_comm] at k
    exact k.trans (add_le_add (step _ ht _ _ ha hb) ih)
theorem Retention.back (h : Retention F K C p) (D : Complex (quotientFaces F T K))
    (i : Fin n → Fin n) (zero : ∀ x, distances C p (i x) (F.rep (F.code x)) = 0)
    (x y : Fin n) :
    intrinsic p (vertex C (i x)) (vertex C (i y)) ≤
      intrinsic (F.placed p) (vertex D (F.code x)) (vertex D (F.code y)) := by
  have W := C.dist_weights p
  have t := C.triangle p
  change distances C p (i x) (i y) ≤ _
  apply le_trans _ (h.reverse D _ _)
  have k : ∀ u v w, distances C p u w ≤ distances C p u v + distances C p v w :=
    fun _ _ _ => t _ _ _
  refine (k _ (F.rep (F.code x)) _).trans ?_
  rw [zero,zero_add]
  refine (k _ (F.rep (F.code y)) _).trans ?_
  rw [W.swap (F.rep (F.code y)) (i y),zero,add_zero]
  exact le_rfl
theorem project_join (P : Polygon T) (o : Oriented T p) (h : Retention F K C p)
    (j : Retention G J C p) (R : Projection F C) (S : Projection G C)
    (step : ∀ t ∈ T, ∀ x y : Point T, InFace t x.val → InFace t y.val →
      dist (R.image p x) (R.image p y) + dist (S.image p x) (S.image p y) ≤
        dist (dev p x.val) (dev p y.val))
    (z : Fin n)
    (cut : ∀ i, (distances C p i (F.rep (F.code i)) = 0 ∧
        distances C p z (G.rep (G.code i)) = 0) ∨
      (distances C p z (F.rep (F.code i)) = 0 ∧ distances C p i (G.rep (G.code i)) = 0)) :
    Assembly polygons n (intrinsic p) (vertex C) := by
  have D := h.proj.connected P C
  have E := j.proj.connected P C
  have part (i : Fin n) : ∃ a b, distances C p a (F.rep (F.code i)) = 0 ∧
      distances C p b (G.rep (G.code i)) = 0 ∧ (a = i ∧ b = z ∨ a = z ∧ b = i) := by
    rcases cut i with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨_,_,l,r,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,_,l,r,.inr ⟨rfl,rfl⟩⟩
  choose i k hk using part
  exact .join (C.weight p) (D.weight _) (E.weight _) _ _
    (projection_bound P h.proj j.proj R S step) i k
    (h.back D i (fun x => (hk x).1)) (j.back E k (fun x => (hk x).2.1))
    id id (fun x => Subtype.ext (R.on_vertex x)) (fun x => Subtype.ext (S.on_vertex x))
    z (fun x => (hk x).2.2) (h.assembled P o D) (j.assembled P o E)
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {C : Complex T} {z : Fin n}
def Within (t : Face (Fin n)) (a b : Fin n) := ∀ i, Has t i → Arc a b i
theorem Polygon.sides (P : Polygon T) (ab : Chord T a b) (ne : a ≠ b) (ht : t ∈ T) :
    Within t a b ∨ Within t b a := by
  by_cases h : Within t a b
  · exact .inl h
  unfold Within at h
  push Not at h
  obtain ⟨i,hi,ki⟩ := h
  right
  intro j hj
  by_contra r
  exact P.planar _ _ ab _ _ ⟨t,ht,hj,hi⟩ (arc_other ne.symm r) (arc_other ne ki)
theorem Polygon.third (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (hi : Ccw b i a) (l : Chord T a i) (r : Chord T b i) : i = c := by
  have v := (P.sorted _ ht).ccw cy
  rcases v.next.split hi with eq|u|u
  · exact eq
  · exact (P.planar _ _ (cy_chord ht cy.next) _ _ l.symm u v.next.next).elim
  · exact (P.planar _ _ (cy_chord ht cy.next.next) _ _ r.symm u v).elim
theorem Chord.distance (h : Chord T a b) (C : Complex T) (p : Fin n → Plane) :
    distances C p a b = dist (p a) (p b) := by
  obtain ⟨t,ht,ha,hb⟩ := h
  exact (C.common (x := vertex C a) (y := vertex C b) ht ha.inFace hb.inFace p).trans
    (by simp [vertex,dev_atom])
def Run (F : Compression n) (a b z : Fin n) :=
  ∀ i, F.rep (F.code i) = retractIndex a b z i
theorem Run.inward (r : Run F a b z) (h : Arc a b i) : F.rep (F.code i) = z :=
  (r _).trans (ite_eq_left h)
theorem Run.label (r : Run F a b z) (h : Arc a b i) : F.code i = F.code z :=
  (F.section_eq _).symm.trans (congrArg F.code (r.inward h))
theorem Run.exterior (r : Run F a b z) (h : Ccw b i a) : F.rep (F.code i) = i :=
  (r _).trans (ite_eq_right h.no_arc)
theorem Run.fiber (r : Run F a b z) (ne : a ≠ b) (hz : Arc a b z) (h : Ccw b i a)
    (w : Fin n → ℝ) : spread F.code w (F.code i) = w i := by
  have eq {j : Fin n} (e : F.code i = F.code j) : j = i := by
    have l := (r.exterior h).symm.trans (congrArg F.rep e)
    by_cases hj : Arc a b j
    · exact (h.no_arc ((l.trans (r.inward hj)).symm ▸ hz)).elim
    exact (l.trans (r.exterior (arc_other ne hj))).symm
  unfold spread
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj =>
    by simp [atom,show F.code i ≠ F.code j from fun e => hj (eq e)])]
  simp [atom]
theorem Run.retains (r : Run F a b z) (ne : a ≠ b) (hz : Arc b a z) (i : Fin F.k) :
    Arc b a (F.rep i) := by
  by_cases h : Arc a b (F.rep i)
  · have e := r.inward h
    rw [F.section_eq] at e
    rwa [e]
  exact .inr (.inr (arc_other ne h))
theorem Run.preimages (r : Run F a b z) (ne : a ≠ b) (hz : Arc b a z)
    (P : Polygon T) (C : Complex T) (ab : Chord T a b) : Projects F T (Arc b a) := by
  intro t ht
  rcases P.sides ab ne ht with h|h
  · obtain ⟨u,hu,hu'⟩ := C.labels z
    refine ⟨u,hu,fun i hi => ⟨z,hu'.support (by simp [atom]),hz,(r.label (h _ hi)).symm⟩⟩
  · exact ⟨t,ht,fun i hi => ⟨i,hi,h i hi,rfl⟩⟩
theorem coord_rigid (x y : Point T) (a : Fin n) (eq : ∀ i, i ≠ a → x.val i = y.val i) :
    x = y := by
  obtain ⟨t,_,hx⟩ := x.property
  obtain ⟨u,_,hy⟩ := y.property
  have xs := hx.total
  have ys := hy.total
  rw [← add_sum_erase _ _ (mem_univ a)] at xs ys
  have he : ∑ i ∈ univ.erase a, x.val i = ∑ i ∈ univ.erase a, y.val i :=
    sum_congr rfl fun _ hi => eq _ (mem_erase.mp hi).1
  apply Subtype.ext;funext i
  by_cases e : i = a
  · subst i;linarith
  exact eq i e
theorem Polygon.common_zero (P : Polygon T) (ab : Chord T a b) (_ne : a ≠ b)
    {x y : Point T} (kx : Kept (Arc b a) x) (_ky : Kept (Arc b a) y)
    (eq : ∀ i, i ≠ a → i ≠ b → x.val i = y.val i) (xy : x ≠ y) :
    ∃ t ∈ T, InFace t x.val ∧ InFace t y.val := by
  obtain ⟨t,ht,hx⟩ := x.property
  obtain ⟨u,hu,hy⟩ := y.property
  have neqA : x.val a ≠ y.val a := by
    intro e
    apply xy (coord_rigid _ _ b ?_)
    intro i ib
    by_cases ia : i = a
    · rwa [ia]
    exact eq i ia ib
  have neqB : x.val b ≠ y.val b := by
    intro e
    apply xy (coord_rigid _ _ a ?_)
    intro i ia
    by_cases ib : i = b
    · rwa [ib]
    exact eq i ia ib
  have both (i : Fin n) (hi : x.val i ≠ 0 ∨ y.val i ≠ 0) (ia : i ≠ a) (ib : i ≠ b) :
      Ccw b i a ∧ Chord T a i ∧ Chord T b i := by
    have e := eq i ia ib
    have ix : x.val i ≠ 0 := hi.elim id fun k => e ▸ k
    have iy : y.val i ≠ 0 := e ▸ ix
    have adj (z : Fin n) (h : x.val z ≠ y.val z) : Chord T z i := by
      by_cases k : x.val z = 0
      · exact ⟨u,hu,hy.support (fun e => h (k.trans e.symm)),hy.support iy⟩
      exact ⟨t,ht,hx.support k,hx.support ix⟩
    exact ⟨((kx i ix).resolve_left ib).resolve_left ia,adj _ neqA,adj _ neqB⟩
  have cover : ∃ v ∈ T, ∀ i, x.val i ≠ 0 ∨ y.val i ≠ 0 → Has v i := by
    by_cases e : ∃ i, Ccw b i a
    · obtain ⟨i,hi⟩ := e
      obtain ⟨v,hv,c,(cy : Cyclic v a b c)⟩ := P.filled _ _ ab _ hi.next.next
      refine ⟨_,hv,fun j hj => (cy.has j).mpr ?_⟩
      by_cases ja : j = a
      · exact .inl ja
      by_cases jb : j = b
      · exact .inr (.inl jb)
      obtain ⟨k,l,m⟩ := both j hj ja jb
      exact .inr (.inr (P.third hv cy k l m))
    obtain ⟨v,hv,va,vb⟩ := ab
    refine ⟨v,hv,?_⟩
    intro i hi
    by_cases ia : i = a
    · rwa [ia]
    by_cases ib : i = b
    · rwa [ib]
    exact (e ⟨_,(both i hi ia ib).1⟩).elim
  obtain ⟨v,hv,k⟩ := cover
  exact ⟨_,hv,hx.move fun i hi => k i (.inl hi),hy.move fun i hi => k i (.inr hi)⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {C : Complex T} {z : Fin n}
theorem Run.zero_keep (r : Run F a b z) (ne : a ≠ b) (hz : z = a ∨ z = b)
    (P : Polygon T) (C : Complex T) (ab : Chord T a b) (eq : p a = p b) :
    Retention F (Arc b a) C p := by
  have ha : Arc a b z := hz.imp_right Or.inl
  have hb : Arc b a z := hz.elim (fun h => .inr (.inl h)) Or.inl
  have fix (i : Fin n) (hi : Arc b a i) : p (F.rep (F.code i)) = p i := by
    rcases hi with rfl|rfl|cc
    · rw [r.inward (Arc.stop _ _)]
      rcases hz with h|h <;> rw [h]
      exact eq
    · rw [r.inward (Arc.start _ _)]
      rcases hz with h|h <;> rw [h]
      exact eq.symm
    · rw [r.exterior cc]
  refine ⟨r.preimages ne hb P C ab,r.retains ne hb,fix,?_⟩
  intro x y kx ky e
  by_cases xy : x = y
  · rw [xy,(C.weight p).self]
  have vals (i : Fin n) (ia : i ≠ a) (ib : i ≠ b) : x.val i = y.val i := by
    by_cases h : Ccw b i a
    · rw [← r.fiber ne ha h x.val,e,r.fiber ne ha h y.val]
    have l : ¬ Arc b a i := fun s => h ((s.resolve_left ib).resolve_left ia)
    have hx : x.val i = 0 := not_ne_iff.mp (fun h => l (kx _ h))
    have hy : y.val i = 0 := not_ne_iff.mp (fun h => l (ky _ h))
    rw [hx,hy]
  obtain ⟨t,ht,hx,hy⟩ := P.common_zero ab ne kx ky vals xy
  have de (x : Point T) (k : Kept (Arc b a) x) :
      dev (F.placed p) (spread F.code x.val) = dev p x.val := by
    rw [spread_dev]
    exact dev_agree fun i hi => fix _ (k _ hi)
  rw [C.common ht hx hy,← de _ kx,← de _ ky,e,dist_self]
theorem Run.constant (r : Run F a b z) (h : Within t a b)
    {x : Point T} (hx : InFace t x.val) (C : Complex T) (p : Fin n → Plane) :
    (plain F C).image p x = p z := by
  change dev (F.placed p) (spread F.code x.val) = _
  rw [spread_single hx F.code (F.code z) (fun i hi => r.label (h _ (hx.support hi))),
    dev_atom]
  change p (F.rep (F.code z)) = p z
  rw [← r.label (Arc.start a b),r.inward (Arc.start a b)]
theorem Retention.fixed (h : Retention F K C p) (k : ∀ i, Has t i → K i)
    {x : Point T} (hx : InFace t x.val) :
    (plain F C).image p x = Surface.dev p x.val :=
  h.dev fun _ hi => k _ (hx.support hi)
theorem Polygon.zero_edge (P : Polygon T) (C : Complex T) (o : Oriented T p)
    (ab : Chord T a b) (ne : a ≠ b) (eq : p a = p b) :
    Assembly polygons n (intrinsic p) (vertex C) := by
  obtain ⟨F,(r : Run F a b a)⟩ := compress_run ne (Arc.start a b)
  obtain ⟨G,(s : Run G b a a)⟩ := compress_run ne.symm (Arc.stop b a)
  have f := r.zero_keep ne (.inl rfl) P C ab eq
  have g := s.zero_keep ne.symm (.inr rfl) P C ab.symm eq.symm
  apply project_join P o f g (plain F C) (plain G C) _ a
  · intro i
    have d := (C.dist_weights p).self
    rcases ccw_cases ne i with e|e|h|h
    · rw [e,r.inward (Arc.start _ _),s.inward (Arc.stop _ _)]
      exact .inl ⟨d _,d _⟩
    · rw [e,r.inward (Arc.stop _ _),s.inward (Arc.start _ _)]
      exact .inl ⟨by rw [ab.symm.distance,eq,dist_self],d _⟩
    · rw [r.inward (.inr (.inr h)),s.exterior h]
      exact .inr ⟨d _,d _⟩
    · rw [s.inward (.inr (.inr h)),r.exterior h]
      exact .inl ⟨d _,d _⟩
  · intro t ht x y hx hy
    rcases P.sides ab ne ht with h|h
    · rw [r.constant h hx,r.constant h hy,g.fixed h hx,g.fixed h hy,dist_self,zero_add]
    · rw [s.constant h hx,s.constant h hy,f.fixed h hx,f.fixed h hy,dist_self,add_zero]
theorem Polygon.zero_side (P : Polygon T) (C : Complex T) (o : Oriented T p)
    (h : ZeroSide T p) : Assembly polygons n (intrinsic p) (vertex C) := by
  obtain ⟨t,ht,a,b,c,cy,eq⟩ := h
  exact P.zero_edge C o (cy_chord ht cy) ((P.sorted _ ht).ccw cy).ne eq
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {C : Complex T} {z : Fin n}
theorem Polygon.exposed_gap (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (ex : Exposed T t a b) (x) : ¬ Ccw a x b := by
  intro h
  obtain ⟨u,hu,d,(w : Cyclic u b a d)⟩ :=
    P.filled _ _ (cy_chord ht cy).symm _ h.next.next
  have e := ex _ hu ((w.has a).mpr (.inr (.inl rfl))) ((w.has b).mpr (.inl rfl))
  subst u
  have ha := (P.sorted _ ht).ccw w
  rcases (cy.has d).mp ((w.has d).mpr (.inr (.inr rfl))) with e|e|e
  · exact ha.next.ne e.symm
  · exact ha.next.next.ne e
  · subst d;exact ((P.sorted _ ht).ccw cy).asym ha
theorem Ccw.no_gap (v : Ccw a b c) (ex : ∀ i, ¬ Ccw a i b) (x) :
    Arc b c x ∨ Arc c a x := by
  by_cases k : Arc b c x
  · exact .inl k
  rcases v.next.next.split (arc_other v.next.ne k) with l|l|l
  · exact .inr (.inr (.inl l))
  · exact .inr (.inr (.inr l))
  · exact (ex _ l).elim
theorem Ccw.intersection (v : Ccw a b c) (hx : Arc b c x) (hy : Arc c a x) : x = c := by
  rcases hx with rfl|e|l
  · exact (hy.nrev v).elim
  · exact e
  exact (hy.nrev (l.skip v.next).2.next.next).elim
theorem Polygon.boundary_sides (P : Polygon T) (ht : t ∈ T) (cy : Cyclic t a b c)
    (ex : Exposed T t a b) (hu : u ∈ T) :
    u = t ∨ Within u b c ∨ Within u c a := by
  have v := (P.sorted _ ht).ccw cy
  have gap := P.exposed_gap ht cy ex
  rcases P.sides (cy_chord ht cy.next) v.next.ne hu with h|h
  · exact .inr (.inl h)
  rcases P.sides (cy_chord ht cy.next.next) v.next.next.ne hu with k|k
  · exact .inr (.inr k)
  have mem (i : Fin n) (hi : Has u i) : i = a ∨ i = b ∨ i = c := by
    rcases v.no_gap gap i with l|l
    · rcases l with e|e|j
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact ((h i hi).nrev j).elim
    · rcases l with e|e|j
      · exact .inr (.inr e)
      · exact .inl e
      · exact ((k i hi).nrev j).elim
  have d1 := mem _ (.inl rfl)
  have d2 := mem _ (.inr (.inl rfl))
  have d3 := mem _ (.inr (.inr rfl))
  have q : Ccw u.1 u.2.1 u.2.2 := .inl (P.sorted _ hu)
  have e1 := q.ne
  have e2 := q.next.ne
  have e3 := q.next.next.ne
  left
  apply ex u hu <;> unfold Has <;>
    rcases d1 with d1|d1|d1 <;> rcases d2 with d2|d2|d2 <;> rcases d3 with d3|d3|d3 <;>
    simp [d1,d2,d3] at e1 e2 e3 ⊢
theorem Projects.exact_keep (h : Projects F T K) (C : Complex T)
    (rep : ∀ i, K (F.rep i)) (fix : ∀ i, K i → F.rep (F.code i) = i) (p : Fin n → Plane) :
    Retention F K C p := by
  refine ⟨h,rep,fun i hi => congrArg p (fix _ hi),?_⟩
  intro x y kx ky e
  have back (x : Point T) (k : Kept K x) :
      spread F.rep (spread F.code x.val) = x.val := by
    rw [spread_comp,spread_agree (w := x.val) (f := F.rep ∘ F.code)
      (g := id) (fun i hi => fix i (k _ hi)),spread_id]
  have eq : x = y := Subtype.ext (by rw [← back x kx,e,back y ky])
  rw [eq,(C.weight p).self]
theorem Run.boundary_keep (r : Run F a b z) (ne : a ≠ b) (_hz : Arc a b z)
    (C : Complex T) (K : Fin n → Prop) (hz' : K z)
    (union : ∀ i, K i ∨ Arc a b i) (overlap : ∀ i, K i → Arc a b i → i = z)
    (fac : ∀ t ∈ T, Has t z ∨ Within t a b ∨ ∀ i, Has t i → K i)
    (p : Fin n → Plane) : Retention F K C p := by
  have rep (i : Fin n) : K (F.rep (F.code i)) := by
    by_cases h : Arc a b i
    · rwa [r.inward h]
    rw [r.exterior (arc_other ne h)]
    exact (union i).resolve_right h
  have fix (i : Fin n) (hi : K i) : F.rep (F.code i) = i := by
    by_cases h : Arc a b i
    · exact (r.inward h).trans (overlap _ hi h).symm
    exact r.exterior (arc_other ne h)
  apply Projects.exact_keep _ C (fun i => by simpa [F.section_eq] using rep (F.rep i)) fix
  intro t ht
  rcases fac t ht with k|k|k
  · refine ⟨t,ht,?_⟩
    intro i hi
    rcases union i with l|l
    · exact ⟨_,hi,l,rfl⟩
    · exact ⟨_,k,hz',(r.label l).symm⟩
  · obtain ⟨u,hu,hu'⟩ := C.labels z
    exact ⟨_,hu,fun i hi => ⟨z,hu'.support (by simp [atom]),hz',(r.label (k i hi)).symm⟩⟩
  · exact ⟨_,ht,fun i hi => ⟨_,hi,k _ hi,rfl⟩⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {C : Complex T} {s : ℝ} {w : Fin n → ℝ} {G : Compression n}
theorem Cyclic.reroute (cy : Cyclic t a b c) (hw : InFace t w)
    (k : w a = 0 ∨ w b = 0) : w ∈ double (c,a,c) (c,b,c) := by
  rcases k with k|k
  · right
    apply hw.move
    intro i hi
    have e := (cy.has i).mp (hw.support hi)
    change i = c ∨ i = b ∨ i = c
    exact (e.resolve_left (by rintro rfl;exact hi k)).elim (fun h => .inr (.inl h)) Or.inl
  left
  apply hw.move
  intro i hi
  have e := (cy.has i).mp (hw.support hi)
  change i = c ∨ i = a ∨ i = c
  rcases e with rfl|rfl|rfl
  · exact .inr (.inl rfl)
  · exact (hi k).elim
  · exact .inl rfl
theorem Cyclic.includes_short (cy : Cyclic t a b c) (h : w ∈ double (c,a,c) (c,b,c)) :
    InFace t w := by
  rcases h with h|h
  · have l : InFace (c,a,c) w := h
    apply l.move
    intro i hi
    rw [cy.has]
    have e : i = c ∨ i = a ∨ i = c := l.support hi
    tauto
  have l : InFace (c,b,c) w := h
  apply l.move
  intro i hi
  rw [cy.has]
  have e : i = c ∨ i = b ∨ i = c := l.support hi
  tauto
theorem fold_exists (C : Complex T) (ht : t ∈ T) (cy : Cyclic t a b c) (ne : a ≠ b)
    (ex : Exposed T t a b) (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1) :
    ∃ f : Point T → Point T, (∀ i, f (vertex C i) = vertex C i) ∧
      (∀ u ∈ T, ∀ x : Point T, InFace u x.val → InFace u (f x).val) ∧
      (∀ x, dev p (f x).val = dev p x.val) ∧
      (∀ x, InFace t x.val → (f x).val ∈ double (c,a,c) (c,b,c)) := by
  have pick (x : Point T) : ∃ y : Point T, (x.val a = 0 ∨ x.val b = 0 → y = x) ∧
      (∀ u ∈ T, InFace u x.val → InFace u y.val) ∧ dev p y.val = dev p x.val ∧
      (InFace t x.val → y.val ∈ double (c,a,c) (c,b,c)) := by
    by_cases k : x.val a = 0 ∨ x.val b = 0
    · exact ⟨x,fun _ => rfl,fun _ _ h => h,rfl,fun h => cy.reroute h k⟩
    have same (u) (hu : u ∈ T) (h : InFace u x.val) : u = t :=
      ex _ hu (h.support (fun e => k (.inl e))) (h.support (fun e => k (.inr e)))
    have hx : InFace t x.val := by
      obtain ⟨u,hu,h⟩ := x.property
      rwa [← same _ hu h]
    have old : InFace (a,b,c) x.val := hx.move fun i hi => (cy.has _).mp (hx.support hi)
    have mv : dev p x.val ∈ dev p '' double (c,a,c) (c,b,c) := by
      rw [← flip_image hc hs hs']
      exact ⟨_,.inl old,rfl⟩
    obtain ⟨y,hy,he⟩ := mv
    have nh := cy.includes_short hy
    refine ⟨⟨y,t,ht,nh⟩,fun h => (k h).elim,?_,he,fun _ => hy⟩
    intro u hu h
    rw [same _ hu h];exact nh
  choose f hf using pick
  refine ⟨f,?_,fun u hu x hx => (hf _).2.1 u hu hx,fun x => (hf x).2.2.1,
    fun x => (hf x).2.2.2⟩
  intro i
  apply (hf _).1
  by_cases e : a = i
  · exact .inr (by simp [vertex,atom,← e,ne.symm])
  exact .inl (by simp [vertex,atom,e])
def foldProj (C : Complex T) (F : Compression n) (f : Point T → Point T)
    (v : ∀ i, f (vertex C i) = vertex C i)
    (m : ∀ u ∈ T, ∀ x : Point T, InFace u x.val → InFace u (f x).val) :
    Projection F C where
  coord x := spread F.code (f x).val
  on_vertex i := by rw [v];exact spread_atom _ _
  on_face u hu x hx := (m u hu x hx).spread_mem _
theorem short_rays (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1)
    (x y : Point T) (hx : InFace (c,a,c) x.val) (hy : InFace (c,b,c) y.val) :
    dist (dev p x.val) (p c) + dist (p c) (dev p y.val) = dist (dev p x.val) (dev p y.val) := by
  obtain ⟨r,_,_,e⟩ := split_hit hc hs.le hs'.le (hx.hull p) (hy.hull p)
  rwa [show interp (p c) (p c) r = p c by unfold interp;module] at e
theorem short_bound (hc : p c = interp (p a) (p b) s) (hs : 0 < s) (hs' : s < 1)
    (C : Complex T) (r : Run F c a c) (l : Run G b c c)
    (f : Retention F (Arc b c) C p) (g : Retention G (Arc c a) C p)
    (x y : Point T) (hx : x.val ∈ double (c,a,c) (c,b,c))
    (hy : y.val ∈ double (c,a,c) (c,b,c)) :
    dist ((plain F C).image p x) ((plain F C).image p y) +
    dist ((plain G C).image p x) ((plain G C).image p y) ≤ dist (dev p x.val) (dev p y.val) := by
  have ca : Within (c,a,c) c a := by
    intro i hi
    rcases hi with rfl|rfl|rfl
    · exact Arc.start _ _
    · exact Arc.stop _ _
    · exact Arc.start _ _
  have bc : Within (c,b,c) b c := by
    intro i hi
    rcases hi with rfl|rfl|rfl
    · exact Arc.stop _ _
    · exact Arc.start _ _
    · exact Arc.stop _ _
  change InFace (c,a,c) x.val ∨ InFace (c,b,c) x.val at hx
  change InFace (c,a,c) y.val ∨ InFace (c,b,c) y.val at hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · rw [r.constant ca hx,r.constant ca hy,g.fixed ca hx,g.fixed ca hy,dist_self,zero_add]
  · rw [r.constant ca hx,f.fixed bc hy,g.fixed ca hx,l.constant bc hy,add_comm,
      short_rays hc hs hs' x y hx hy]
  · rw [f.fixed bc hx,r.constant ca hy,l.constant bc hx,g.fixed ca hy,dist_comm (dev p x.val),
      dist_comm (p c) (dev p y.val),add_comm,short_rays hc hs hs' y x hy hx,dist_comm]
  · rw [f.fixed bc hx,f.fixed bc hy,l.constant bc hx,l.constant bc hy,dist_self,add_zero]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
theorem Polygon.long_side (P : Polygon T) (C : Complex T) (o : Oriented T p)
    (h : LongBoundary T p) : Assembly polygons n (intrinsic p) (vertex C) := by
  obtain ⟨t,ht,a,b,c,cy,ex,_,s,hs,hs',hc⟩ := h
  have v := (P.sorted _ ht).ccw cy
  have sides := fun u hu => P.boundary_sides ht cy ex (u := u) hu
  have union := v.no_gap (P.exposed_gap ht cy ex)
  have both := fun i => v.intersection (x := i)
  obtain ⟨F,(r : Run F c a c)⟩ := compress_run v.next.next.ne (Arc.start c a)
  obtain ⟨G,(l : Run G b c c)⟩ := compress_run v.next.ne (Arc.stop b c)
  have f : Retention F (Arc b c) C p := by
    apply r.boundary_keep v.next.next.ne (Arc.start c a) C _ (Arc.stop b c) union both
    intro u hu
    rcases sides u hu with rfl|e|e
    · exact .inl ((cy.has _).mpr (.inr (.inr rfl)))
    · exact .inr (.inr e)
    · exact .inr (.inl e)
  have g : Retention G (Arc c a) C p := by
    apply l.boundary_keep v.next.ne (Arc.stop b c) C _ (Arc.start c a) (fun i => (union i).symm)
      (fun i h k => both i k h)
    intro u hu
    rcases sides u hu with rfl|e|e
    · exact .inl ((cy.has _).mpr (.inr (.inr rfl)))
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  obtain ⟨w,hw,hm,hd,hsw⟩ := fold_exists C ht cy v.ne ex hc hs hs'
  apply project_join P o f g (foldProj C F w hw hm) (foldProj C G w hw hm) _ c
  · intro i
    have d := (C.dist_weights p).self
    rcases union i with k|k
    · left
      rw [l.inward k]
      refine ⟨?_,d _⟩
      by_cases h : Arc c a i
      · rw [r.inward h,both i k h,d]
      rw [r.exterior (arc_other v.next.next.ne h),d]
    · right
      rw [r.inward k]
      refine ⟨d _,?_⟩
      by_cases h : Arc b c i
      · rw [l.inward h,both i h k,d]
      rw [l.exterior (arc_other v.next.ne h),d]
  · intro u hu x y hx hy
    change dist ((plain F C).image p (w x)) ((plain F C).image p (w y)) +
      dist ((plain G C).image p (w x)) ((plain G C).image p (w y)) ≤ _
    rw [← hd x,← hd y]
    rcases sides u hu with e|e|e
    · subst u
      exact short_bound hc hs hs' C r l f g _ _ (hsw _ hx) (hsw _ hy)
    · have h1 := hm u hu x hx
      have h2 := hm u hu y hy
      rw [f.fixed e h1,f.fixed e h2,l.constant e h1,l.constant e h2,dist_self,add_zero]
    · have h1 := hm u hu x hx
      have h2 := hm u hu y hy
      rw [g.fixed e h1,g.fixed e h2,r.constant e h1,r.constant e h2,dist_self,zero_add]
theorem polygons_splits : polygons.Splits := by
  intro n T C p ok h
  have P : Polygon T := ok.1.1
  rcases h with l|r
  · exact P.zero_side C ok.2.2 l
  · exact P.long_side C ok.2.2 r
theorem polygons_collapse : polygons.Collapse :=
  Layouts.collapse_of_splits polygons_exchange polygons_splits
theorem polygon_regular_counterexample {I : Pattern (Fin n)}
    (ih : ∀ k < n, ¬ (polygons.family k).fails)
    (ok : p ∈ (polygons.family n).allowed I.faces) (bad : I.bad p) :
    ∃ J : Pattern (Fin n), p ∈ (polygons.family n).allowed J.faces ∧ J.bad p ∧
      J.marks = I.marks ∧ J.S p = I.S p ∧ distances J.connected p = distances I.connected p ∧
      Positive J.faces p :=
  Layouts.regularize polygons_collapse ih ok bad
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
variable {A B D E X Y : Plane}
theorem hull_left (h : X ∈ hull3 A B D) (a b : Plane)
    (l : 0 ≤ turn a b A) (m : 0 ≤ turn a b B) (r : 0 ≤ turn a b D) : 0 ≤ turn a b X := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
  have eq : turn a b (mix3 A B D i j) =
      (1-i-j)*turn a b A+i*turn a b B+j*turn a b D := by
    unfold turn mix3
    rw [show (1-i-j) • A + i • B + j • D - a =
      (1-i-j) • (A-a) + i • (B-a) + j • (D-a) by module]
    simp only [map_add,map_smul,smul_eq_mul]
  rw [eq]
  exact add_nonneg (add_nonneg (mul_nonneg (by linarith) l) (mul_nonneg hi m)) (mul_nonneg hj r)
theorem hull_of_turns (pos : 0 < turn A B D) (l : 0 ≤ turn A B X)
    (m : 0 ≤ turn B D X) (r : 0 ≤ turn D A X) : X ∈ hull3 A B D := by
  have e : turn D A X + turn A B X + turn B D X = turn A B D := by
    simp [turn,cross];ring
  refine ⟨turn D A X / turn A B D,turn A B X / turn A B D,
    div_nonneg r pos.le,div_nonneg l pos.le,?_,?_⟩
  · rw [← add_div,div_le_iff₀ pos]
    linarith
  have k := decompose (B-A) (D-A) (X-A) pos.ne'
  change X-A = (turn A X D/turn A B D) • (B-A) + (turn A B X/turn A B D) • (D-A) at k
  rw [turn_rotate D A X]
  calc
    X = A + (X-A) := by module
    _ = A + ((turn A X D/turn A B D) • (B-A) +
         (turn A B X/turn A B D) • (D-A)) := by rw [← k]
    _ = _ := by unfold mix3;module
def ConvexFour (A B D E : Plane) :=
  0 < turn A B D ∧ 0 < turn B A E ∧ 0 < turn D E B ∧ 0 < turn E D A
theorem ConvexFour.other (h : ConvexFour A B D E) : ConvexFour D E B A :=
  ⟨h.2.2.1,h.2.2.2,h.2.1,h.1⟩
def FourSides (A B D E X : Plane) :=
  0 ≤ turn B D X ∧ 0 ≤ turn D A X ∧ 0 ≤ turn A E X ∧ 0 ≤ turn E B X
theorem ConvexFour.inside (h : ConvexFour A B D E)
    (k : X ∈ hull3 A B D ∪ hull3 A B E) : FourSides A B D E X := by
  obtain ⟨u,v,w,z⟩ := h
  have h1 : 0 ≤ turn B D A := by rw [← turn_rotate];exact u.le
  have h2 : 0 ≤ turn D A B := by rw [turn_rotate];exact u.le
  have h3 : 0 ≤ turn B D E := by rw [turn_rotate];exact w.le
  have h4 : 0 ≤ turn D A E := by rw [← turn_rotate];exact z.le
  have h5 : 0 ≤ turn A E B := by rw [← turn_rotate];exact v.le
  have h6 : 0 ≤ turn A E D := by rw [turn_rotate];exact z.le
  have h7 : 0 ≤ turn E B A := by rw [turn_rotate];exact v.le
  have h8 : 0 ≤ turn E B D := by rw [← turn_rotate];exact w.le
  rcases k with k|k <;> refine ⟨hull_left k _ _ ?_ ?_ ?_,hull_left k _ _ ?_ ?_ ?_,
    hull_left k _ _ ?_ ?_ ?_,hull_left k _ _ ?_ ?_ ?_⟩ <;>
      first | assumption | exact (turn_refl _ _).ge | exact (turn_refl' _ _).ge
theorem ConvexFour.contains (h : ConvexFour A B D E)
    (k : FourSides A B D E X) : X ∈ hull3 A B D ∪ hull3 A B E := by
  rcases le_total 0 (turn A B X) with l|l
  · exact .inl (hull_of_turns h.1 l k.1 k.2.1)
  have hy := hull_of_turns h.2.1 (show 0 ≤ turn B A X by rw [turn_swap];linarith)
    k.2.2.1 k.2.2.2
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := hy
  exact .inr ⟨1-i-j,j,by linarith,hj,by linarith,by unfold mix3;module⟩
theorem ConvexFour.equiv (h : ConvexFour A B D E) :
    hull3 A B D ∪ hull3 A B E = hull3 D E B ∪ hull3 D E A := by
  ext x
  constructor
  · intro l
    obtain ⟨r,s,t,u⟩ := h.inside l
    exact h.other.contains ⟨u,r,s,t⟩
  · intro l
    obtain ⟨r,s,t,u⟩ := h.other.inside l
    exact h.contains ⟨s,t,u,r⟩
theorem ConvexFour.meet (h : ConvexFour A B D E) (l : X ∈ hull3 A B D)
    (r : Y ∈ hull3 A B E) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ dist X (interp A B t) + dist (interp A B t) Y = dist X Y := by
  have ty := hull_left l A B (turn_refl _ _).ge (turn_refl' _ _).ge h.1.le
  have tz : turn A B Y ≤ 0 := by
    rw [turn_swap]
    exact neg_nonpos.mpr (hull_left r B A (turn_refl' _ _).ge (turn_refl _ _).ge h.2.1.le)
  let f := fun u : ℝ => (1-u) * turn A B X + u * turn A B Y
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by simp [f,tz,ty])
  have ht : turn A B (interp X Y u) = 0 := by rw [interp,turn_split];exact he
  have ne : A ≠ B := by
    intro e
    have := h.1
    rw [e,turn_rotate,turn_refl] at this
    exact lt_irrefl _ this
  obtain ⟨t,eq⟩ := on_line ne ht
  have k := h.inside (X := X) (.inl l)
  have j := h.inside (X := Y) (.inr r)
  have left : 0 ≤ turn D A (interp X Y u) := by
    rw [interp,turn_split]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') k.2.1) (mul_nonneg hu j.2.1)
  have right : 0 ≤ turn B D (interp X Y u) := by
    rw [interp,turn_split]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') k.1) (mul_nonneg hu j.1)
  rw [eq,interp,turn_split,turn_refl',mul_zero,zero_add,turn_rotate D A B] at left
  rw [eq,interp,turn_split,turn_refl,mul_zero,add_zero,← turn_rotate A B D] at right
  exact ⟨t,nonneg_of_mul_nonneg_left left h.1,
    sub_nonneg.mp (nonneg_of_mul_nonneg_left right h.1),interp_between eq.symm hu hu'⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {D : Complex U} {q : Fin n} {v w : Face (Fin n)}
theorem convex_patch (C : Complex T) (k : PairIn T S (a,b,c) (a,b,d))
    (h : ConvexFour (p a) (p b) (p c) (p d)) : Patch C p S (double (a,b,c) (a,b,d)) := by
  apply k.patch
  intro x hx y hy
  obtain ⟨s,hs,hs',e⟩ :=
    h.meet (InFace.hull (show InFace (a,b,c) x from hx) p)
      (InFace.hull (show InFace (a,b,d) y from hy) p)
  exact ⟨seam a b s,⟨base_in hs hs',base_in hs hs'⟩,by rwa [dev_seam]⟩
theorem Quad.mirror (Q : Quad S a b c d) : Quad S c d b a :=
  ⟨Q.cd,Q.bc.symm,Q.ac.symm,Q.bd.symm,Q.ad.symm,Q.ab.symm,Q.new,
    fun _ ht hb ha => Q.old _ ht ha hb⟩
theorem convex_flip (Q : Quad S a b c d) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) (C : Complex T) (D : Complex U)
    (h : ConvexFour (p a) (p b) (p c) (p d)) :
    distances C p = distances D p ∧
      ∀ P : Finset (Fin n), P.Nonempty → cost C p P = cost D p P := by
  apply (convex_patch C (old.old_pair Q) h).invariant
    (convex_patch D (new.old_pair Q.mirror) h.other)
  · have eq : double (c,a,d) (c,b,d) = double (c,d,b) (c,d,a) := by
      have l : faceSet (c,a,d) = faceSet (c,d,a) :=
        face_eq_of_vertices Q.cd Q.ac.symm Q.ad.symm (by intro i;simp only [Has];tauto)
      have r : faceSet (c,b,d) = faceSet (c,d,b) :=
        face_eq_of_vertices Q.cd Q.bc.symm Q.bd.symm (by intro i;simp only [Has];tauto)
      rw [double,l,r,Set.union_comm];rfl
    rw [← eq]
    exact Q.boundary
  · simp only [double,Set.image_union,face_image]
    exact h.equiv
def incidence (q : Fin n) (T : Finset (Face (Fin n))) : ℕ :=
  (T.filter fun t => Has t q).card
theorem CutPair.less (Q : Quad S a b c d) (old : CutPair T S a b c d)
    (new : CutPair U S c d b a) : incidence a U < incidence a T := by
  obtain ⟨v,w,ne,hv,hw,rfl,l,r⟩ := old
  obtain ⟨t,u,ne',ht,hu,rfl,j,k⟩ := new
  have la := (l.has a).mpr (.inl rfl)
  have ra := (r.has a).mpr (.inr (.inl rfl))
  have ja : ¬ Has t a := by rw [j.has];simp [Q.ac,Q.ad,Q.ab]
  have ka := (k.has a).mpr (.inr (.inr rfl))
  simp [incidence,filter_insert,la,ra,ja,ka,ne,hv,hw,hu]
theorem CutPair.positive (old : CutPair T S a b c d) (new : CutPair U S c d b a)
    (pos : Positive T p) (h : ConvexFour (p a) (p b) (p c) (p d)) : Positive U p := by
  obtain ⟨t,u,_,_,_,rfl,l,r⟩ := new
  intro z hz
  simp only [mem_insert] at hz
  rcases hz with rfl|rfl|e
  · rw [l.area_eq];exact h.2.2.1
  · rw [r.area_eq];exact h.2.2.2
  exact pos _ (old.sub e)
def Sector (T : Finset (Face (Fin n))) (q i j : Fin n) :=
  ∃ t ∈ T, Cyclic t q i j
def SupportVertex (p : Fin n → Plane) (q : Fin n) :=
  ∃ w : Plane, ∀ i, p i ≠ p q → 0 < ⟪w,p i - p q⟫
def TautFan (T : Finset (Face (Fin n))) (p : Fin n → Plane) (q : Fin n) :=
  ∀ i j k, Sector T q i j → Sector T q j k → turn (p i) (p j) (p k) ≤ 0
theorem SupportVertex.wide (h : SupportVertex p q) (l : 0 < turn (p q) (p a) (p b))
    (r : 0 < turn (p q) (p b) (p c)) : 0 < turn (p q) (p a) (p c) := by
  obtain ⟨w,hw⟩ := h
  have ha := hw a (fun e => by rw [e,turn_rotate,turn_refl] at l;exact lt_irrefl _ l)
  have hb := hw b (fun e => by rw [e,turn_refl] at l;exact lt_irrefl _ l)
  have hc := hw c (fun e => by rw [e,turn_refl] at r;exact lt_irrefl _ r)
  apply pos_of_mul_pos_left _ hb.le
  rw [show turn (p q) (p a) (p c) * ⟪w,p b - p q⟫ =
    turn (p q) (p a) (p b) * ⟪w,p c - p q⟫ + turn (p q) (p b) (p c) * ⟪w,p a - p q⟫ by
      simp [turn,cross,PiLp.inner_apply,Fin.sum_univ_two]; ring]
  exact add_pos (mul_pos l hc) (mul_pos r ha)
theorem Polygon.spoke_flip (P : Polygon T) (C : Complex T) (pos : Positive T p)
    (h : SupportVertex p q) (l : Sector T q a b) (r : Sector T q b c)
    (good : 0 < turn (p a) (p b) (p c)) :
    ∃ U, ∃ D : Complex U, Polygon U ∧ Positive U p ∧ incidence q U < incidence q T ∧
      distances C p = distances D p ∧
      ∀ A : Finset (Fin n), A.Nonempty → cost C p A = cost D p A := by
  obtain ⟨t,ht,cy⟩ := r
  obtain ⟨u,hu,cz⟩ := l
  have lt1 : 0 < turn (p q) (p a) (p b) := (pos u hu).trans_eq (cz.area_eq p)
  have lt2 : 0 < turn (p q) (p b) (p c) := (pos t ht).trans_eq (cy.area_eq p)
  have ne : u ≠ t := by
    rintro rfl
    have d := (cy.has a).mp ((cz.has _).mpr (.inr (.inl rfl)))
    have hh := (P.sorted _ hu).ccw cz
    rcases d with d|d|d
    · exact hh.ne d.symm
    · exact hh.next.ne d
    · rw [← d,turn_refl] at good;exact lt_irrefl _ good
  have inte : ¬ Exposed T t q b := fun e => ne (e u hu
    ((cz.has _).mpr (.inl rfl)) ((cz.has _).mpr (.inr (.inr rfl))))
  obtain ⟨U,S,d,pu,Q,old,new⟩ := P.exchange ht cy inte
  have eq : d = a := by
    obtain ⟨v,w,_,_,_,e,_,wcy⟩ := old
    have hw : w ∈ T := by rw [e];simp
    have wu := P.unique hw hu (cyc_dart wcy) (cyc_dart cz.next.next)
    subst w
    have k := (cz.has d).mp ((wcy.has d).mpr (.inr (.inr rfl)))
    exact (k.resolve_left Q.ad.symm).resolve_right Q.bd.symm
  subst d
  have cf : ConvexFour (p q) (p b) (p c) (p a) := by
    refine ⟨lt2,?_,?_,?_⟩
    · rw [turn_rotate];exact lt1
    · rw [turn_rotate];exact good
    · rw [← turn_rotate];exact h.wide lt1 lt2
  have D := Q.connected C (old.old_pair Q) (new.new_pair Q)
  exact ⟨U,D,pu,old.positive new pos cf,old.less Q new,convex_flip Q old new C D cf⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
theorem Polygon.thin {I : Pattern (Fin n)} (P : Polygon I.faces)
    (pos : Positive I.faces p) (h : SupportVertex p q) (bad : I.bad p) :
    ∃ J : Pattern (Fin n), Polygon J.faces ∧ Positive J.faces p ∧
      J.bad p ∧ J.marks = I.marks ∧ TautFan J.faces p q := by
  let : Fintype (Pattern (Fin n)) := Fintype.ofFinite _
  let A := univ.filter (fun K : Pattern (Fin n) => Polygon K.faces ∧
    Positive K.faces p ∧ K.bad p ∧ K.marks = I.marks)
  have hn : A.Nonempty := ⟨I,mem_filter.mpr ⟨mem_univ _,P,pos,bad,rfl⟩⟩
  obtain ⟨J,hj,hm⟩ := exists_min_image A (fun K => incidence q K.faces) hn
  obtain ⟨pu,hp,hb,eq⟩ := (mem_filter.mp hj).2
  refine ⟨J,pu,hp,hb,eq,?_⟩
  intro i j k l r
  by_contra! e
  obtain ⟨U,D,ok,pos',lt,hd,hc⟩ := pu.spoke_flip J.connected hp h l r e
  let L : Pattern (Fin n) := ⟨U,D,J.marks,J.ne⟩
  have lb : L.bad p := by
    change cost D p J.marks < ratio * marked (distances D p) J.marks
    rw [← hc _ J.ne,← hd]
    exact hb
  exact (not_le_of_gt lt) (hm L (mem_filter.mpr ⟨mem_univ _,ok,pos',lb,eq⟩))
theorem ccw_shift (ha : a ≠ q) (hb : b ≠ q) :
    Ccw q a b ↔ shiftIndex q a < shiftIndex q b := by
  refine ⟨shift_lt,?_⟩
  intro h
  rcases ccw_cases ha.symm b with e|e|l|l
  · exact (hb e).elim
  · rw [e] at h;exact (lt_irrefl _ h).elim
  · exact ((not_le_of_gt (shift_lt l)) h.le).elim
  · exact l.next.next
theorem shift_inj (_ha : a ≠ q) (_hb : b ≠ q)
    (e : shiftIndex q a = shiftIndex q b) : a = b := by
  unfold shiftIndex at e
  split_ifs at e <;> omega
theorem arc_lt (h : Ccw q a b) {x : Fin n} :
    Arc a b x ↔ x ≠ q ∧ shiftIndex q a ≤ shiftIndex q x ∧ shiftIndex q x ≤ shiftIndex q b := by
  constructor
  · rintro (rfl|rfl|k)
    · exact ⟨h.ne.symm,le_rfl,(shift_lt h).le⟩
    · exact ⟨h.next.next.ne,(shift_lt h).le,le_rfl⟩
    have d := k.skip h.next
    exact ⟨d.1.next.ne, (shift_lt d.1.next.next).le,(shift_lt d.2.next.next).le⟩
  · rintro ⟨nq,l,r⟩
    rcases l.eq_or_lt with e|e
    · exact .inl (shift_inj nq h.ne.symm e.symm)
    rcases r.eq_or_lt with k|k
    · exact .inr (.inl (shift_inj nq h.next.next.ne k))
    exact .inr (.inr ((((ccw_shift h.ne.symm nq).mpr e).skip
      ((ccw_shift nq h.next.next.ne).mpr k)).2))
theorem arc_le (ha : a ≠ q) (hx : x ≠ q) :
    Arc q a x ↔ shiftIndex q x ≤ shiftIndex q a := by
  constructor
  · rintro (e|rfl|k)
    · exact (hx e).elim
    · exact le_rfl
    · exact (shift_lt k).le
  intro k
  rcases k.eq_or_lt with e|e
  · exact .inr (.inl (shift_inj hx ha e))
  exact .inr (.inr ((ccw_shift hx ha).mpr e))
theorem le_arc (ha : a ≠ q) (hx : x ≠ q) :
    Arc a q x ↔ shiftIndex q a ≤ shiftIndex q x := by
  constructor
  · rintro (rfl|e|k)
    · exact le_rfl
    · exact (hx e).elim
    · exact (shift_lt k.next.next).le
  intro k
  rcases k.eq_or_lt with e|e
  · exact .inl (shift_inj hx ha e.symm)
  exact .inr (.inr ((ccw_shift ha hx).mpr e).next)
def Spoke (T : Finset (Face (Fin n))) (q a : Fin n) : Prop := a ≠ q ∧ Chord T q a
theorem Sector.ccw (h : Sector T q a b) (P : Polygon T) : Ccw q a b := by
  obtain ⟨t,ht,cy⟩ := h
  exact (P.sorted _ ht).ccw cy
theorem Sector.ends (h : Sector T q a b) (P : Polygon T) : Spoke T q a ∧ Spoke T q b := by
  have v := h.ccw P
  obtain ⟨t,ht,cy⟩ := h
  exact ⟨⟨v.ne.symm,cy_chord ht cy⟩,v.next.next.ne,(cy_chord ht cy.next.next).symm⟩
theorem Sector.base (h : Sector T q a b) : Chord T a b := by
  obtain ⟨t,ht,cy⟩ := h
  exact cy_chord ht cy.next
theorem Sector.pos (h : Sector T q a b) (pos : Positive T p) :
    0 < turn (p q) (p a) (p b) := by
  obtain ⟨t,ht,cy⟩ := h
  exact (pos t ht).trans_eq (cy.area_eq _)
theorem Sector.consecutive (h : Sector T q a b) (P : Polygon T) (k : Spoke T q i)
    (l : shiftIndex q a < shiftIndex q i) : shiftIndex q b ≤ shiftIndex q i := by
  by_contra! e
  have v := h.ccw P
  have m := ((ccw_shift v.ne.symm k.1).mpr l).skip ((ccw_shift k.1 v.next.next.ne).mpr e)
  exact P.planar _ _ h.base _ _ k.2.symm m.2 v.next.next
theorem Spoke.before (h : Spoke T q a) (P : Polygon T) (l : Ccw q i a) :
    ∃ x, Sector T q x a := by
  obtain ⟨t,ht,x,(cy : Cyclic t a q x)⟩ := P.filled _ _ h.2.symm _ l.next.next
  exact ⟨_,_,ht,cy.next⟩
theorem Spoke.after (h : Spoke T q a) (P : Polygon T) (l : Ccw q a i) :
    ∃ x, Sector T q a x := by
  obtain ⟨t,ht,x,(cy : Cyclic t q a x)⟩ := P.filled _ _ h.2 _ l
  exact ⟨_,_,ht,cy⟩
theorem face_sector (ht : t ∈ T) (hq : Has t q) : ∃ a b, Cyclic t q a b ∧ Sector T q a b := by
  have k : ∃ a b, Cyclic t q a b := by
    rcases hq with rfl|rfl|rfl
    · exact ⟨_,_,.inl rfl⟩
    · exact ⟨_,_,.inr (.inr rfl)⟩
    · exact ⟨_,_,.inr (.inl rfl)⟩
  obtain ⟨a,b,l⟩ := k
  exact ⟨_,_,l,_,ht,l⟩
structure FirstRay (T : Finset (Face (Fin n))) (q a : Fin n) : Prop where
  edge : Spoke T q a
  least : ∀ i, i ≠ q → shiftIndex q a ≤ shiftIndex q i
theorem Polygon.first (P : Polygon T) (C : Complex T) (q : Fin n) : ∃ a, FirstRay T q a := by
  let S := univ.filter (Spoke T q)
  obtain ⟨t,ht,hh⟩ := C.labels q
  obtain ⟨i,j,_,v⟩ := face_sector (q := q) ht (hh.support (by simp [atom]))
  obtain ⟨a,ha,hm⟩ := exists_min_image S (shiftIndex q)
    ⟨i,mem_filter.mpr ⟨mem_univ _,(v.ends P).1⟩⟩
  have k := (mem_filter.mp ha).2
  refine ⟨_,k,?_⟩
  intro x hx
  by_contra! h
  obtain ⟨u,l⟩ := k.before P ((ccw_shift hx k.1).mpr h)
  exact (not_le_of_gt (shift_lt (l.ccw P))) (hm u (mem_filter.mpr ⟨mem_univ _,(l.ends P).1⟩))
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
theorem in_arc_vertex (C : Complex T) {K : Fin n → Prop} (h : K i) :
    Kept K (vertex C i) := by
  intro j hj
  have e : j = i := by simpa [vertex,atom] using hj
  rwa [e]
theorem within_kept (h : Within t a b) (hx : InFace t x₀.val) : Kept (Arc a b) x₀ :=
  fun i hi => h i (hx.support hi)
theorem side_le (h : Kept (Arc a b) x₀) (k : Kept (Arc b a) x₀) (ne : a ≠ b) :
    ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ x₀.val = seam a b r := by
  obtain ⟨_,_,hx⟩ := x₀.property
  apply hx.pair ne
  intro i hi
  rcases h i hi with e|e|e
  · exact .inl e
  · exact .inr e
  exact ((k i hi).nrev e).elim
theorem Polygon.barrier (P : Polygon T) (C : Complex T) (ab : Chord T a b) (ne : a ≠ b)
    (h : Kept (Arc a b) x₀) (k : Kept (Arc b a) y₀) {s : ℝ}
    (cut : ∀ z : Point T, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → z.val = seam a b r →
      s ≤ intrinsic p x₀ z + intrinsic p z y₀) : s ≤ intrinsic p x₀ y₀ := by
  have aux {x y : Point T} {l : ℝ} (N : Walk p T x y l)
      (hx : Kept (Arc a b) x) (hy : Kept (Arc b a) y) :
      ∃ z : Point T, Kept (Arc a b) z ∧ Kept (Arc b a) z ∧
        intrinsic p x z + intrinsic p z y ≤ l := by
    induction N with
    | stay => exact ⟨_,hx,hy,by rw [(C.weight _).self,zero_add]⟩
    | @step u v w l t ht hu hv M ih =>
      rcases P.sides ab ne ht with e|e
      · obtain ⟨z,hz,kz,le⟩ := ih (within_kept e hv) hy
        refine ⟨z,hz,kz,?_⟩
        have d := C.triangle p u v z
        rw [C.common ht hu hv] at d
        linarith only [d,le]
      · refine ⟨u,hx,within_kept e hu,?_⟩
        rw [(C.weight _).self,zero_add]
        exact (Walk.step t ht hu hv M).cost
  apply C.lower
  intro l N
  obtain ⟨z,hz,kz,le⟩ := aux N h k
  obtain ⟨r,l,u,e⟩ := side_le hz kz ne
  exact (cut _ _ l u e).trans le
theorem unit_projection {A B : Plane} (ne : A ≠ B) :
    ⟪unit A B,B-A⟫ = dist A B := by
  rw [arm_decompose ne,real_inner_smul_right,real_inner_self_eq_norm_sq,unit_norm ne]
  ring
theorem unit_diff {u v w : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : cross u v ≤ 0)
    (l : 0 < cross u w) (r : 0 < cross v w) : ⟪v,w⟫ ≤ ⟪u,w⟫ := by
  rcases h.eq_or_lt with e|e
  · have eq := parallel hu e
    have d : 0 < ⟪u,v⟫ := by
      have hh := r
      conv at hh => rhs;rw [eq]
      rw [show cross (⟪u,v⟫ • u) w = ⟪u,v⟫ * cross u w by simp [cross];ring] at hh
      exact pos_of_mul_pos_left hh l.le
    have he := congrArg norm eq
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos d,hv,hu,mul_one] at he
    rw [← he,one_smul] at eq
    exact (congrArg (fun z => ⟪z,w⟫) eq).le
  have t := real_inner_le_norm u v
  rw [hu,hv,one_mul] at t
  have idn : cross u v * (⟪v,w⟫ - ⟪u,w⟫) =
      cross v w * (⟪u,u⟫ - ⟪u,v⟫) + cross u w * (⟪v,v⟫ - ⟪u,v⟫) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
    simp [cross]; ring
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv,one_pow] at idn
  have he := add_nonneg (mul_nonneg r.le (sub_nonneg.mpr t)) (mul_nonneg l.le (sub_nonneg.mpr t))
  rw [← idn] at he
  exact le_of_not_gt (fun k => (not_le_of_gt (mul_neg_of_neg_of_pos e (sub_pos.mpr k))) he)
theorem sector_ne {A B D : Plane} (h : 0 < turn A B D) : B ≠ D := by
  intro e;rw [e,turn_refl'] at h;exact lt_irrefl _ h
theorem rim_support {A B D Q : Plane} (l : 0 < turn Q A B)
    (r : 0 < turn Q B D) (h : turn A B D ≤ 0) :
    ⟪unit B D,Q-B⟫ ≤ ⟪unit A B,Q-B⟫ := by
  have u := sector_ne l
  have v := sector_ne r
  have m (a b : Plane) (ne : a ≠ b) : 0 < ‖b-a‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm))
  apply unit_diff (unit_norm u) (unit_norm v)
  · rw [show cross (unit A B) (unit B D) =
      ‖B-A‖⁻¹ * (‖D-B‖⁻¹ * turn A B D) by simp [unit,turn,cross];ring]
    exact mul_nonpos_of_nonneg_of_nonpos (m _ _ u).le
      (mul_nonpos_of_nonneg_of_nonpos (m _ _ v).le h)
  · rw [show cross (unit A B) (Q-B) = ‖B-A‖⁻¹ * turn Q A B by simp [unit,turn,cross];ring]
    exact mul_pos (m _ _ u) l
  · rw [show cross (unit B D) (Q-B) = ‖D-B‖⁻¹ * turn Q B D by simp [unit,turn,cross];ring]
    exact mul_pos (m _ _ v) r
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
variable {s : Fin n}
theorem projection_diff (A B X Y : Plane) (ne : A ≠ B) :
    ⟪unit A B,X-A⟫ ≤ ⟪unit A B,Y-A⟫ + dist Y X := by
  have h := real_inner_le_norm (unit A B) (X-Y)
  rw [unit_norm ne,one_mul,← dist_eq_norm,dist_comm] at h
  rw [show X-A = Y-A + (X-Y) by module,inner_add_right]
  exact add_le_add le_rfl h
theorem Kept.seam_left (_C : Complex T) {x : Point T} {r : ℝ} (e : x.val = seam q i r)
    (k : Ccw q a i) : Kept (Arc a q) x := by
  intro u hu
  rw [e] at hu
  by_cases h : u = q
  · exact .inr (.inl h)
  by_cases l : u = i
  · rw [l];exact .inr (.inr k.next)
  exact (hu (by simp [seam,blend,atom,h,l])).elim
structure RimPath (C : Complex T) (p : Fin n → Plane) (q s : Fin n) : Prop where
  poly : Polygon T
  pos : Positive T p
  taut : TautFan T p q
  first : FirstRay T q s
namespace RimPath
variable (R : RimPath C p q s)
include R
theorem linear_lower (e : Sector T q i j) (x : Point T) (hx : Kept (Arc i q) x) :
    distances C p s i + ⟪unit (p i) (p j),dev p x.val - p i⟫ ≤
      intrinsic p (vertex C s) x := by
  induction i using WellFounded.induction (measure (shiftIndex q)).wf generalizing j x with
  | h i ih =>
    have v := e.ccw R.poly
    have ne := sector_ne (e.pos R.pos)
    have hi := (e.ends R.poly).1
    by_cases si : s = i
    · subst i
      rw [(C.dist_weights p).self,zero_add]
      have h := real_inner_le_norm (unit (p s) (p j)) (dev p x.val - p s)
      rw [unit_norm ne,one_mul,← dist_eq_norm,dist_comm] at h
      exact h.trans (by simpa [vertex,dev_atom] using C.short p (vertex C s) x)
    have k : Ccw q s i := (ccw_shift R.first.edge.1 hi.1).mpr
      (lt_of_le_of_ne (R.first.least i hi.1) fun he => si (shift_inj R.first.edge.1 hi.1 he))
    obtain ⟨a,l⟩ := hi.before R.poly k
    have kl := l.ccw R.poly
    apply R.poly.barrier C hi.2 hi.1.symm
      (in_arc_vertex C (.inr (.inr k))) hx
    intro z t ht ht' hz
    have h := ih a (shift_lt kl) l z (Kept.seam_left C hz kl)
    have e1 : distances C p s i ≤ distances C p s a + dist (p a) (p i) := by
      rw [← l.base.distance C]
      exact C.triangle p _ _ _
    have h2 := rim_support (l.pos R.pos) (e.pos R.pos) (R.taut _ _ _ l e)
    have w : dev p z.val - p i = (1-t) • (p q-p i) := by
      rw [hz,dev_seam];unfold interp;module
    have h3 : ⟪unit (p i) (p j),dev p z.val-p i⟫ ≤
        ⟪unit (p a) (p i),dev p z.val-p i⟫ := by
      rw [w,real_inner_smul_right,real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ht')
    rw [show dev p z.val - p a = (dev p z.val - p i) + (p i - p a) by module,
        inner_add_right,unit_projection (sector_ne (l.pos R.pos))] at h
    linarith only [h,h3,e1,projection_diff _ _ (dev p x.val) (dev p z.val) ne,C.short p z x]
theorem edge_sum (e : Sector T q i j) :
    distances C p s i + distances C p i j = distances C p s j := by
  refine le_antisymm ?_ (C.triangle p _ _ _)
  have k := e.ccw R.poly
  have h := R.linear_lower e (vertex C j) (in_arc_vertex C (.inr (.inr k.next)))
  rw [e.base.distance]
  change distances C p s i + ⟪unit (p i) (p j),dev p (atom j)-p i⟫ ≤ distances C p s j at h
  rwa [dev_atom,unit_projection (sector_ne (e.pos R.pos))] at h
theorem along (hi : Spoke T q i) (hj : Spoke T q j)
    (le : shiftIndex q i ≤ shiftIndex q j) :
    distances C p s i + distances C p i j = distances C p s j := by
  induction j using WellFounded.induction (measure (shiftIndex q)).wf with
  | h j ih =>
    rcases le.eq_or_lt with k|k
    · rw [shift_inj hi.1 hj.1 k,(C.dist_weights p).self,add_zero]
    obtain ⟨a,l⟩ := hj.before R.poly ((ccw_shift hi.1 hj.1).mpr k)
    have il : shiftIndex q i ≤ shiftIndex q a := le_of_not_gt fun h =>
      (not_le_of_gt k) (l.consecutive R.poly hi h)
    have h1 := ih a (shift_lt (l.ccw R.poly)) (l.ends R.poly).1 il
    refine le_antisymm ?_ (C.triangle p _ _ _)
    rw [← R.edge_sum l,← h1,add_assoc]
    exact add_le_add le_rfl (C.triangle p _ _ _)
end RimPath
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
variable {s : Fin n} {r : ℝ} {w : Point T}
def OnSide (i j : Fin n) (x : Point T) :=
  ∃ r, 0 ≤ r ∧ r ≤ 1 ∧ x.val = seam i j r
def OnRim (q : Fin n) (x : Point T) :=
  ∃ i j, Sector T q i j ∧ OnSide i j x
theorem OnSide.support (h : OnSide i j x₀) (k : Fin n) (hk : x₀.val k ≠ 0) : k = i ∨ k = j := by
  obtain ⟨r,_,_,e⟩ := h
  by_contra! h
  exact hk (by simp [e,seam,blend,atom,h])
theorem OnSide.beginning (C : Complex T) (i j : Fin n) : OnSide i j (vertex C i) := by
  refine ⟨0,le_rfl,zero_le_one,?_⟩
  funext k;simp [vertex,seam,blend]
theorem OnSide.ending (C : Complex T) (i j : Fin n) : OnSide i j (vertex C j) := by
  refine ⟨1,zero_le_one,le_rfl,?_⟩
  funext k;simp [vertex,seam,blend]
theorem OnSide.common (h : OnSide i j x₀) (k : OnSide i j y₀)
    (C : Complex T) (c : Chord T i j) (p : Fin n → Plane) :
    intrinsic p x₀ y₀ = dist (dev p x₀.val) (dev p y₀.val) := by
  obtain ⟨t,ht,hi,hj⟩ := c
  obtain ⟨r,hr,hr',e⟩ := h
  obtain ⟨s,hs,hs',f⟩ := k
  exact C.common ht (by rw [e];exact hi.seam_in hj hr hr')
    (by rw [f];exact hi.seam_in hj hs hs') _
theorem OnSide.add (h : OnSide i j x₀) (C : Complex T) (c : Chord T i j)
    (p : Fin n → Plane) :
    intrinsic p (vertex C i) x₀ + intrinsic p x₀ (vertex C j) = distances C p i j := by
  rw [(OnSide.beginning C i j).common h C c,h.common (.ending C i j) C c,c.distance]
  obtain ⟨r,l,u,e⟩ := h
  simp only [vertex,dev_atom,e,dev_seam]
  exact interp_between rfl l u
theorem OnSide.collinear (h : OnSide i j x₀) (k : OnSide i j y₀)
    (C : Complex T) (c : Chord T i j) (p : Fin n → Plane) :
    intrinsic p x₀ y₀ = |intrinsic p (vertex C i) x₀ - intrinsic p (vertex C i) y₀| := by
  rw [h.common k C c,(OnSide.beginning C i j).common h C c,(OnSide.beginning C i j).common k C c]
  obtain ⟨r,l,_,e⟩ := h
  obtain ⟨s,m,_,f⟩ := k
  simp only [vertex,dev_atom,e,f,dev_seam]
  have z (r : ℝ) (hr : 0 ≤ r) : dist (p i) (interp (p i) (p j) r) = r * dist (p i) (p j) := by
    simpa only [interp_zero,zero_sub,abs_neg,abs_of_nonneg hr] using interp_dist (p i) (p j) 0 r
  rw [interp_dist,z r l,z s m,← sub_mul,abs_mul,abs_of_nonneg dist_nonneg]
def Via (C : Complex T) (p : Fin n → Plane) (s : Fin n) (x y : Point T) : Prop :=
  intrinsic p (vertex C s) x + intrinsic p x y = intrinsic p (vertex C s) y
theorem Via.trans (h : Via C p s x₀ y₀) (k : Via C p s y₀ w) : Via C p s x₀ w := by
  unfold Via at *
  linarith only [h,k,C.triangle p (vertex C s) x₀ w,C.triangle p x₀ y₀ w]
theorem Via.length (h : Via C p s x₀ y₀) :
    intrinsic p x₀ y₀ = |intrinsic p (vertex C s) x₀ - intrinsic p (vertex C s) y₀| := by
  unfold Via at h
  rw [← h,sub_add_cancel_left,abs_neg,abs_of_nonneg ((C.weight p).nn _ _)]
theorem Via.le (h : Via C p s x₀ y₀) : intrinsic p (vertex C s) x₀ ≤ intrinsic p (vertex C s) y₀ :=
  (le_add_of_nonneg_right ((C.weight p).nn x₀ y₀)).trans_eq h
namespace RimPath
variable (R : RimPath C p q s)
include R
theorem through (l : Sector T q i j) (h : OnSide i j x₀) :
    Via C p s (vertex C i) x₀ ∧ Via C p s x₀ (vertex C j) := by
  have a := R.edge_sum l
  have b := h.add C l.base p
  unfold distances at a b
  unfold Via
  constructor <;> linarith only [a,b,C.triangle p (vertex C s) (vertex C i) x₀,
    C.triangle p (vertex C s) x₀ (vertex C j)]
theorem via_left (h : OnRim q x₀) (k : Spoke T q z) (l : Kept (Arc q z) x₀) :
    Via C p s x₀ (vertex C z) := by
  obtain ⟨i,j,e,hx⟩ := h
  have ij := e.ends R.poly
  rcases le_or_gt (shiftIndex q j) (shiftIndex q z) with le|gt
  · exact (R.through e hx).2.trans (R.along ij.2 k le)
  have no : x₀.val j = 0 := not_ne_iff.mp fun hj => (not_le_of_gt gt)
    ((arc_le k.1 ij.2.1).mp (l _ hj))
  obtain ⟨t,_,mem⟩ := x₀.property
  have eq : x₀ = vertex C i := Subtype.ext (mem.single fun y hy =>
    (hx.support _ hy).resolve_right (by rintro rfl;exact hy no))
  rw [eq] at l ⊢
  exact R.along ij.1 k ((arc_le k.1 ij.1.1).mp (l i (by simp [vertex,atom])))
theorem via_right (h : OnRim q x₀) (k : Spoke T q z) (l : Kept (Arc z q) x₀) :
    Via C p s (vertex C z) x₀ := by
  obtain ⟨i,j,e,hx⟩ := h
  have ij := e.ends R.poly
  rcases le_or_gt (shiftIndex q z) (shiftIndex q i) with le|gt
  · exact Via.trans (R.along k ij.1 le) (R.through e hx).1
  have no : x₀.val i = 0 := not_ne_iff.mp fun hi => (not_le_of_gt gt)
    ((le_arc k.1 ij.1.1).mp (l _ hi))
  obtain ⟨t,_,mem⟩ := x₀.property
  have eq : x₀ = vertex C j := Subtype.ext (mem.single fun y hy =>
    (hx.support _ hy).resolve_left (by rintro rfl;exact hy no))
  rw [eq] at l ⊢
  exact R.along k ij.2 ((le_arc k.1 ij.2.1).mp (l j (by simp [vertex,atom])))
theorem isometry (h : OnRim q x₀) (k : OnRim q y₀) :
    intrinsic p x₀ y₀ = |intrinsic p (vertex C s) x₀ - intrinsic p (vertex C s) y₀| := by
  obtain ⟨i,j,l,u⟩ := h
  obtain ⟨a,b,r,v⟩ := k
  have ij := l.ends R.poly
  have ab := r.ends R.poly
  rcases lt_trichotomy (shiftIndex q i) (shiftIndex q a) with e|e|e
  · have m := R.along ij.2 ab.1 (l.consecutive R.poly ab.1 e)
    exact ((R.through l u).2.trans (Via.trans m (R.through r v).1)).length
  · have ia := shift_inj ij.1.1 ab.1.1 e
    subst a
    have jb := le_antisymm (l.consecutive R.poly ab.2 (shift_lt (r.ccw R.poly)))
      (r.consecutive R.poly ij.2 (shift_lt (l.ccw R.poly)))
    have eq := shift_inj ij.2.1 ab.2.1 jb
    subst b
    have lu := (R.through l u).1
    have lv := (R.through l v).1
    unfold Via at lu lv
    rw [← lu,← lv,add_sub_add_left_eq_sub]
    exact u.collinear v C l.base p
  · have m := R.along ab.2 ij.1 (r.consecutive R.poly ij.1 e)
    rw [(C.weight p).swap x₀ y₀,abs_sub_comm]
    exact ((R.through r v).2.trans (Via.trans m (R.through l u).1)).length
end RimPath
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
variable {s : Fin n} {r : ℝ} {w : Point T}
theorem star_rim (P : Polygon T) (ht : t ∈ T) (hq : Has t q)
    (hx : InFace t x₀.val) (eq : x₀.val q = 0) : OnRim q x₀ := by
  obtain ⟨i,j,cy,e⟩ := face_sector ht hq
  exact ⟨i,j,e,hx.pair (e.ccw P).next.ne fun k hk =>
    ((cy.has k).mp (hx.support hk)).resolve_left (by rintro rfl;exact hk eq)⟩
theorem Spoke.rim (k : Spoke T q i) (P : Polygon T) (C : Complex T) :
    OnRim q (vertex C i) := by
  obtain ⟨t,ht,hq,hi⟩ := k.2
  exact star_rim P ht hq hi.inFace (by simp [vertex,atom,k.1.symm])
theorem OnRim.off (k : OnRim q x₀) (P : Polygon T) : x₀.val q = 0 := by
  obtain ⟨i,j,e,l⟩ := k
  have v := e.ccw P
  exact not_ne_iff.mp fun h => (l.support _ h).elim v.ne v.next.next.ne.symm
theorem Chord.at_length (k : Chord T i j) (C : Complex T) (p : Fin n → Plane)
    (hr : 0 ≤ r) (hr' : r ≤ distances C p i j) :
    ∃ x : Point T, OnSide i j x ∧ intrinsic p (vertex C i) x = r := by
  by_cases z : distances C p i j = 0
  · have eq : r = 0 := by linarith
    exact ⟨vertex C i,.beginning C _ _,by rw [(C.weight _).self,eq]⟩
  have pos := lt_of_le_of_ne ((C.dist_weights p).nn i j) (Ne.symm z)
  let t := r / distances C p i j
  have ht : 0 ≤ t := div_nonneg hr pos.le
  have ht' : t ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using hr')
  obtain ⟨u,hu,hi,hj⟩ := k
  let x : Point T := ⟨seam i j t,u,hu,hi.seam_in hj ht ht'⟩
  have e : OnSide i j x := ⟨_,ht,ht',rfl⟩
  have h : Chord T i j := ⟨u,hu,hi,hj⟩
  refine ⟨x,e,?_⟩
  rw [(OnSide.beginning C i j).common e C h]
  change dist (dev p (atom i)) (dev p (seam i j t)) = r
  have hd := interp_dist (p i) (p j) 0 t
  rw [interp_zero,zero_sub,abs_neg,abs_of_nonneg ht] at hd
  rw [dev_atom,dev_seam,hd,← h.distance C]
  exact div_mul_cancel₀ _ z
namespace RimPath
variable (R : RimPath C p q s)
include R
theorem fill (k : Spoke T q i) (hr : 0 ≤ r) (hr' : r ≤ distances C p s i) :
    ∃ x : Point T, OnRim q x ∧ intrinsic p (vertex C s) x = r := by
  induction i using WellFounded.induction (measure (shiftIndex q)).wf with
  | h i ih =>
    by_cases e : i = s
    · subst i
      rw [(C.dist_weights _).self] at hr'
      exact ⟨_,R.first.edge.rim R.poly C,by rw [(C.weight _).self];exact le_antisymm hr hr'⟩
    have si := (ccw_shift R.first.edge.1 k.1).mpr
      (lt_of_le_of_ne (R.first.least i k.1) fun h => e (shift_inj k.1 R.first.edge.1 h.symm))
    obtain ⟨j,l⟩ := k.before R.poly si
    rcases le_total r (distances C p s j) with lt|lt
    · exact ih j (shift_lt (l.ccw R.poly)) (l.ends R.poly).1 lt
    obtain ⟨x,hx,he⟩ := l.base.at_length C p (sub_nonneg.mpr lt)
      (by linarith only [R.edge_sum l,hr'])
    have v := (R.through l hx).1
    unfold Via at v
    exact ⟨x,⟨j,i,l,hx⟩,by rw [← v,he];unfold distances;ring⟩
theorem projection :
    ∃ f : Point T → Point T, (∀ x, x.val q = 0 → f x = x) ∧ (∀ x, (f x).val q = 0) ∧
      (∀ t ∈ T, Has t q → ∀ x : Point T, InFace t x.val → OnRim q (f x)) ∧
      ∀ t ∈ T, Has t q → ∀ x y : Point T, InFace t x.val → InFace t y.val →
        intrinsic p (f x) (f y) ≤ intrinsic p x y := by
  let S := univ.filter (Spoke T q)
  obtain ⟨i,hi,hm⟩ := exists_max_image S (distances C p s)
    ⟨_,mem_filter.mpr ⟨mem_univ _,R.first.edge⟩⟩
  let g (x : Point T) := min (intrinsic p (vertex C s) x) (distances C p s i)
  have pick (x : Point T) : ∃ y : Point T, (x.val q = 0 → y = x) ∧ y.val q = 0 ∧
      (∀ t ∈ T, Has t q → InFace t x.val → OnRim q y ∧ intrinsic p (vertex C s) y = g x) := by
    by_cases h : x.val q = 0
    · refine ⟨x,fun _ => rfl,h,?_⟩
      intro t ht hq hx
      have rim := star_rim R.poly ht hq hx h
      refine ⟨rim,?_⟩
      obtain ⟨a,b,l,u⟩ := rim
      exact (min_eq_left ((R.through l u).2.le.trans
        (hm b (mem_filter.mpr ⟨mem_univ _,(l.ends R.poly).2⟩)))).symm
    obtain ⟨y,k,e⟩ := R.fill (mem_filter.mp hi).2
      (le_min ((C.weight _).nn (vertex C s) x) ((C.dist_weights p).nn s i)) (min_le_right ..)
    exact ⟨_,fun he => (h he).elim,k.off R.poly,fun _ _ _ _ => ⟨k,e⟩⟩
  choose f hf using pick
  refine ⟨f,fun x => (hf x).1,fun x => (hf x).2.1,fun t ht hq x hx =>
    ((hf x).2.2 _ ht hq hx).1,?_⟩
  intro t ht hq x y hx hy
  obtain ⟨l,le⟩ := (hf x).2.2 _ ht hq hx
  obtain ⟨u,ue⟩ := (hf y).2.2 _ ht hq hy
  rw [R.isometry l u,le,ue]
  unfold g
  have dx := C.triangle p (vertex C s) y x
  have dy := C.triangle p (vertex C s) x y
  rw [(C.weight _).swap y x] at dx
  have nn := (C.weight p).nn x y
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith
end RimPath
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
variable {s : Fin n} {r : ℝ} {w : Point T}
theorem Complex.two_maps (C : Complex T) (p : Fin n → Plane) (f g : Point T → Point T)
    (step : ∀ t ∈ T, ∀ x y : Point T, InFace t x.val → InFace t y.val →
      intrinsic p (f x) (f y) + intrinsic p (g x) (g y) ≤ intrinsic p x y) (x y : Point T) :
    intrinsic p (f x) (f y) + intrinsic p (g x) (g y) ≤ intrinsic p x y := by
  apply C.lower
  intro l N
  induction N with
  | stay => rw [(C.weight p).self,(C.weight p).self,zero_add]
  | @step a b c r t ht ha hb _ ih =>
    have k := add_le_add (C.triangle p (f a) (f b) (f c)) (C.triangle p (g a) (g b) (g c))
    rw [add_add_add_comm] at k
    exact k.trans (add_le_add ((step _ ht _ _ ha hb).trans_eq (C.common ht ha hb p)) ih)
def lclip (q z i : Fin n) : Fin n := if Arc q z i then i else z
def rclip (q z i : Fin n) : Fin n := if Arc q z i then z else i
theorem RimPath.split (R : RimPath C p q s) (k : Spoke T q z) :
    ∃ f g : Point T → Point T, (∀ i, i ≠ q → f (vertex C i) = vertex C (lclip q z i) ∧
      g (vertex C i) = vertex C (rclip q z i)) ∧ ∀ x y,
      intrinsic p (f x) (f y) + intrinsic p (g x) (g y) ≤ intrinsic p x y := by
  obtain ⟨h,fix,off,rim,short⟩ := R.projection
  let L (x : Point T) := Kept (Arc q z) (h x)
  let f (x : Point T) := if L x then h x else vertex C z
  let g (x : Point T) := if L x then vertex C z else h x
  have right (x : Point T) (u : ¬ L x) : Kept (Arc z q) (h x) := by
    obtain ⟨t,ht,hx⟩ := (h x).property
    exact within_kept ((R.poly.sides k.2 k.1.symm ht).resolve_left (fun e => u (within_kept e hx))) hx
  have same (x : Point T) (u : L x) (v : Kept (Arc z q) (h x)) : h x = vertex C z := by
    obtain ⟨t,_,e⟩ := (h x).property
    apply Subtype.ext
    apply e.single
    intro i hi
    have ne : i ≠ q := by rintro rfl;exact hi (off _)
    exact shift_inj ne k.1 (le_antisymm ((arc_le k.1 ne).mp (u _ hi))
      ((le_arc k.1 ne).mp (v _ hi)))
  have left_val (x : Point T) (e : L x) : f x = h x ∧ g x = vertex C z :=
    ⟨ite_eq_left e,ite_eq_left e⟩
  have right_val (x : Point T) (e : Kept (Arc z q) (h x)) : f x = vertex C z ∧ g x = h x := by
    by_cases u : L x
    · exact ⟨(left_val x u).1.trans (same _ u e),(left_val x u).2.trans (same _ u e).symm⟩
    exact ⟨ite_eq_right u,ite_eq_right u⟩
  refine ⟨f,g,?_,C.two_maps p f g ?_⟩
  · intro i ne
    have e : h (vertex C i) = vertex C i := fix _ (by simp [vertex,atom,ne.symm])
    have iff : L (vertex C i) ↔ Arc q z i := by
      unfold L
      rw [e]
      exact ⟨fun l => l i (by simp [vertex,atom]),in_arc_vertex C⟩
    simp only [f,g,iff,e,lclip,rclip]
    split <;> simp
  intro t ht x y hx hy
  by_cases hq : Has t q
  · have rx := rim _ ht hq _ hx
    have ry := rim _ ht hq _ hy
    apply le_trans _ (short _ ht hq _ _ hx hy)
    have bridge (u v : Point T) (ru : OnRim q (h u)) (rv : OnRim q (h v))
        (a : L u) (b : ¬ L v) :
        intrinsic p (f u) (f v) + intrinsic p (g u) (g v) ≤ intrinsic p (h u) (h v) := by
      have e1 := R.via_left ru k a
      have e2 := R.via_right rv k (right _ b)
      have e3 := e1.trans e2
      rw [(left_val u a).1,(left_val u a).2,(right_val v (right _ b)).1,(right_val v (right _ b)).2]
      unfold Via at *
      linarith only [e1,e2,e3]
    by_cases a : L x <;> by_cases b : L y
    · rw [(left_val x a).1,(left_val x a).2,(left_val y b).1,(left_val y b).2,
        (C.weight _).self,add_zero]
    · exact bridge x y rx ry a b
    · rw [(C.weight p).swap (f x),(C.weight p).swap (g x),(C.weight p).swap (h x)]
      exact bridge y x ry rx b a
    · rw [(right_val x (right _ a)).1,(right_val x (right _ a)).2,
        (right_val y (right _ b)).1,(right_val y (right _ b)).2,(C.weight _).self,zero_add]
  have ix := fix x (not_ne_iff.mp fun e => hq (hx.support e))
  have iy := fix y (not_ne_iff.mp fun e => hq (hy.support e))
  rcases R.poly.sides k.2 k.1.symm ht with u|u
  · have a := left_val x (by unfold L;rw [ix];exact within_kept u hx)
    have b := left_val y (by unfold L;rw [iy];exact within_kept u hy)
    rw [a.1,a.2,b.1,b.2,ix,iy,(C.weight _).self,add_zero]
  · have a := right_val x (by rw [ix];exact within_kept u hx)
    have b := right_val y (by rw [iy];exact within_kept u hy)
    rw [a.1,a.2,b.1,b.2,ix,iy,(C.weight _).self,zero_add]
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
variable {s : Fin n} {r : ℝ} {w : Point T}
def HoldsOn (C : Complex T) (p : Fin n → Plane) (A : Finset (Fin n)) :=
  ratio * marked (distances C p) A ≤ cost C p A
def ArcBound (C : Complex T) (p : Fin n → Plane) (i j : Fin n) :=
  ∀ A : Finset (Fin n), A.Nonempty → (∀ x ∈ A, Arc i j x) → HoldsOn C p A
theorem clip_estimate (C : Complex T) (p : Fin n → Plane)
    {A : Finset (Fin n)} (h : A.Nonempty) (q z : Fin n) :
    marked (distances C p) A ≤ marked (distances C p) (A.image (lclip q z)) +
      marked (distances C p) (A.image (rclip q z)) := by
  let W := C.dist_weights p
  let L := A.image (lclip q z)
  let H := A.image (rclip q z)
  have both (i : Fin n) (hi : i ∈ A) : (i ∈ L ∧ z ∈ H) ∨ (z ∈ L ∧ i ∈ H) := by
    have l := mem_image_of_mem (lclip q z) hi
    have r := mem_image_of_mem (rclip q z) hi
    by_cases hz : Arc q z i
    · simp only [lclip,rclip,ite_eq_left hz] at l r; exact .inl ⟨l,r⟩
    · simp only [lclip,rclip,ite_eq_right hz] at l r;exact .inr ⟨l,r⟩
  have sub : A ⊆ L ∪ H := by
    intro i hi
    exact mem_union.mpr ((both i hi).imp And.left And.right)
  have nl : L.Nonempty := h.image _
  have nh : H.Nonempty := h.image _
  by_cases a : A ⊆ L
  · exact (W.ultra.subset_mono h a).trans (le_add_of_nonneg_right (marked_nonneg W nh))
  by_cases b : A ⊆ H
  · exact (W.ultra.subset_mono h b).trans (le_add_of_nonneg_left (marked_nonneg W nl))
  obtain ⟨i,hi,li⟩ := not_subset.mp a
  obtain ⟨j,hj,hj'⟩ := not_subset.mp b
  exact (W.ultra.subset_mono h sub).trans (span_join W.bottle_nn
    ((both _ hi).resolve_left (fun e => li e.1)).1
    ((both _ hj).resolve_right (fun e => hj' e.2)).2)
theorem RimPath.combine (R : RimPath C p q s) (k : Spoke T q z)
    {A : Finset (Fin n)} (h : A.Nonempty) (off : ∀ i ∈ A, i ≠ q)
    (l : HoldsOn C p (A.image (lclip q z))) (r : HoldsOn C p (A.image (rclip q z))) :
    HoldsOn C p A := by
  obtain ⟨f,g,fg,lip⟩ := R.split k
  apply (mul_le_mul_of_nonneg_left (clip_estimate C p h q z) ratio_pos.le).trans
  rw [mul_add]
  apply (add_le_add l r).trans
  apply le_steiner (h.image (vertex C))
  intro B t sub N
  obtain ⟨_,_,u,v,le⟩ := N.project_pair f g lip
  refine le_trans (add_le_add (u.steiner_le (C.weight p).nn ?_)
    (v.steiner_le (C.weight p).nn ?_)) le
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [← (fg i (off _ hi)).1]
    exact mem_image_of_mem _ (sub (mem_image_of_mem _ hi))
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [← (fg i (off _ hi)).2]
    exact mem_image_of_mem _ (sub (mem_image_of_mem _ hi))
theorem RimPath.initial (R : RimPath C p q s)
    (localBound : ∀ i j, Sector T q i j → ArcBound C p i j) (k : Spoke T q z)
    (A : Finset (Fin n)) (h : A.Nonempty)
    (range : ∀ i ∈ A, i ≠ q ∧ shiftIndex q i ≤ shiftIndex q z) : HoldsOn C p A := by
  induction z using WellFounded.induction (measure (shiftIndex q)).wf generalizing A with
  | h z ih =>
    by_cases e : z = s
    · subst z
      have sub (x : Fin n) (hx : x ∈ A) : x = s :=
        shift_inj (range _ hx).1 k.1 (le_antisymm (range _ hx).2 (R.first.least _ (range _ hx).1))
      have eq : A = {s} := by
        obtain ⟨i,hi⟩ := h
        exact eq_singleton_iff_unique_mem.mpr ⟨(sub i hi) ▸ hi,sub⟩
      subst A
      unfold HoldsOn marked
      rw [span_singleton (C.dist_weights p).bottle_nn,mul_zero]
      exact Pattern.nonneg ⟨T,C,_,singleton_nonempty s⟩ p
    have sz := (ccw_shift R.first.edge.1 k.1).mpr
      (lt_of_le_of_ne (R.first.least z k.1) fun h => e (shift_inj k.1 R.first.edge.1 h.symm))
    obtain ⟨i,l⟩ := k.before R.poly sz
    have ik := (l.ends R.poly).1
    have lt := shift_lt (l.ccw R.poly)
    apply R.combine ik h (fun x hx => (range _ hx).1)
    · apply ih i lt ik _ (h.image _)
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      by_cases ji : Arc q i j
      · rw [lclip,ite_eq_left ji]
        exact ⟨(range _ hj).1,(arc_le ik.1 (range _ hj).1).mp ji⟩
      · rw [lclip,ite_eq_right ji]
        exact ⟨ik.1,le_rfl⟩
    apply localBound _ _ l _ (h.image _)
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    by_cases ji : Arc q i j
    · rw [rclip,ite_eq_left ji];exact Arc.start _ _
    rw [rclip,ite_eq_right ji]
    exact (arc_lt (l.ccw R.poly)).mpr ⟨(range _ hj).1,
      (lt_of_not_ge (fun e => ji ((arc_le ik.1 (range _ hj).1).mpr e))).le,(range _ hj).2⟩
theorem RimPath.excludes (R : RimPath C p q s)
    (localBound : ∀ i j, Sector T q i j → ArcBound C p i j)
    (A : Finset (Fin n)) (h : A.Nonempty) (off : q ∉ A) : HoldsOn C p A := by
  let S := univ.filter (Spoke T q)
  obtain ⟨z,hz,hm⟩ := exists_max_image S (shiftIndex q)
    ⟨_,mem_filter.mpr ⟨mem_univ _,R.first.edge⟩⟩
  have k := (mem_filter.mp hz).2
  apply R.initial localBound k _ h
  intro i hi
  have ne : i ≠ q := by rintro rfl;exact off hi
  refine ⟨ne,?_⟩
  by_contra! h
  obtain ⟨x,l⟩ := k.after R.poly ((ccw_shift k.1 ne).mpr h)
  exact (not_le_of_gt (shift_lt (l.ccw R.poly))) (hm x (mem_filter.mpr ⟨mem_univ _,(l.ends R.poly).2⟩))
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
variable {s : Fin n} {r : ℝ} {w : Point T}
theorem Arc.inter (h : Arc a b i) (k : Arc b a i) : i = a ∨ i = b := by
  rcases h with e|e|e
  · exact .inl e
  · exact .inr e
  · exact (k.nrev e).elim
theorem Polygon.compress_arc (P : Polygon T) (C : Complex T) (p : Fin n → Plane)
    (h : Ccw q a b) (c : Chord T a b) :
    ∃ F : Compression n, Retention F (Arc a b) C p ∧
      ∀ i, Arc a b i → F.rep (F.code i) = i := by
  let S := univ.erase a
  obtain ⟨z,hz,hm⟩ := exists_max_image S (shiftIndex a)
    ⟨q,mem_erase.mpr ⟨h.ne,mem_univ _⟩⟩
  have za := (mem_erase.mp hz).1
  have bz := (ccw_shift h.next.ne.symm za).mpr
    ((shift_lt h.next).trans_le (hm q (mem_erase.mpr ⟨h.ne,mem_univ _⟩)))
  obtain ⟨F,(r : Run F b z b)⟩ := compress_run bz.next.ne (Arc.start b z)
  have both (i : Fin n) (l : Arc a b i) (u : Arc b z i) : i = b := bz.next.next.intersection l u
  have union (i : Fin n) : Arc a b i ∨ Arc b z i := by
    by_cases k : Arc a b i
    · exact .inl k
    have e := arc_other h.next.ne k
    exact .inr ((arc_lt bz).mpr ⟨e.next.ne,(shift_lt e.next.next).le,
      hm _ (mem_erase.mpr ⟨e.next.ne,mem_univ _⟩)⟩)
  have fix (i) (hi : Arc a b i) : F.rep (F.code i) = i := by
    by_cases k : Arc b z i
    · exact (r.inward k).trans (both _ hi k).symm
    exact r.exterior (arc_other bz.next.ne k)
  have rep (i : Fin F.k) : Arc a b (F.rep i) := by
    rcases union (F.rep i) with e|e
    · exact e
    have fe := r.inward e
    rw [F.section_eq] at fe
    rw [fe];exact Arc.stop _ _
  refine ⟨F,Projects.exact_keep ?_ C rep fix p,fix⟩
  intro t ht
  rcases P.sides c h.next.ne ht with k|k
  · exact ⟨t,ht,fun i hi => ⟨_,hi,k _ hi,rfl⟩⟩
  obtain ⟨u,hu,ua,ub⟩ := c
  refine ⟨u,hu,?_⟩
  intro i hi
  rcases union i with l|l
  · rcases l.inter (k _ hi) with rfl|rfl
    · exact ⟨_,ua,Arc.start _ _,rfl⟩
    · exact ⟨_,ub,Arc.stop _ _,rfl⟩
  · exact ⟨_,ub,Arc.stop _ _,(r.label l).symm⟩
theorem OnSide.kept (h : OnSide a b x₀) : Kept (Arc a b) x₀ := by
  intro i hi
  exact (h.support _ hi).imp_right Or.inl
theorem retract_chord (C : Complex T) (p : Fin n → Plane) (c : Chord T a b) (ne : a ≠ b) :
    ∃ f : Point T → Point T, (∀ x, Kept (Arc a b) x → f x = x) ∧
    (∀ x, Kept (Arc b a) x → OnSide a b (f x)) ∧
    ∀ x y, Kept (Arc b a) x → Kept (Arc b a) y → intrinsic p (f x) (f y) ≤ intrinsic p x y := by
  let g (x : Point T) := min (intrinsic p (vertex C a) x) (distances C p a b)
  have pick (x : Point T) : ∃ y : Point T, (Kept (Arc a b) x → y = x) ∧
      (Kept (Arc b a) x → OnSide a b y ∧ intrinsic p (vertex C a) y = g x) := by
    by_cases h : Kept (Arc a b) x
    · refine ⟨x,fun _ => rfl,?_⟩
      intro k
      have l : OnSide a b x := side_le h k ne
      refine ⟨l,(min_eq_left ?_).symm⟩
      exact (le_add_of_nonneg_right ((C.weight _).nn x (vertex C b))).trans_eq (l.add C c p)
    obtain ⟨y,u,v⟩ := c.at_length C p
      (le_min ((C.weight _).nn (vertex C a) x) ((C.dist_weights p).nn a b)) (min_le_right ..)
    exact ⟨y,fun k => (h k).elim,fun _ => ⟨u,v⟩⟩
  choose f hf using pick
  refine ⟨f,fun x => (hf _).1,fun x hx => ((hf x).2 hx).1,?_⟩
  intro x y hx hy
  obtain ⟨l,le⟩ := (hf x).2 hx
  obtain ⟨u,ue⟩ := (hf y).2 hy
  rw [l.collinear u C c,le,ue,abs_le]
  have dx := C.triangle p (vertex C a) y x
  have dy := C.triangle p (vertex C a) x y
  rw [(C.weight _).swap y x] at dx
  have nn := (C.weight p).nn x y
  unfold g
  simp only [min_def]
  split_ifs <;> constructor <;> linarith
theorem Projects.face_cost (h : Projects F T K) (P : Polygon T) (C : Complex T)
    (ht : t ∈ T) (hx : InFace t x₀.val) (hy : InFace t y₀.val) (p : Fin n → Plane) :
    intrinsic (F.placed p) (h.mapPoint P C x₀) (h.mapPoint P C y₀) =
      dist (dev (F.placed p) (spread F.code x₀.val)) (dev (F.placed p) (spread F.code y₀.val)) := by
  obtain ⟨u,hu,g⟩ := (plain F C).inside P h ht
  exact (h.connected P C).common hu (g _ hx) (g _ hy) _
theorem Retention.lip_chord (h : Retention F (Arc a b) C p) (P : Polygon T)
    (c : Chord T a b) (ne : a ≠ b) :
    ∃ f : Point T → Point (quotientFaces F T (Arc a b)),
      (∀ i, f (vertex C (F.rep i)) = vertex (h.proj.connected P C) i) ∧
      ∀ x y, intrinsic (F.placed p) (f x) (f y) ≤ intrinsic p x y := by
  obtain ⟨k,fix,side,lip⟩ := retract_chord C p c ne
  let f := h.proj.mapPoint P C ∘ k
  have D := h.proj.connected P C
  have step (t : Face (Fin n)) (ht : t ∈ T) (x y : Point T)
      (hx : InFace t x.val) (hy : InFace t y.val) :
      intrinsic (F.placed p) (f x) (f y) ≤ dist (Surface.dev p x.val) (Surface.dev p y.val) := by
    unfold f
    simp only [Function.comp_apply]
    rcases P.sides c ne ht with e|e
    · have l := within_kept e hx
      have r := within_kept e hy
      rw [fix x l,fix y r,h.proj.face_cost P C ht hx hy,h.dev l,h.dev r]
    have l := within_kept e hx
    have r := within_kept e hy
    have ka := side x l
    have kb := side y r
    obtain ⟨u,hu,ha,hb⟩ := c
    have mem (z : Point T) (km : OnSide a b z) : InFace u z.val := by
      obtain ⟨s,h1,h2,e⟩ := km
      rw [e];exact ha.seam_in hb h1 h2
    rw [h.proj.face_cost P C hu (mem _ ka) (mem _ kb),h.dev ka.kept,h.dev kb.kept]
    exact (C.short p _ _).trans ((lip _ _ l r).trans_eq (C.common ht hx hy p))
  refine ⟨f,?_,?_⟩
  · intro i
    rw [show f (vertex C (F.rep i)) = h.proj.mapPoint P C (vertex C (F.rep i)) from
      congrArg (h.proj.mapPoint P C) (fix _ (in_arc_vertex C (h.reps i)))]
    exact Subtype.ext ((spread_atom _ _).trans (by rw [F.section_eq];rfl))
  intro x y
  apply C.lower
  intro l N
  induction N with
  | stay => exact ((D.weight _).self _).le
  | @step x y z r t ht hx hy _ ih =>
    exact (D.triangle _ (f x) (f y) (f z)).trans (add_le_add (step _ ht _ _ hx hy) ih)
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset
open scoped Classical
variable {n : ℕ} {a b c d e i j x y : Fin n} {T U S : Finset (Face (Fin n))}
  {t u : Face (Fin n)}
variable {F : Compression n} {K : Fin n → Prop} {p : Fin n → Plane}
open scoped RealInnerProductSpace
variable {C : Complex T} {q z : Fin n} {x₀ y₀ : Point T}
variable {s : Fin n} {r : ℝ} {w : Point T}
theorem Polygon.subarc (P : Polygon T) (C : Complex T) (pos : Positive T p)
    (ih : ∀ k < n, ¬ (polygons.family k).fails) (sec : Sector T q a b) :
    ArcBound C p a b := by
  obtain ⟨F,h,fix⟩ := P.compress_arc C p (sec.ccw P) sec.base
  have D := h.proj.connected P C
  have good : AllMarks (intrinsic (F.placed p)) (vertex D) := by
    have ass : Assembly polygons n (intrinsic (F.placed p)) (vertex D) := by
      rcases le_or_gt F.k 2 with sm|large
      · exact .small (D.weight _) (D.triangle _) _ (by simpa using sm)
      exact polygon_assembly F.smaller (h.proj.polygon P large) D
        (h.oriented P (fun t ht => (pos t ht).le) large) ⟨0,by omega⟩
    exact ass.good ih
  obtain ⟨f,verts,lip⟩ := h.lip_chord P sec.base (sec.ccw P).next.ne
  intro A ha within
  have sub := remove_cap (C.weight p) (D.weight (F.placed p)) (v := vertex C)
    f lip F.rep (h.reverse D) verts good (ha.image F.code)
  have he : (A.image F.code).image F.rep = A := by
    rw [image_image,show A.image (F.rep ∘ F.code) = A.image id from
      image_congr (fun i hi => fix i (within i hi)),image_id]
  rw [he] at sub
  exact sub
theorem support_of_max (p : Fin n → Plane) (o : Plane)
    (h : ∀ i, dist o (p i) ≤ dist o (p q)) : SupportVertex p q := by
  refine ⟨o - p q,?_⟩
  intro i hi
  have idn := norm_sub_sq_real (o - p q) (p i - p q)
  rw [sub_sub_sub_cancel_right] at idn
  have le := h i
  rw [dist_eq_norm,dist_eq_norm] at le
  have lt := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi))
  nlinarith only [idn,lt,le,norm_nonneg (o - p i)]
theorem unmarked_extreme {I : Pattern (Fin n)} (P : Polygon I.faces)
    (pos : Positive I.faces p) (ih : ∀ k < n, ¬ (polygons.family k).fails)
    (bad : I.bad p) (h : SupportVertex p q) : q ∈ I.marks := by
  by_contra off
  obtain ⟨J,U,hp,hb,eq,taut⟩ := P.thin pos h bad
  obtain ⟨a,first⟩ := U.first J.connected q
  have R : RimPath J.connected p q a := ⟨U,hp,taut,first⟩
  exact (not_le_of_gt hb) (R.excludes (fun _ _ => U.subarc J.connected hp ih) J.marks J.ne
    (by rwa [eq]))
theorem polygon_bounded (ih : ∀ k < n, ¬ (polygons.family k).fails) :
    (polygons.family n).bounded := by
  refine ⟨2,?_⟩
  intro I p ok bad hn
  obtain ⟨J,ho,hb,_,hs,_,pos⟩ := polygon_regular_counterexample ih ok bad
  obtain ⟨i,hi⟩ := J.ne
  obtain ⟨j,hj⟩ := polygons.anchor (I := J) ho
  obtain ⟨q,_,hm⟩ := exists_max_image univ (fun x => dist (p i) (p x)) ⟨i,mem_univ i⟩
  have h : ∀ x, dist (p i) (p x) ≤ dist (p i) (p q) := fun x => hm x (mem_univ x)
  have mark := unmarked_extreme ho.1.1 pos ih hb (support_of_max p (p i) h)
  have bound : dist (p i) (p q) ≤ 1 :=
    (J.connected.develop p _ _).trans ((J.diameter p hi mark).trans (hs.le.trans hn))
  rw [← dist_zero_right,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)]
  intro k
  change dist (p k) 0 ≤ 2
  rw [← hj,dist_comm]
  exact (dist_triangle_left _ _ (p i)).trans (by linarith only [h j,h k,bound])
theorem polygons_no_failure (n : ℕ) : ¬ (polygons.family n).fails := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro bad
    obtain ⟨I,p,ok,hb,st,flat⟩ := polygons.final_failure (polygon_bounded ih) bad
    exact (not_le_of_gt hb) ((polygons_collapse n I p ok st flat).good ih I.marks I.ne)
theorem Polygon.all_marks (P : Polygon T) (C : Complex T) (o : Oriented T p) :
    AllMarks (intrinsic p) (vertex C) := by
  intro A ha
  let i := ha.choose
  have ass := polygon_assembly (Nat.lt_succ_self n) P C o i
  exact ass.good (fun k _ => polygons_no_failure k) A ha
end GilbertPollak.Surface
end
noncomputable section
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
theorem hull_rotate (h : X ∈ hull3 A B D) : X ∈ hull3 B D A := by
  obtain ⟨i,j,hi,hj,hij,rfl⟩ := h
  exact ⟨j,1-i-j,hj,by linarith,by linarith,by unfold mix3;module⟩
theorem hull_seam {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (D : Plane) :
    interp A B t ∈ hull3 A B D :=
  ⟨t,0,ht,le_rfl,by linarith,by simp [mix3,interp]⟩
theorem hull_area (A B D : Plane) (x y : ℝ) :
    turn A B (mix3 A B D x y) = y * turn A B D := by
  simp [turn,cross,mix3];ring
theorem hull_right_area (A B D : Plane) (x y : ℝ) :
    turn A (mix3 A B D x y) D = x * turn A B D := by
  simp [turn,cross,mix3];ring
structure EmptyTri (W : Finset Plane) (A B D : Plane) : Prop where
  first : A ∈ W
  second : B ∈ W
  third : D ∈ W
  pos : 0 < turn A B D
  clear : ∀ X ∈ W, X ∈ hull3 A B D → X = A ∨ X = B ∨ X = D
theorem EmptyTri.next (h : EmptyTri W A B D) : EmptyTri W B D A := by
  refine ⟨h.second,h.third,h.first,by rw [← turn_rotate];exact h.pos,?_⟩
  intro X hx hx'
  have := h.clear X hx (hull_rotate (hull_rotate hx'))
  tauto
theorem EmptyTri.open_edge (h : EmptyTri W A B D) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (m : interp A B t ∈ W) :
    interp A B t = A ∨ interp A B t = B := by
  rcases h.clear _ m (hull_seam ht ht' D) with e|e|e
  · exact .inl e
  · exact .inr e
  have pos := h.pos
  rw [← e,interp,turn_split,turn_refl,turn_refl'] at pos
  simp at pos
theorem EmptyTri.across (h : EmptyTri W A B D) (out : ∃ E ∈ W, 0 < turn B A E) :
    ∃ E, EmptyTri W B A E := by
  let S := W.filter (fun E => 0 < turn B A E)
  obtain ⟨e,he,hp⟩ := out
  obtain ⟨Z,hz,hm⟩ := exists_min_image S (turn B A) ⟨_,mem_filter.mpr ⟨he,hp⟩⟩
  obtain ⟨mem,pos⟩ := mem_filter.mp hz
  refine ⟨Z,h.second,h.first,mem,pos,?_⟩
  rintro X hx ⟨i,j,hi,hj,hij,rfl⟩
  rcases hj.eq_or_lt with z|z
  · subst j
    rw [show mix3 B A Z i 0 = interp A B (1-i) by unfold mix3 interp;module] at hx ⊢
    rcases h.open_edge (by linarith) (by linarith) hx with e|e
    · exact .inr (.inl e)
    · exact .inl e
  have l := hm _ (mem_filter.mpr ⟨hx,by rw [hull_area];exact mul_pos z pos⟩)
  rw [hull_area] at l
  have ge := le_of_mul_le_mul_right ((one_mul _).trans_le l) pos
  have eq : j = 1 := by linarith
  have e : i = 0 := by linarith
  exact .inr (.inr (by simp [mix3,e,eq]))
theorem initial_triangle (ha : A ∈ W) (out : ∃ B ∈ W, ∃ D ∈ W, 0 < turn A B D) :
    ∃ B D, EmptyTri W A B D := by
  let S := (W ×ˢ W).filter fun z => 0 < turn A z.1 z.2
  obtain ⟨b,hb,d,hd,pos⟩ := out
  have hn : S.Nonempty := ⟨(b,d),mem_filter.mpr ⟨mem_product.mpr ⟨hb,hd⟩,pos⟩⟩
  obtain ⟨⟨B,D⟩,h,hm⟩ := exists_min_image S (fun z => turn A z.1 z.2) hn
  have m : (B,D) ∈ W ×ˢ W ∧ 0 < turn A B D := mem_filter.mp h
  obtain ⟨u,v⟩ := mem_product.mp m.1
  refine ⟨B,D,ha,u,v,m.2,?_⟩
  rintro X hx ⟨i,j,hi,hj,hij,rfl⟩
  have pos := m.2
  rcases hj.eq_or_lt with z|z
  · subst j
    rcases hi.eq_or_lt with e|e
    · exact .inl (by simp [mix3,← e])
    have l : turn A B D ≤ turn A (mix3 A B D i 0) D :=
      hm (_,D) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,v⟩,by
        change 0 < turn A (mix3 A B D i 0) D
        rw [hull_right_area];exact mul_pos e pos⟩)
    rw [hull_right_area] at l
    have ge := le_of_mul_le_mul_right ((one_mul _).trans_le l) pos
    exact .inr (.inl (by simp [mix3,show i = 1 by linarith]))
  have l : turn A B D ≤ turn A B (mix3 A B D i j) :=
    hm (B,_) (mem_filter.mpr ⟨mem_product.mpr ⟨u,hx⟩,by
      change 0 < turn A B (mix3 A B D i j)
      rw [hull_area];exact mul_pos z pos⟩)
  rw [hull_area] at l
  have ge := le_of_mul_le_mul_right ((one_mul _).trans_le l) pos
  exact .inr (.inr (by simp [mix3,show i = 0 by linarith,show j = 1 by linarith]))
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
def Supported (W : Finset Plane) (Y : Plane) :=
  ∀ A B, 0 < turn A B Y → ∃ E ∈ W, 0 < turn A B E
structure Padding (P W : Finset Plane) (R : ℝ) : Prop where
  sites : P ⊆ W
  far : ∀ i ∈ W, i ∉ P → 3 * R ≤ ‖i‖
  surround : ∀ X, ‖X‖ ≤ R → Supported W X
  initial : ∀ X ∈ P, ‖X‖ ≤ R → ∃ B D, EmptyTri W X B D
theorem coord_le (X : Plane) (i : Fin 2) : |X i| ≤ ‖X‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le X i
def outerA (M : ℝ) : Plane := !₂[-M,-M]
def outerB (M : ℝ) : Plane := !₂[3*M,-M]
def outerD (M : ℝ) : Plane := !₂[-M,3*M]
theorem surrounded {M : ℝ} (m : 0 < M) (l : ‖X‖ < M) :
    0 < turn (outerA M) (outerB M) (outerD M) ∧
    0 < turn (outerA M) (outerB M) X ∧
    0 < turn (outerB M) (outerD M) X ∧
    0 < turn (outerD M) (outerA M) X := by
  obtain ⟨x₀,x₁⟩ := abs_lt.mp ((coord_le X 0).trans_lt l)
  obtain ⟨y₀,y₁⟩ := abs_lt.mp ((coord_le X 1).trans_lt l)
  have f : turn (outerA M) (outerB M) (outerD M) = 16*M*M := by
    norm_num [turn,cross,outerA,outerB,outerD];ring
  have g : turn (outerA M) (outerB M) X = 4*M*(X 1+M) := by
    norm_num [turn,cross,outerA,outerB];ring_nf;simp
  have h : turn (outerB M) (outerD M) X = 4*M*(2*M-X 0-X 1) := by
    norm_num [turn,cross,outerB,outerD];ring
  have k : turn (outerD M) (outerA M) X = 4*M*(X 0+M) := by
    norm_num [turn,cross,outerA,outerD];ring
  rw [f,g,h,k]
  exact ⟨by positivity,mul_pos (by positivity) (by linarith),
    mul_pos (by positivity) (by linarith),mul_pos (by positivity) (by linarith)⟩
theorem padding (P : Finset Plane) (hR : 0 ≤ R) : ∃ W, Padding P W R := by
  let M := 4 * R + 1
  have mp : 0 < M := by unfold M;linarith
  have rm : R < M := by unfold M;linarith
  let W := insert (outerA M) (insert (outerB M) (insert (outerD M) P))
  have sub : P ⊆ W := by intro x hx;simp [W,hx]
  have a : outerA M ∈ W := by simp [W]
  have b : outerB M ∈ W := by simp [W]
  have d : outerD M ∈ W := by simp [W]
  refine ⟨W,sub,?_,?_,?_⟩
  · intro i hi h
    have le : 3 * R ≤ M := by unfold M;linarith
    simp only [W,mem_insert] at hi
    rcases hi with rfl|rfl|rfl|k
    · exact le.trans (by simpa [outerA,abs_of_pos mp] using coord_le (outerA M) 0)
    · exact le.trans (by simpa [outerB,abs_of_pos mp] using coord_le (outerB M) 1)
    · exact le.trans (by simpa [outerD,abs_of_pos mp] using coord_le (outerD M) 0)
    · exact (h k).elim
  · intro X l A B he
    obtain ⟨u,v,w,z⟩ := surrounded mp (l.trans_lt rm)
    have hx := hull_of_turns u v.le w.le z.le
    by_contra! no
    have nn (x : Plane) (h : x ∈ W) : 0 ≤ turn B A x := by
      rw [turn_swap];exact neg_nonneg.mpr (no _ h)
    have h := hull_left hx B A (nn _ a) (nn _ b) (nn _ d)
    rw [turn_swap] at h;linarith
  intro X hx l
  exact initial_triangle (sub hx) ⟨_,a,_,b,by
    rw [turn_rotate];exact (surrounded mp (l.trans_lt rm)).2.1⟩
def sendHome (P : Finset Plane) (A X : Plane) : Plane := if X ∈ P then X else A
theorem Padding.lip (h : Padding P W R) (ha : A ∈ P) (bound : ∀ Y ∈ P, ‖Y‖ ≤ R)
    (hx : X ∈ W) (hy : Y ∈ W) :
    dist (sendHome P A X) (sendHome P A Y) ≤ dist X Y := by
  have helper (x y : Plane) (l : x ∈ P) (m : y ∈ W) (k : y ∉ P) : dist x A ≤ dist x y := by
    have e := dist_triangle x 0 A
    have f := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_left] at e
    rw [dist_zero_right,dist_zero_right,dist_comm y x] at f
    linarith only [e,f,h.far _ m k,bound _ ha,bound _ l]
  unfold sendHome
  split_ifs with x y y
  · exact le_rfl
  · exact helper _ _ x hy y
  · rw [dist_comm,dist_comm X];exact helper _ _ y hx x
  · rw [dist_self];exact dist_nonneg
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}
def slot (a i : Fin n) : Fin (n+1) :=
  ⟨if i ≤ a then i.val else i.val+1,by split <;> omega⟩
def fresh (a : Fin n) : Fin (n+1) := ⟨a.val+1,by omega⟩
theorem slot_mono (a : Fin n) : StrictMono (slot a) := by
  intro i j ij
  simp only [slot,Fin.mk_lt_mk]
  split_ifs <;> omega
theorem slot_fresh (a i : Fin n) : slot a i ≠ fresh a := by
  simp only [slot,fresh,ne_eq,Fin.mk.injEq]
  split <;> omega
theorem insert_cases (a : Fin n) (i : Fin (n+1)) :
    i = fresh a ∨ ∃ j, i = slot a j := by
  rcases lt_trichotomy i.val (a.val+1) with l|l|l
  · right
    refine ⟨⟨i.val,by omega⟩,?_⟩
    apply Fin.ext
    simp only [slot,Fin.le_def]
    split <;> omega
  · exact .inl (Fin.ext l)
  right
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  apply Fin.ext
  simp only [slot,Fin.le_def]
  split <;> omega
theorem slot_ccw (a i j k : Fin n) :
    Ccw (slot a i) (slot a j) (slot a k) ↔ Ccw i j k := by
  simp only [Ccw,(slot_mono a).lt_iff_lt]
theorem slot_new (a i j : Fin n) :
    Ccw (slot a i) (slot a j) (fresh a) ↔ i ≠ j ∧ (j = a ∨ Ccw i j a) := by
  simp only [Ccw,slot,fresh,Fin.mk_lt_mk]
  split_ifs <;> omega
def Consecutive (a b : Fin n) := a ≠ b ∧ ∀ x, ¬ Ccw a x b
theorem Consecutive.fresh_left (_h : Consecutive a b) : Consecutive (slot a a) (fresh a) := by
  refine ⟨slot_fresh _ _,?_⟩
  intro k hk
  rcases insert_cases a k with rfl|⟨i,rfl⟩
  · exact hk.next.ne rfl
  rcases ((slot_new _ _ _).mp hk).2 with e|e
  · subst i;exact hk.ne rfl
  exact e.next.next.ne rfl
theorem Consecutive.fresh_right (h : Consecutive a b) : Consecutive (fresh a) (slot a b) := by
  refine ⟨(slot_fresh _ _).symm,?_⟩
  intro k hk
  rcases insert_cases a k with rfl|⟨i,rfl⟩
  · exact hk.ne rfl
  rcases ((slot_new _ _ _).mp hk.next).2 with e|e
  · exact h.1 e.symm
  exact h.2 _ e.next.next
theorem Consecutive.ear (h : Consecutive a b) :
    Ccw (slot a b) (slot a a) (fresh a) :=
  (slot_new ..).mpr ⟨h.1.symm,.inl rfl⟩
theorem Consecutive.old_witness (h : Consecutive a b)
    (k : Ccw (slot a i) (slot a j) (fresh a)) :
    (i = b ∧ j = a) ∨ ∃ x, Ccw i j x := by
  obtain ⟨ne,e|e⟩ := (slot_new ..).mp k
  · subst j
    rcases ccw_cases h.1 i with w|w|w|w
    · exact (ne w).elim
    · exact .inl ⟨w,rfl⟩
    · exact (h.2 _ w).elim
    · exact .inr ⟨b,w.next⟩
  exact .inr ⟨_,e⟩
theorem SortedFace.slot_map (h : SortedFace t) (a : Fin n) :
    SortedFace (faceMap (slot a) t) := ⟨slot_mono a h.1,slot_mono a h.2⟩
theorem Cyclic.face_map {m : ℕ} (cy : Cyclic t a b c) (f : Fin n → Fin m) :
    Cyclic (faceMap f t) (f a) (f b) (f c) := by
  rcases cy with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
theorem chord_types (cy : Cyclic t a b c) (hi : Has t i) (hj : Has t j) (ne : i ≠ j) :
    SameSide a b i j ∨ SameSide b c i j ∨ SameSide c a i j := by
  rw [cy.has] at hi hj
  unfold SameSide
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | contradiction | simp
theorem adjacent_safe (h : Consecutive a b) (ij : SameSide a b i j) :
    ∀ x y, ¬ (Ccw i x j ∧ Ccw j y i) := by
  rintro x y ⟨l,r⟩
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.2 x l
  · exact h.2 y r
theorem adjacent_filled (h : Consecutive a b) (ij : SameSide a b i j)
    (e : Ccw i j x) : i = a ∧ j = b := by
  rcases ij with l|⟨rfl,rfl⟩
  · exact l
  · exact (h.2 _ e.next).elim
theorem alternating_flip (h : Ccw a x b) (k : Ccw b y a) : Ccw x b y ∧ Ccw y a x := by
  unfold Ccw at *
  omega
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}
variable {v : Face (Fin (n+1))} {r s : Fin (n+1)}
def addEar (T : Finset (Face (Fin n))) (a : Fin n) (v : Face (Fin (n+1))) :=
  insert v (T.image (faceMap (slot a)))
structure Ear (T : Finset (Face (Fin n))) (a b : Fin n) (v : Face (Fin (n+1))) : Prop where
  poly : Polygon T
  edge : Chord T a b
  next : Consecutive a b
  sorted : SortedFace v
  tri : Cyclic v (slot a b) (slot a a) (fresh a)
namespace Ear
variable (H : Ear T a b v)
include H
theorem types (k : Chord (addEar T a v) r s) (ne : r ≠ s) :
    SameSide (slot a a) (fresh a) r s ∨ SameSide (fresh a) (slot a b) r s ∨
      ∃ i j, Chord T i j ∧ r = slot a i ∧ s = slot a j := by
  obtain ⟨w,hw,hr,hs⟩ := k
  rcases mem_insert.mp hw with e|e
  · subst w
    rcases chord_types H.tri hr hs ne with f|f|f
    · rcases f with ⟨l,u⟩|⟨l,u⟩
      · exact .inr (.inr ⟨_,_,H.edge.symm,l,u⟩)
      · exact .inr (.inr ⟨_,_,H.edge,l,u⟩)
    · exact .inl f
    · exact .inr (.inl f)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp e
  obtain ⟨i,hi,ei⟩ := hr.of_map
  obtain ⟨j,hj,ej⟩ := hs.of_map
  exact .inr (.inr ⟨_,_,⟨_,hu,hi,hj⟩,ei.symm,ej.symm⟩)
theorem no_cross (rs : Chord (addEar T a v) r s) {x y : Fin (n+1)}
    (xy : Chord (addEar T a v) x y) (l : Ccw r x s) (k : Ccw s y r) : False := by
  obtain ⟨w,z⟩ := alternating_flip l k
  rcases H.types rs l.next.next.ne.symm with e|e|⟨i,j,h,rfl,rfl⟩
  · exact adjacent_safe H.next.fresh_left e _ _ ⟨l,k⟩
  · exact adjacent_safe H.next.fresh_right e _ _ ⟨l,k⟩
  rcases H.types xy w.next.next.ne.symm with e|e|⟨a,b,t,rfl,rfl⟩
  · exact adjacent_safe H.next.fresh_left e _ _ ⟨w,z⟩
  · exact adjacent_safe H.next.fresh_right e _ _ ⟨w,z⟩
  exact H.poly.planar _ _ h _ _ t ((slot_ccw ..).mp l) ((slot_ccw ..).mp k)
theorem border_old (k : Chord T i j) {x : Fin (n+1)}
    (l : Ccw (slot a i) (slot a j) x) : Border (addEar T a v) (slot a i) (slot a j) := by
  have help (u : Fin n) (cc : Ccw i j u) : Border (addEar T a v) (slot a i) (slot a j) := by
    obtain ⟨t,ht,c,(cy : Cyclic t i j c)⟩ := H.poly.filled _ _ k _ cc
    exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ ht),cyc_dart (cy.face_map _)⟩
  rcases insert_cases a x with rfl|⟨u,rfl⟩
  · rcases H.next.old_witness l with ⟨rfl,rfl⟩|⟨u,cc⟩
    · exact ⟨_,mem_insert_self ..,cyc_dart H.tri⟩
    · exact help _ cc
  exact help _ ((slot_ccw ..).mp l)
theorem polygon : Polygon (addEar T a v) := by
  refine ⟨?_,fun _ _ h _ _ k => H.no_cross h k,?_⟩
  · intro w hw
    rcases mem_insert.mp hw with e|e
    · rw [e];exact H.sorted
    obtain ⟨t,ht,rfl⟩ := mem_image.mp e
    exact (H.poly.sorted _ ht).slot_map a
  intro i j ij x h
  rcases H.types ij h.ne with e|e|⟨r,s,k,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := adjacent_filled H.next.fresh_left e h
    exact ⟨_,mem_insert_self ..,cyc_dart H.tri.next⟩
  · obtain ⟨rfl,rfl⟩ := adjacent_filled H.next.fresh_right e h
    exact ⟨_,mem_insert_self ..,cyc_dart H.tri.next.next⟩
  exact H.border_old k h
end Ear
def Enlarges {m : ℕ} (T : Finset (Face (Fin n))) (U : Finset (Face (Fin m)))
    (f : Fin n → Fin m) : Prop := ∀ t ∈ T, faceMap f t ∈ U
variable {m : ℕ} {U : Finset (Face (Fin m))} {f : Fin n → Fin m}
def Enlarges.send (H : Enlarges T U f) (x : Point T) : Point U :=
  ⟨spread f x.val,by
    obtain ⟨t,ht,hx⟩ := x.property
    exact ⟨_,H _ ht,hx.spread_mem f⟩⟩
theorem Enlarges.walk (H : Enlarges T U f) {p : Fin n → Plane} {q : Fin m → Plane}
    (keep : ∀ i, q (f i) = p i) {x y : Point T} {l : ℝ} (N : Walk p T x y l) :
    Walk q U (H.send x) (H.send y) l := by
  have e (x : Point T) : dev q (H.send x).val = dev p x.val :=
    (spread_dev f q _).trans (by rw [show q ∘ f = p by exact funext keep])
  induction N with
  | stay => exact .stay _
  | @step x y z r t ht hx hy _ ih =>
    rw [← e x,← e y]
    exact .step _ (H t ht) (hx.spread_mem f) (hy.spread_mem f) ih
theorem Ear.complex (H : Ear T a b v) (C : Complex T) : Complex (addEar T a v) := by
  have E : Enlarges T (addEar T a v) (slot a) :=
    fun t ht => mem_insert_of_mem (mem_image_of_mem _ ht)
  have old (i : Fin n) : (E.send (vertex C i)).val = atom (slot a i) := spread_atom _ _
  have access (x : Point (addEar T a v)) : ∃ y : Point T, ∃ l,
      Walk 0 (addEar T a v) x (E.send y) l := by
    obtain ⟨w,hw,hx⟩ := x.property
    rcases mem_insert.mp hw with e|e
    · subst w
      refine ⟨vertex C a,_,direct _ _ (mem_insert_self ..) hx ?_⟩
      rw [old];exact Has.inFace ((H.tri.has _).mpr (.inr (.inl rfl)))
    obtain ⟨t,ht,rfl⟩ := mem_image.mp e
    refine ⟨vertex C t.1,_,direct _ _ (E t ht) hx ?_⟩
    rw [old];exact InFace.first (faceMap (slot a) t)
  constructor
  · intro i
    rcases insert_cases a i with rfl|⟨u,rfl⟩
    · exact ⟨_,mem_insert_self ..,Has.inFace ((H.tri.has _).mpr (.inr (.inr rfl)))⟩
    · exact (old u) ▸ (E.send (vertex C u)).property
  intro x y
  obtain ⟨u,_,l⟩ := access x
  obtain ⟨w,_,r⟩ := access y
  obtain ⟨_,N⟩ := C.connected u w
  exact ⟨_,(l.join (E.walk (q := 0) (fun _ => rfl) N)).join r.reverse⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}
theorem triangle_mesh : Polygon ({(0,1,2)} : Finset (Face (Fin 3))) := by
  refine ⟨?_,?_,?_⟩
  · intro t h
    rw [mem_singleton.mp h]
    exact ⟨by decide,by decide⟩
  · intro i j _ x y _ l r
    have d := alternating_flip l r
    have a := l.ne
    have b := l.next.ne
    have c := l.next.next.ne
    have e := r.ne
    have f := r.next.ne
    have g := d.1.next.next.ne
    omega
  · intro i j _ k h
    have cy := SortedFace.cyclic (t := (0,1,2)) ⟨by decide,by decide⟩
      (a := i) (b := j) (c := k)
    have mem (x : Fin 3) : Has (0,1,2) x := by fin_cases x <;> simp [Has]
    exact ⟨_,mem_singleton_self _,cyc_dart (cy (mem _) (mem _) (mem _) h)⟩
theorem triangle_complex : Complex ({(0,1,2)} : Finset (Face (Fin 3))) := by
  constructor
  · intro i
    exact ⟨_,mem_singleton_self _,Has.inFace (by fin_cases i <;> simp [Has])⟩
  intro x y
  obtain ⟨t,ht,hx⟩ := x.property
  obtain ⟨u,hu,hy⟩ := y.property
  rw [mem_singleton.mp ht] at hx
  rw [mem_singleton.mp hu] at hy
  exact ⟨_,direct _ _ (mem_singleton_self _) hx hy⟩
structure Sheet (W : Finset Plane) where
  n : ℕ
  faces : Finset (Face (Fin n))
  mesh : Polygon faces
  conn : Complex faces
  p : Fin n → Plane
  empty : ∀ t ∈ faces, EmptyTri W (p t.1) (p t.2.1) (p t.2.2)
namespace Sheet
abbrev Space (L : Sheet W) := Point L.faces
abbrev Dst (L : Sheet W) : L.Space → L.Space → ℝ := intrinsic L.p
abbrev atLabel (L : Sheet W) : Fin L.n → L.Space := vertex L.conn
def loc (L : Sheet W) (x : L.Space) := dev L.p x.val
theorem label_loc (L : Sheet W) (i : Fin L.n) : L.loc (L.atLabel i) = L.p i :=
  dev_atom _ _
theorem cyclic (L : Sheet W) {t : Face (Fin L.n)} (ht : t ∈ L.faces) {i j k : Fin L.n}
    (cy : Cyclic t i j k) : EmptyTri W (L.p i) (L.p j) (L.p k) := by
  rcases cy with rfl|rfl|rfl
  · exact L.empty _ ht
  · exact (L.empty _ ht).next.next
  · exact (L.empty _ ht).next
theorem positive (L : Sheet W) : Positive L.faces L.p := fun _ h => (L.empty _ h).pos
theorem site (L : Sheet W) (i : Fin L.n) : L.p i ∈ W := by
  obtain ⟨t,ht,k⟩ := L.conn.labels i
  have v := L.empty _ ht
  rcases k.support (i := i) (by simp [atom]) with eq|eq|eq
  · rw [eq];exact v.first
  · rw [eq];exact v.second
  · rw [eq];exact v.third
theorem vertex_of_site (L : Sheet W) (x : L.Space) (hx : L.loc x ∈ W) :
    ∃ i, x = L.atLabel i := by
  obtain ⟨t,ht,v⟩ := x.property
  have w := (L.empty _ ht).clear _ hx (InFace.hull (a := t.1) (b := t.2.1) (c := t.2.2) v L.p)
  have pick (i : Fin L.n) (hi : Has t i) (e : L.loc x = L.p i) : x = L.atLabel i := by
    exact Subtype.ext (L.positive.regular t ht v hi.inFace (e.trans (dev_atom _ _).symm))
  rcases w with e|e|e
  · exact ⟨_,pick _ (.inl rfl) e⟩
  · exact ⟨_,pick _ (.inr (.inl rfl)) e⟩
  · exact ⟨_,pick _ (.inr (.inr rfl)) e⟩
theorem start (h : EmptyTri W A B D) : ∃ L : Sheet W, ∃ x : L.Space, L.loc x = A := by
  let f : Fin 3 → Plane := ![A,B,D]
  have e : ∀ t ∈ ({(0,1,2)} : Finset (Face (Fin 3))), EmptyTri W (f t.1) (f t.2.1) (f t.2.2) := by
    intro t ht
    rw [mem_singleton.mp ht];exact h
  let L : Sheet W := ⟨_,_,triangle_mesh,triangle_complex,f,e⟩
  exact ⟨L,L.atLabel 0,L.label_loc 0⟩
end Sheet
structure Extension (L M : Sheet W) where
  index : Fin L.n → Fin M.n
  carry : Enlarges L.faces M.faces index
  loc : ∀ i, M.p (index i) = L.p i
variable {L M N : Sheet W}
namespace Extension
def refl (L : Sheet W) : Extension L L := ⟨id,fun _ ht => ht,fun _ => rfl⟩
def thenExt (f : Extension L M) (g : Extension M N) : Extension L N :=
  ⟨g.index ∘ f.index,fun t ht => g.carry _ (f.carry t ht),
    fun i => (g.loc _).trans (f.loc i)⟩
abbrev send (f : Extension L M) := f.carry.send
theorem then_send (f : Extension L M) (g : Extension M N) (x : L.Space) :
    (f.thenExt g).send x = g.send (f.send x) :=
  Subtype.ext (spread_comp f.index g.index x.val).symm
theorem refl_send (x : L.Space) : (refl L).send x = x := Subtype.ext (spread_id x.val)
theorem place (f : Extension L M) (x : L.Space) : M.loc (f.send x) = L.loc x :=
  (spread_dev f.index M.p x.val).trans (by rw [show M.p ∘ f.index = L.p from funext f.loc];rfl)
theorem short (f : Extension L M) (x y : L.Space) :
    M.Dst (f.send x) (f.send y) ≤ L.Dst x y :=
  L.conn.lower fun _ h => (f.carry.walk f.loc h).cost
end Extension
theorem fresh_placement (a : Fin n) (p : Fin n → Plane) (E : Plane) :
    ∃ p' : Fin (n+1) → Plane, (∀ i, p' (slot a i) = p i) ∧ p' (fresh a) = E := by
  let p' (i : Fin (n+1)) :=
    if h : ∃ j, i = slot a j then p h.choose else E
  refine ⟨p',?_,?_⟩
  · intro i
    have h : ∃ j, slot a i = slot a j := ⟨i,rfl⟩
    rw [show p' (slot a i) = p h.choose from dite_eq_left h]
    exact congrArg p ((slot_mono a).injective h.choose_spec).symm
  · exact dite_eq_right (by rintro ⟨j,e⟩;exact slot_fresh a j e.symm)
theorem Sheet.attach (L : Sheet W) {a b : Fin L.n} (k : Chord L.faces a b)
    (con : Consecutive a b) (h : EmptyTri W (L.p b) (L.p a) E) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ d, Sector M.faces (f.index b) (f.index a) d := by
  obtain ⟨v,hv,cy⟩ := con.ear.canon
  have e : Ear L.faces a b v := ⟨L.mesh,k,con,hv,cy⟩
  obtain ⟨p',keep,new⟩ := fresh_placement a L.p E
  have empty : ∀ t ∈ addEar L.faces a v, EmptyTri W (p' t.1) (p' t.2.1) (p' t.2.2) := by
    intro t ht
    rcases mem_insert.mp ht with eq|eq
    · subst t
      have g : EmptyTri W (p' (slot a b)) (p' (slot a a)) (p' (fresh a)) := by
        rwa [keep,keep,new]
      rcases cy with rfl|rfl|rfl
      · exact g
      · exact g.next
      · exact g.next.next
    obtain ⟨t,hprev,rfl⟩ := mem_image.mp eq
    simp only [faceMap,keep]
    exact L.empty _ hprev
  let M : Sheet W := ⟨_,_,e.polygon,e.complex L.conn,p',empty⟩
  let f : Extension L M := ⟨slot a,fun _ ht => mem_insert_of_mem (mem_image_of_mem _ ht),keep⟩
  exact ⟨M,f,fresh a,v,mem_insert_self ..,cy⟩
theorem Sheet.beyond (L : Sheet W) {a b c : Fin L.n} (h : Sector L.faces a b c)
    (sup : Supported W Y) (out : turn (L.p a) (L.p b) Y < 0) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ d, Sector M.faces (f.index b) (f.index a) d := by
  by_cases k : ∃ i, Ccw a i b
  · obtain ⟨i,hi⟩ := k
    obtain ⟨t,ht,d,(cy : Cyclic t b a d)⟩ :=
      L.mesh.filled _ _ (h.ends L.mesh).1.2.symm _ hi.next.next
    exact ⟨L,.refl L,d,t,ht,cy⟩
  obtain ⟨t,ht,cy⟩ := h
  have e := L.cyclic ht cy
  obtain ⟨D,g⟩ := e.across (sup _ _ (by rw [turn_swap];exact neg_pos.mpr out))
  exact L.attach (cy_chord ht cy) ⟨((L.mesh.sorted _ ht).ccw cy).ne,fun i l => k ⟨_,l⟩⟩ g
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {n : ℕ} {a b c d e i j x y : Fin n} {T : Finset (Face (Fin n))}
  {t u : Face (Fin n)} {C : Complex T} {p : Fin n → Plane}
def clockwiseGap (W : Finset Plane) (X A B : Plane) :=
  W.filter fun D => turn X A D < 0 ∧ turn X D B < 0
theorem turn_quad (X A B D E : Plane) :
    turn X A D * turn X B E = turn X A B * turn X D E + turn X A E * turn X B D := by
  simp [turn,cross];ring
theorem clockwise_less_left (h : turn X A B < 0) (e : D ∈ W)
    (l : turn X A D < 0) (r : turn X D B < 0) :
    (clockwiseGap W X D B).card < (clockwiseGap W X A B).card := by
  apply card_lt_card
  have sub : clockwiseGap W X D B ⊆ clockwiseGap W X A B := by
    intro Y hy
    obtain ⟨m,u,v⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨m,?_,v⟩
    have le := add_pos (mul_pos_of_neg_of_neg l v) (mul_pos_of_neg_of_neg h u)
    rw [← turn_quad] at le
    exact neg_of_mul_pos_left le r.le
  exact (ssubset_iff_of_subset sub).mpr
    ⟨D,mem_filter.mpr ⟨e,l,r⟩,fun k => by simpa [turn_refl'] using (mem_filter.mp k).2.1⟩
theorem clockwise_less_right (h : turn X A B < 0) (e : D ∈ W)
    (l : turn X A D < 0) (r : turn X D B < 0) :
    (clockwiseGap W X A D).card < (clockwiseGap W X A B).card := by
  apply card_lt_card
  have sub : clockwiseGap W X A D ⊆ clockwiseGap W X A B := by
    intro Y hy
    obtain ⟨m,u,v⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨m,u,?_⟩
    have le := add_pos (mul_pos_of_neg_of_neg u r) (mul_pos_of_neg_of_neg h v)
    rw [← turn_quad] at le
    exact neg_of_mul_pos_right le l.le
  exact (ssubset_iff_of_subset sub).mpr
    ⟨D,mem_filter.mpr ⟨e,l,r⟩,fun k => by simpa [turn_refl'] using (mem_filter.mp k).2.2⟩
def exitCount (W : Finset Plane) (X Y A B : Plane) : ℕ :=
  if X = A then (clockwiseGap W A B Y).card else (clockwiseGap W B Y A).card
theorem smaller_exit (h : EmptyTri W B A D) (bad : turn A B Y < 0)
    (onBase : turn A B X = 0)
    (next : (turn A D X = 0 ∧ turn A D Y < 0) ∨ (turn D B X = 0 ∧ turn D B Y < 0)) :
    (turn A D X = 0 ∧ turn A D Y < 0 ∧ exitCount W X Y A D < exitCount W X Y A B) ∨
    (turn D B X = 0 ∧ turn D B Y < 0 ∧ exitCount W X Y D B < exitCount W X Y A B) := by
  have neg : turn A B D < 0 := by rw [turn_swap];exact neg_neg_of_pos h.pos
  have ne : A ≠ B := by
    intro e
    rw [e,turn_rotate,turn_refl] at neg
    exact lt_irrefl _ neg
  obtain ⟨t,xt⟩ := on_line ne onBase
  rcases next with ⟨zero,f⟩|⟨zero,f⟩
  · refine .inl ⟨zero,f,?_⟩
    have d : 0 < turn A D B := by rw [← turn_rotate];exact h.pos
    have eq := zero
    rw [xt,interp,turn_split,turn_refl,mul_zero,zero_add] at eq
    have et := (mul_eq_zero.mp eq).resolve_right d.ne'
    rw [xt,et,interp_zero,exitCount,exitCount,ite_eq_left rfl,ite_eq_left rfl]
    exact clockwise_less_left bad h.third neg f
  · refine .inr ⟨zero,f,?_⟩
    have d : 0 < turn D B A := by rw [turn_rotate];exact h.pos
    have eq := zero
    rw [xt,interp,turn_split,turn_refl',mul_zero,add_zero] at eq
    have et : t = 1 := by linarith only [(mul_eq_zero.mp eq).resolve_right d.ne']
    have bd : B ≠ D := (sector_ne h.next.pos).symm
    rw [xt,et,interp_one,exitCount,exitCount,ite_eq_right bd,ite_eq_right ne.symm]
    rw [turn_rotate] at bad neg f
    exact clockwise_less_right bad h.third f neg
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}
def Blocks (A B X Y : Plane) := turn A B X = 0 ∧ turn A B Y < 0
def Enters (A B D X Y : Plane) :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ interp X Y t ∈ hull3 A B D
theorem turn_near (h : 0 ≤ turn A B X) (k : ¬ Blocks A B X Y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ turn A B (interp X Y t) := by
  rcases h.eq_or_lt with e|e
  · have l : 0 ≤ turn A B Y := le_of_not_gt fun h => k ⟨e.symm,h⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [interp,turn_split,← e,mul_zero,zero_add]
    exact mul_nonneg (le_of_lt (show 0 < t from ht)) l
  have hc : Continuous (fun t => turn A B (interp X Y t)) := by
    simp only [interp,turn_split];fun_prop
  have pos : 0 < turn A B (interp X Y 0) := by rwa [interp_zero]
  exact ((hc.tendsto 0).eventually (lt_mem_nhds pos)).mono
    (fun _ h => le_of_lt h) |>.filter_mono nhdsWithin_le_nhds
theorem enters_of_clear (h : 0 < turn A B D) (mem : X ∈ hull3 A B D)
    (l : ¬ Blocks A B X Y) (m : ¬ Blocks B D X Y) (r : ¬ Blocks D A X Y) : Enters A B D X Y := by
  have a := turn_near (hull_left mem A B (turn_refl _ _).ge (turn_refl' _ _).ge h.le) l
  have b := turn_near (hull_left mem B D (by rw [← turn_rotate];exact h.le)
    (turn_refl _ _).ge (turn_refl' _ _).ge) m
  have d := turn_near (hull_left mem D A (turn_refl' _ _).ge (by rw [turn_rotate];exact h.le)
    (turn_refl _ _).ge) r
  have nz : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have on : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ha,hb,hd,ht,ht'⟩ := (a.and (b.and (d.and (nz.and on)))).exists
  exact ⟨t,ht,ht'.le,hull_of_turns h ha hb hd⟩
structure AtFace (L : Sheet W) (x : L.Space) (a b c : Fin L.n) : Prop where
  sector : Sector L.faces a b c
  inside : InFace (a,b,c) x.val
theorem Sheet.some_face (L : Sheet W) (x : L.Space) : ∃ a b c, AtFace L x a b c := by
  obtain ⟨t,ht,hx⟩ := x.property
  exact ⟨t.1,t.2.1,t.2.2,⟨t,ht,.inl rfl⟩,hx⟩
namespace AtFace
theorem rotate (h : AtFace L x a b c) : AtFace L x b c a := by
  obtain ⟨⟨t,ht,k⟩,m⟩ := h
  refine ⟨⟨t,ht,k.next⟩,m.move ?_⟩
  intro i hi
  have e : i = a ∨ i = b ∨ i = c := m.support hi
  change i = b ∨ i = c ∨ i = a
  tauto
theorem empty (h : AtFace L x a b c) : EmptyTri W (L.p a) (L.p b) (L.p c) := by
  obtain ⟨t,ht,k⟩ := h.sector
  exact L.cyclic ht k
theorem hull (h : AtFace L x a b c) : L.loc x ∈ hull3 (L.p a) (L.p b) (L.p c) :=
  h.inside.hull L.p
theorem segment (h : AtFace L x a b c) (hx : turn (L.p a) (L.p b) (L.loc x) = 0) :
    OnSide a b x := by
  obtain ⟨i,j,hi,hj,hij,e⟩ := h.inside
  have eu : L.loc x = mix3 (L.p a) (L.p b) (L.p c) i j := by
    rw [Sheet.loc,e,dev_blend];rfl
  rw [eu,hull_area] at hx
  have z := (mul_eq_zero.mp hx).resolve_right h.empty.pos.ne'
  subst j
  refine ⟨i,hi,by linarith,?_⟩
  rw [e]
  funext k;simp [seam,blend]
theorem through (h : AtFace L x a b c) (m : Y ∈ hull3 (L.p a) (L.p b) (L.p c)) :
    ∃ y : L.Space, L.loc y = Y ∧ L.Dst x y = dist (L.loc x) Y := by
  obtain ⟨t,ht,cy⟩ := h.sector
  have toT (z : Fin L.n → ℝ) (hz : InFace (a,b,c) z) : InFace t z :=
    hz.move (fun i hi => (cy.has i).mpr (hz.support hi))
  rw [← face_image L.p a b c] at m
  obtain ⟨z,hz,rfl⟩ := m
  let y : L.Space := ⟨z,t,ht,toT z hz⟩
  exact ⟨y,rfl,L.conn.common (x := x) (y := y) ht (toT _ h.inside) (toT z hz) L.p⟩
theorem across (h : AtFace L x a b c) (sup : Supported W Y)
    (k : Blocks (L.p a) (L.p b) (L.loc x) Y) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ d, AtFace M (f.send x) (f.index b) (f.index a) d := by
  obtain ⟨M,f,d,sec⟩ := L.beyond h.sector sup k.2
  obtain ⟨r,l,u,e⟩ := h.segment k.1
  refine ⟨M,f,d,sec,?_⟩
  change InFace _ (spread f.index x.val)
  rw [e,seam,spread_blend]
  apply (show InFace (f.index a,f.index b,f.index b) (seam (f.index a) (f.index b) r)
    from base_in l u).move
  intro i hi
  have t : i = f.index a ∨ i = f.index b ∨ i = f.index b :=
    InFace.support (base_in l u : InFace (f.index a,f.index b,f.index b)
      (seam (f.index a) (f.index b) r)) hi
  change i = f.index b ∨ i = f.index a ∨ i = d
  tauto
end AtFace
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}
def Advances (L : Sheet W) (x : L.Space) (Y : Plane) :=
  ∃ M : Sheet W, ∃ f : Extension L M, ∃ y : M.Space, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    M.loc y = interp (L.loc x) Y t ∧ M.Dst (f.send x) y = dist (L.loc x) (M.loc y)
theorem Advances.pull (f : Extension L M) (h : Advances M (f.send x) Y) : Advances L x Y := by
  obtain ⟨N,g,y,t,ht,h1,e,l⟩ := h
  exact ⟨N,f.thenExt g,y,t,ht,h1,by rwa [f.place] at e,by rw [f.then_send,l,f.place]⟩
theorem AtFace.advances (h : AtFace L x a b c) (k : Enters (L.p a) (L.p b) (L.p c) (L.loc x) Y) :
    Advances L x Y := by
  obtain ⟨t,ht,h1,v⟩ := k
  obtain ⟨y,e,w⟩ := h.through v
  exact ⟨L,Extension.refl L,y,t,ht,h1,e,by rw [Extension.refl_send,w,e]⟩
theorem AtFace.blocked (h : AtFace L x a b c) (denied : ¬ Advances L x Y) :
    Blocks (L.p a) (L.p b) (L.loc x) Y ∨ Blocks (L.p b) (L.p c) (L.loc x) Y ∨
    Blocks (L.p c) (L.p a) (L.loc x) Y := by
  by_contra! no
  exact denied (h.advances (enters_of_clear h.empty.pos h.hull no.1 no.2.1 no.2.2))
theorem AtFace.pass (sup : Supported W Y) (h : AtFace L x a b c)
    (k : Blocks (L.p a) (L.p b) (L.loc x) Y) : Advances L x Y := by
  suffices aux : ∀ n : ℕ, ∀ (L : Sheet W) (x : L.Space) (a b c : Fin L.n),
      AtFace L x a b c → Blocks (L.p a) (L.p b) (L.loc x) Y →
      exitCount W (L.loc x) Y (L.p a) (L.p b) = n → Advances L x Y from
    aux _ L x a b c h k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S z i j l face block eq
    obtain ⟨U,f,d,u⟩ := face.across sup block
    have old : Blocks (U.p (f.index i)) (U.p (f.index j)) (U.loc (f.send z)) Y := by
      rwa [f.loc,f.loc,f.place]
    have ec : exitCount W (U.loc (f.send z)) Y (U.p (f.index i)) (U.p (f.index j)) = n := by
      rwa [f.loc,f.loc,f.place]
    apply Advances.pull f
    by_contra no
    have other := (u.blocked no).resolve_left (fun v => by
      have neg := v.2
      rw [turn_swap] at neg
      linarith only [neg,old.2])
    rcases smaller_exit u.empty old.2 old.1 other with ⟨e,lt,rank⟩|⟨e,lt,rank⟩
    · exact no (ih _ (rank.trans_eq ec) _ _ _ _ _ u.rotate ⟨e,lt⟩ rfl)
    exact no (ih _ (rank.trans_eq ec) _ _ _ _ _ u.rotate.rotate ⟨e,lt⟩ rfl)
theorem Sheet.advance (L : Sheet W) (x : L.Space) (sup : Supported W Y) :
    Advances L x Y := by
  obtain ⟨a,b,c,h⟩ := L.some_face x
  by_contra no
  rcases h.blocked no with e|e|e
  · exact no (h.pass sup e)
  · exact no (h.rotate.pass sup e)
  · exact no (h.rotate.rotate.pass sup e)
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}
theorem hull_compact (A B D : Plane) : IsCompact (hull3 A B D) := by
  let f := fun t : ℝ × ℝ => mix3 A B D t.1 t.2
  have hc : Continuous f := by unfold f mix3;fun_prop
  have eq : hull3 A B D = f '' delta := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hy,hxy,rfl⟩
      exact ⟨(x,y),⟨hx,hy,hxy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy,hxy⟩,rfl⟩
      exact ⟨x,y,hx,hy,hxy,rfl⟩
  rw [eq]
  exact delta_compact.image hc
theorem ordered_distance (X Y : Plane) {s t : ℝ} (l : 0 ≤ s) (r : s ≤ t) :
    dist X (interp X Y s) + dist (interp X Y s) (interp X Y t) = dist X (interp X Y t) := by
  have d (r : ℝ) (hr : 0 ≤ r) : dist X (interp X Y r) = r * dist X Y := by
    simpa only [interp_zero,zero_sub,abs_neg,abs_of_nonneg hr] using interp_dist X Y 0 r
  rw [d _ l,d _ (l.trans r),interp_dist,abs_of_nonpos (sub_nonpos.mpr r)]
  ring
def Reach (L : Sheet W) (x : L.Space) (Y : Plane) (t : ℝ) :=
  t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ M : Sheet W, ∃ f : Extension L M, ∃ z : M.Space,
    M.loc z = interp (L.loc x) Y t ∧ M.Dst (f.send x) z ≤ dist (L.loc x) (M.loc z)
theorem Reach.zero (L : Sheet W) (x : L.Space) (Y : Plane) : Reach L x Y 0 :=
  ⟨⟨le_rfl,zero_le_one⟩,L,.refl L,x,(interp_zero ..).symm,by
    rw [Extension.refl_send,dist_self];exact ((L.conn.weight _).self _).le⟩
def Seen (L : Sheet W) (x : L.Space) (Y : Plane) (u : ↥W × ↥W × ↥W) :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ M : Sheet W, ∃ f : Extension L M, ∃ z : M.Space,
    M.loc z = interp (L.loc x) Y t ∧ M.Dst (f.send x) z ≤ dist (L.loc x) (M.loc z) ∧
    ∃ a b c, AtFace M z a b c ∧ M.p a = u.1.val ∧ M.p b = u.2.1.val ∧ M.p c = u.2.2.val
def timesIn (L : Sheet W) (x : L.Space) (Y : Plane) (u : ↥W × ↥W × ↥W) :=
  Set.Icc (0:ℝ) 1 ∩ (interp (L.loc x) Y ⁻¹' hull3 u.1.val u.2.1.val u.2.2.val)
theorem Reach.seen (h : Reach L x Y s) :
    ∃ u : {u // Seen L x Y u}, s ∈ timesIn L x Y u.val := by
  obtain ⟨hs,M,f,z,e,l⟩ := h
  obtain ⟨a,b,c,k⟩ := M.some_face z
  let t : ↥W × ↥W × ↥W := (⟨_,M.site a⟩,⟨_,M.site b⟩,⟨_,M.site c⟩)
  have ht : Seen L x Y t := ⟨s,hs,M,f,z,e,l,a,b,c,k,rfl,rfl,rfl⟩
  exact ⟨⟨t,ht⟩,hs,show interp (L.loc x) Y s ∈ hull3 (M.p a) (M.p b) (M.p c) from e ▸ k.hull⟩
theorem Reach.maximum (L : Sheet W) (x : L.Space) (Y : Plane) :
    ∃ s, Reach L x Y s ∧ ∀ t, Reach L x Y t → t ≤ s := by
  let I := {u // Seen L x Y u}
  let K := fun u : I => timesIn L x Y u.val
  have compact (u : I) : IsCompact (K u) :=
    isCompact_Icc.inter_right ((hull_compact _ _ _).isClosed.preimage
      (show Continuous (interp (L.loc x) Y) by unfold interp;fun_prop))
  obtain ⟨i,hi⟩ := (Reach.zero L x Y).seen
  obtain ⟨u,t,ht,hm⟩ := finite_maximum K (fun _ t => t) compact
    (fun _ => continuous_id) ⟨i,0,hi⟩
  refine ⟨t,?_,?_⟩
  · obtain ⟨s,hs,M,f,z,e,l,a,b,c,v,ea,eb,ec⟩ := u.property
    have old : s ∈ K u := by
      refine ⟨hs,?_⟩
      change interp (L.loc x) Y s ∈ hull3 _ _ _
      rw [← ea,← eb,← ec,← e]
      exact v.hull
    have le : s ≤ t := hm u s old
    have inside : interp (L.loc x) Y t ∈ hull3 (M.p a) (M.p b) (M.p c) := by
      rw [ea,eb,ec]
      exact ht.2
    obtain ⟨w,ew,hw⟩ := v.through inside
    refine ⟨ht.1,M,f,w,ew,?_⟩
    apply (M.conn.triangle M.p (f.send x) z w).trans
    apply (add_le_add l hw.le).trans
    rw [e,ew,ordered_distance _ _ hs.1 le]
  · intro r hr
    obtain ⟨j,hj⟩ := hr.seen
    exact hm j r hj
theorem Reach.advance (h : Reach L x Y s) (sup : Supported W Y) (lt : s < 1) :
    ∃ t, Reach L x Y t ∧ s < t := by
  obtain ⟨hs,M,f,z,e,l⟩ := h
  obtain ⟨N,g,y,r,hr,hr',k,d⟩ := M.advance z sup
  let t := s + (1-s) * r
  have le : s < t := lt_add_of_pos_right _ (mul_pos (sub_pos.mpr lt) hr)
  have b : t ≤ 1 := by
    unfold t
    linarith only [mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr lt.le)]
  have he : N.loc y = interp (L.loc x) Y t := by
    rw [k,e];unfold t interp;module
  refine ⟨t,⟨⟨hs.1.trans le.le,b⟩,N,f.thenExt g,y,he,?_⟩,le⟩
  rw [Extension.then_send]
  apply (N.conn.triangle _ _ (g.send z) _).trans
  apply (add_le_add ((g.short _ _).trans l) d.le).trans
  rw [e,he,ordered_distance _ _ hs.1 le.le]
theorem Sheet.travel (L : Sheet W) (x : L.Space) (sup : Supported W Y) :
    ∃ M : Sheet W, ∃ f : Extension L M, ∃ y : M.Space, M.loc y = Y ∧
      M.Dst (f.send x) y ≤ dist (L.loc x) Y := by
  obtain ⟨s,h,hm⟩ := Reach.maximum L x Y
  have eq : s = 1 := by
    apply le_antisymm h.1.2
    by_contra! e
    obtain ⟨t,ht,lt⟩ := h.advance sup e
    exact (not_le_of_gt lt) (hm _ ht)
  subst s
  obtain ⟨_,M,f,y,e,l⟩ := h
  rw [interp_one] at e
  exact ⟨M,f,y,e,by rwa [e] at l⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}
variable {S U : Finset Plane} {l k : ℝ}
def Carries (L : Sheet W) (x : L.Space) (S : Finset Plane) (l : ℝ) :=
  ∃ Q : Finset L.Space, ∃ t, t ≤ l ∧ Net L.Dst Q t ∧ x ∈ Q ∧
    ∀ A ∈ S, ∃ y ∈ Q, L.loc y = A
theorem Carries.leaf (L : Sheet W) (x : L.Space) : Carries L x {L.loc x} 0 := by
  refine ⟨{x},0,le_rfl,.point x,mem_singleton_self _,?_⟩
  intro A h
  exact ⟨x,mem_singleton_self _,(mem_singleton.mp h).symm⟩
theorem Carries.stem (h : Carries L y S l) (d : L.Dst x y ≤ k) :
    Carries L x S (k+l) := by
  obtain ⟨Q,t,ht,N,m,hq⟩ := h
  refine ⟨{x,y} ∪ Q,_,add_le_add d ht,(Net.edge x y).join N (by simp) m,
    mem_union_left _ (mem_insert_self _ _),?_⟩
  intro A ha
  obtain ⟨z,hz,e⟩ := hq A ha
  exact ⟨_,mem_union_right _ hz,e⟩
theorem Carries.fork (h : Carries L x S l) (m : Carries L x U k) :
    Carries L x (S ∪ U) (l+k) := by
  obtain ⟨Q,t,ht,N,v,hq⟩ := h
  obtain ⟨B,r,hr,D,w,hb⟩ := m
  refine ⟨Q ∪ B,_,add_le_add ht hr,N.join D v w,mem_union_left _ v,?_⟩
  intro A ha
  rcases mem_union.mp ha with a|a
  · obtain ⟨z,hz,e⟩ := hq A a
    exact ⟨_,mem_union_left _ hz,e⟩
  obtain ⟨z,hz,e⟩ := hb A a
  exact ⟨_,mem_union_right _ hz,e⟩
theorem Carries.extend (h : Carries L x S l) (f : Extension L M) :
    Carries M (f.send x) S l := by
  obtain ⟨Q,t,ht,N,v,hq⟩ := h
  obtain ⟨r,hr,M'⟩ := N.map_le (e := M.Dst) f.send (fun x _ y _ => f.short x y)
  refine ⟨_,r,hr.trans ht,M',mem_image_of_mem _ v,?_⟩
  intro A ha
  obtain ⟨z,hz,e⟩ := hq _ ha
  exact ⟨_,mem_image_of_mem _ hz,(f.place _).trans e⟩
theorem lift_rooted (h : Padding P W R) (N : Rooted dist A S l)
    (b : ‖A‖ + l ≤ R) (L : Sheet W) (x : L.Space) (e : L.loc x = A) :
    ∃ M : Sheet W, ∃ f : Extension L M, Carries M (f.send x) S l := by
  induction N generalizing L with
  | leaf A =>
    refine ⟨L,Extension.refl L,?_⟩
    rw [Extension.refl_send,← e]
    exact .leaf L x
  | @stem A B U t N ih =>
    have nn := N.nn (fun _ _ => dist_nonneg)
    have nl : ‖B‖ + t ≤ R := by
      have u := dist_triangle B A 0
      rw [dist_zero_right,dist_zero_right,dist_comm B A] at u
      linarith only [u,b]
    obtain ⟨M,f,y,ey,d⟩ := L.travel x (h.surround B (by linarith only [nl,nn]))
    obtain ⟨D,g,sub⟩ := ih nl M y ey
    rw [e] at d
    refine ⟨D,f.thenExt g,?_⟩
    rw [Extension.then_send]
    exact sub.stem ((g.short _ _).trans d)
  | @fork A U V t r N M ih ik =>
    have nt := N.nn (fun _ _ => dist_nonneg)
    have nr := M.nn (fun _ _ => dist_nonneg)
    obtain ⟨D,f,left⟩ := ih (by linarith only [b,nr]) L x e
    obtain ⟨E,g,right⟩ := ik (by linarith only [b,nt]) D (f.send x) ((f.place x).trans e)
    refine ⟨E,f.thenExt g,?_⟩
    rw [Extension.then_send]
    exact (left.extend g).fork right
theorem lift_plane_net {Q : Finset Plane} (N : Net dist Q l) (ha : A ∈ P) (sub : P ⊆ Q) :
    ∃ (R : ℝ) (W : Finset Plane), Padding P W R ∧ (∀ X ∈ P, ‖X‖ ≤ R) ∧
      ∃ (L : Sheet W) (x : L.Space), Carries L x P l := by
  let R := ‖A‖ + l
  have nn := N.nonneg fun _ _ => dist_nonneg
  have bounded (X : Plane) (hx : X ∈ P) : ‖X‖ ≤ R := by
    have d := N.diameter _ (sub ha) _ (sub hx)
    have k := dist_triangle X A 0
    rw [dist_zero_right,dist_zero_right,dist_comm X A] at k
    unfold R
    linarith only [d,k]
  obtain ⟨W,h⟩ := padding P (show 0 ≤ R by unfold R;positivity)
  obtain ⟨B,D,tri⟩ := h.initial _ ha (bounded _ ha)
  obtain ⟨L,x,e⟩ := Sheet.start tri
  have root := N.rooted dist_comm (sub ha)
  obtain ⟨k,le,G⟩ := root.trim (fun _ _ => dist_nonneg) ⟨A,ha⟩ sub
  obtain ⟨M,f,U,t,lt,K,atX,cover⟩ :=
    lift_rooted h G (show ‖A‖ + k ≤ R from add_le_add le_rfl le) L x e
  exact ⟨R,W,h,bounded,M,f.send x,U,t,lt.trans le,K,atX,cover⟩
end GilbertPollak.Surface
end
noncomputable section
namespace GilbertPollak.Surface
open Finset Filter Topology
open scoped Classical RealInnerProductSpace
variable {W P : Finset Plane} {A B D E X Y Z : Plane} {R : ℝ}
variable {L M N : Sheet W} {x y : L.Space} {a b c : Fin L.n} {s : ℝ}
theorem terminal_span_le {V : Type} [Fintype V] [DecidableEq V] {d : V → V → ℝ}
    (h : Weights d) {S : Finset V} (hs : S.Nonempty)
    (f : V → Plane) (into : ∀ i, f i ∈ P) (onto : ∀ X ∈ P, ∃ i ∈ S, f i = X)
    (lip : ∀ i j, dist (f i) (f j) ≤ d i j) :
    span dist P ≤ marked d S := by
  let g : V → ↥P := fun i => ⟨f i,into i⟩
  let b := fun i j : ↥P => dist i.val j.val
  have B : Weights b := ⟨fun _ _ => dist_nonneg,fun _ => dist_self _,fun _ _ => dist_comm _ _⟩
  have eq : S.image g = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,e⟩ := onto _ x.property
    exact mem_image.mpr ⟨_,hi,Subtype.ext e⟩
  have hn : (univ : Finset ↥P).Nonempty := eq ▸ hs.image g
  have h1 := B.marked_map h g lip hs
  rw [eq,B.full hn] at h1
  have h2 := span_map (d := b) (e := dist) (Subtype.val : ↥P → Plane) hn
    (fun _ _ => dist_nonneg) (fun _ _ _ _ => le_rfl)
  rw [show univ.image (Subtype.val : ↥P → Plane) = P by ext x;simp] at h2
  exact h2.trans h1
theorem Carries.bound {l : ℝ} (k : Carries L x P l) (h : Padding P W R)
    (ha : A ∈ P) (bound : ∀ Y ∈ P, ‖Y‖ ≤ R) : ratio * span dist P ≤ l := by
  obtain ⟨Q,t,le,N,_,cover⟩ := k
  let S := univ.filter (fun i => L.atLabel i ∈ Q ∧ L.p i ∈ P)
  let f := fun i => sendHome P A (L.p i)
  have into (i : Fin L.n) : f i ∈ P := by
    by_cases hi : L.p i ∈ P
    · simp [f,sendHome,hi]
    · simpa [f,sendHome,hi] using ha
  have onto (Y : Plane) (hy : Y ∈ P) : ∃ i ∈ S, f i = Y := by
    obtain ⟨z,hz,e⟩ := cover Y hy
    obtain ⟨i,ei⟩ := L.vertex_of_site z (e.symm ▸ h.sites hy)
    subst z
    rw [L.label_loc] at e
    subst Y
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hz,hy⟩,ite_eq_left hy⟩
  have hs : S.Nonempty := by
    obtain ⟨i,hi,_⟩ := onto _ ha
    exact ⟨_,hi⟩
  have lip (i j : Fin L.n) : dist (f i) (f j) ≤ distances L.conn L.p i j :=
    (h.lip ha bound (L.site i) (L.site j)).trans (L.conn.develop _ _ _)
  have u := terminal_span_le (L.conn.dist_weights L.p) hs f into onto lip
  have m := L.mesh.all_marks L.conn (fun t ht => (L.positive t ht).le) S hs
  apply (mul_le_mul_of_nonneg_left u ratio_pos.le).trans
  refine m.trans ((N.steiner_le (L.conn.weight L.p).nn ?_).trans le)
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact (mem_filter.mp hi).2.1
theorem all_plane_networks {Q : Finset Plane} {l : ℝ} (hp : P.Nonempty)
    (sub : P ⊆ Q) (N : Net dist Q l) : ratio * span dist P ≤ l := by
  obtain ⟨A,ha⟩ := hp
  obtain ⟨_,_,h,b,L,x,k⟩ := lift_plane_net N ha sub
  exact k.bound h ha b
end GilbertPollak.Surface
end
noncomputable section
end
noncomputable section
namespace SteinerRatio
open Finset
open scoped Classical
abbrev Point := EuclideanSpace ℝ (Fin 2)
def length {V : Finset Point} (G : SimpleGraph ↥V) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift
    ⟨fun x y : ↥V => dist x.val y.val, fun _ _ => dist_comm _ _⟩ e
def mst (P : Finset Point) : ℝ :=
  sInf {r | ∃ G : SimpleGraph ↥P, G.IsTree ∧ length G = r}
variable {P Q : Finset Point}
theorem mst_attained (hP : P.Nonempty) :
    ∃ G : SimpleGraph ↥P, G.IsTree ∧ length G = mst P := by
  let T := univ.filter (fun G : SimpleGraph ↥P => G.IsTree)
  obtain ⟨_,N⟩ := GilbertPollak.exists_net dist hP
  obtain ⟨_,_,G,hG,_⟩ := N.toTree
  have hn : T.Nonempty := ⟨G,mem_filter.mpr ⟨mem_univ _,hG⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image T length hn
  have tr := (mem_filter.mp hB).2
  refine ⟨B,tr,le_antisymm ?_ ?_⟩
  · apply le_csInf (show {r | ∃ G : SimpleGraph ↥P, G.IsTree ∧ length G = r}.Nonempty
      from ⟨_,B,tr,rfl⟩)
    rintro _ ⟨C,hC,rfl⟩
    exact hmin C (mem_filter.mpr ⟨mem_univ _,hC⟩)
  · change GilbertPollak.graphSpan P ≤ _
    exact csInf_le (show BddBelow {r | GilbertPollak.TreePrice P r} from
      ⟨0,fun _ e => e.nn⟩) ⟨B,tr,rfl⟩
theorem connected_bound (hP : P.Nonempty) (sub : P ⊆ Q)
    (G : SimpleGraph ↥Q) (hG : G.Connected) :
    Real.sqrt 3 / 2 * mst P ≤ length G := by
  obtain ⟨_,le,N⟩ := GilbertPollak.graph_coverage Subtype.val hG
  obtain ⟨_,hl,M⟩ := N.map_le (e := dist) Subtype.val (fun _ _ _ _ => le_rfl)
  have he : univ.image (Subtype.val : ↥Q → Point) = Q := by ext x; simp
  rw [he] at M
  change Real.sqrt 3 / 2 * GilbertPollak.graphSpan P ≤ _
  rw [GilbertPollak.graphSpan_eq hP]
  exact (GilbertPollak.Surface.all_plane_networks hP sub M).trans (hl.trans le)
end SteinerRatio
end


open Finset

namespace GPBridge

abbrev E := EuclideanSpace ℝ (Fin 2)

theorem len_eq {Q : Finset E} (G : SimpleGraph Q) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun (x y : Q) => dist (x : E) (y : E),
      fun x y => dist_comm _ _⟩ e) = SteinerRatio.length G := by
  unfold SteinerRatio.length
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp [SimpleGraph.mem_edgeFinset]

theorem len_nonneg {Q : Finset E} (G : SimpleGraph Q) [DecidableRel G.Adj] :
    0 ≤ ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun (x y : Q) => dist (x : E) (y : E),
      fun x y => dist_comm _ _⟩ e := by
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.ind with
  | h x y => simp [dist_nonneg]

theorem mst_bdd (Q : Finset E) :
    BddBelow {L | ∃ G : SimpleGraph Q, ∃ _ : DecidableRel G.Adj, G.Connected ∧
      L = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun (x y : Q) => dist (x : E) (y : E),
        fun x y => dist_comm _ _⟩ e} := by
  refine ⟨0, ?_⟩
  rintro L ⟨G, inst, _, rfl⟩
  exact len_nonneg G

end GPBridge

open GPBridge in
theorem oeisLowerBound : ∀ P : Finset E, 2 ≤ P.card →
    Real.sqrt 3 / 2 * OMA.S_oeis_a010527.mstLength P ≤
      OMA.S_oeis_a010527.steinerLength P := by
  intro P hP
  classical
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  set c : ℝ := Real.sqrt 3 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨T0, hT0, hlen0⟩ := SteinerRatio.mst_attained hPne
  -- the connected-graph minimum is at most the tree minimum
  have hM : OMA.S_oeis_a010527.mstLength P ≤ SteinerRatio.mst P := by
    rw [← hlen0]
    apply csInf_le (mst_bdd P)
    exact ⟨T0, inferInstance, hT0.connected, (len_eq T0).symm⟩
  -- every connected network on a superset costs at least c * mst P
  have hlow : ∀ S : Finset E, c * SteinerRatio.mst P ≤
      OMA.S_oeis_a010527.mstLength (P ∪ S) := by
    intro S
    apply le_csInf
    · have : Nonempty (↥(P ∪ S)) := by
        obtain ⟨x, hx⟩ := hPne
        exact ⟨⟨x, Finset.mem_union_left _ hx⟩⟩
      exact ⟨_, ⊤, inferInstance, SimpleGraph.connected_top, rfl⟩
    · rintro L ⟨G, inst, hG, rfl⟩
      rw [len_eq G]
      exact SteinerRatio.connected_bound hPne Finset.subset_union_left G hG
  unfold OMA.S_oeis_a010527.steinerLength
  apply le_csInf
  · exact ⟨_, ∅, rfl⟩
  · rintro L ⟨S, rfl⟩
    exact (mul_le_mul_of_nonneg_left hM hc0).trans (hlow S)

namespace EquiBridge
open Finset
open scoped Classical
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def ea : E := !₂[1, 0]
def eb : E := !₂[-1/2, Real.sqrt 3 / 2]
def ec : E := !₂[-1/2, -Real.sqrt 3 / 2]
def eo : E := !₂[0, 0]
def EP : Finset E := {ea, eb, ec}

lemma sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma dist_ea_eo : dist ea eo = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp [ea, eo, Real.dist_eq]

lemma dist_eb_eo : dist eb eo = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp [eb, eo, Real.dist_eq]
  nlinarith [sq3]

lemma dist_ec_eo : dist ec eo = 1 := by
  rw [EuclideanSpace.dist_eq]
  simp [ec, eo, Real.dist_eq]
  nlinarith [sq3]

lemma dist_ea_eb : dist ea eb = Real.sqrt 3 := by
  rw [EuclideanSpace.dist_eq]
  simp [ea, eb, Real.dist_eq]
  have h2 : (1 : ℝ) - -1 / 2 = 3 / 2 := by norm_num
  rw [h2]
  congr 1
  nlinarith [sq3]

lemma dist_ea_ec : dist ea ec = Real.sqrt 3 := by
  rw [EuclideanSpace.dist_eq]
  simp [ea, ec, Real.dist_eq]
  have h2 : (1 : ℝ) - -1 / 2 = 3 / 2 := by norm_num
  rw [h2]
  congr 1
  nlinarith [sq3]

lemma dist_eb_ec : dist eb ec = Real.sqrt 3 := by
  rw [EuclideanSpace.dist_eq]
  simp [eb, ec, Real.dist_eq]
  congr 1
  nlinarith [sq3]

lemma dist_eo_ea : dist eo ea = 1 := by rw [dist_comm]; exact dist_ea_eo
lemma dist_eo_eb : dist eo eb = 1 := by rw [dist_comm]; exact dist_eb_eo
lemma dist_eo_ec : dist eo ec = 1 := by rw [dist_comm]; exact dist_ec_eo
lemma dist_eb_ea : dist eb ea = Real.sqrt 3 := by rw [dist_comm]; exact dist_ea_eb
lemma dist_ec_ea : dist ec ea = Real.sqrt 3 := by rw [dist_comm]; exact dist_ea_ec
lemma dist_ec_eb : dist ec eb = Real.sqrt 3 := by rw [dist_comm]; exact dist_eb_ec

lemma ea_ne_eb : ea ≠ eb := by
  intro h
  have := dist_ea_eb
  rw [h, dist_self] at this
  have := sqrt3_pos
  linarith

lemma ea_ne_ec : ea ≠ ec := by
  intro h
  have := dist_ea_ec
  rw [h, dist_self] at this
  have := sqrt3_pos
  linarith

lemma eb_ne_ec : eb ≠ ec := by
  intro h
  have := dist_eb_ec
  rw [h, dist_self] at this
  have := sqrt3_pos
  linarith

lemma eo_ne_ea : eo ≠ ea := by
  intro h
  have := dist_eo_ea
  rw [h, dist_self] at this
  norm_num at this

lemma eo_ne_eb : eo ≠ eb := by
  intro h
  have := dist_eo_eb
  rw [h, dist_self] at this
  norm_num at this

lemma eo_ne_ec : eo ≠ ec := by
  intro h
  have := dist_eo_ec
  rw [h, dist_self] at this
  norm_num at this

lemma EP_card : EP.card = 3 := by
  simp [EP, ea_ne_eb, ea_ne_ec, eb_ne_ec]

lemma eo_notMem_EP : eo ∉ EP := by
  simp [EP, eo_ne_ea, eo_ne_eb, eo_ne_ec]

private lemma sym2_dist_nonneg {Q : Finset E} (e : Sym2 Q) :
    0 ≤ Sym2.lift ⟨fun (x y : Q) => dist (x : E) (y : E),
      fun _ _ => dist_comm _ _⟩ e := by
  induction e using Sym2.inductionOn with
  | _ x y => exact dist_nonneg (x := (x : E)) (y := (y : E))

private lemma mst_le_graph (Q : Finset E)
    (G : SimpleGraph Q) [dec : DecidableRel G.Adj] (hG : G.Connected) :
    OMA.S_oeis_a010527.mstLength Q ≤
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun (x y : Q) => dist (x : E) (y : E),
        fun _ _ => dist_comm _ _⟩ e := by
  unfold OMA.S_oeis_a010527.mstLength
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    exact Finset.sum_nonneg fun e _ => sym2_dist_nonneg e
  · exact ⟨G, dec, hG, rfl⟩

private lemma mstLength_nonneg (Q : Finset E) (hQ : Q.Nonempty) :
    0 ≤ OMA.S_oeis_a010527.mstLength Q := by
  unfold OMA.S_oeis_a010527.mstLength
  apply le_csInf
  · have : Nonempty Q := hQ.to_subtype
    exact ⟨_, (⊤ : SimpleGraph Q), inferInstance, SimpleGraph.connected_top, rfl⟩
  · rintro L ⟨G, inst, hG, rfl⟩
    apply Finset.sum_nonneg
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y => exact dist_nonneg (x := (x : E)) (y := (y : E))

lemma EP_dist_of_ne {x y : E} (hx : x ∈ EP) (hy : y ∈ EP) (hne : x ≠ y) :
    dist x y = Real.sqrt 3 := by
  simp only [EP, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | exact (hne rfl).elim
    | exact dist_ea_eb
    | exact dist_ea_ec
    | exact dist_eb_ea
    | exact dist_eb_ec
    | exact dist_ec_ea
    | exact dist_ec_eb

lemma EP_mst_le : OMA.S_oeis_a010527.mstLength EP ≤ 2 * Real.sqrt 3 := by
  have haP : ea ∈ EP := by simp [EP]
  have hbP : eb ∈ EP := by simp [EP]
  have hcP : ec ∈ EP := by simp [EP]
  let a' : EP := ⟨ea, haP⟩
  let b' : EP := ⟨eb, hbP⟩
  let c' : EP := ⟨ec, hcP⟩
  have hab : a' ≠ b' := fun h => ea_ne_eb (congrArg Subtype.val h)
  have hbc : b' ≠ c' := fun h => eb_ne_ec (congrArg Subtype.val h)
  let G : SimpleGraph EP := SimpleGraph.fromEdgeSet {s(a', b'), s(b', c')}
  have hadj_ab : G.Adj a' b' := by simp [G, hab]
  have hadj_bc : G.Adj b' c' := by simp [G, hbc]
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨b', fun w => ?_⟩
    have hw : (w : E) ∈ ({ea, eb, ec} : Finset E) := by
      simpa [EP] using w.2
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw | hw | hw
    · have : w = a' := Subtype.ext hw
      rw [this]
      exact hadj_ab.symm.reachable
    · have : w = b' := Subtype.ext hw
      rw [this]
    · have : w = c' := Subtype.ext hw
      rw [this]
      exact hadj_bc.reachable
  have hsub : G.edgeFinset ⊆ ({s(a', b'), s(b', c')} : Finset (Sym2 EP)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    have he' : e ∈ (SimpleGraph.fromEdgeSet {s(a', b'), s(b', c')}).edgeSet := he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
    simpa using he'.1
  let wP : Sym2 EP → ℝ :=
    Sym2.lift ⟨fun (x y : EP) => dist (x : E) (y : E), fun _ _ => dist_comm _ _⟩
  have hmstG : OMA.S_oeis_a010527.mstLength EP ≤ ∑ e ∈ G.edgeFinset, wP e := by
    convert mst_le_graph EP G hconn
  calc
    OMA.S_oeis_a010527.mstLength EP ≤ ∑ e ∈ G.edgeFinset, wP e := hmstG
    _ ≤ ∑ e ∈ ({s(a', b'), s(b', c')} : Finset (Sym2 EP)), wP e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => sym2_dist_nonneg e
    _ ≤ wP s(a', b') + wP s(b', c') := by
      by_cases hm : (s(a', b') : Sym2 EP) ∈ ({s(b', c')} : Finset (Sym2 EP))
      · rw [Finset.insert_eq_of_mem hm, Finset.sum_singleton]
        linarith [sym2_dist_nonneg s(a', b')]
      · rw [Finset.sum_insert hm, Finset.sum_singleton]
    _ = dist ea eb + dist eb ec := rfl
    _ = 2 * Real.sqrt 3 := by
      rw [dist_ea_eb, dist_eb_ec]; ring

lemma EP_mst_ge : 2 * Real.sqrt 3 ≤ OMA.S_oeis_a010527.mstLength EP := by
  unfold OMA.S_oeis_a010527.mstLength
  apply le_csInf
  · have : Nonempty EP := ⟨⟨ea, by simp [EP]⟩⟩
    exact ⟨_, (⊤ : SimpleGraph EP), inferInstance, SimpleGraph.connected_top, rfl⟩
  · rintro L ⟨G, inst, hG, rfl⟩
    let wP : Sym2 EP → ℝ :=
      Sym2.lift ⟨fun (x y : EP) => dist (x : E) (y : E), fun _ _ => dist_comm _ _⟩
    change 2 * Real.sqrt 3 ≤ ∑ e ∈ G.edgeFinset, wP e
    have hterm : ∀ e ∈ G.edgeFinset, wP e = Real.sqrt 3 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.inductionOn with
      | _ x y =>
        have hxy : x ≠ y := G.ne_of_adj he
        have hx : (x : E) ∈ EP := x.2
        have hy : (y : E) ∈ EP := y.2
        exact EP_dist_of_ne hx hy (fun h => hxy (Subtype.ext h))
    have hsum : (∑ e ∈ G.edgeFinset, wP e) = (G.edgeFinset.card : ℝ) * Real.sqrt 3 := by
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcard : 2 ≤ G.edgeFinset.card := by
      have h := hG.card_vert_le_card_edgeSet_add_one
      have hE : Nat.card G.edgeSet = G.edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
      have hV : Nat.card EP = 3 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, EP_card]
      rw [hE, hV] at h
      omega
    rw [hsum]
    have hcardR : (2 : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hcard
    calc
      2 * Real.sqrt 3 = (2 : ℝ) * Real.sqrt 3 := rfl
      _ ≤ (G.edgeFinset.card : ℝ) * Real.sqrt 3 :=
        mul_le_mul_of_nonneg_right hcardR sqrt3_pos.le

lemma EP_mst : OMA.S_oeis_a010527.mstLength EP = 2 * Real.sqrt 3 :=
  le_antisymm EP_mst_le EP_mst_ge

lemma EP_steiner_le_three : OMA.S_oeis_a010527.steinerLength EP ≤ 3 := by
  have haP : ea ∈ EP := by simp [EP]
  have hbP : eb ∈ EP := by simp [EP]
  have hcP : ec ∈ EP := by simp [EP]
  have hoQ : eo ∈ EP ∪ {eo} := by simp
  have haQ : ea ∈ EP ∪ {eo} := by simp [haP]
  have hbQ : eb ∈ EP ∪ {eo} := by simp [hbP]
  have hcQ : ec ∈ EP ∪ {eo} := by simp [hcP]
  let Q := EP ∪ {eo}
  let o' : Q := ⟨eo, hoQ⟩
  let a' : Q := ⟨ea, haQ⟩
  let b' : Q := ⟨eb, hbQ⟩
  let c' : Q := ⟨ec, hcQ⟩
  have hneq : ∀ x ∈ ({ea, eb, ec} : Finset E), eo ≠ x := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact eo_ne_ea
    · exact eo_ne_eb
    · exact eo_ne_ec
  have hoa : o' ≠ a' := fun h => eo_ne_ea (congrArg Subtype.val h)
  have hob : o' ≠ b' := fun h => eo_ne_eb (congrArg Subtype.val h)
  have hoc : o' ≠ c' := fun h => eo_ne_ec (congrArg Subtype.val h)
  let G : SimpleGraph Q := SimpleGraph.fromEdgeSet {s(o', a'), s(o', b'), s(o', c')}
  have hadj_a : G.Adj o' a' := by simp [G, hoa]
  have hadj_b : G.Adj o' b' := by simp [G, hob]
  have hadj_c : G.Adj o' c' := by simp [G, hoc]
  have hconn : G.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨o', fun w => ?_⟩
    have hw : (w : E) ∈ EP ∪ ({eo} : Finset E) := w.2
    rw [Finset.mem_union] at hw
    rcases hw with hwP | hwS
    · have hw' : (w : E) ∈ ({ea, eb, ec} : Finset E) := by simpa [EP] using hwP
      simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with hw | hw | hw
      · have : w = a' := Subtype.ext hw
        rw [this]; exact hadj_a.reachable
      · have : w = b' := Subtype.ext hw
        rw [this]; exact hadj_b.reachable
      · have : w = c' := Subtype.ext hw
        rw [this]; exact hadj_c.reachable
    · have hw' : (w : E) = eo := by simpa using hwS
      have : w = o' := Subtype.ext hw'
      rw [this]
  have hsub : G.edgeFinset ⊆ ({s(o', a'), s(o', b'), s(o', c')} : Finset (Sym2 Q)) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    have he' : e ∈ (SimpleGraph.fromEdgeSet {s(o', a'), s(o', b'), s(o', c')}).edgeSet := he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
    simpa using he'.1
  have hab' : a' ≠ b' := fun h => ea_ne_eb (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h => ea_ne_ec (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h => eb_ne_ec (congrArg Subtype.val h)
  have h_ab : (s(o', a') : Sym2 Q) ≠ s(o', b') := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hab' h
    · exact hob h
  have h_ac : (s(o', a') : Sym2 Q) ≠ s(o', c') := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hac' h
    · exact hoc h
  have h_bc : (s(o', b') : Sym2 Q) ≠ s(o', c') := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact hbc' h
    · exact hoc h
  let wQ : Sym2 Q → ℝ :=
    Sym2.lift ⟨fun (x y : Q) => dist (x : E) (y : E), fun _ _ => dist_comm _ _⟩
  have hA : wQ s(o', a') = 1 := by
    change dist (o' : E) (a' : E) = 1
    exact dist_eo_ea
  have hB : wQ s(o', b') = 1 := by
    change dist (o' : E) (b' : E) = 1
    exact dist_eo_eb
  have hC : wQ s(o', c') = 1 := by
    change dist (o' : E) (c' : E) = 1
    exact dist_eo_ec
  have hcost : OMA.S_oeis_a010527.mstLength Q ≤ 3 := by
    have hmstG : OMA.S_oeis_a010527.mstLength Q ≤ ∑ e ∈ G.edgeFinset, wQ e := by
      convert mst_le_graph Q G hconn
    calc
      OMA.S_oeis_a010527.mstLength Q ≤ ∑ e ∈ G.edgeFinset, wQ e := hmstG
      _ ≤ ∑ e ∈ ({s(o', a'), s(o', b'), s(o', c')} : Finset (Sym2 Q)), wQ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => sym2_dist_nonneg e
      _ = 3 := by
        rw [Finset.sum_insert (by simp [h_ab, h_ac]), Finset.sum_insert (by simp [h_bc]),
          Finset.sum_singleton, hA, hB, hC]
        norm_num
  have hbdd : BddBelow {L | ∃ S : Finset E,
      L = OMA.S_oeis_a010527.mstLength (EP ∪ S)} := by
    refine ⟨0, ?_⟩
    rintro L ⟨S, rfl⟩
    apply mstLength_nonneg
    exact ⟨ea, by simp [EP]⟩
  calc
    OMA.S_oeis_a010527.steinerLength EP
        = sInf {L | ∃ S : Finset E, L = OMA.S_oeis_a010527.mstLength (EP ∪ S)} := rfl
    _ ≤ OMA.S_oeis_a010527.mstLength (EP ∪ {eo}) :=
      csInf_le hbdd ⟨{eo}, rfl⟩
    _ ≤ 3 := hcost

lemma EP_steiner_ratio_le : OMA.S_oeis_a010527.steinerLength EP /
    OMA.S_oeis_a010527.mstLength EP ≤ Real.sqrt 3 / 2 := by
  rw [EP_mst]
  have hden : 0 < 2 * Real.sqrt 3 := by positivity
  rw [div_le_iff₀ hden]
  have hR : Real.sqrt 3 / 2 * (2 * Real.sqrt 3) = 3 := by
    nlinarith [sq3]
  rw [hR]
  exact EP_steiner_le_three

lemma EP_mst_pos : 0 < OMA.S_oeis_a010527.mstLength EP := by
  rw [EP_mst]
  positivity

lemma target_of_lower
    (hlow : ∀ P : Finset E, 2 ≤ P.card →
      Real.sqrt 3 / 2 * OMA.S_oeis_a010527.mstLength P ≤
        OMA.S_oeis_a010527.steinerLength P) :
    OMA.S_oeis_a010527.steinerRatio = Real.sqrt 3 / 2 := by
  set c : ℝ := Real.sqrt 3 / 2 with hc
  let S : Set ℝ := {r | ∃ P : Finset E, 2 ≤ P.card ∧
    0 < OMA.S_oeis_a010527.mstLength P ∧
    r = OMA.S_oeis_a010527.steinerLength P / OMA.S_oeis_a010527.mstLength P}
  have hlowS : ∀ r ∈ S, c ≤ r := by
    rintro r ⟨P, hP, hpos, rfl⟩
    rw [hc]
    rw [le_div_iff₀ hpos]
    exact hlow P hP
  have hbdd : BddBelow S := ⟨c, fun r hr => hlowS r hr⟩
  have hmem : OMA.S_oeis_a010527.steinerLength EP /
      OMA.S_oeis_a010527.mstLength EP ∈ S := by
    refine ⟨EP, ?_, EP_mst_pos, rfl⟩
    rw [EP_card]
    norm_num
  unfold OMA.S_oeis_a010527.steinerRatio
  apply le_antisymm
  · calc
      sInf S ≤ OMA.S_oeis_a010527.steinerLength EP /
          OMA.S_oeis_a010527.mstLength EP := csInf_le hbdd hmem
      _ ≤ Real.sqrt 3 / 2 := EP_steiner_ratio_le
  · apply le_csInf
    · exact ⟨_, hmem⟩
    · intro r hr
      exact hlowS r hr

end
end EquiBridge

theorem OMA.solution : type_of% @OMA.S_oeis_a010527.main := by
  exact EquiBridge.target_of_lower oeisLowerBound
