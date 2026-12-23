import OMAStatements.S_mo_515469

/- Offline arithmetic and logical regression case. No platform declaration or claim of a tree encoding. -/
namespace PrefixBudget

/-- No maximum-existence theorem is needed for this implication. -/
theorem no_joint_maximum {T : Type _} {P Q : Nat → Prop} {Bad : List T → Prop}
    (longer : ∀ n, Q n → ∃ s, Bad s ∧ n < s.length) :
    ¬ ∃ n, P n ∧ Q n ∧ ∀ s, Bad s → s.length ≤ n := by
  rintro ⟨n, _, hq, hmax⟩
  obtain ⟨s, hs, hgt⟩ := longer n hq
  exact Nat.not_lt_of_ge (hmax s hs) hgt

theorem from_expansion {T : Type _} {P Q : Nat → Prop} {Bad : List T → Prop}
    (expand : ∀ n, Q n → ∃ s, Bad s ∧ 3*n+8 ≤ s.length) :
    ¬ ∃ n, P n ∧ Q n ∧ ∀ s, Bad s → s.length ≤ n := by
  apply no_joint_maximum
  intro n hn
  obtain ⟨s, good, bound⟩ := expand n hn
  exact ⟨s, good, by omega⟩

def budget (n : Nat) := 10^(4*(n+1))

theorem budget_step (n : Nat) : budget (n+1) = budget n * 10000 := by
  unfold budget
  rw [show 4*(n+1+1) = 4*(n+1)+4 by omega, Nat.pow_add]

theorem room (n : Nat) : 30*(n+1)*81^n ≤ budget n / 2 := by
  suffices stronger : 60*(n+1)*81^n ≤ budget n by rw [Nat.mul_assoc] at stronger ⊢; omega
  induction n with
  | zero => decide
  | succ n ih =>
    rw [budget_step, Nat.pow_succ]
    calc
      _ ≤ 60*(2*(n+1))*(81^n*81) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (60*(n+1)*81^n)*(2*81) := by ac_rfl
      _ ≤ budget n * 10000 := Nat.mul_le_mul ih (by decide)

/-- Sum of row lengths for 1 ≤ q ≤ p ≤ k. -/
def slots : Nat → Nat
  | 0 => 0
  | k+1 => slots k + (k+1)

theorem twice_slots (k : Nat) : 2 * slots k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [slots, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem block_size (n size p q : Nat)
    (hsize : size + 7 ≤ 30*(n+1)*81^n)
    (hp : p ≤ budget n / 4) (hq : q ≤ p) :
    size + 7 + p + q ≤ budget n := by
  have h := room n
  omega

theorem next_block (n : Nat) (hn : 4 ≤ n) :
    budget (n+1) ≤ slots (budget n / 4) := by
  have lo : 320000 ≤ budget n := by
    unfold budget
    exact Nat.le_trans (m := 10^6) (by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have exact_div : budget n = 4 * (budget n / 4) := by
    cases n with
    | zero => decide
    | succ n => rw [budget_step]; omega
  let k := budget n / 4
  change budget n = 4 * k at exact_div
  change budget (n+1) ≤ slots k
  have product : 320000 * budget n ≤ budget n * budget n :=
    Nat.mul_le_mul_right _ lo
  have scale : budget n * budget n = 16 * (k*k) := by
    rw [exact_div, show (16 : Nat) = 4*4 by decide]
    ac_rfl
  have pairs : k*k ≤ 2 * slots k := by
    rw [twice_slots]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [budget_step]
  omega






end PrefixBudget

namespace OMA.S_mo_515469.Worker

open OMA.S_mo_515469

/-- An injective inf-preserving map preserves and reflects ancestry. -/
theorem map_le_iff {S T : LTree} (f : S.tree ↪ T.tree)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) {x y : S.tree} :
    f x ≤ f y ↔ x ≤ y := by
  constructor
  · intro h
    apply inf_eq_left.mp
    apply f.injective
    rw [hf x y]
    exact inf_eq_left.mpr h
  · intro h
    apply inf_eq_left.mp
    rw [← hf x y, inf_eq_left.mpr h]

theorem map_lt_iff {S T : LTree} (f : S.tree ↪ T.tree)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) {x y : S.tree} :
    f x < f y ↔ x < y := by
  simp only [lt_iff_le_not_ge, map_le_iff f hf]

/-- Strict descendants occupy different branches at z exactly when their images do. -/
theorem branches_iff {S T : LTree} (f : S.tree ↪ T.tree)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) {x y z : S.tree} :
    (f z < f x ∧ f z < f y ∧ f x ⊓ f y = f z) ↔
      (z < x ∧ z < y ∧ x ⊓ y = z) := by
  have hinf : f x ⊓ f y = f z ↔ x ⊓ y = z := by
    rw [← hf x y]
    exact ⟨fun h => f.injective h, fun h => congrArg (fun v : S.tree => f v) h⟩
  simp only [map_lt_iff f hf, hinf]

private theorem finTwo (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

/-- The two-vertex prefix tree embeds exactly when the required labels occur in strict ancestry. -/
theorem embeds_second_iff (d : Fin 3) (T : LTree) :
    Embeds (secondTree d) T ↔
      ∃ x y : T.tree, x < y ∧ T.label x = 1 ∧ T.label y = d := by
  let z : (secondTree d).tree := (0 : Fin 2)
  let o : (secondTree d).tree := (1 : Fin 2)
  have hzo : z < o := by
    change (0 : Fin 2) < 1
    decide
  have hcase (i : (secondTree d).tree) : i = z ∨ i = o :=
    finTwo (show Fin 2 from i)
  constructor
  · rintro ⟨f, hl, hi⟩
    exact ⟨f z, f o, (map_lt_iff f hi).2 hzo, hl z, hl o⟩
  · rintro ⟨x, y, hxy, hx, hy⟩
    let f : (secondTree d).tree ↪ T.tree :=
      ⟨fun i => if (show Fin 2 from i) = 0 then x else y, by
        intro i j e
        rcases hcase i with rfl | rfl <;> rcases hcase j with rfl | rfl
        · rfl
        · exact (ne_of_lt hxy e).elim
        · exact (ne_of_lt hxy e.symm).elim
        · rfl⟩
    refine ⟨f, ?_, ?_⟩
    · intro i
      rcases hcase i with rfl | rfl
      · exact hx
      · exact hy
    · intro i j
      rcases hcase i with rfl | rfl <;> rcases hcase j with rfl | rfl
      · simp only [inf_idem]
      · rw [inf_eq_left.mpr hzo.le]
        exact (inf_eq_left.mpr hxy.le).symm
      · rw [inf_eq_right.mpr hzo.le]
        exact (inf_eq_right.mpr hxy.le).symm
      · simp only [inf_idem]

/-- For d = 1 or d = 2 this gives the bb or bc restriction on later trees. -/
theorem tail_no_colored_descendant {d : Fin 3} {tail : List LTree}
    (h : Bad (firstTree :: secondTree d :: tail)) {T : LTree} (hT : T ∈ tail)
    {x y : T.tree} (hxy : x < y) (hx : T.label x = 1) : T.label y ≠ d := by
  intro hy
  have ht := (List.pairwise_cons.mp h.1).2
  exact (List.pairwise_cons.mp ht).1 T hT
    ((embeds_second_iff d T).2 ⟨x, y, hxy, hx, hy⟩)

/-- The c vertices of B_{k+2} consist of a hub and k vertices strictly above it. -/
structure TerminalHub (T : LTree) (k : ℕ) where
  hub : T.tree
  leaves : Fin k ↪ T.tree
  hub_color : T.label hub = 2
  leaf_color : ∀ i, T.label (leaves i) = 2
  hub_lt_leaf : ∀ i, hub < leaves i
  cases_color : ∀ v, T.label v = 2 → v = hub ∨ ∃ i, leaves i = v

/-- Each source leaf must land among the enumerated target leaves. -/
theorem terminalHub_le_of_embeds {S T : LTree} {r s : ℕ}
    (A : TerminalHub S r) (B : TerminalHub T s) (h : Embeds S T) : r ≤ s := by
  obtain ⟨f, hl, hi⟩ := h
  have hmin (v : T.tree) (hv : T.label v = 2) : B.hub ≤ v := by
    rcases B.cases_color v hv with e | ⟨j, e⟩
    · exact le_of_eq e.symm
    · rw [← e]
      exact (B.hub_lt_leaf j).le
  have himage (i : Fin r) : ∃ j, B.leaves j = f (A.leaves i) := by
    rcases B.cases_color _ ((hl (A.leaves i)).trans (A.leaf_color i)) with e | hleaf
    · have hlt := (map_lt_iff f hi).2 (A.hub_lt_leaf i)
      rw [e] at hlt
      exact (not_lt_of_ge (hmin _ ((hl A.hub).trans A.hub_color)) hlt).elim
    · exact hleaf
  let g : Fin r → Fin s := fun i => (himage i).choose
  have hg (i : Fin r) : B.leaves (g i) = f (A.leaves i) := (himage i).choose_spec
  have hinj : Function.Injective g := by
    intro i j e
    apply A.leaves.injective
    apply f.injective
    exact (hg i).symm.trans ((congrArg (fun k => B.leaves k) e).trans (hg j))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hinj

theorem terminalHub_forbidden {S T : LTree} {r s : ℕ}
    (A : TerminalHub S r) (B : TerminalHub T s) (h : s < r) : ¬ Embeds S T :=
  fun he => (not_lt_of_ge (terminalHub_le_of_embeds A B he)) h

/-- The stated expansion bound rules out a joint maximum. -/
theorem conditional
    (expand : ∀ n, PrefixLength 2 n →
      ∃ s : List LTree, Bad s ∧ 3 * n + 8 ≤ s.length) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  exact PrefixBudget.from_expansion (P := PrefixLength 1) (Q := PrefixLength 2) (Bad := Bad) expand

end OMA.S_mo_515469.Worker

namespace OMA.S_mo_515469.Worker

open OMA.S_mo_515469

def HasBDescendant (T : LTree) (v : T.tree) : Prop :=
  ∃ w : T.tree, v < w ∧ T.label w = 1

def StartsCChain (T : LTree) (v : T.tree) : Prop :=
  T.label v = 2 ∧
    ∃ x y : T.tree, v < x ∧ x < y ∧ T.label x = 2 ∧ T.label y = 2

def CMarker (T : LTree) (v : T.tree) : Prop :=
  (T.label v = 2 ∧ HasBDescendant T v) ∨ StartsCChain T v

def SkeletonMarker (T : LTree) (v : T.tree) : Prop :=
  CMarker T v ∨ T.label v = 1

/-- Every witness to `Embeds S T` sends vertices satisfying `P` to vertices satisfying `Q`. -/
def ForwardPreserved {S T : LTree} (P : S.tree → Prop) (Q : T.tree → Prop) : Prop :=
  ∀ (f : S.tree ↪ T.tree),
    (∀ v, T.label (f v) = S.label v) →
    (∀ v w, f (v ⊓ w) = f v ⊓ f w) →
    ∀ ⦃v : S.tree⦄, P v → Q (f v)

theorem hasBDescendant_map {S T : LTree} :
    ForwardPreserved (HasBDescendant S) (HasBDescendant T) := by
  rintro f hl hi v ⟨w, hvw, hw⟩
  exact ⟨f w, (map_lt_iff f hi).2 hvw, (hl w).trans hw⟩

theorem startsCChain_map {S T : LTree} :
    ForwardPreserved (StartsCChain S) (StartsCChain T) := by
  rintro f hl hi v ⟨hv, x, y, hvx, hxy, hx, hy⟩
  exact ⟨(hl v).trans hv, f x, f y, (map_lt_iff f hi).2 hvx,
    (map_lt_iff f hi).2 hxy, (hl x).trans hx, (hl y).trans hy⟩

theorem cMarker_map {S T : LTree} :
    ForwardPreserved (CMarker S) (CMarker T) := by
  rintro f hl hi v (⟨hc, hb⟩ | hchain)
  · exact Or.inl ⟨(hl v).trans hc,
      hasBDescendant_map (S := S) (T := T) f hl hi hb⟩
  · exact Or.inr (startsCChain_map (S := S) (T := T) f hl hi hchain)

theorem skeletonMarker_map {S T : LTree} :
    ForwardPreserved (SkeletonMarker S) (SkeletonMarker T) := by
  rintro f hl hi v (hc | hb)
  · exact Or.inl (cMarker_map (S := S) (T := T) f hl hi hc)
  · exact Or.inr ((hl v).trans hb)

/-- A labelled, inf-preserving copy whose image is exactly the marked set. -/
structure MarkedCopy (A T : LTree) (marked : T.tree → Prop) where
  map : A.tree ↪ T.tree
  map_label : ∀ x, T.label (map x) = A.label x
  map_inf : ∀ x y, map (x ⊓ y) = map x ⊓ map y
  marked_iff : ∀ v, marked v ↔ ∃ x, map x = v

/-- Restrict an encoding embedding to the marked vertices and transport it along the copies. -/
theorem decodeMarked {A B S T : LTree} {P : S.tree → Prop} {Q : T.tree → Prop}
    (a : MarkedCopy A S P) (b : MarkedCopy B T Q)
    (hmap : ForwardPreserved P Q) (h : Embeds S T) : Embeds A B := by
  obtain ⟨f, hl, hi⟩ := h
  have hit (x : A.tree) : ∃ y : B.tree, b.map y = f (a.map x) := by
    have hx : P (a.map x) := (a.marked_iff (a.map x)).2 ⟨x, rfl⟩
    exact (b.marked_iff (f (a.map x))).1 (hmap f hl hi hx)
  let g : A.tree → B.tree := fun x => Classical.choose (hit x)
  have hg (x : A.tree) : b.map (g x) = f (a.map x) :=
    Classical.choose_spec (hit x)
  have hinj : Function.Injective g := by
    intro x y e
    apply a.map.injective
    apply f.injective
    rw [← hg x, ← hg y, e]
  refine ⟨⟨g, hinj⟩, ?_, ?_⟩
  · intro x
    change B.label (g x) = A.label x
    rw [← b.map_label (g x), hg x, hl (a.map x), a.map_label x]
  · intro x y
    change g (x ⊓ y) = g x ⊓ g y
    apply b.map.injective
    rw [hg (x ⊓ y), b.map_inf (g x) (g y), hg x, hg y, a.map_inf x y, hi]

theorem decodeStartsCChain {A B S T : LTree}
    (a : MarkedCopy A S (StartsCChain S))
    (b : MarkedCopy B T (StartsCChain T)) :
    Embeds S T → Embeds A B :=
  decodeMarked a b (startsCChain_map (S := S) (T := T))

/-- For the contracted trees of §3, each pure b block is represented by its b root. -/
theorem decodeSkeleton {A B S T : LTree}
    (a : MarkedCopy A S (SkeletonMarker S))
    (b : MarkedCopy B T (SkeletonMarker T)) :
    Embeds S T → Embeds A B :=
  decodeMarked a b (skeletonMarker_map (S := S) (T := T))

theorem pair_eq_of_le_of_sum_le {p q p' q' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hsum : p' + q' ≤ p + q) :
    (p, q) = (p', q') := by
  have ep : p = p' := by omega
  have eq' : q = q' := by omega
  rw [ep, eq']

/-- Source order and decreasing coordinate sums rule out forward embeddings, including ties. -/
theorem no_forward_output_embed {ι κ : Type*} [Preorder ι]
    (source : ι → LTree) (kind : ι → κ) (output : ι → ℕ → ℕ → LTree)
    (hbad : ∀ ⦃i j : ι⦄, i < j → ¬ Embeds (source i) (source j))
    {i j : ι} {p q p' q' : ℕ}
    (hkind : Embeds (output i p q) (output j p' q') → kind i = kind j)
    (hreflect : i ≠ j → kind i = kind j →
      Embeds (output i p q) (output j p' q') → Embeds (source i) (source j))
    (hcoords : i = j → Embeds (output i p q) (output j p' q') → p ≤ p' ∧ q ≤ q')
    (horder : i < j ∨ (i = j ∧ p' + q' ≤ p + q ∧ (p, q) ≠ (p', q'))) :
    ¬ Embeds (output i p q) (output j p' q') := by
  intro h
  rcases horder with hij | ⟨hij, hsum, hne⟩
  · exact hbad hij (hreflect (ne_of_lt hij) (hkind h) h)
  · obtain ⟨hp, hq⟩ := hcoords hij h
    exact hne (pair_eq_of_le_of_sum_le hp hq hsum)

end OMA.S_mo_515469.Worker

namespace OMA.S_mo_515469

def Segment (offset : ℕ) (xs : List LTree) : Prop :=
  xs.Pairwise (fun x y => ¬ Embeds x y) ∧
    ∀ i : Fin xs.length, Nat.card (xs.get i).tree ≤ offset + i.val + 1

/-- Every entry of the first list fails to embed in every entry of the second. -/
def NoCrossEmbeds (xs ys : List LTree) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ¬ Embeds x y

private theorem noCrossEmbeds_append_left {xs ys zs : List LTree}
    (hx : NoCrossEmbeds xs zs) (hy : NoCrossEmbeds ys zs) :
    NoCrossEmbeds (xs ++ ys) zs := by
  intro x hmem z hz
  rcases List.mem_append.mp hmem with hxs | hys
  · exact hx x hxs z hz
  · exact hy x hys z hz

private theorem segment_cons_iff {offset : ℕ} {x : LTree} {xs : List LTree} :
    Segment offset (x :: xs) ↔
      (∀ y ∈ xs, ¬ Embeds x y) ∧
        Nat.card x.tree ≤ offset + 1 ∧ Segment (offset + 1) xs := by
  constructor
  · rintro ⟨hp, hs⟩
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    refine ⟨hhead, ?_, ⟨htail, ?_⟩⟩
    · exact hs (⟨0, Nat.zero_lt_succ xs.length⟩ : Fin (x :: xs).length)
    · intro i
      have h := hs i.succ
      change Nat.card (xs.get i).tree ≤ offset + (i.val + 1) + 1 at h
      omega
  · rintro ⟨hhead, hsize, htail⟩
    obtain ⟨hp, hs⟩ := htail
    refine ⟨List.pairwise_cons.mpr ⟨hhead, hp⟩, ?_⟩
    rintro ⟨k, hk⟩
    cases k with
    | zero => exact hsize
    | succ k =>
      let i : Fin xs.length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have h := hs i
      change Nat.card (xs.get i).tree ≤ offset + 1 + k + 1 at h
      change Nat.card (xs.get i).tree ≤ offset + (k + 1) + 1
      omega

theorem segment_append {xs ys : List LTree} :
    ∀ {offset : ℕ}, Segment offset xs → Segment (offset + xs.length) ys →
      NoCrossEmbeds xs ys → Segment offset (xs ++ ys) := by
  induction xs with
  | nil =>
    intro offset _ hy _
    exact hy
  | cons x xs ih =>
    intro offset hx hy hxy
    obtain ⟨hhead, hsize, hxs⟩ := segment_cons_iff.mp hx
    have hoff : offset + (x :: xs).length = (offset + 1) + xs.length := by
      rw [List.length_cons]
      omega
    have hy' : Segment ((offset + 1) + xs.length) ys := by
      rw [← hoff]
      exact hy
    have htailCross : NoCrossEmbeds xs ys := by
      intro u hu v hv
      exact hxy u (List.mem_cons.mpr (Or.inr hu)) v hv
    change Segment offset (x :: (xs ++ ys))
    refine segment_cons_iff.mpr ⟨?_, hsize, ih hxs hy' htailCross⟩
    intro u hu
    rcases List.mem_append.mp hu with hmem | hmem
    · exact hhead u hmem
    · exact hxy x (List.mem_cons.mpr (Or.inl rfl)) u hmem

theorem segment_zero_iff_bad (xs : List LTree) : Segment 0 xs ↔ Bad xs := by
  simp only [Segment, Bad, Nat.zero_add]

theorem segment_append_three {offset : ℕ} {xs ys zs : List LTree}
    (hx : Segment offset xs)
    (hy : Segment (offset + xs.length) ys)
    (hz : Segment (offset + xs.length + ys.length) zs)
    (hxy : NoCrossEmbeds xs ys) (hxz : NoCrossEmbeds xs zs)
    (hyz : NoCrossEmbeds ys zs) :
    Segment offset ((xs ++ ys) ++ zs) := by
  have hz' : Segment (offset + (xs ++ ys).length) zs := by
    simpa only [List.length_append, Nat.add_assoc] using hz
  exact segment_append (segment_append hx hy hxy) hz'
    (noCrossEmbeds_append_left hxz hyz)

/-- Each block starts at the offset reached by adding the preceding block lengths. -/
def BlockSegments : ℕ → List (List LTree) → Prop
  | _, [] => True
  | offset, xs :: blocks =>
    Segment offset xs ∧ BlockSegments (offset + xs.length) blocks

theorem segment_flatten {blocks : List (List LTree)} :
    ∀ {offset : ℕ}, BlockSegments offset blocks →
      blocks.Pairwise NoCrossEmbeds → Segment offset blocks.flatten := by
  induction blocks with
  | nil =>
    intro offset _ _
    change Segment offset []
    exact ⟨List.Pairwise.nil, fun i => Fin.elim0 i⟩
  | cons xs blocks ih =>
    intro offset hs hcross
    change Segment offset xs ∧ BlockSegments (offset + xs.length) blocks at hs
    obtain ⟨hxs, hsTail⟩ := hs
    obtain ⟨hhead, hcrossTail⟩ := List.pairwise_cons.mp hcross
    have hflat : NoCrossEmbeds xs blocks.flatten := by
      intro x hx y hy
      obtain ⟨ys, hys, hy'⟩ := List.mem_flatten.mp hy
      exact hhead ys hys x hx y hy'
    change Segment offset (xs ++ blocks.flatten)
    exact segment_append hxs (ih hsTail hcrossTail) hflat

theorem splice_no_joint_maximum (fixed : List LTree)
    (hfixedLength : fixed.length = 20) (hfixed : Segment 0 fixed)
    (expand : ∀ n, PrefixLength 2 n →
      ∃ pad₁ pad₂ encoded : List LTree,
        Segment fixed.length pad₁ ∧
        Segment (fixed.length + pad₁.length) pad₂ ∧
        Segment (fixed.length + pad₁.length + pad₂.length) encoded ∧
        NoCrossEmbeds fixed pad₁ ∧
        NoCrossEmbeds fixed pad₂ ∧
        NoCrossEmbeds fixed encoded ∧
        NoCrossEmbeds pad₁ pad₂ ∧
        NoCrossEmbeds pad₁ encoded ∧
        NoCrossEmbeds pad₂ encoded ∧
        3 * (n - 4) ≤ encoded.length) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  apply Worker.conditional
  intro n hn
  obtain ⟨pad₁, pad₂, encoded, hp₁, hp₂, he, hf₁, hf₂, hfe, h₁₂, h₁e, h₂e, hlen⟩ :=
    expand n hn
  have hp₁' : Segment (0 + fixed.length) pad₁ := by
    simpa only [Nat.zero_add] using hp₁
  have hp₂' : Segment (0 + fixed.length + pad₁.length) pad₂ := by
    simpa only [Nat.zero_add] using hp₂
  have hprefix : Segment 0 ((fixed ++ pad₁) ++ pad₂) :=
    segment_append_three hfixed hp₁' hp₂' hf₁ hf₂ h₁₂
  have he' : Segment (0 + ((fixed ++ pad₁) ++ pad₂).length) encoded := by
    simpa only [Nat.zero_add, List.length_append] using he
  have hall : Segment 0 (((fixed ++ pad₁) ++ pad₂) ++ encoded) :=
    segment_append hprefix he'
      (noCrossEmbeds_append_left (noCrossEmbeds_append_left hfe h₁e) h₂e)
  refine ⟨((fixed ++ pad₁) ++ pad₂) ++ encoded, (segment_zero_iff_bad _).mp hall, ?_⟩
  simp only [List.length_append, hfixedLength]
  omega

end OMA.S_mo_515469

namespace OMA.S_mo_515469.Worker.Star

variable {k l : ℕ}

inductive Node (k : ℕ)
  | base
  | hub
  | leaf (i : Fin k)
  deriving DecidableEq

def nodeEquiv (k : ℕ) : Node k ≃ Option (Option (Fin k)) where
  toFun
    | .base => none
    | .hub => some none
    | .leaf i => some (some i)
  invFun
    | none => .base
    | some none => .hub
    | some (some i) => .leaf i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some y => cases y <;> rfl

instance : Fintype (Node k) :=
  Fintype.ofEquiv (Option (Option (Fin k))) (nodeEquiv k).symm

def Rel : Node k → Node k → Prop
  | .base, _ => True
  | .hub, .base => False
  | .hub, _ => True
  | .leaf i, .leaf j => i = j
  | .leaf _, _ => False

def meet : Node k → Node k → Node k
  | .base, _ => .base
  | _, .base => .base
  | .hub, _ => .hub
  | _, .hub => .hub
  | .leaf i, .leaf j => if i = j then .leaf i else .hub

instance : SemilatticeInf (Node k) where
  le := Rel
  le_refl x := by
    cases x <;> simp [Rel]
  le_trans x y z hxy hyz := by
    change Rel x y at hxy
    change Rel y z at hyz
    cases x <;> cases y <;> cases z <;> simp_all [Rel]
  le_antisymm x y hxy hyx := by
    change Rel x y at hxy
    change Rel y x at hyx
    cases x <;> cases y <;> simp_all [Rel]
  inf := meet
  inf_le_left x y := by
    cases x <;> cases y <;> dsimp only [meet] <;>
      (try split_ifs) <;> simp_all [Rel]
  inf_le_right x y := by
    cases x <;> cases y <;> dsimp only [meet] <;>
      (try split_ifs) <;> simp_all [Rel]
  le_inf x y z hxy hxz := by
    change Rel x y at hxy
    change Rel x z at hxz
    cases x <;> cases y <;> cases z <;> dsimp only [meet] <;>
      (try split_ifs) <;> simp_all [Rel]

instance : OrderBot (Node k) where
  bot := .base
  bot_le x := by
    change Rel .base x
    cases x <;> exact True.intro

def parent : Node k → Node k
  | .base => .base
  | .hub => .base
  | .leaf _ => .hub

instance : PredOrder (Node k) where
  pred := parent
  pred_le x := by
    change Rel (parent x) x
    cases x <;> exact True.intro
  min_of_le_pred := by
    intro x hx
    change Rel x (parent x) at hx
    cases x with
    | base => intro y _; exact bot_le
    | hub => exact False.elim hx
    | leaf _ => exact False.elim hx
  le_pred_of_lt := by
    intro x y h
    rcases lt_iff_le_not_ge.mp h with ⟨hxy, hyx⟩
    change Rel x y at hxy
    change ¬ Rel y x at hyx
    change Rel x (parent y)
    cases x <;> cases y <;> dsimp only [parent] <;> simp_all [Rel]

def rank : Node k → ℕ
  | .base => 0
  | .hub => 1
  | .leaf _ => 2

theorem rank_lt {x y : Node k} (h : x < y) : rank x < rank y := by
  rcases lt_iff_le_not_ge.mp h with ⟨hxy, hyx⟩
  change Rel x y at hxy
  change ¬ Rel y x at hyx
  cases x <;> cases y <;> dsimp only [rank] <;> simp_all [Rel]

instance : WellFoundedLT (Node k) where
  wf := by
    apply Subrelation.wf _ (measure (rank (k := k))).wf
    intro x y h
    exact rank_lt h

def color : Node k → Fin 3
  | .base => 1
  | .hub => 2
  | .leaf _ => 2

/-- The block B_{k+2} with a b root, a c hub, and k c leaves. -/
def B (k : ℕ) : LTree where
  tree := { α := Node k }
  finite := inferInstanceAs (Finite (Node k))
  label := color

theorem card_B (k : ℕ) : Nat.card (B k).tree = k + 2 := by
  change Nat.card (Node k) = k + 2
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_option, Fintype.card_fin] using
    Fintype.card_congr (nodeEquiv k)

def terminalHub (k : ℕ) : TerminalHub (B k) k where
  hub := Node.hub
  leaves := ⟨Node.leaf, fun _ _ h => Node.leaf.inj h⟩
  hub_color := rfl
  leaf_color _ := rfl
  hub_lt_leaf i := by
    change (Node.hub : Node k) < Node.leaf i
    rw [lt_iff_le_not_ge]
    exact ⟨True.intro, id⟩
  cases_color x hx := by
    change color (k := k) x = 2 at hx
    cases x with
    | base => exact ((by decide : (1 : Fin 3) ≠ 2) hx).elim
    | hub => exact Or.inl rfl
    | leaf i => exact Or.inr ⟨i, rfl⟩

def castNode (h : k ≤ l) : Node k → Node l
  | .base => .base
  | .hub => .hub
  | .leaf i => .leaf (Fin.castLE h i)

theorem castNode_injective (h : k ≤ l) : Function.Injective (castNode h) := by
  intro x y e
  cases x <;> cases y <;> first
  | rfl
  | exact congrArg Node.leaf
      (Fin.ext (congrArg (fun i : Fin l => i.val) (Node.leaf.inj e)))
  | cases e

theorem castNode_meet (h : k ≤ l) (x y : Node k) :
    castNode h (meet x y) = meet (castNode h x) (castNode h y) := by
  cases x <;> cases y <;> try rfl
  rename_i i j
  by_cases e : i = j
  · subst j
    simp [meet, castNode]
  · have he : Fin.castLE h i ≠ Fin.castLE h j := fun he =>
      e (Fin.ext (congrArg (fun z : Fin l => z.val) he))
    simp only [meet, castNode, if_neg e, if_neg he]

theorem embeds_B_iff (k l : ℕ) : Embeds (B k) (B l) ↔ k ≤ l := by
  refine ⟨terminalHub_le_of_embeds (terminalHub k) (terminalHub l), ?_⟩
  intro h
  refine ⟨⟨castNode h, castNode_injective h⟩, ?_, ?_⟩
  · intro x
    change color (castNode h x) = color x
    cases x <;> rfl
  · exact castNode_meet h

theorem eq_base_of_label_one {x : (B k).tree} (hx : (B k).label x = 1) :
    x = Node.base := by
  change color (k := k) x = 1 at hx
  cases x with
  | base => rfl
  | hub => exact ((by decide : (2 : Fin 3) ≠ 1) hx).elim
  | leaf _ => exact ((by decide : (2 : Fin 3) ≠ 1) hx).elim

theorem no_b_pair (k : ℕ) :
    ¬ ∃ x y : (B k).tree, x < y ∧ (B k).label x = 1 ∧ (B k).label y = 1 := by
  rintro ⟨x, y, hxy, hx, hy⟩
  exact (ne_of_lt hxy) ((eq_base_of_label_one hx).trans (eq_base_of_label_one hy).symm)

theorem no_c_chain (k : ℕ) (v : (B k).tree) : ¬ StartsCChain (B k) v := by
  rintro ⟨hv, x, y, hvx, hxy, _, _⟩
  have h₁ := rank_lt (k := k) hvx
  have h₂ := rank_lt (k := k) hxy
  have hy : rank (k := k) y ≤ 2 := by
    cases y <;> dsimp only [rank] <;> decide
  have hv' : 1 ≤ rank (k := k) v := by
    rcases (terminalHub k).cases_color v hv with e | ⟨i, e⟩
    · rw [e]; exact Nat.le_refl 1
    · rw [← e]; exact Nat.le_succ 1
  omega

end OMA.S_mo_515469.Worker.Star

namespace OMA.S_mo_515469.Pad

def SizeBound (Z : ℕ → ℕ → ℕ → LTree) : Prop :=
  ∀ u r s, Nat.card (Z u r s).tree ≤ 6 + 2 * u + r + s

def EmbedBounds (Z : ℕ → ℕ → ℕ → LTree) : Prop :=
  ∀ ⦃u r s u' r' s' : ℕ⦄, Embeds (Z u r s) (Z u' r' s') →
    u ≤ u' ∧ (u = u' → r ≤ r' ∧ s ≤ s')

def row (Z : ℕ → ℕ → ℕ → LTree) (u r : ℕ) : ℕ → List LTree
  | 0 => [Z u r 0]
  | h + 1 => Z u r (h + 1) :: row Z u r h

def rows (Z : ℕ → ℕ → ℕ → LTree) (u : ℕ) : ℕ → ℕ → List LTree
  | 0, h => row Z u 0 h
  | r + 1, h => row Z u (r + 1) h ++ rows Z u r (2 * h + 2)

variable {Z : ℕ → ℕ → ℕ → LTree}

theorem row_length (u r h : ℕ) : (row Z u r h).length = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [row, List.length_cons, ih]

theorem rows_length (u r h : ℕ) :
    (rows Z u r h).length + h + r + 3 = 2 ^ (r + 1) * (h + 2) := by
  induction r generalizing h with
  | zero =>
    rw [rows, row_length]
    change h + 1 + h + 0 + 3 = 2 * (h + 2)
    omega
  | succ r ih =>
    have he := ih (2 * h + 2)
    have hmul : (2 : ℕ) ^ (r + 1) * (2 * h + 2 + 2) =
        (2 ^ (r + 1) * 2) * (h + 2) := by ring
    rw [hmul] at he
    rw [rows, List.length_append, row_length, Nat.pow_succ]
    omega

theorem rows_length_zero (u r : ℕ) :
    (rows Z u r 0).length = 2 ^ (r + 2) - (r + 3) := by
  have he := rows_length (Z := Z) u r 0
  change (rows Z u r 0).length = 2 ^ ((r + 1) + 1) - (r + 3)
  rw [Nat.pow_succ]
  omega

private theorem row_mem {u r h : ℕ} {x : LTree} (hx : x ∈ row Z u r h) :
    ∃ s : ℕ, s ≤ h ∧ x = Z u r s := by
  induction h with
  | zero =>
    exact ⟨0, le_rfl, by simpa [row] using hx⟩
  | succ h ih =>
    change x ∈ Z u r (h + 1) :: row Z u r h at hx
    rcases List.mem_cons.mp hx with he | ht
    · exact ⟨h + 1, le_rfl, he⟩
    · obtain ⟨s, hs, he⟩ := ih ht
      exact ⟨s, hs.trans (Nat.le_succ h), he⟩

private theorem rows_mem {u r h : ℕ} {x : LTree} (hx : x ∈ rows Z u r h) :
    ∃ r' s : ℕ, r' ≤ r ∧ x = Z u r' s := by
  induction r generalizing h with
  | zero =>
    change x ∈ row Z u 0 h at hx
    obtain ⟨s, _, he⟩ := row_mem hx
    exact ⟨0, s, le_rfl, he⟩
  | succ r ih =>
    change x ∈ row Z u (r + 1) h ++ rows Z u r (2 * h + 2) at hx
    rcases List.mem_append.mp hx with hh | ht
    · obtain ⟨s, _, he⟩ := row_mem hh
      exact ⟨r + 1, s, le_rfl, he⟩
    · obtain ⟨r', s, hr', he⟩ := ih (h := 2 * h + 2) ht
      exact ⟨r', s, hr'.trans (Nat.le_succ r), he⟩

private theorem singleton_segment {offset : ℕ} {x : LTree}
    (hs : Nat.card x.tree ≤ offset + 1) : Segment offset [x] := by
  refine ⟨by simp, ?_⟩
  rintro ⟨i, hi⟩
  change i < 1 at hi
  have hi0 : i = 0 := by omega
  subst i
  exact hs

theorem row_segment (hsize : SizeBound Z) (hemb : EmbedBounds Z)
    (u r h : ℕ) {offset : ℕ} (hbound : 6 + 2 * u + r + h ≤ offset + 1) :
    Segment offset (row Z u r h) := by
  induction h generalizing offset with
  | zero => exact singleton_segment ((hsize u r 0).trans hbound)
  | succ h ih =>
    have hh : Segment offset [Z u r (h + 1)] :=
      singleton_segment ((hsize u r (h + 1)).trans hbound)
    have ht : Segment (offset + 1) (row Z u r h) :=
      ih (offset := offset + 1) (by omega)
    have hc : NoCrossEmbeds [Z u r (h + 1)] (row Z u r h) := by
      intro x hx y hy he
      have hx' : x = Z u r (h + 1) := by simpa using hx
      subst x
      obtain ⟨s, hs, rfl⟩ := row_mem hy
      have hle := ((hemb he).2 rfl).2
      omega
    exact segment_append hh ht hc

theorem row_noCross_rows (hemb : EmbedBounds Z) (u r h k : ℕ) :
    NoCrossEmbeds (row Z u (r + 1) h) (rows Z u r k) := by
  intro x hx y hy he
  obtain ⟨s, _, rfl⟩ := row_mem hx
  obtain ⟨r', s', hr', rfl⟩ := rows_mem hy
  have hle := ((hemb he).2 rfl).1
  omega

theorem rows_noCross_of_lt (hemb : EmbedBounds Z)
    {u v r r' h h' : ℕ} (hu : v < u) :
    NoCrossEmbeds (rows Z u r h) (rows Z v r' h') := by
  intro x hx y hy he
  obtain ⟨rx, sx, _, rfl⟩ := rows_mem hx
  obtain ⟨ry, sy, _, rfl⟩ := rows_mem hy
  exact (not_le_of_gt hu) (hemb he).1

theorem rows_segment (hsize : SizeBound Z) (hemb : EmbedBounds Z)
    (u r h : ℕ) {offset : ℕ} (hbound : 6 + 2 * u + r + h ≤ offset + 1) :
    Segment offset (rows Z u r h) := by
  induction r generalizing h offset with
  | zero => exact row_segment hsize hemb u 0 h hbound
  | succ r ih =>
    have hh := row_segment hsize hemb u (r + 1) h hbound
    have ht : Segment (offset + (row Z u (r + 1) h).length)
        (rows Z u r (2 * h + 2)) := by
      apply ih
      rw [row_length]
      omega
    exact segment_append hh ht (row_noCross_rows hemb u r h (2 * h + 2))

theorem first_length : (rows Z 1 9 0).length = 2036 := by
  rw [rows_length_zero]; norm_num

theorem second_length : (rows Z 0 200 0).length = 2 ^ 202 - 203 :=
  rows_length_zero 0 200

theorem second_length_ge : 10 ^ 60 ≤ (rows Z 0 200 0).length := by
  rw [second_length]
  norm_num

theorem padding_segments (hsize : SizeBound Z) (hemb : EmbedBounds Z) :
    Segment 20 (rows Z 1 9 0) ∧
      Segment (20 + (rows Z 1 9 0).length) (rows Z 0 200 0) := by
  refine ⟨rows_segment hsize hemb 1 9 0 (offset := 20) (by decide), ?_⟩
  apply rows_segment hsize hemb
  rw [first_length]
  decide

theorem padding_segment (hsize : SizeBound Z) (hemb : EmbedBounds Z) :
    Segment 20 (rows Z 1 9 0 ++ rows Z 0 200 0) := by
  obtain ⟨hfirst, hsecond⟩ := padding_segments hsize hemb
  have hu : (0 : ℕ) < 1 := by decide
  exact segment_append hfirst hsecond (rows_noCross_of_lt hemb hu)

theorem padding_length_ge : 10 ^ 60 ≤ (rows Z 1 9 0 ++ rows Z 0 200 0).length := by
  rw [List.length_append]
  exact (second_length_ge (Z := Z)).trans (Nat.le_add_left _ _)

end OMA.S_mo_515469.Pad

namespace OMA.S_mo_515469.Fork

inductive Node (p q : ℕ)
  | root
  | l (i : Fin p)
  | r (j : Fin q)
  deriving DecidableEq

variable {p q r s : ℕ}

def nodeEquiv (p q : ℕ) : Node p q ≃ Option (Fin p ⊕ Fin q) where
  toFun
    | .root => none
    | .l i => some (.inl i)
    | .r j => some (.inr j)
  invFun
    | none => .root
    | some (.inl i) => .l i
    | some (.inr j) => .r j
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some y => cases y <;> rfl

instance : Fintype (Node p q) :=
  Fintype.ofEquiv (Option (Fin p ⊕ Fin q)) (nodeEquiv p q).symm

def Rel : Node p q → Node p q → Prop
  | .root, _ => True
  | .l i, .l j => i ≤ j
  | .r i, .r j => i ≤ j
  | _, _ => False

def meet : Node p q → Node p q → Node p q
  | .l i, .l j => .l (min i j)
  | .r i, .r j => .r (min i j)
  | _, _ => .root

instance : SemilatticeInf (Node p q) where
  le := Rel
  le_refl x := by
    cases x <;> simp [Rel]
  le_trans x y z hxy hyz := by
    change Rel x y at hxy
    change Rel y z at hyz
    cases x <;> cases y <;> cases z <;> simp_all only [Rel] <;>
      exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    change Rel x y at hxy
    change Rel y x at hyx
    cases x <;> cases y <;> simp_all only [Rel] <;> first
    | rfl
    | exact congrArg Node.l (le_antisymm hxy hyx)
    | exact congrArg Node.r (le_antisymm hxy hyx)
  inf := meet
  inf_le_left x y := by
    cases x <;> cases y <;> simp only [meet, Rel] <;> exact min_le_left _ _
  inf_le_right x y := by
    cases x <;> cases y <;> simp only [meet, Rel] <;> exact min_le_right _ _
  le_inf x y z hxy hxz := by
    change Rel x y at hxy
    change Rel x z at hxz
    cases x <;> cases y <;> cases z <;> simp_all only [meet, Rel] <;>
      exact le_min hxy hxz

instance : OrderBot (Node p q) where
  bot := .root
  bot_le _ := True.intro

private def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def parent : Node p q → Node p q
  | .root => .root
  | .l i => if i.val = 0 then .root else .l (prev i)
  | .r i => if i.val = 0 then .root else .r (prev i)

instance : PredOrder (Node p q) where
  pred := parent
  pred_le x := by
    change Rel (parent x) x
    cases x
    case root => exact True.intro
    all_goals
      rename_i i
      by_cases hi : i.val = 0
      · simp only [parent, if_pos hi, Rel]
      · rw [parent, if_neg hi]
        exact Nat.sub_le _ _
  min_of_le_pred := by
    intro x h
    change Rel x (parent x) at h
    cases x
    case root =>
      intro y _
      exact bot_le
    all_goals
      rename_i i
      by_cases hi : i.val = 0
      · rw [parent, if_pos hi] at h
        exact False.elim h
      · rw [parent, if_neg hi] at h
        change i.val ≤ i.val - 1 at h
        exfalso
        omega
  le_pred_of_lt := by
    intro x y h
    rcases lt_iff_le_not_ge.mp h with ⟨hxy, hyx⟩
    change Rel x y at hxy
    change ¬ Rel y x at hyx
    change Rel x (parent y)
    cases x <;> cases y <;> simp_all only [Rel, not_true_eq_false]
    all_goals
      rename_i i j
      change i.val ≤ j.val at hxy
      change ¬ j.val ≤ i.val at hyx
      have hj : j.val ≠ 0 := by omega
      rw [parent, if_neg hj]
      change i.val ≤ j.val - 1
      omega

def height : Node p q → ℕ
  | .root => 0
  | .l i => i.val + 1
  | .r j => j.val + 1

theorem height_lt {x y : Node p q} (h : x < y) : height x < height y := by
  rcases lt_iff_le_not_ge.mp h with ⟨hxy, hyx⟩
  change Rel x y at hxy
  change ¬ Rel y x at hyx
  cases x <;> cases y <;>
    simp_all only [Rel, height, Fin.le_def, not_true_eq_false] <;> omega

instance : WellFoundedLT (Node p q) where
  wf := by
    apply Subrelation.wf _ (measure (height (p := p) (q := q))).wf
    intro x y h
    exact height_lt h

def D (p q : ℕ) : LTree where
  tree := { α := Node p q }
  finite := inferInstanceAs (Finite (Node p q))
  label := fun _ => 2

theorem card_D (p q : ℕ) : Nat.card (D p q).tree = p + q + 1 := by
  change Nat.card (Node p q) = p + q + 1
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] using
    Fintype.card_congr (nodeEquiv p q)

private theorem index_bound {n : ℕ} (g : Fin n → ℕ) (hg : StrictMono g)
    (hpos : ∀ i, 0 < g i) (k : ℕ) (hk : k < n) : k + 1 ≤ g ⟨k, hk⟩ := by
  induction k with
  | zero => exact hpos ⟨0, hk⟩
  | succ k ih =>
    have hk' : k < n := by omega
    have hlt : (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') (hg hlt))

private theorem bounds_of_incomparable {x y : Node r s}
    (hxy : ¬ Rel x y) (hyx : ¬ Rel y x) (hpq : q ≤ p) (hrs : s ≤ r)
    (hx : p ≤ height x) (hy : q ≤ height y) : p ≤ r ∧ q ≤ s := by
  cases x <;> cases y <;> simp_all only [Rel, height, Fin.le_def, not_true_eq_false]
  all_goals
    rename_i i j
    have hi := i.isLt
    have hj := j.isLt
    constructor <;> omega

theorem coords_le_of_embeds (hpq : q ≤ p) (hq : 1 ≤ q) (hrs : s ≤ r) (_hs : 1 ≤ s)
    (he : Embeds (D p q) (D r s)) : p ≤ r ∧ q ≤ s := by
  obtain ⟨f, _, hi⟩ := he
  have hlt {x y : Node p q} (h : x < y) : f x < f y :=
    (Worker.map_lt_iff (S := D p q) (T := D r s) f hi).2 h
  have hle {x y : Node p q} : f x ≤ f y ↔ x ≤ y :=
    Worker.map_le_iff (S := D p q) (T := D r s) f hi
  have bound {n : ℕ} (arm : Fin n → Node p q) (ha : StrictMono arm)
      (hb : ∀ i, Node.root < arm i) (hn : 1 ≤ n) :
      n ≤ height (f (arm ⟨n - 1, by omega⟩)) := by
    have h := index_bound (fun j : Fin n => height (f (arm j)))
      (fun _ _ e => height_lt (hlt (ha e)))
      (fun j => Nat.lt_of_le_of_lt (Nat.zero_le _) (height_lt (hlt (hb j))))
      (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn] at h
    exact h
  let i : Fin p := ⟨p - 1, by omega⟩
  let j : Fin q := ⟨q - 1, by omega⟩
  have hx : p ≤ height (f (Node.l i)) :=
    bound Node.l
      (fun a b h => lt_iff_le_not_ge.mpr ⟨h.le, (not_le_of_gt h : ¬ b ≤ a)⟩)
      (fun _ => lt_iff_le_not_ge.mpr ⟨True.intro, id⟩) (hq.trans hpq)
  have hy : q ≤ height (f (Node.r j)) :=
    bound Node.r
      (fun a b h => lt_iff_le_not_ge.mpr ⟨h.le, (not_le_of_gt h : ¬ b ≤ a)⟩)
      (fun _ => lt_iff_le_not_ge.mpr ⟨True.intro, id⟩) hq
  exact bounds_of_incomparable
    (fun h => (hle (x := Node.l i) (y := Node.r j)).mp h)
    (fun h => (hle (x := Node.r j) (y := Node.l i)).mp h)
    hpq hrs hx hy

theorem no_forward_embed (hpq : q ≤ p) (hq : 1 ≤ q) (hrs : s ≤ r) (hs : 1 ≤ s)
    (hsum : r + s ≤ p + q) (hne : (p, q) ≠ (r, s)) : ¬ Embeds (D p q) (D r s) := by
  intro h
  obtain ⟨hp, hq'⟩ := coords_le_of_embeds hpq hq hrs hs h
  exact hne (Worker.pair_eq_of_le_of_sum_le hp hq' hsum)

end OMA.S_mo_515469.Fork

namespace OMA.S_mo_515469.Worker

def SmallBelow (T : LTree) : Prop :=
  ∀ b : T.tree, T.label b = 1 →
    (∀ w : T.tree, b < w → T.label w ≠ 1) ∧
    (∀ x y : T.tree, b < x → b < y → T.label x = 2 → T.label y = 2 →
      x ≤ y ∨ y ≤ x)

theorem embeds_trans {S T U : LTree}
    (hst : Embeds S T) (htu : Embeds T U) : Embeds S U := by
  obtain ⟨f, hfl, hfi⟩ := hst
  obtain ⟨g, hgl, hgi⟩ := htu
  refine ⟨⟨fun x => g (f x), fun _ _ h => f.injective (g.injective h)⟩, ?_, ?_⟩
  · intro x
    exact (hgl (f x)).trans (hfl x)
  · intro x y
    change g (f (x ⊓ y)) = g (f x) ⊓ g (f y)
    rw [hfi x y, hgi (f x) (f y)]

private theorem not_comparable_of_meet_eq {α : Type*} [SemilatticeInf α]
    {x y z : α} (hx : z < x) (hy : z < y) (hmeet : x ⊓ y = z) :
    ¬ (x ≤ y ∨ y ≤ x) := by
  rintro (hxy | hyx)
  · exact (ne_of_lt hx) (hmeet.symm.trans (inf_eq_left.mpr hxy))
  · exact (ne_of_lt hy) (hmeet.symm.trans (inf_eq_right.mpr hyx))

private theorem fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

theorem embeds_B4_iff {T : LTree} :
    Embeds (Star.B 2) T ↔
      ∃ b hub x y : T.tree,
        T.label b = 1 ∧ T.label hub = 2 ∧ T.label x = 2 ∧ T.label y = 2 ∧
        b < hub ∧ hub < x ∧ hub < y ∧ x ⊓ y = hub := by
  constructor
  · rintro ⟨f, hl, hi⟩
    let b : (Star.B 2).tree := Star.Node.base
    let centerNode : (Star.B 2).tree := Star.Node.hub
    let x : (Star.B 2).tree := Star.Node.leaf 0
    let y : (Star.B 2).tree := Star.Node.leaf 1
    have hbh : b < centerNode := by
      change (Star.Node.base : Star.Node 2) < Star.Node.hub
      exact lt_iff_le_not_ge.mpr ⟨True.intro, id⟩
    have hhx : centerNode < x := (Star.terminalHub 2).hub_lt_leaf 0
    have hhy : centerNode < y := (Star.terminalHub 2).hub_lt_leaf 1
    have hmeet : x ⊓ y = centerNode := by
      change Star.meet (Star.Node.leaf (0 : Fin 2)) (Star.Node.leaf 1) =
        Star.Node.hub
      simp only [Star.meet, if_neg (by decide : (0 : Fin 2) ≠ 1)]
    refine ⟨f b, f centerNode, f x, f y, hl b, hl centerNode, hl x, hl y, ?_, ?_, ?_, ?_⟩
    · exact (map_lt_iff f hi).2 hbh
    · exact (map_lt_iff f hi).2 hhx
    · exact (map_lt_iff f hi).2 hhy
    · rw [← hi x y, hmeet]
  · rintro ⟨b, hub, x, y, hb, hh, hx, hy, hbh, hhx, hhy, hmeet⟩
    let leafImage : Fin 2 → T.tree := fun i => if i = 0 then x else y
    have hzero : leafImage 0 = x := by
      simp [leafImage]
    have hone : leafImage 1 = y := by
      simp only [leafImage, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    have hleafLabel (i : Fin 2) : T.label (leafImage i) = 2 := by
      rcases fin_two_cases i with rfl | rfl
      · rw [hzero]
        exact hx
      · rw [hone]
        exact hy
    have hleafLt (i : Fin 2) : hub < leafImage i := by
      rcases fin_two_cases i with rfl | rfl
      · rw [hzero]
        exact hhx
      · rw [hone]
        exact hhy
    have hbaseLt (i : Fin 2) : b < leafImage i := hbh.trans (hleafLt i)
    have hleafMeet (i j : Fin 2) (hne : i ≠ j) :
        leafImage i ⊓ leafImage j = hub := by
      rcases fin_two_cases i with rfl | rfl <;>
        rcases fin_two_cases j with rfl | rfl
      · exact (hne rfl).elim
      · rw [hzero, hone]
        exact hmeet
      · rw [hone, hzero, inf_comm]
        exact hmeet
      · exact (hne rfl).elim
    let f : Star.Node 2 → T.tree := fun
      | .base => b
      | .hub => hub
      | .leaf i => leafImage i
    have hinj : Function.Injective f := by
      intro u v e
      cases u with
      | base =>
        cases v with
        | base => rfl
        | hub => exact (ne_of_lt hbh e).elim
        | leaf j => exact (ne_of_lt (hbaseLt j) e).elim
      | hub =>
        cases v with
        | base => exact (ne_of_lt hbh e.symm).elim
        | hub => rfl
        | leaf j => exact (ne_of_lt (hleafLt j) e).elim
      | leaf i =>
        cases v with
        | base => exact (ne_of_lt (hbaseLt i) e.symm).elim
        | hub => exact (ne_of_lt (hleafLt i) e.symm).elim
        | leaf j =>
          by_cases hij : i = j
          · exact congrArg Star.Node.leaf hij
          · change leafImage i = leafImage j at e
            have hm := hleafMeet i j hij
            rw [← e, inf_idem] at hm
            exact (ne_of_lt (hleafLt i) hm.symm).elim
    refine ⟨⟨f, hinj⟩, ?_, ?_⟩
    · intro u
      change T.label (f u) = Star.color u
      cases u with
      | base => exact hb
      | hub => exact hh
      | leaf i => exact hleafLabel i
    · intro u v
      change f (Star.meet u v) = f u ⊓ f v
      cases u with
      | base =>
        cases v with
        | base => simp only [Star.meet, inf_idem]
        | hub => exact (inf_eq_left.mpr hbh.le).symm
        | leaf j => exact (inf_eq_left.mpr (hbaseLt j).le).symm
      | hub =>
        cases v with
        | base => exact (inf_eq_right.mpr hbh.le).symm
        | hub => simp only [Star.meet, inf_idem]
        | leaf j => exact (inf_eq_left.mpr (hleafLt j).le).symm
      | leaf i =>
        cases v with
        | base => exact (inf_eq_right.mpr (hbaseLt i).le).symm
        | hub => exact (inf_eq_right.mpr (hleafLt i).le).symm
        | leaf j =>
          by_cases hij : i = j
          · subst j
            simp [Star.meet]
          · rw [Star.meet, if_neg hij]
            exact (hleafMeet i j hij).symm

theorem not_embeds_B4_of_smallBelow {T : LTree} (hsmall : SmallBelow T) :
    ¬ Embeds (Star.B 2) T := by
  intro h
  obtain ⟨b, hub, x, y, hb, _, hx, hy, hbh, hhx, hhy, hmeet⟩ :=
    embeds_B4_iff.mp h
  exact not_comparable_of_meet_eq hhx hhy hmeet
    ((hsmall b hb).2 x y (hbh.trans hhx) (hbh.trans hhy) hx hy)

theorem noCrossEmbeds_B4_smallBelow {xs ys : List LTree}
    (hx : ∀ x ∈ xs, Embeds (Star.B 2) x)
    (hy : ∀ y ∈ ys, SmallBelow y) : NoCrossEmbeds xs ys := by
  intro x hxm y hym hxy
  exact not_embeds_B4_of_smallBelow (hy y hym) (embeds_trans (hx x hxm) hxy)

theorem segment_append_B4_smallBelow {offset : ℕ} {xs ys : List LTree}
    (hxs : Segment offset xs) (hys : Segment (offset + xs.length) ys)
    (hx : ∀ x ∈ xs, Embeds (Star.B 2) x)
    (hy : ∀ y ∈ ys, SmallBelow y) :
    Segment offset (xs ++ ys) :=
  segment_append hxs hys (noCrossEmbeds_B4_smallBelow hx hy)

namespace FixedFork

inductive Node
  | root
  | leaf (side : Bool)
  deriving DecidableEq

private def nodeEquiv : Node ≃ Option Bool where
  toFun
    | .root => none
    | .leaf side => some side
  invFun
    | none => .root
    | some side => .leaf side
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype Node := Fintype.ofEquiv (Option Bool) nodeEquiv.symm

def Rel : Node → Node → Prop
  | .root, _ => True
  | .leaf i, .leaf j => i = j
  | .leaf _, .root => False

def meet : Node → Node → Node
  | .root, _ => .root
  | _, .root => .root
  | .leaf i, .leaf j => if i = j then .leaf i else .root

instance : SemilatticeInf Node where
  le := Rel
  le_refl x := by
    cases x <;> simp [Rel]
  le_trans x y z hxy hyz := by
    change Rel x y at hxy
    change Rel y z at hyz
    cases x <;> cases y <;> cases z <;> simp_all [Rel]
  le_antisymm x y hxy hyx := by
    change Rel x y at hxy
    change Rel y x at hyx
    cases x <;> cases y <;> simp_all [Rel]
  inf := meet
  inf_le_left x y := by
    cases x <;> cases y <;> dsimp only [meet] <;>
      (try split_ifs) <;> simp_all [Rel]
  inf_le_right x y := by
    cases x <;> cases y <;> dsimp only [meet] <;>
      (try split_ifs) <;> simp_all [Rel]
  le_inf x y z hxy hxz := by
    change Rel x y at hxy
    change Rel x z at hxz
    cases x <;> cases y <;> cases z <;> dsimp only [meet] <;>
      (try split_ifs) <;> simp_all [Rel]

instance : OrderBot Node where
  bot := .root
  bot_le x := by
    change Rel .root x
    exact True.intro

instance : PredOrder Node where
  pred := fun _ => .root
  pred_le x := by
    change Rel .root x
    exact True.intro
  min_of_le_pred := by
    intro x hx
    change Rel x .root at hx
    cases x with
    | root =>
      intro y _
      exact bot_le
    | leaf _ => exact False.elim hx
  le_pred_of_lt := by
    intro x y h
    rcases lt_iff_le_not_ge.mp h with ⟨hxy, hyx⟩
    change Rel x y at hxy
    change ¬ Rel y x at hyx
    change Rel x .root
    cases x <;> cases y <;> simp_all [Rel]

private def rank : Node → ℕ
  | .root => 0
  | .leaf _ => 1

instance : WellFoundedLT Node where
  wf := by
    apply Subrelation.wf _ (measure rank).wf
    intro x y h
    rcases lt_iff_le_not_ge.mp h with ⟨hxy, hyx⟩
    change Rel x y at hxy
    change ¬ Rel y x at hyx
    change rank x < rank y
    cases x <;> cases y <;> simp_all [Rel, rank]

def color : Node → Fin 3
  | .root => 1
  | .leaf _ => 2

def tree : LTree where
  tree := { α := Node }
  finite := inferInstanceAs (Finite Node)
  label := color

theorem root_lt_leaf (side : Bool) : Node.root < Node.leaf side := by
  exact lt_iff_le_not_ge.mpr ⟨True.intro, id⟩

end FixedFork

noncomputable def fourthTree : LTree where
  tree := { α := Fin 4 }
  finite := inferInstanceAs (Finite (Fin 4))
  label := fun v => if (v : Fin 4) = 0 then 1 else 2

noncomputable def fixedFive : List LTree :=
  [firstTree, secondTree 1, FixedFork.tree, fourthTree, Star.B 3]

theorem not_embeds_firstTree_of_no_a {T : LTree}
    (ha : ∀ v : T.tree, T.label v ≠ 0) : ¬ Embeds firstTree T := by
  rintro ⟨f, hl, _⟩
  let v : firstTree.tree := (0 : Fin 1)
  exact ha (f v) (hl v)

theorem not_embeds_secondTree_one_of_no_b_pair {T : LTree}
    (hb : ∀ b : T.tree, T.label b = 1 →
      ∀ w : T.tree, b < w → T.label w ≠ 1) : ¬ Embeds (secondTree 1) T := by
  intro h
  obtain ⟨b, w, hbw, hbl, hwl⟩ := (embeds_second_iff 1 T).mp h
  exact hb b hbl w hbw hwl

theorem not_embeds_fixedFork_of_no_split {T : LTree}
    (hno : ∀ b x y : T.tree, T.label b = 1 → T.label x = 2 → T.label y = 2 →
      b < x → b < y → x ⊓ y ≠ b) : ¬ Embeds FixedFork.tree T := by
  rintro ⟨f, hl, hi⟩
  let b : (FixedFork.tree).tree := FixedFork.Node.root
  let x : (FixedFork.tree).tree := FixedFork.Node.leaf false
  let y : (FixedFork.tree).tree := FixedFork.Node.leaf true
  have hbx : b < x := FixedFork.root_lt_leaf false
  have hby : b < y := FixedFork.root_lt_leaf true
  have hmeet : x ⊓ y = b := by
    change FixedFork.meet (FixedFork.Node.leaf false) (FixedFork.Node.leaf true) =
      FixedFork.Node.root
    simp [FixedFork.meet]
  apply hno (f b) (f x) (f y) (hl b) (hl x) (hl y)
    ((map_lt_iff f hi).2 hbx) ((map_lt_iff f hi).2 hby)
  rw [← hi x y, hmeet]

theorem not_embeds_fixedFork_of_comparable {T : LTree}
    (hc : ∀ b : T.tree, T.label b = 1 →
      ∀ x y : T.tree, b < x → b < y → T.label x = 2 → T.label y = 2 →
        x ≤ y ∨ y ≤ x) : ¬ Embeds FixedFork.tree T := by
  apply not_embeds_fixedFork_of_no_split
  intro b x y hb hx hy hbx hby hmeet
  exact not_comparable_of_meet_eq hbx hby hmeet (hc b hb x y hbx hby hx hy)

theorem not_embeds_fourthTree_of_no_c_chain {T : LTree}
    (hc : ∀ b v : T.tree, T.label b = 1 → b < v → ¬ StartsCChain T v) :
    ¬ Embeds fourthTree T := by
  rintro ⟨f, hl, hi⟩
  let b : fourthTree.tree := (0 : Fin 4)
  let x : fourthTree.tree := (1 : Fin 4)
  let y : fourthTree.tree := (2 : Fin 4)
  let z : fourthTree.tree := (3 : Fin 4)
  have hbx : b < x := by
    change (0 : Fin 4) < 1
    decide
  have hxy : x < y := by
    change (1 : Fin 4) < 2
    decide
  have hyz : y < z := by
    change (2 : Fin 4) < 3
    decide
  exact hc (f b) (f x) (hl b) ((map_lt_iff f hi).2 hbx)
    ⟨hl x, f y, f z, (map_lt_iff f hi).2 hxy, (map_lt_iff f hi).2 hyz, hl y, hl z⟩

theorem not_embeds_B5_of_smallBelow {T : LTree} (hsmall : SmallBelow T) :
    ¬ Embeds (Star.B 3) T := by
  intro h
  have h45 : Embeds (Star.B 2) (Star.B 3) :=
    (Star.embeds_B_iff 2 3).2 (by decide)
  exact not_embeds_B4_of_smallBelow hsmall (embeds_trans h45 h)

theorem noCrossEmbeds_fixedFive_smallBelow {ys : List LTree}
    (ha : ∀ y ∈ ys, ∀ v : y.tree, y.label v ≠ 0)
    (hs : ∀ y ∈ ys, SmallBelow y)
    (hc : ∀ y ∈ ys, ∀ b v : y.tree, y.label b = 1 → b < v → ¬ StartsCChain y v) :
    NoCrossEmbeds fixedFive ys := by
  intro x hx y hy
  change x ∈ [firstTree, secondTree 1, FixedFork.tree, fourthTree, Star.B 3] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact not_embeds_firstTree_of_no_a (ha y hy)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact not_embeds_secondTree_one_of_no_b_pair (fun b hb => (hs y hy b hb).1)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact not_embeds_fixedFork_of_comparable (fun b hb => (hs y hy b hb).2)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact not_embeds_fourthTree_of_no_c_chain (hc y hy)
  rcases List.mem_cons.mp hx with rfl | hx
  · exact not_embeds_B5_of_smallBelow (hs y hy)
  · simp at hx

end OMA.S_mo_515469.Worker

namespace OMA.S_mo_515469.Census

noncomputable def count (T : LTree) (d : Fin 3) : ℕ :=
  Nat.card {x : T.tree // T.label x = d}

noncomputable def active (T : LTree) : ℕ :=
  Nat.card {x : T.tree // T.label x = 2 ∧
    ∃ y : T.tree, x < y ∧ T.label y = 2}

theorem card_subtype_sum {α β : Type*} [Finite α] [Finite β]
    (P : α ⊕ β → Prop) :
    Nat.card {z : α ⊕ β // P z} =
      Nat.card {x : α // P (Sum.inl x)} +
      Nat.card {y : β // P (Sum.inr y)} := by
  let e : {z : α ⊕ β // P z} ≃
      ({x : α // P (Sum.inl x)} ⊕ {y : β // P (Sum.inr y)}) :=
    { toFun := fun
        | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
        | ⟨Sum.inr y, hy⟩ => Sum.inr ⟨y, hy⟩
      invFun := fun
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := by
        rintro ⟨z, hz⟩
        cases z <;> rfl
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨y, hy⟩) <;> rfl }
  let : Fintype {x : α // P (Sum.inl x)} := Fintype.ofFinite _
  let : Fintype {y : β // P (Sum.inr y)} := Fintype.ofFinite _
  rw [Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum]

private theorem subtype_card_le {S T : LTree}
    {P : S.tree → Prop} {Q : T.tree → Prop}
    (f : S.tree ↪ T.tree) (hf : ∀ x, P x → Q (f x)) :
    Nat.card {x : S.tree // P x} ≤ Nat.card {x : T.tree // Q x} := by
  let : Finite S.tree := S.finite
  let : Finite T.tree := T.finite
  let : Fintype {x : S.tree // P x} := Fintype.ofFinite _
  let : Fintype {x : T.tree // Q x} := Fintype.ofFinite _
  let g : {x : S.tree // P x} ↪ {x : T.tree // Q x} :=
    ⟨fun x => ⟨f x.val, hf x.val x.property⟩, by
      intro x y h
      apply Subtype.ext
      exact f.injective (congrArg (fun z : {v : T.tree // Q v} => z.val) h)⟩
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective g g.injective

theorem count_le_of_embeds {S T : LTree} (h : Embeds S T) (d : Fin 3) :
    count S d ≤ count T d := by
  obtain ⟨f, hl, _⟩ := h
  unfold count
  exact subtype_card_le (S := S) (T := T) f (fun x hx => (hl x).trans hx)

theorem active_le_of_embeds {S T : LTree} (h : Embeds S T) :
    active S ≤ active T := by
  obtain ⟨f, hl, hi⟩ := h
  unfold active
  apply subtype_card_le (S := S) (T := T) f
  rintro x ⟨hx, y, hxy, hy⟩
  exact ⟨(hl x).trans hx, f y, (Worker.map_lt_iff f hi).2 hxy, (hl y).trans hy⟩

theorem active_formula_strict {u u' s s' : ℕ} (h : u' < u) :
    2 + u' + (if u' + s' = 0 then 0 else 1) <
      2 + u + (if u + s = 0 then 0 else 1) := by
  have hn : u + s ≠ 0 := by omega
  rw [if_neg hn]
  by_cases hz : u' + s' = 0
  · rw [if_pos hz]
    omega
  · rw [if_neg hz]
    omega

theorem parameter_bounds {u r s u' r' s' : ℕ}
    (hb : 1 + r ≤ 1 + r')
    (hc : 5 + 2 * u + s ≤ 5 + 2 * u' + s')
    (ha : 2 + u + (if u + s = 0 then 0 else 1) ≤
      2 + u' + (if u' + s' = 0 then 0 else 1)) :
    u ≤ u' ∧ (u = u' → r ≤ r' ∧ s ≤ s') := by
  refine ⟨le_of_not_gt (fun h => (not_lt_of_ge ha) (active_formula_strict h)), ?_⟩
  intro h
  subst u'
  exact ⟨by omega, by omega⟩

theorem sizeBound {Z : ℕ → ℕ → ℕ → LTree}
    (hsize : ∀ u r s, Nat.card (Z u r s).tree = 6 + 2 * u + r + s) :
    Pad.SizeBound Z := by
  intro u r s
  exact (hsize u r s).le

theorem embedBounds {Z : ℕ → ℕ → ℕ → LTree}
    (hb : ∀ u r s, count (Z u r s) 1 = 1 + r)
    (hc : ∀ u r s, count (Z u r s) 2 = 5 + 2 * u + s)
    (ha : ∀ u r s, active (Z u r s) = 2 + u + (if u + s = 0 then 0 else 1)) :
    Pad.EmbedBounds Z := by
  intro u r s u' r' s' h
  apply parameter_bounds
  · simpa only [hb] using count_le_of_embeds h 1
  · simpa only [hc] using count_le_of_embeds h 2
  · simpa only [ha] using active_le_of_embeds h

theorem padding_segment {Z : ℕ → ℕ → ℕ → LTree}
    (hsize : ∀ u r s, Nat.card (Z u r s).tree = 6 + 2 * u + r + s)
    (hb : ∀ u r s, count (Z u r s) 1 = 1 + r)
    (hc : ∀ u r s, count (Z u r s) 2 = 5 + 2 * u + s)
    (ha : ∀ u r s, active (Z u r s) = 2 + u + (if u + s = 0 then 0 else 1)) :
    Segment 20 (Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0) :=
  Pad.padding_segment (sizeBound hsize) (embedBounds hb hc ha)

end OMA.S_mo_515469.Census

namespace OMA.S_mo_515469.Worker

private theorem fixedFive_second_no_a (v : (secondTree 1).tree) :
    (secondTree 1).label v ≠ 0 := by
  let i : Fin 2 := v
  change (if i = 0 then (1 : Fin 3) else 1) ≠ 0
  split <;> decide

private theorem fixedFive_fork_no_a (v : FixedFork.tree.tree) :
    FixedFork.tree.label v ≠ 0 := by
  change FixedFork.color v ≠ 0
  cases v <;> simp only [FixedFork.color] <;> decide

private theorem fixedFive_fourth_no_a (v : fourthTree.tree) :
    fourthTree.label v ≠ 0 := by
  let i : Fin 4 := v
  change (if i = 0 then (1 : Fin 3) else 2) ≠ 0
  split <;> decide

private theorem fixedFive_star_no_a (v : (Star.B 3).tree) :
    (Star.B 3).label v ≠ 0 := by
  change Star.color v ≠ 0
  cases v <;> simp only [Star.color] <;> decide

private theorem fixedFive_fork_b_eq_root {v : FixedFork.tree.tree}
    (hv : FixedFork.tree.label v = 1) : v = FixedFork.Node.root := by
  change FixedFork.color v = 1 at hv
  cases v with
  | root => rfl
  | leaf side => exact ((by decide : (2 : Fin 3) ≠ 1) hv).elim

private theorem fixedFive_fourth_b_eq_zero {v : fourthTree.tree}
    (hv : fourthTree.label v = 1) : v = (0 : Fin 4) := by
  let i : Fin 4 := v
  change (if i = 0 then (1 : Fin 3) else 2) = 1 at hv
  by_cases hz : i = 0
  · exact hz
  · have h : (2 : Fin 3) = 1 := by
      simpa only [if_neg hz] using hv
    exact ((by decide : (2 : Fin 3) ≠ 1) h).elim

private theorem fixedFive_no_bb_of_unique_b {T : LTree} {r : T.tree}
    (hr : ∀ v : T.tree, T.label v = 1 → v = r) :
    ¬ Embeds (secondTree 1) T :=
  not_embeds_secondTree_one_of_no_b_pair fun b hb w hbw hw =>
    (ne_of_lt hbw) ((hr b hb).trans (hr w hw).symm)

private theorem fixedFive_star_base_lt_hub (k : ℕ) :
    (Star.Node.base : (Star.B k).tree) < Star.Node.hub := by
  exact lt_iff_le_not_ge.mpr ⟨True.intro, id⟩

private theorem fixedFive_fork_not_embeds_star :
    ¬ Embeds FixedFork.tree (Star.B 3) := by
  apply not_embeds_fixedFork_of_no_split
  intro b x y hb hx hy _ _ hmeet
  have hub_le (v : (Star.B 3).tree) (hv : (Star.B 3).label v = 2) :
      (Star.terminalHub 3).hub ≤ v := by
    rcases (Star.terminalHub 3).cases_color v hv with e | ⟨i, e⟩
    · exact le_of_eq e.symm
    · rw [← e]
      exact ((Star.terminalHub 3).hub_lt_leaf i).le
  have h : (Star.terminalHub 3).hub ≤ x ⊓ y := le_inf (hub_le x hx) (hub_le y hy)
  have hbase : b = Star.Node.base := Star.eq_base_of_label_one (k := 3) hb
  exact (not_le_of_gt (fixedFive_star_base_lt_hub 3))
    (h.trans (le_of_eq (hmeet.trans hbase)))

private theorem fixedFive_pairwise :
    fixedFive.Pairwise (fun x y => ¬ Embeds x y) := by
  change [firstTree, secondTree 1, FixedFork.tree, fourthTree, Star.B 3].Pairwise
    (fun x y => ¬ Embeds x y)
  refine List.pairwise_cons.mpr ⟨?_, ?_⟩
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact not_embeds_firstTree_of_no_a fixedFive_second_no_a
    · exact not_embeds_firstTree_of_no_a fixedFive_fork_no_a
    · exact not_embeds_firstTree_of_no_a fixedFive_fourth_no_a
    · exact not_embeds_firstTree_of_no_a fixedFive_star_no_a
  · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro T hT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · exact fixedFive_no_bb_of_unique_b (T := FixedFork.tree)
          (fun _ hv => fixedFive_fork_b_eq_root hv)
      · exact fixedFive_no_bb_of_unique_b (T := fourthTree)
          (fun _ hv => fixedFive_fourth_b_eq_zero hv)
      · exact fixedFive_no_bb_of_unique_b (T := Star.B 3)
          (fun _ hv => Star.eq_base_of_label_one (k := 3) hv)
    · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro T hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with rfl | rfl
        · apply not_embeds_fixedFork_of_comparable
          intro _ _ x y _ _ _ _
          exact le_total (α := Fin 4) x y
        · exact fixedFive_fork_not_embeds_star
      · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
        · intro T hT
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
          subst T
          exact not_embeds_fourthTree_of_no_c_chain
            (fun _ v _ _ => Star.no_c_chain 3 v)
        · exact List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩

private theorem fixedFive_fork_card : Nat.card FixedFork.Node = 3 := by
  rw [Nat.card_eq_fintype_card]
  have h : ∃ e : Option Bool ≃ FixedFork.Node,
      (inferInstance : Fintype FixedFork.Node) = Fintype.ofEquiv (Option Bool) e :=
    ⟨_, rfl⟩
  obtain ⟨e, _⟩ := h
  simpa only [Fintype.card_option, Fintype.card_bool] using
    (Fintype.card_congr e).symm

theorem fixedFive_bad : Bad fixedFive := by
  refine ⟨fixedFive_pairwise, ?_⟩
  intro i
  change Fin 5 at i
  fin_cases i
  · change Nat.card (Fin 1) ≤ 1
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  · change Nat.card (Fin 2) ≤ 2
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  · change Nat.card FixedFork.Node ≤ 3
    rw [fixedFive_fork_card]
  · change Nat.card (Fin 4) ≤ 4
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  · change Nat.card (Star.B 3).tree ≤ 5
    rw [Star.card_B]

theorem fixedFive_segment : Segment 0 fixedFive :=
  (segment_zero_iff_bad fixedFive).2 fixedFive_bad

theorem five_le_of_common_maximum {n : ℕ}
    (h : PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) : 5 ≤ n :=
  h.2.2 fixedFive fixedFive_bad

theorem not_embeds_B5_of_b_descendants_card_le_three {T : LTree}
    (hdesc : ∀ b : T.tree, T.label b = 1 →
      Nat.card {v : T.tree // b < v} ≤ 3) :
    ¬ Embeds (Star.B 3) T := by
  rintro ⟨f, hl, hi⟩
  let rootNode : (Star.B 3).tree := Star.Node.base
  let b : T.tree := f rootNode
  let d : Option (Fin 3) → (Star.B 3).tree := fun i =>
    (Star.nodeEquiv 3).symm (some i)
  have hbelow (i : Option (Fin 3)) : rootNode < d i := by
    cases i with
    | none =>
      change (Star.Node.base : Star.Node 3) < Star.Node.hub
      exact fixedFive_star_base_lt_hub 3
    | some j =>
      change (Star.Node.base : Star.Node 3) < Star.Node.leaf j
      exact (fixedFive_star_base_lt_hub 3).trans ((Star.terminalHub 3).hub_lt_leaf j)
  have hd : Function.Injective d := by
    intro i j e
    exact Option.some.inj ((Star.nodeEquiv 3).symm.injective e)
  let g : Option (Fin 3) → {v : T.tree // b < v} := fun i =>
    ⟨f (d i), (map_lt_iff f hi).2 (hbelow i)⟩
  have hg : Function.Injective g := by
    intro i j e
    apply hd
    apply f.injective
    exact congrArg (fun v : {v : T.tree // b < v} => v.val) e
  let _ : Finite T.tree := T.finite
  let _ : Fintype {v : T.tree // b < v} := Fintype.ofFinite _
  have hcard : 4 ≤ Nat.card {v : T.tree // b < v} := by
    simpa only [Fintype.card_option, Fintype.card_fin, Nat.card_eq_fintype_card] using
      Fintype.card_le_of_injective g hg
  have hb : T.label b = 1 := hl rootNode
  exact (by decide : ¬ (4 : ℕ) ≤ 3) (hcard.trans (hdesc b hb))

theorem noCrossEmbeds_fixedFive_singleton {T : LTree}
    (ha : ∀ v : T.tree, T.label v ≠ 0)
    (hbb : ∀ b : T.tree, T.label b = 1 →
      ∀ w : T.tree, b < w → T.label w ≠ 1)
    (hsplit : ∀ b x y : T.tree, T.label b = 1 → T.label x = 2 → T.label y = 2 →
      b < x → b < y → x ⊓ y ≠ b)
    (hchain : ∀ b v : T.tree, T.label b = 1 → b < v → ¬ StartsCChain T v)
    (hdesc : ∀ b : T.tree, T.label b = 1 →
      Nat.card {v : T.tree // b < v} ≤ 3) :
    NoCrossEmbeds fixedFive [T] := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  subst y
  change x ∈ [firstTree, secondTree 1, FixedFork.tree, fourthTree, Star.B 3] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact not_embeds_firstTree_of_no_a ha
  · exact not_embeds_secondTree_one_of_no_b_pair hbb
  · exact not_embeds_fixedFork_of_no_split hsplit
  · exact not_embeds_fourthTree_of_no_c_chain hchain
  · exact not_embeds_B5_of_b_descendants_card_le_three hdesc

end OMA.S_mo_515469.Worker

namespace OMA.S_mo_515469.Leaves

noncomputable section

inductive Node (T : LTree) {ι : Type} (atNode : ι → T.tree) : Type where
  | old (x : T.tree)
  | leaf (i : ι)

variable {T : LTree} {ι : Type} {atNode : ι → T.tree}

def anchor : Node T atNode → T.tree
  | .old x => x
  | .leaf i => atNode i

def Rel : Node T atNode → Node T atNode → Prop
  | .old x, y => x ≤ anchor y
  | .leaf i, y =>
    match y with
    | .old _ => False
    | .leaf j => i = j

def meet : Node T atNode → Node T atNode → Node T atNode
  | .old x, y => .old (x ⊓ anchor y)
  | .leaf i, .old y => .old (atNode i ⊓ y)
  | .leaf i, .leaf j => by
    classical
    exact if i = j then .leaf i else .old (atNode i ⊓ atNode j)

private theorem rel_refl (x : Node T atNode) : Rel x x := by
  cases x with
  | old x => exact le_rfl
  | leaf i => exact Eq.refl i

private theorem eq_of_leaf_rel {i : ι} {y : Node T atNode}
    (h : Rel (.leaf i) y) : Node.leaf i = y := by
  cases y with
  | old y => exact False.elim h
  | leaf j =>
    exact congrArg (fun k => (Node.leaf k : Node T atNode)) (show i = j from h)

private theorem anchor_mono {x y : Node T atNode} (h : Rel x y) :
    anchor x ≤ anchor y := by
  cases x with
  | old x => exact h
  | leaf i =>
    have e := eq_of_leaf_rel h
    subst y
    exact le_rfl

private theorem meet_eq_old_or_eq_left (x y : Node T atNode) :
    meet x y = Node.old (anchor x ⊓ anchor y) ∨
      (meet x y = x ∧ x = y) := by
  classical
  cases x with
  | old x => exact Or.inl rfl
  | leaf i =>
    cases y with
    | old y => exact Or.inl rfl
    | leaf j =>
      by_cases h : i = j
      · subst j
        exact Or.inr ⟨by simp [meet], rfl⟩
      · exact Or.inl (by simp only [meet, if_neg h, anchor])

instance : SemilatticeInf (Node T atNode) where
  le := Rel
  le_refl := rel_refl
  le_trans x y z hxy hyz := by
    change Rel x y at hxy
    change Rel y z at hyz
    cases x with
    | old x => exact le_trans hxy (anchor_mono hyz)
    | leaf i =>
      have e := eq_of_leaf_rel hxy
      subst y
      exact hyz
  le_antisymm x y hxy hyx := by
    change Rel x y at hxy
    change Rel y x at hyx
    cases x with
    | old x =>
      cases y with
      | old y =>
        have e : x = y := le_antisymm hxy hyx
        exact congrArg (fun v => (Node.old v : Node T atNode)) e
      | leaf i => exact (eq_of_leaf_rel hyx).symm
    | leaf i => exact eq_of_leaf_rel hxy
  inf := meet
  inf_le_left x y := by
    rcases meet_eq_old_or_eq_left x y with h | ⟨h, _⟩
    · rw [h]
      exact inf_le_left
    · rw [h]
      exact rel_refl x
  inf_le_right x y := by
    rcases meet_eq_old_or_eq_left x y with h | ⟨h, e⟩
    · rw [h]
      exact inf_le_right
    · rw [h, e]
      exact rel_refl y
  le_inf z x y hzx hzy := by
    change Rel z x at hzx
    change Rel z y at hzy
    cases z with
    | old z =>
      rcases meet_eq_old_or_eq_left x y with h | ⟨h, _⟩
      · rw [h]
        exact le_inf hzx hzy
      · rw [h]
        exact hzx
    | leaf i =>
      have hx := eq_of_leaf_rel hzx
      have hy := eq_of_leaf_rel hzy
      subst x
      subst y
      simp [meet, Rel]

instance : OrderBot (Node T atNode) where
  bot := .old ⊥
  bot_le x := by
    change (⊥ : T.tree) ≤ anchor x
    exact bot_le

def parent : Node T atNode → Node T atNode
  | .old x => .old ((inferInstance : PredOrder T.tree).pred x)
  | .leaf i => .old (atNode i)

instance : PredOrder (Node T atNode) where
  pred := parent
  pred_le x := by
    change Rel (parent x) x
    cases x with
    | old x => exact (inferInstance : PredOrder T.tree).pred_le x
    | leaf i => exact le_rfl
  min_of_le_pred := by
    intro x h
    change Rel x (parent x) at h
    cases x with
    | old x =>
      have hmin : IsMin x :=
        (inferInstance : PredOrder T.tree).min_of_le_pred (a := x) h
      intro y hy
      change Rel y (.old x) at hy
      change Rel (.old x) y
      cases y with
      | old y => exact hmin hy
      | leaf i => exact False.elim hy
    | leaf i => exact False.elim h
  le_pred_of_lt := by
    intro x y h
    obtain ⟨hxy, hyx⟩ := lt_iff_le_not_ge.mp h
    change Rel x y at hxy
    change ¬ Rel y x at hyx
    change Rel x (parent y)
    cases y with
    | old y =>
      cases x with
      | old x =>
        have hlt : x < y := lt_iff_le_not_ge.mpr ⟨hxy, hyx⟩
        exact (inferInstance : PredOrder T.tree).le_pred_of_lt hlt
      | leaf i => exact False.elim hxy
    | leaf j =>
      cases x with
      | old x => exact hxy
      | leaf i =>
        have e : i = j := hxy
        exact False.elim (hyx e.symm)

def nodeEquiv (T : LTree) {ι : Type} (atNode : ι → T.tree) :
    Node T atNode ≃ (T.tree ⊕ ι) where
  toFun
    | .old x => .inl x
    | .leaf i => .inr i
  invFun
    | .inl x => .old x
    | .inr i => .leaf i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance [Fintype ι] : Fintype (Node T atNode) := by
  letI : Finite T.tree := T.finite
  letI : Fintype T.tree := Fintype.ofFinite T.tree
  exact Fintype.ofEquiv (T.tree ⊕ ι) (nodeEquiv T atNode).symm

instance [Fintype ι] : WellFoundedLT (Node T atNode) where
  wf := by
    classical
    let below (x : Node T atNode) : Finset (Node T atNode) :=
      Finset.univ.filter (fun y => y < x)
    apply Subrelation.wf _ (measure (fun x => (below x).card)).wf
    intro x y h
    change (below x).card < (below y).card
    apply Finset.card_lt_card
    have hsub : below x ⊆ below y := by
      intro z hz
      change z ∈ Finset.univ.filter (fun w => w < x) at hz
      change z ∈ Finset.univ.filter (fun w => w < y)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, lt_trans (Finset.mem_filter.mp hz).2 h⟩
    have hmem : x ∈ below y := by
      change x ∈ Finset.univ.filter (fun w => w < y)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
    have hnmem : x ∉ below x := by
      intro hx
      change x ∈ Finset.univ.filter (fun w => w < x) at hx
      exact lt_irrefl x (Finset.mem_filter.mp hx).2
    change below x < below y
    exact lt_of_le_not_ge hsub (fun hrev => hnmem (hrev hmem))

@[simp] theorem old_le_old_iff (x y : T.tree) :
    (Node.old x : Node T atNode) ≤ Node.old y ↔ x ≤ y :=
  Iff.rfl

@[simp] theorem old_le_leaf_iff (x : T.tree) (i : ι) :
    (Node.old x : Node T atNode) ≤ Node.leaf i ↔ x ≤ atNode i :=
  Iff.rfl

@[simp] theorem leaf_le_leaf_iff (i j : ι) :
    (Node.leaf i : Node T atNode) ≤ Node.leaf j ↔ i = j :=
  Iff.rfl

@[simp] theorem not_leaf_le_old (i : ι) (x : T.tree) :
    ¬ (Node.leaf i : Node T atNode) ≤ Node.old x :=
  fun h => h

@[simp] theorem old_lt_leaf_iff (x : T.tree) (i : ι) :
    (Node.old x : Node T atNode) < Node.leaf i ↔ x ≤ atNode i := by
  constructor
  · intro h
    exact (lt_iff_le_not_ge.mp h).1
  · intro h
    exact lt_iff_le_not_ge.mpr ⟨h, not_leaf_le_old i x⟩

theorem lt_leaf_iff (z : Node T atNode) (i : ι) :
    z < Node.leaf i ↔ ∃ x : T.tree, z = Node.old x ∧ x ≤ atNode i := by
  cases z with
  | old x =>
    constructor
    · intro h
      exact ⟨x, rfl, (old_lt_leaf_iff x i).mp h⟩
    · rintro ⟨y, h, hy⟩
      have e : x = y := Node.old.inj h
      subst y
      exact (old_lt_leaf_iff x i).mpr hy
  | leaf j =>
    constructor
    · intro h
      obtain ⟨hji, hij⟩ := lt_iff_le_not_ge.mp h
      have e : j = i := hji
      exact False.elim (hij e.symm)
    · rintro ⟨x, h, _⟩
      cases h

@[simp] theorem old_inf (x y : T.tree) :
    (Node.old x : Node T atNode) ⊓ Node.old y = Node.old (x ⊓ y) :=
  rfl

def grow (T : LTree) {ι : Type} [Fintype ι]
    (atNode : ι → T.tree) (color : ι → Fin 3) : LTree where
  tree := { α := Node T atNode }
  finite := inferInstanceAs (Finite (Node T atNode))
  label := fun v =>
    match (show Node T atNode from v) with
    | .old x => T.label x
    | .leaf i => color i

theorem embeds_grow (T : LTree) {ι : Type} [Fintype ι]
    (atNode : ι → T.tree) (color : ι → Fin 3) :
    Embeds T (grow T atNode color) := by
  let f : T.tree ↪ (grow T atNode color).tree :=
    ⟨fun x => (Node.old x : Node T atNode), fun _ _ h => Node.old.inj h⟩
  refine ⟨f, ?_, ?_⟩
  · intro x
    rfl
  · intro x y
    exact (old_inf (atNode := atNode) x y).symm

theorem card_grow (T : LTree) {ι : Type} [Fintype ι]
    (atNode : ι → T.tree) (color : ι → Fin 3) :
    Nat.card (grow T atNode color).tree = Nat.card T.tree + Fintype.card ι := by
  let : Finite T.tree := T.finite
  let : Fintype T.tree := Fintype.ofFinite T.tree
  change Nat.card (Node T atNode) = Nat.card T.tree + Fintype.card ι
  calc
    Nat.card (Node T atNode) = Fintype.card (Node T atNode) := by
      rw [Nat.card_eq_fintype_card]
    _ = Fintype.card (T.tree ⊕ ι) := Fintype.card_congr (nodeEquiv T atNode)
    _ = Nat.card T.tree + Fintype.card ι := by
      rw [Fintype.card_sum, Nat.card_eq_fintype_card]

end

end OMA.S_mo_515469.Leaves

namespace OMA.S_mo_515469.Fill

noncomputable section

private theorem card_subtype_equiv {α β : Type*} (e : α ≃ β) (P : β → Prop) :
    Nat.card {x : α // P (e x)} = Nat.card {y : β // P y} := by
  apply Nat.card_congr
  exact
    { toFun := fun x => ⟨e x.val, x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        simpa only [Equiv.apply_symm_apply] using y.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }

theorem card_grow_subtype (T : LTree) {ι : Type} [Fintype ι]
    (atNode : ι → T.tree) (color : ι → Fin 3)
    (P : (Leaves.grow T atNode color).tree → Prop) :
    Nat.card {x : (Leaves.grow T atNode color).tree // P x} =
      Nat.card {x : T.tree // P (Leaves.Node.old (atNode := atNode) x)} +
      Nat.card {i : ι // P (Leaves.Node.leaf (atNode := atNode) i)} := by
  let : Finite T.tree := T.finite
  let e := Leaves.nodeEquiv T atNode
  calc
    _ = Nat.card {z : T.tree ⊕ ι // P (e.symm z)} :=
      (card_subtype_equiv e.symm P).symm
    _ = _ := Census.card_subtype_sum (fun z => P (e.symm z))

private theorem count_grow (T : LTree) {ι : Type} [Fintype ι]
    (atNode : ι → T.tree) (color : ι → Fin 3) (d : Fin 3) :
    Census.count (Leaves.grow T atNode color) d =
      Census.count T d + Nat.card {i : ι // color i = d} :=
  card_grow_subtype T atNode color (fun x => (Leaves.grow T atNode color).label x = d)

def baseLabel : Fork.Node 3 1 → Fin 3
  | .l i => if i = 0 then 1 else 2
  | _ => 2

def baseTree : LTree where
  tree := (Fork.D 3 1).tree
  finite := (Fork.D 3 1).finite
  label := baseLabel

abbrev LayerOneIndex (u r s : ℕ) := Unit ⊕ (Fin u ⊕ (Fin r ⊕ Fin s))

def layerOneAnchor {u r s : ℕ} : LayerOneIndex u r s → baseTree.tree
  | .inl _ => (Fork.Node.l 1 : Fork.Node 3 1)
  | .inr _ => (Fork.Node.r 0 : Fork.Node 3 1)

def layerOneColor {u r s : ℕ} : LayerOneIndex u r s → Fin 3
  | .inr (.inr (.inl _)) => 1
  | _ => 2

def layerOne (u r s : ℕ) : LTree :=
  Leaves.grow baseTree (layerOneAnchor (u := u) (r := r) (s := s))
    (layerOneColor (u := u) (r := r) (s := s))

def layerTwoAnchor {u r s : ℕ} (i : Fin u) : (layerOne u r s).tree :=
  (show Leaves.Node baseTree (layerOneAnchor (u := u) (r := r) (s := s)) from
    .leaf (.inr (.inl i)))

def Z (u r s : ℕ) : LTree :=
  Leaves.grow (layerOne u r s) (layerTwoAnchor (u := u) (r := r) (s := s))
    (fun _ => 2)

private theorem card_baseTree : Nat.card baseTree.tree = 5 := by
  change Nat.card (Fork.D 3 1).tree = 5
  exact Fork.card_D 3 1

private theorem count_base_one : Census.count baseTree 1 = 1 := by
  change Nat.card {x : Fork.Node 3 1 // baseLabel x = 1} = 1
  rw [Nat.card_eq_fintype_card]
  decide

private theorem count_base_two : Census.count baseTree 2 = 4 := by
  change Nat.card {x : Fork.Node 3 1 // baseLabel x = 2} = 4
  rw [Nat.card_eq_fintype_card]
  decide

private theorem unit_card : Fintype.card Unit = 1 := by decide

private theorem card_const (α : Type*) [Fintype α] (p : Prop) [Decidable p] :
    Nat.card {_x : α // p} = if p then Fintype.card α else 0 := by
  by_cases hp : p
  · rw [if_pos hp]
    let e : {_x : α // p} ≃ α :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, hp⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  · rw [if_neg hp]
    let e : {_x : α // p} ≃ Fin 0 :=
      { toFun := fun x => (hp x.property).elim
        invFun := Fin.elim0
        left_inv := fun x => (hp x.property).elim
        right_inv := fun i => Fin.elim0 i }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem card_layerOneColor (u r s : ℕ) (d : Fin 3) :
    Nat.card {i : LayerOneIndex u r s // layerOneColor i = d} =
      (if (2 : Fin 3) = d then 1 else 0) +
        ((if (2 : Fin 3) = d then u else 0) +
          ((if (1 : Fin 3) = d then r else 0) + (if (2 : Fin 3) = d then s else 0))) := by
  change Nat.card {i : Unit ⊕ (Fin u ⊕ (Fin r ⊕ Fin s)) // layerOneColor i = d} = _
  rw [Census.card_subtype_sum, Census.card_subtype_sum, Census.card_subtype_sum]
  change Nat.card {_i : Unit // (2 : Fin 3) = d} +
    (Nat.card {_i : Fin u // (2 : Fin 3) = d} +
      (Nat.card {_i : Fin r // (1 : Fin 3) = d} +
        Nat.card {_i : Fin s // (2 : Fin 3) = d})) = _
  simp only [card_const, unit_card, Fintype.card_fin]

theorem card_Z (u r s : ℕ) : Nat.card (Z u r s).tree = 6 + 2 * u + r + s := by
  unfold Z
  rw [Leaves.card_grow]
  unfold layerOne
  rw [Leaves.card_grow, card_baseTree]
  change 5 + Fintype.card (Unit ⊕ (Fin u ⊕ (Fin r ⊕ Fin s))) + Fintype.card (Fin u) = _
  simp only [Fintype.card_sum, unit_card, Fintype.card_fin]
  omega

theorem count_Z_one (u r s : ℕ) : Census.count (Z u r s) 1 = 1 + r := by
  have h : (2 : Fin 3) ≠ 1 := by decide
  unfold Z
  rw [count_grow]
  unfold layerOne
  rw [count_grow, count_base_one, card_layerOneColor u r s 1,
    card_const (Fin u) ((2 : Fin 3) = 1)]
  simp only [if_neg h, if_true]
  omega

theorem count_Z_two (u r s : ℕ) : Census.count (Z u r s) 2 = 5 + 2 * u + s := by
  have h : (1 : Fin 3) ≠ 2 := by decide
  unfold Z
  rw [count_grow]
  unfold layerOne
  rw [count_grow, count_base_two, card_layerOneColor u r s 2,
    card_const (Fin u) ((2 : Fin 3) = 2)]
  simp only [if_neg h, if_true, Fintype.card_fin]
  omega

end

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def Live (T : LTree) (x : T.tree) : Prop :=
  T.label x = 2 ∧ ∃ y : T.tree, x < y ∧ T.label y = 2

private theorem old_lt_old_iff (T : LTree) {ι : Type} (atNode : ι → T.tree)
    (x y : T.tree) :
    Leaves.Node.old (atNode := atNode) x < Leaves.Node.old (atNode := atNode) y ↔
      x < y := by
  simp only [lt_iff_le_not_ge, Leaves.old_le_old_iff]

theorem live_old_iff (T : LTree) {ι : Type} [Fintype ι]
    (atNode : ι → T.tree) (color : ι → Fin 3) (x : T.tree) :
    Live (Leaves.grow T atNode color) (Leaves.Node.old (atNode := atNode) x) ↔
      T.label x = 2 ∧
        ((∃ y : T.tree, x < y ∧ T.label y = 2) ∨
          ∃ i : ι, x ≤ atNode i ∧ color i = 2) := by
  constructor
  · rintro ⟨hx, y, hxy, hy⟩
    refine ⟨hx, ?_⟩
    change Leaves.Node T atNode at y
    cases y with
    | old y => exact Or.inl ⟨y, (old_lt_old_iff T atNode x y).mp hxy, hy⟩
    | leaf i => exact Or.inr ⟨i, (Leaves.old_lt_leaf_iff x i).mp hxy, hy⟩
  · rintro ⟨hx, ⟨y, hxy, hy⟩ | ⟨i, hxi, hi⟩⟩
    · exact ⟨hx, Leaves.Node.old y, (old_lt_old_iff T atNode x y).mpr hxy, hy⟩
    · exact ⟨hx, Leaves.Node.leaf i, (Leaves.old_lt_leaf_iff x i).mpr hxi, hi⟩

theorem not_live_leaf (T : LTree) {ι : Type} [Fintype ι]
    (atNode : ι → T.tree) (color : ι → Fin 3) (i : ι) :
    ¬ Live (Leaves.grow T atNode color) (Leaves.Node.leaf (atNode := atNode) i) := by
  rintro ⟨_, y, h, _⟩
  change Leaves.Node T atNode at y
  cases y with
  | old y => exact Leaves.not_leaf_le_old i y h.le
  | leaf j =>
    have e : i = j := h.le
    subst j
    exact (lt_irrefl _) h

private def baseLive (b : Bool) : Fork.Node 3 1 → Prop
  | .root => True
  | .l i => i = 1
  | .r _ => b = true

private instance (b : Bool) : DecidablePred (baseLive b) :=
  fun x => match x with
    | .root => isTrue True.intro
    | .l i => inferInstanceAs (Decidable (i = 1))
    | .r _ => inferInstanceAs (Decidable (b = true))

private theorem live_layerOne_old (u r s : ℕ) (x : Fork.Node 3 1) :
    Live (layerOne u r s)
      (Leaves.Node.old (atNode := layerOneAnchor (u := u) (r := r) (s := s)) x) ↔
      baseLive (decide (u + s ≠ 0)) x := by
  refine (live_old_iff baseTree
    (layerOneAnchor (u := u) (r := r) (s := s))
    (layerOneColor (u := u) (r := r) (s := s)) x).trans ?_
  change baseLabel x = 2 ∧
    ((∃ y : Fork.Node 3 1, x < y ∧ baseLabel y = 2) ∨
      ∃ i : LayerOneIndex u r s,
        x ≤ layerOneAnchor (u := u) (r := r) (s := s) i ∧
          layerOneColor (u := u) (r := r) (s := s) i = 2) ↔ _
  cases x with
  | root =>
    exact ⟨fun _ => True.intro, fun _ =>
      ⟨rfl, Or.inl ⟨Fork.Node.l 1, lt_iff_le_not_ge.mpr ⟨True.intro, id⟩, by decide⟩⟩⟩
  | l i =>
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
      have hlt := i.isLt
      have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hv with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hi with rfl | rfl | rfl
    · have hc : baseLabel (Fork.Node.l 0) ≠ 2 := by decide
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      exact ⟨fun h => (hc h.1).elim, fun h => (h01 h).elim⟩
    · refine ⟨fun _ => rfl, fun _ =>
        ⟨by decide, Or.inl ⟨Fork.Node.l 2, lt_iff_le_not_ge.mpr ⟨?_, ?_⟩, by decide⟩⟩⟩
      · change (1 : Fin 3) ≤ 2
        decide
      · change ¬ (2 : Fin 3) ≤ 1
        decide
    · have h21 : (2 : Fin 3) ≠ 1 := by decide
      constructor
      · rintro ⟨_, ⟨y, hy, _⟩ | ⟨j, hj, _⟩⟩
        · exfalso
          cases y with
          | root => exact hy.le
          | l k =>
            apply (lt_iff_le_not_ge.mp hy).2
            change k.val ≤ 2
            have hk := k.isLt
            omega
          | r k => exact hy.le
        · cases j with
          | inl j =>
            change (2 : Fin 3) ≤ 1 at hj
            exact ((by decide : ¬ (2 : Fin 3) ≤ 1) hj).elim
          | inr j => exact False.elim hj
      · intro h
        exact (h21 h).elim
  | r i =>
    have hi : i = 0 := Fin.ext (by
      change i.val = 0
      have h := i.isLt
      omega)
    subst i
    simp only [baseLive, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨y, hy, _⟩ | ⟨j, hj, hc⟩⟩
      · exfalso
        cases y with
        | root => exact hy.le
        | l k => exact hy.le
        | r k =>
          apply (lt_iff_le_not_ge.mp hy).2
          change k.val ≤ 0
          have hk := k.isLt
          omega
      · rcases j with (j | (j | (j | j)))
        · exact False.elim hj
        · have hj' := j.isLt
          omega
        · exact ((by decide : (1 : Fin 3) ≠ 2) hc).elim
        · have hj' := j.isLt
          omega
    · intro h
      refine ⟨rfl, Or.inr ?_⟩
      by_cases hu : u = 0
      · have hs : 0 < s := by omega
        exact ⟨.inr (.inr (.inr ⟨0, hs⟩)), le_rfl, rfl⟩
      · have hu' : 0 < u := by omega
        exact ⟨.inr (.inl ⟨0, hu'⟩), le_rfl, rfl⟩

private theorem live_Z_old_old (u r s : ℕ) (x : Fork.Node 3 1) :
    Live (Z u r s)
      (Leaves.Node.old (atNode := layerTwoAnchor (u := u) (r := r) (s := s))
        (Leaves.Node.old (atNode := layerOneAnchor (u := u) (r := r) (s := s)) x)) ↔
      baseLive (decide (u + s ≠ 0)) x := by
  refine (live_old_iff (layerOne u r s)
    (layerTwoAnchor (u := u) (r := r) (s := s)) (fun _ => 2)
    (Leaves.Node.old (atNode := layerOneAnchor (u := u) (r := r) (s := s)) x)).trans ?_
  refine Iff.trans ?_ (live_layerOne_old u r s x)
  constructor
  · rintro ⟨hx, h | ⟨i, hi, _⟩⟩
    · exact ⟨hx, h⟩
    · exact ⟨hx, layerTwoAnchor (u := u) (r := r) (s := s) i,
        (Leaves.old_lt_leaf_iff
          (atNode := layerOneAnchor (u := u) (r := r) (s := s)) x (.inr (.inl i))).mpr hi,
        rfl⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, Or.inl h⟩

private def secondIndex {u r s : ℕ} : LayerOneIndex u r s → Prop
  | .inr (.inl _) => True
  | _ => False

private theorem live_Z_old_leaf (u r s : ℕ) (i : LayerOneIndex u r s) :
    Live (Z u r s)
      (Leaves.Node.old (atNode := layerTwoAnchor (u := u) (r := r) (s := s))
        (Leaves.Node.leaf (atNode := layerOneAnchor (u := u) (r := r) (s := s)) i)) ↔
      secondIndex i := by
  refine (live_old_iff (layerOne u r s)
    (layerTwoAnchor (u := u) (r := r) (s := s)) (fun _ => 2)
    (Leaves.Node.leaf (atNode := layerOneAnchor (u := u) (r := r) (s := s)) i)).trans ?_
  constructor
  · rintro ⟨hx, h | ⟨j, hj, _⟩⟩
    · exact (not_live_leaf baseTree
        (layerOneAnchor (u := u) (r := r) (s := s))
        (layerOneColor (u := u) (r := r) (s := s)) i ⟨hx, h⟩).elim
    · change i = (Sum.inr (Sum.inl j) : LayerOneIndex u r s) at hj
      subst i
      exact True.intro
  · intro h
    rcases i with (i | (i | (i | i)))
    · exact False.elim h
    · exact ⟨rfl, Or.inr ⟨i, le_rfl, rfl⟩⟩
    · exact False.elim h
    · exact False.elim h

private theorem card_baseLive (b : Bool) :
    Nat.card {x : Fork.Node 3 1 // baseLive b x} = 2 + (if b = true then 1 else 0) := by
  cases b with
  | false =>
    calc
      _ = Fintype.card {x : Fork.Node 3 1 // baseLive false x} := Nat.card_eq_fintype_card
      _ = _ := by decide
  | true =>
    calc
      _ = Fintype.card {x : Fork.Node 3 1 // baseLive true x} := Nat.card_eq_fintype_card
      _ = _ := by decide

private theorem card_secondIndex (u r s : ℕ) :
    Nat.card {i : LayerOneIndex u r s // secondIndex i} = u := by
  let e : {i : LayerOneIndex u r s // secondIndex i} ≃ Fin u :=
    { toFun := fun
        | ⟨.inl _, h⟩ => False.elim h
        | ⟨.inr (.inl i), _⟩ => i
        | ⟨.inr (.inr (.inl _)), h⟩ => False.elim h
        | ⟨.inr (.inr (.inr _)), h⟩ => False.elim h
      invFun := fun i => ⟨.inr (.inl i), True.intro⟩
      left_inv := by
        rintro ⟨i, hi⟩
        rcases i with (i | (i | (i | i)))
        · exact False.elim hi
        · rfl
        · exact False.elim hi
        · exact False.elim hi
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem card_no_witness {α : Type} {P : α → Prop} (h : ∀ x, ¬ P x) :
    Nat.card {x : α // P x} = 0 := by
  let e : {x : α // P x} ≃ Fin 0 :=
    { toFun := fun x => (h x.val x.property).elim
      invFun := Fin.elim0
      left_inv := fun x => (h x.val x.property).elim
      right_inv := fun i => Fin.elim0 i }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem active_Z (u r s : ℕ) :
    Census.active (Z u r s) = 2 + u + (if u + s = 0 then 0 else 1) := by
  let a := layerOneAnchor (u := u) (r := r) (s := s)
  let b := layerTwoAnchor (u := u) (r := r) (s := s)
  let c := layerOneColor (u := u) (r := r) (s := s)
  have houter : Census.active (Z u r s) = _ :=
    card_grow_subtype (layerOne u r s) b (fun _ => 2) (Live (Z u r s))
  have hinner : Nat.card {x : (layerOne u r s).tree //
      Live (Z u r s) (Leaves.Node.old (atNode := b) x)} = _ :=
    card_grow_subtype baseTree a c (fun x => Live (Z u r s) (Leaves.Node.old (atNode := b) x))
  have hbase : (fun x : baseTree.tree => Live (Z u r s)
      (Leaves.Node.old (atNode := b) (Leaves.Node.old (atNode := a) x))) =
      baseLive (decide (u + s ≠ 0)) := by
    funext x
    exact propext (live_Z_old_old u r s x)
  have hfirst : (fun i : LayerOneIndex u r s => Live (Z u r s)
      (Leaves.Node.old (atNode := b) (Leaves.Node.leaf (atNode := a) i))) =
      secondIndex := by
    funext i
    exact propext (live_Z_old_leaf u r s i)
  have hlast : Nat.card {i : Fin u //
      Live (Z u r s) (Leaves.Node.leaf (atNode := b) i)} = 0 :=
    card_no_witness (not_live_leaf (layerOne u r s) b (fun _ => 2))
  rw [houter, hinner, hbase, hfirst, hlast]
  change Nat.card {x : Fork.Node 3 1 // baseLive (decide (u + s ≠ 0)) x} +
    Nat.card {i : LayerOneIndex u r s // secondIndex i} + 0 =
      2 + u + (if u + s = 0 then 0 else 1)
  rw [card_baseLive, card_secondIndex]
  simp only [decide_eq_true_eq]
  have hbonus : (if u + s ≠ 0 then (1 : ℕ) else 0) =
      (if u + s = 0 then 0 else 1) := by
    by_cases h : u + s = 0
    · rw [if_neg (fun hn : u + s ≠ 0 => hn h), if_pos h]
    · rw [if_pos h, if_neg h]
  rw [hbonus, Nat.add_zero, Nat.add_right_comm 2]

theorem padding_segment :
    Segment 20 (Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0) :=
  Census.padding_segment card_Z count_Z_one count_Z_two active_Z

theorem padding_no_forward_embed :
    (Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0).Pairwise (fun x y => ¬ Embeds x y) :=
  padding_segment.1

theorem padding_noCross :
    NoCrossEmbeds (Pad.rows Z 1 9 0) (Pad.rows Z 0 200 0) :=
  Pad.rows_noCross_of_lt (Census.embedBounds count_Z_one count_Z_two active_Z) (by decide)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable section

private abbrev OneNode (u r s : ℕ) :=
  Leaves.Node baseTree (layerOneAnchor (u := u) (r := r) (s := s))

private abbrev TwoNode (u r s : ℕ) :=
  Leaves.Node (layerOne u r s) (layerTwoAnchor (u := u) (r := r) (s := s))

private def leftOne (u r s : ℕ) (i : Fin 3) : (layerOne u r s).tree :=
  (show OneNode u r s from .old (Fork.Node.l i))

private def unitOne (u r s : ℕ) : (layerOne u r s).tree :=
  (show OneNode u r s from .leaf (Sum.inl ()))

private theorem leftOne_lt_leftOne (u r s : ℕ) {i j : Fin 3} (h : i < j) :
    leftOne u r s i < leftOne u r s j := by
  apply lt_iff_le_not_ge.mpr
  change i ≤ j ∧ ¬ j ≤ i
  exact lt_iff_le_not_ge.mp h

private theorem leftOne_lt_unitOne (u r s : ℕ) :
    leftOne u r s 1 < unitOne u r s := by
  change (Leaves.Node.old (Fork.Node.l 1) : OneNode u r s) <
    Leaves.Node.leaf (Sum.inl ())
  apply (Leaves.old_lt_leaf_iff _ _).2
  change (1 : Fin 3) ≤ 1
  exact le_rfl

theorem B4_in_Z (u r s : ℕ) : Embeds (Worker.Star.B 2) (Z u r s) := by
  have h : Embeds (Worker.Star.B 2) (layerOne u r s) := by
    apply Worker.embeds_B4_iff.mpr
    refine ⟨leftOne u r s 0, leftOne u r s 1, leftOne u r s 2, unitOne u r s,
      rfl, rfl, rfl, rfl,
      leftOne_lt_leftOne u r s (by decide : (0 : Fin 3) < 1),
      leftOne_lt_leftOne u r s (by decide : (1 : Fin 3) < 2),
      leftOne_lt_unitOne u r s, ?_⟩
    change leftOne u r s (min (2 : Fin 3) 1) = leftOne u r s 1
    rw [min_eq_right (by decide : (1 : Fin 3) ≤ 2)]
  exact Worker.embeds_trans h
    (Leaves.embeds_grow (layerOne u r s)
      (layerTwoAnchor (u := u) (r := r) (s := s)) (fun _ => 2))

theorem row_forall {F : ℕ → ℕ → ℕ → LTree} {P : LTree → Prop}
    (h : ∀ u r s, P (F u r s)) (u r k : ℕ) :
    ∀ x ∈ Pad.row F u r k, P x := by
  induction k with
  | zero =>
    intro x hx
    change x ∈ [F u r 0] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h u r 0
    · simp at hx
  | succ k ih =>
    intro x hx
    change x ∈ F u r (k + 1) :: Pad.row F u r k at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h u r (k + 1)
    · exact ih x hx

theorem rows_forall {F : ℕ → ℕ → ℕ → LTree} {P : LTree → Prop}
    (h : ∀ u r s, P (F u r s)) (u r k : ℕ) :
    ∀ x ∈ Pad.rows F u r k, P x := by
  induction r generalizing k with
  | zero => exact row_forall h u 0 k
  | succ r ih =>
    intro x hx
    change x ∈ Pad.row F u (r + 1) k ++ Pad.rows F u r (2 * k + 2) at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact row_forall h u (r + 1) k x hx
    · exact ih (2 * k + 2) x hx

theorem padding_forall {P : LTree → Prop} (h : ∀ u r s, P (Z u r s)) :
    ∀ x ∈ Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0, P x := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact rows_forall h 1 9 0 x hx
  · exact rows_forall h 0 200 0 x hx

theorem noCrossEmbeds_padding_smallBelow {ys : List LTree}
    (hy : ∀ y ∈ ys, Worker.SmallBelow y) :
    NoCrossEmbeds (Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0) ys :=
  Worker.noCrossEmbeds_B4_smallBelow
    (padding_forall (P := fun x => Embeds (Worker.Star.B 2) x) B4_in_Z) hy

private def leftZ (u r s : ℕ) (i : Fin 3) : (Z u r s).tree :=
  (show TwoNode u r s from .old (leftOne u r s i))

private def unitZ (u r s : ℕ) : (Z u r s).tree :=
  (show TwoNode u r s from .old (unitOne u r s))

private def rightB (u r s : ℕ) (i : Fin r) : (Z u r s).tree :=
  (show TwoNode u r s from .old (.leaf (Sum.inr (Sum.inr (Sum.inl i)))))

private theorem Z_no_a (u r s : ℕ) (v : (Z u r s).tree) :
    (Z u r s).label v ≠ 0 := by
  change TwoNode u r s at v
  cases v with
  | leaf i => exact (by decide : (2 : Fin 3) ≠ 0)
  | old v =>
    cases v with
    | old w =>
      cases w with
      | root => exact (by decide : (2 : Fin 3) ≠ 0)
      | l i =>
        change (if i = 0 then (1 : Fin 3) else 2) ≠ 0
        split <;> decide
      | r j => exact (by decide : (2 : Fin 3) ≠ 0)
    | leaf i =>
      rcases i with a | (i | (j | k))
      · exact (by decide : (2 : Fin 3) ≠ 0)
      · exact (by decide : (2 : Fin 3) ≠ 0)
      · exact (by decide : (1 : Fin 3) ≠ 0)
      · exact (by decide : (2 : Fin 3) ≠ 0)

private theorem label_one_cases (u r s : ℕ) {b : (Z u r s).tree}
    (hb : (Z u r s).label b = 1) :
    b = leftZ u r s 0 ∨ ∃ i : Fin r, b = rightB u r s i := by
  have hne : (2 : Fin 3) ≠ 1 := by decide
  change TwoNode u r s at b
  cases b with
  | leaf i => exact (hne hb).elim
  | old v =>
    cases v with
    | old w =>
      cases w with
      | root => exact (hne hb).elim
      | r j => exact (hne hb).elim
      | l i =>
        change (if i = 0 then (1 : Fin 3) else 2) = 1 at hb
        by_cases hi : i = 0
        · subst i
          exact Or.inl rfl
        · rw [if_neg hi] at hb
          exact (hne hb).elim
    | leaf i =>
      rcases i with a | (i | (j | k))
      · exact (hne hb).elim
      · exact (hne hb).elim
      · exact Or.inr ⟨j, rfl⟩
      · exact (hne hb).elim

private theorem rightB_no_lt (u r s : ℕ) (i : Fin r) (v : (Z u r s).tree) :
    ¬ rightB u r s i < v := by
  intro h
  have hle := h.le
  change TwoNode u r s at v
  cases v with
  | old v =>
    cases v with
    | old w => exact False.elim hle
    | leaf j =>
      change (Sum.inr (Sum.inr (Sum.inl i)) : LayerOneIndex u r s) = j at hle
      subst j
      exact lt_irrefl (rightB u r s i) h
  | leaf j =>
    change (Sum.inr (Sum.inr (Sum.inl i)) : LayerOneIndex u r s) =
      Sum.inr (Sum.inl j) at hle
    cases Sum.inr.inj hle

private theorem left_desc_cases (u r s : ℕ) {v : (Z u r s).tree}
    (h : leftZ u r s 0 < v) :
    v = leftZ u r s 1 ∨ v = leftZ u r s 2 ∨ v = unitZ u r s := by
  have hle := h.le
  change TwoNode u r s at v
  cases v with
  | leaf j => exact False.elim hle
  | old v =>
    cases v with
    | old w =>
      cases w with
      | root => exact False.elim hle
      | r j => exact False.elim hle
      | l i =>
        have hn : (0 : Fin 3) ≠ i := by
          intro e
          subst i
          exact lt_irrefl (leftZ u r s 0) h
        fin_cases i
        · exact (hn rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    | leaf i =>
      cases i with
      | inl a =>
        cases a
        exact Or.inr (Or.inr rfl)
      | inr j => exact False.elim hle

private theorem b_desc_cases (u r s : ℕ) {b v : (Z u r s).tree}
    (hb : (Z u r s).label b = 1) (h : b < v) :
    v = leftZ u r s 1 ∨ v = leftZ u r s 2 ∨ v = unitZ u r s := by
  rcases label_one_cases u r s hb with rfl | ⟨i, rfl⟩
  · exact left_desc_cases u r s h
  · exact (rightB_no_lt u r s i v h).elim

private theorem hub_le_of_left_desc (u r s : ℕ) {v : (Z u r s).tree}
    (h : leftZ u r s 0 < v) : leftZ u r s 1 ≤ v := by
  rcases left_desc_cases u r s h with rfl | rfl | rfl
  · exact le_rfl
  · change (1 : Fin 3) ≤ 2
    decide
  · change (1 : Fin 3) ≤ 1
    exact le_rfl

private theorem eq_hub_of_b_desc_lt (u r s : ℕ) {b v w : (Z u r s).tree}
    (hb : (Z u r s).label b = 1) (hv : b < v) (hw : b < w) (h : v < w) :
    v = leftZ u r s 1 := by
  rcases b_desc_cases u r s hb hv with rfl | rfl | rfl
  · rfl
  · rcases b_desc_cases u r s hb hw with rfl | rfl | rfl
    · exact ((by decide : ¬ (2 : Fin 3) ≤ 1) h.le).elim
    · exact (lt_irrefl _ h).elim
    · exact ((by decide : ¬ (2 : Fin 3) ≤ 1) h.le).elim
  · rcases b_desc_cases u r s hb hw with rfl | rfl | rfl
    · exact False.elim h.le
    · exact False.elim h.le
    · exact (lt_irrefl _ h).elim

private theorem b_desc_card_le_three (u r s : ℕ) (b : (Z u r s).tree)
    (hb : (Z u r s).label b = 1) :
    Nat.card {v : (Z u r s).tree // b < v} ≤ 3 := by
  let vertex : Fin 3 → (Z u r s).tree := fun i =>
    if i = 0 then leftZ u r s 1 else if i = 1 then leftZ u r s 2 else unitZ u r s
  have hit (x : {v : (Z u r s).tree // b < v}) : ∃ i, vertex i = x.val := by
    rcases b_desc_cases u r s hb x.property with h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
  let f : {v : (Z u r s).tree // b < v} → Fin 3 := fun x =>
    Classical.choose (hit x)
  have hf (x : {v : (Z u r s).tree // b < v}) : vertex (f x) = x.val :=
    Classical.choose_spec (hit x)
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact (hf x).symm.trans ((congrArg vertex h).trans (hf y))
  let _ : Finite (Z u r s).tree := (Z u r s).finite
  let _ : Fintype {v : (Z u r s).tree // b < v} := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_le_of_injective f hinj

private theorem noCrossEmbeds_fixedFive_Z (u r s : ℕ) :
    NoCrossEmbeds Worker.fixedFive [Z u r s] := by
  apply Worker.noCrossEmbeds_fixedFive_singleton (Z_no_a u r s)
  · intro b hb w hbw
    rcases b_desc_cases u r s hb hbw with rfl | rfl | rfl <;>
      exact (by decide : (2 : Fin 3) ≠ 1)
  · intro b x y hb _ _ hbx hby hmeet
    rcases label_one_cases u r s hb with rfl | ⟨i, rfl⟩
    · have hle : leftZ u r s 1 ≤ leftZ u r s 0 :=
        (le_inf (hub_le_of_left_desc u r s hbx)
          (hub_le_of_left_desc u r s hby)).trans (le_of_eq hmeet)
      exact (by decide : ¬ (1 : Fin 3) ≤ 0) hle
    · exact rightB_no_lt u r s i x hbx
  · intro b v hb hbv
    rintro ⟨_, x, y, hvx, hxy, _, _⟩
    have hbx := hbv.trans hvx
    have ev := eq_hub_of_b_desc_lt u r s hb hbv hbx hvx
    have ex := eq_hub_of_b_desc_lt u r s hb hbx (hbx.trans hxy) hxy
    exact (ne_of_lt hvx) (ev.trans ex.symm)
  · exact b_desc_card_le_three u r s

theorem noCrossEmbeds_fixedFive_padding :
    NoCrossEmbeds Worker.fixedFive (Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0) := by
  intro x hx y hy
  have h := padding_forall
    (P := fun T => NoCrossEmbeds Worker.fixedFive [T]) noCrossEmbeds_fixedFive_Z y hy
  exact h x hx y (by simp)

end

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def padding : List LTree :=
  Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0

theorem padding_length_ge : (10 : ℕ) ^ 60 ≤ padding.length :=
  Pad.padding_length_ge (Z := Z)

private theorem fixedFive_length : Worker.fixedFive.length = 5 := rfl

private theorem front_length (middle : List LTree) (hlength : middle.length = 15) :
    (Worker.fixedFive ++ middle).length = 20 := by
  rw [List.length_append, fixedFive_length, hlength]

private theorem append_at_length {xs ys : List LTree} {offset : ℕ}
    (hxs : Segment 0 xs) (hlen : xs.length = offset)
    (hys : Segment offset ys) (hcross : NoCrossEmbeds xs ys) :
    Segment 0 (xs ++ ys) := by
  have htail : Segment (0 + xs.length) ys := by
    simpa only [Nat.zero_add, hlen] using hys
  exact segment_append hxs htail hcross

private theorem cross_append_left {xs ys zs : List LTree}
    (hxs : NoCrossEmbeds xs zs) (hys : NoCrossEmbeds ys zs) :
    NoCrossEmbeds (xs ++ ys) zs := by
  intro x hx z hz
  rcases List.mem_append.mp hx with hx | hx
  · exact hxs x hx z hz
  · exact hys x hx z hz

private theorem front_segment (middle : List LTree)
    (hmiddle : Segment 5 middle)
    (hfixedMiddle : NoCrossEmbeds Worker.fixedFive middle) :
    Segment 0 (Worker.fixedFive ++ middle) :=
  append_at_length Worker.fixedFive_segment fixedFive_length hmiddle hfixedMiddle

theorem prefix_segment (middle : List LTree)
    (hlength : middle.length = 15) (hmiddle : Segment 5 middle)
    (hfixedMiddle : NoCrossEmbeds Worker.fixedFive middle)
    (hmiddlePadding : NoCrossEmbeds middle padding) :
    Segment 0 ((Worker.fixedFive ++ middle) ++ padding) :=
  append_at_length (front_segment middle hmiddle hfixedMiddle)
    (front_length middle hlength) padding_segment
    (cross_append_left noCrossEmbeds_fixedFive_padding hmiddlePadding)

private theorem le_length_append_of_le_right {xs ys : List LTree} {bound : ℕ}
    (hbound : bound ≤ ys.length) : bound ≤ (xs ++ ys).length := by
  rw [List.length_append]
  exact hbound.trans (Nat.le_add_left _ _)

theorem prefix_length_ge (middle : List LTree) :
    (10 : ℕ) ^ 60 ≤ ((Worker.fixedFive ++ middle) ++ padding).length :=
  le_length_append_of_le_right padding_length_ge

private theorem length_le_of_maximum {xs : List LTree} {n : ℕ}
    (hxs : Segment 0 xs) (hmax : ∀ s : List LTree, Bad s → s.length ≤ n) :
    xs.length ≤ n :=
  hmax xs ((segment_zero_iff_bad xs).mp hxs)

theorem common_maximum_ge_prefix (middle : List LTree)
    (hlength : middle.length = 15) (hmiddle : Segment 5 middle)
    (hfixedMiddle : NoCrossEmbeds Worker.fixedFive middle)
    (hmiddlePadding : NoCrossEmbeds middle padding)
    (n : ℕ) (hmax : PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) :
    ((Worker.fixedFive ++ middle) ++ padding).length ≤ n :=
  length_le_of_maximum (prefix_segment middle hlength hmiddle hfixedMiddle hmiddlePadding)
    hmax.2.2

private theorem longer_than_maximum {xs ys : List LTree} {n offset : ℕ}
    (hlen : xs.length = offset) (hoffset : 20 ≤ offset)
    (hxs : Segment 0 xs) (hys : Segment offset ys)
    (hcross : NoCrossEmbeds xs ys) (hcount : n - 4 ≤ ys.length)
    (hmax : ∀ s : List LTree, Bad s → s.length ≤ n) : False := by
  have hle := length_le_of_maximum (append_at_length hxs hlen hys hcross) hmax
  rw [List.length_append] at hle
  omega

private theorem no_joint_maximum_with_padding (middle pad : List LTree)
    (hfrontLength : (Worker.fixedFive ++ middle).length = 20)
    (hfront : Segment 0 (Worker.fixedFive ++ middle))
    (hprefix : Segment 0 ((Worker.fixedFive ++ middle) ++ pad))
    (hpadLength : (10 : ℕ) ^ 60 ≤ pad.length)
    (hmiddleB4 : ∀ x ∈ middle, Embeds (Worker.Star.B 2) x)
    (hpadBarrier : ∀ ys : List LTree,
      (∀ y ∈ ys, Worker.SmallBelow y) → NoCrossEmbeds pad ys)
    (expand : ∀ n : ℕ, (10 : ℕ) ^ 60 ≤ n → PrefixLength 2 n →
      (∃ encoded : List LTree,
        Segment 20 encoded ∧
        NoCrossEmbeds (Worker.fixedFive ++ middle) encoded ∧
        n - 4 ≤ encoded.length) ∨
      (∃ encoded : List LTree,
        Segment (20 + pad.length) encoded ∧
        (∀ y ∈ encoded, Worker.SmallBelow y) ∧
        (∀ y ∈ encoded, ∀ v : y.tree, y.label v ≠ 0) ∧
        (∀ y ∈ encoded, ∀ b v : y.tree, y.label b = 1 → b < v →
          ¬ Worker.StartsCChain y v) ∧
        n - 4 ≤ encoded.length)) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  rintro ⟨n, _, hmixed, hmax⟩
  have hprefixLength : (10 : ℕ) ^ 60 ≤ ((Worker.fixedFive ++ middle) ++ pad).length :=
    le_length_append_of_le_right hpadLength
  have hn : (10 : ℕ) ^ 60 ≤ n :=
    hprefixLength.trans (length_le_of_maximum hprefix hmax)
  rcases expand n hn hmixed with hshort | hlong
  · obtain ⟨encoded, hsegment, hcross, hcount⟩ := hshort
    exact longer_than_maximum hfrontLength (Nat.le_refl 20)
      hfront hsegment hcross hcount hmax
  · obtain ⟨encoded, hsegment, hsmall, hnoA, hnoChain, hcount⟩ := hlong
    have hfixedCross : NoCrossEmbeds Worker.fixedFive encoded :=
      Worker.noCrossEmbeds_fixedFive_smallBelow hnoA hsmall hnoChain
    have hmiddleCross : NoCrossEmbeds middle encoded :=
      Worker.noCrossEmbeds_B4_smallBelow hmiddleB4 hsmall
    have hcross : NoCrossEmbeds ((Worker.fixedFive ++ middle) ++ pad) encoded :=
      cross_append_left (cross_append_left hfixedCross hmiddleCross)
        (hpadBarrier encoded hsmall)
    have hlen : ((Worker.fixedFive ++ middle) ++ pad).length = 20 + pad.length := by
      rw [List.length_append, hfrontLength]
    exact longer_than_maximum hlen (Nat.le_add_right 20 pad.length)
      hprefix hsegment hcross hcount hmax

theorem no_joint_maximum_of_short_or_padded_encoding (middle : List LTree)
    (hlength : middle.length = 15) (hmiddle : Segment 5 middle)
    (hfixedMiddle : NoCrossEmbeds Worker.fixedFive middle)
    (hmiddlePadding : NoCrossEmbeds middle padding)
    (hmiddleB4 : ∀ x ∈ middle, Embeds (Worker.Star.B 2) x)
    (expand : ∀ n : ℕ, (10 : ℕ) ^ 60 ≤ n → PrefixLength 2 n →
      (∃ encoded : List LTree,
        Segment 20 encoded ∧
        NoCrossEmbeds (Worker.fixedFive ++ middle) encoded ∧
        n - 4 ≤ encoded.length) ∨
      (∃ encoded : List LTree,
        Segment (20 + padding.length) encoded ∧
        (∀ y ∈ encoded, Worker.SmallBelow y) ∧
        (∀ y ∈ encoded, ∀ v : y.tree, y.label v ≠ 0) ∧
        (∀ y ∈ encoded, ∀ b v : y.tree, y.label b = 1 → b < v →
          ¬ Worker.StartsCChain y v) ∧
        n - 4 ≤ encoded.length)) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) :=
  no_joint_maximum_with_padding middle padding
    (front_length middle hlength) (front_segment middle hmiddle hfixedMiddle)
    (prefix_segment middle hlength hmiddle hfixedMiddle hmiddlePadding)
    padding_length_ge hmiddleB4
    (fun _ hsmall => noCrossEmbeds_padding_smallBelow hsmall) expand

theorem no_joint_maximum_of_padded_encoding (middle : List LTree)
    (hlength : middle.length = 15) (hmiddle : Segment 5 middle)
    (hfixedMiddle : NoCrossEmbeds Worker.fixedFive middle)
    (hmiddlePadding : NoCrossEmbeds middle padding)
    (hmiddleB4 : ∀ x ∈ middle, Embeds (Worker.Star.B 2) x)
    (expand : ∀ n : ℕ, (10 : ℕ) ^ 60 ≤ n → PrefixLength 2 n →
      ∃ encoded : List LTree,
        Segment (20 + padding.length) encoded ∧
        (∀ y ∈ encoded, Worker.SmallBelow y) ∧
        (∀ y ∈ encoded, ∀ v : y.tree, y.label v ≠ 0) ∧
        (∀ y ∈ encoded, ∀ b v : y.tree, y.label b = 1 → b < v →
          ¬ Worker.StartsCChain y v) ∧
        n - 4 ≤ encoded.length) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) :=
  no_joint_maximum_of_short_or_padded_encoding middle hlength hmiddle
    hfixedMiddle hmiddlePadding hmiddleB4 (fun n hn hmixed => Or.inr (expand n hn hmixed))

theorem no_joint_maximum (middle : List LTree)
    (hlength : middle.length = 15) (hmiddle : Segment 5 middle)
    (hfixedMiddle : NoCrossEmbeds Worker.fixedFive middle)
    (hmiddlePadding : NoCrossEmbeds middle padding)
    (hmiddleB4 : ∀ x ∈ middle, Embeds (Worker.Star.B 2) x)
    (expand : ∀ n : ℕ, (10 : ℕ) ^ 60 ≤ n → PrefixLength 2 n →
      ∃ encoded : List LTree,
        Segment (20 + padding.length) encoded ∧
        (∀ y ∈ encoded, Worker.SmallBelow y) ∧
        (∀ y ∈ encoded, ∀ v : y.tree, y.label v ≠ 0) ∧
        (∀ y ∈ encoded, ∀ b v : y.tree, y.label b = 1 → b < v →
          ¬ Worker.StartsCChain y v) ∧
        3 * (n - 4) ≤ encoded.length) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  have hscale (k : ℕ) : k ≤ 3 * k := by omega
  apply no_joint_maximum_of_padded_encoding middle hlength hmiddle
    hfixedMiddle hmiddlePadding hmiddleB4
  intro n hn hmixed
  obtain ⟨encoded, hsegment, hsmall, hnoA, hnoChain, hcount⟩ := expand n hn hmixed
  exact ⟨encoded, hsegment, hsmall, hnoA, hnoChain, (hscale (n - 4)).trans hcount⟩

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Worker

theorem size_bound_insert_second {xs : List LTree} {T : LTree}
    (hbad : Bad (firstTree :: xs)) (hsize : Nat.card T.tree ≤ 2) :
    ∀ i : Fin (firstTree :: T :: xs).length,
      Nat.card ((firstTree :: T :: xs).get i).tree ≤ i.val + 1 := by
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
    exact hbad.2 ⟨0, Nat.zero_lt_succ xs.length⟩
  | succ k =>
    cases k with
    | zero => exact hsize
    | succ k =>
      have hk' : k + 1 < (firstTree :: xs).length := Nat.lt_of_succ_lt_succ hk
      let j : Fin xs.length := ⟨k, Nat.lt_of_succ_lt_succ hk'⟩
      have hold := hbad.2 (⟨k + 1, hk'⟩ : Fin (firstTree :: xs).length)
      change Nat.card (xs.get j).tree ≤ k + 1 + 1 at hold
      change Nat.card (xs.get j).tree ≤ k + 1 + 1 + 1
      exact hold.trans (Nat.le_succ _)

private theorem secondTree_two_label_one_eq_zero {v : (secondTree 2).tree}
    (hv : (secondTree 2).label v = 1) : (show Fin 2 from v) = 0 := by
  let i : Fin 2 := v
  change (if i = 0 then (1 : Fin 3) else 2) = 1 at hv
  by_cases hi : i = 0
  · exact hi
  · have he : (2 : Fin 3) = 1 := by simpa only [if_neg hi] using hv
    exact ((by decide : (2 : Fin 3) ≠ 1) he).elim

theorem bad_insert_secondTree_one {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hno : ∀ T ∈ tail, ∀ b : T.tree, T.label b = 1 →
      ∀ w : T.tree, b < w → T.label w ≠ 1) :
    Bad (firstTree :: secondTree 1 :: secondTree 2 :: tail) := by
  have hp := List.pairwise_cons.mp hbad.1
  refine ⟨?_, size_bound_insert_second (T := secondTree 1) hbad ?_⟩
  · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro T hT
      rcases List.mem_cons.mp hT with rfl | hT
      · apply not_embeds_firstTree_of_no_a
        intro v
        let i : Fin 2 := v
        change (if i = 0 then (1 : Fin 3) else 1) ≠ 0
        split <;> decide
      · exact hp.1 T hT
    · refine List.pairwise_cons.mpr ⟨?_, hp.2⟩
      intro T hT he
      obtain ⟨b, w, hbw, hb, hw⟩ := (embeds_second_iff 1 T).mp he
      rcases List.mem_cons.mp hT with rfl | hT
      · exact (ne_of_lt hbw)
          ((secondTree_two_label_one_eq_zero hb).trans
            (secondTree_two_label_one_eq_zero hw).symm)
      · exact hno T hT b hb w hbw hw
  · change Nat.card (Fin 2) ≤ 2
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem embeds_firstTree_of_label_zero {T : LTree} {v : T.tree}
    (hv : T.label v = 0) : Embeds firstTree T := by
  refine ⟨⟨fun _ => v, fun x y _ => Subsingleton.elim (α := Fin 1) x y⟩, ?_, ?_⟩
  · intro _
    exact hv
  · intro _ _
    change v = v ⊓ v
    simp only [inf_idem]

theorem mixed_maximum_has_bb {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hmax : ∀ s : List LTree, Bad s → s.length ≤ (firstTree :: secondTree 2 :: tail).length) :
    ∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
      ∀ v : T.tree, b < v → T.label v = 1 := by
  have hpair : ∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 := by
    by_contra hnone
    have hinsert := bad_insert_secondTree_one hbad (by
      intro T hT b hb w hbw hw
      exact hnone ⟨T, hT, b, w, hbw, hb, hw⟩)
    have hle := hmax _ hinsert
    simp only [List.length_cons] at hle
    omega
  obtain ⟨T, hT, b, w, hbw, hb, hw⟩ := hpair
  refine ⟨T, hT, b, w, hbw, hb, hw, ?_⟩
  intro v hbv
  have hzero : T.label v ≠ 0 := by
    intro hv
    exact (List.pairwise_cons.mp hbad.1).1 T (List.mem_cons.mpr (Or.inr hT))
      (embeds_firstTree_of_label_zero (v := v) hv)
  have htwo : T.label v ≠ 2 := tail_no_colored_descendant hbad hT hbv hb
  have hcolor (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  rcases hcolor (T.label v) with hz | ho | ht
  · exact (hzero hz).elim
  · exact ho
  · exact (htwo ht).elim

end OMA.S_mo_515469.Worker

namespace OMA.S_mo_515469.Fill

private theorem restricted_route_contradiction {front encoded : List LTree}
    {extra tailLength : ℕ}
    (hfront : Segment 0 front)
    (hfrontLength : front.length = 20 + extra)
    (hencoded : Segment (20 + extra) encoded)
    (hcross : NoCrossEmbeds front encoded)
    (hcount : tailLength - (17 + extra) ≤ encoded.length)
    (hmax : ∀ s : List LTree, Bad s → s.length ≤ tailLength + 2) : False := by
  have hencoded' : Segment (0 + front.length) encoded := by
    simpa only [Nat.zero_add, hfrontLength] using hencoded
  have hbad : Bad (front ++ encoded) :=
    (segment_zero_iff_bad _).mp (segment_append hfront hencoded' hcross)
  have hle := hmax (front ++ encoded) hbad
  rw [List.length_append, hfrontLength] at hle
  omega

theorem no_joint_maximum_of_restricted_routes (middle : List LTree)
    (hlength : middle.length = 15) (hmiddle : Segment 5 middle)
    (hfixedMiddle : NoCrossEmbeds Worker.fixedFive middle)
    (hmiddlePadding : NoCrossEmbeds middle padding)
    (hmiddleB4 : ∀ x ∈ middle, Embeds (Worker.Star.B 2) x)
    (expand : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      (∃ encoded : List LTree,
        Segment 20 encoded ∧
        NoCrossEmbeds (Worker.fixedFive ++ middle) encoded ∧
        tail.length - 17 ≤ encoded.length) ∨
      (∃ encoded : List LTree,
        Segment (20 + padding.length) encoded ∧
        (∀ y ∈ encoded, Worker.SmallBelow y) ∧
        (∀ y ∈ encoded, ∀ v : y.tree, y.label v ≠ 0) ∧
        (∀ y ∈ encoded, ∀ b v : y.tree, y.label b = 1 → b < v →
          ¬ Worker.StartsCChain y v) ∧
        tail.length - (17 + padding.length) ≤ encoded.length)) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  rintro ⟨n, _, hmixed, hmax⟩
  obtain ⟨tail, htailLength, hbad⟩ := hmixed
  subst n
  have hprefix := prefix_segment middle hlength hmiddle hfixedMiddle hmiddlePadding
  have hlarge : (10 : ℕ) ^ 60 ≤ tail.length + 2 :=
    (prefix_length_ge middle).trans
      (hmax _ ((segment_zero_iff_bad _).mp hprefix))
  have hbb := Worker.mixed_maximum_has_bb hbad hmax
  have hfixedLength : Worker.fixedFive.length = 5 := rfl
  have hfrontLength : (Worker.fixedFive ++ middle).length = 20 := by
    rw [List.length_append, hfixedLength, hlength]
  rcases expand tail hbad hlarge hbb with hshort | hlong
  · obtain ⟨encoded, hsegment, hcross, hcount⟩ := hshort
    have hmiddle' : Segment (0 + Worker.fixedFive.length) middle := by
      simpa only [Nat.zero_add, hfixedLength] using hmiddle
    have hfront : Segment 0 (Worker.fixedFive ++ middle) :=
      segment_append Worker.fixedFive_segment hmiddle' hfixedMiddle
    exact restricted_route_contradiction (extra := 0) (tailLength := tail.length)
      hfront hfrontLength hsegment hcross hcount hmax
  · obtain ⟨encoded, hsegment, hsmall, hnoA, hnoChain, hcount⟩ := hlong
    have hfixedCross : NoCrossEmbeds Worker.fixedFive encoded :=
      Worker.noCrossEmbeds_fixedFive_smallBelow hnoA hsmall hnoChain
    have hmiddleCross : NoCrossEmbeds middle encoded :=
      Worker.noCrossEmbeds_B4_smallBelow hmiddleB4 hsmall
    have hpaddingCross : NoCrossEmbeds padding encoded :=
      noCrossEmbeds_padding_smallBelow hsmall
    have hcross : NoCrossEmbeds ((Worker.fixedFive ++ middle) ++ padding) encoded := by
      intro x hx y hy
      rcases List.mem_append.mp hx with hfrontMem | hpaddingMem
      · rcases List.mem_append.mp hfrontMem with hfixedMem | hmiddleMem
        · exact hfixedCross x hfixedMem y hy
        · exact hmiddleCross x hmiddleMem y hy
      · exact hpaddingCross x hpaddingMem y hy
    have hpaddedLength :
        ((Worker.fixedFive ++ middle) ++ padding).length = 20 + padding.length := by
      rw [List.length_append, hfrontLength]
    exact restricted_route_contradiction (extra := padding.length) (tailLength := tail.length)
      hprefix hpaddedLength hsegment hcross hcount hmax

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def bridgeNine : List LTree :=
  (Pad.rows Z 2 2 0).take 9

theorem bridgeNine_length : bridgeNine.length = 9 := by
  have hrows : (Pad.rows Z 2 2 0).length = 11 := by
    rw [Pad.rows_length_zero]
    decide
  unfold bridgeNine
  rw [List.length_take, hrows]
  decide

theorem bridgeNine_segment : Segment 11 bridgeNine := by
  have hrows : Segment 11 (Pad.rows Z 2 2 0) :=
    Pad.rows_segment (Census.sizeBound (Z := Z) card_Z)
      (Census.embedBounds (Z := Z) count_Z_one count_Z_two active_Z)
      2 2 0 (offset := 11) (by decide)
  have hsub : List.Sublist bridgeNine (Pad.rows Z 2 2 0) := by
    unfold bridgeNine
    exact List.take_sublist ..
  refine ⟨hrows.1.sublist hsub, ?_⟩
  intro i
  let k := i.val
  have hk : k < ((Pad.rows Z 2 2 0).take 9).length := i.isLt
  have hi : k < (Pad.rows Z 2 2 0).length :=
    lt_of_lt_of_le hk hsub.length_le
  have hsize := hrows.2 (⟨k, hi⟩ : Fin (Pad.rows Z 2 2 0).length)
  change Nat.card (((Pad.rows Z 2 2 0).take 9)[k]'hk).tree ≤ 11 + k + 1
  rw [List.getElem_take]
  exact hsize

private theorem bridgeNine_mem_rows {x : LTree} (hx : x ∈ bridgeNine) :
    x ∈ Pad.rows Z 2 2 0 := by
  change x ∈ (Pad.rows Z 2 2 0).take 9 at hx
  apply List.mem_of_mem_take
  exact hx

theorem noCrossEmbeds_bridgeNine_padding : NoCrossEmbeds bridgeNine padding := by
  have hbounds := Census.embedBounds (Z := Z) count_Z_one count_Z_two active_Z
  have hfirst : NoCrossEmbeds (Pad.rows Z 2 2 0) (Pad.rows Z 1 9 0) :=
    Pad.rows_noCross_of_lt hbounds (by decide)
  have hsecond : NoCrossEmbeds (Pad.rows Z 2 2 0) (Pad.rows Z 0 200 0) :=
    Pad.rows_noCross_of_lt hbounds (by decide)
  intro x hx y hy
  change y ∈ Pad.rows Z 1 9 0 ++ Pad.rows Z 0 200 0 at hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hfirst x (bridgeNine_mem_rows hx) y hy
  · exact hsecond x (bridgeNine_mem_rows hx) y hy

theorem noCrossEmbeds_fixedFive_bridgeNine :
    NoCrossEmbeds Worker.fixedFive bridgeNine := by
  intro x hx y hy
  have h := rows_forall (F := Z) (P := fun T => NoCrossEmbeds Worker.fixedFive [T])
    noCrossEmbeds_fixedFive_Z 2 2 0 y (bridgeNine_mem_rows hy)
  exact h x hx y (by simp)

theorem B4_in_bridgeNine :
    ∀ x ∈ bridgeNine, Embeds (Worker.Star.B 2) x := by
  intro x hx
  exact rows_forall (F := Z) (P := fun T => Embeds (Worker.Star.B 2) T)
    B4_in_Z 2 2 0 x (bridgeNine_mem_rows hx)

noncomputable def middleOfSix (six : List LTree) : List LTree :=
  six ++ bridgeNine

theorem no_joint_maximum_of_six_and_routes (six : List LTree)
    (hlen : six.length = 6) (hseg : Segment 5 six)
    (hfront : NoCrossEmbeds Worker.fixedFive six)
    (hZ : ∀ u r s, NoCrossEmbeds six [Z u r s])
    (hb : ∀ x ∈ six, Embeds (Worker.Star.B 2) x)
    (expand : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      (∃ encoded : List LTree,
        Segment 20 encoded ∧
        NoCrossEmbeds (Worker.fixedFive ++ middleOfSix six) encoded ∧
        tail.length - 17 ≤ encoded.length) ∨
      (∃ encoded : List LTree,
        Segment (20 + padding.length) encoded ∧
        (∀ y ∈ encoded, Worker.SmallBelow y) ∧
        (∀ y ∈ encoded, ∀ v : y.tree, y.label v ≠ 0) ∧
        (∀ y ∈ encoded, ∀ b v : y.tree, y.label b = 1 → b < v →
          ¬ Worker.StartsCChain y v) ∧
        tail.length - (17 + padding.length) ≤ encoded.length)) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  have hmiddleLength : (middleOfSix six).length = 15 := by
    unfold middleOfSix
    rw [List.length_append, hlen, bridgeNine_length]
  have hsixBridge : NoCrossEmbeds six bridgeNine := by
    intro x hx y hy
    have h := rows_forall (F := Z) (P := fun T => NoCrossEmbeds six [T])
      hZ 2 2 0 y (bridgeNine_mem_rows hy)
    exact h x hx y (by simp)
  have hbridgeOffset : Segment (5 + six.length) bridgeNine := by
    rw [hlen]
    exact bridgeNine_segment
  have hmiddleSegment : Segment 5 (middleOfSix six) :=
    segment_append hseg hbridgeOffset hsixBridge
  have hfixedMiddle : NoCrossEmbeds Worker.fixedFive (middleOfSix six) := by
    intro x hx y hy
    change y ∈ six ++ bridgeNine at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hfront x hx y hy
    · exact noCrossEmbeds_fixedFive_bridgeNine x hx y hy
  have hsixPadding : NoCrossEmbeds six padding := by
    intro x hx y hy
    have h := padding_forall (P := fun T => NoCrossEmbeds six [T]) hZ y hy
    exact h x hx y (by simp)
  have hmiddlePadding : NoCrossEmbeds (middleOfSix six) padding :=
    cross_append_left hsixPadding noCrossEmbeds_bridgeNine_padding
  have hmiddleB4 : ∀ x ∈ middleOfSix six, Embeds (Worker.Star.B 2) x := by
    intro x hx
    change x ∈ six ++ bridgeNine at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hb x hx
    · exact B4_in_bridgeNine x hx
  exact no_joint_maximum_of_restricted_routes (middleOfSix six)
    hmiddleLength hmiddleSegment hfixedMiddle hmiddlePadding hmiddleB4 expand

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def NonleafB (S : LTree) (b : S.tree) : Prop :=
  S.label b = 1 ∧ ∃ v : S.tree, b < v

def ZObstruction (S : LTree) : Prop :=
  (∃ a t b : S.tree, a < t ∧ t < b ∧ NonleafB S b) ∨
  (∃ b c : S.tree, b ≠ c ∧ NonleafB S b ∧ NonleafB S c) ∨
  (∃ t b x y : S.tree,
    t < b ∧ t < x ∧ t < y ∧
      b ⊓ x = t ∧ b ⊓ y = t ∧ x ⊓ y = t ∧ NonleafB S b)

private noncomputable def rootZ (u r s : ℕ) : (Z u r s).tree :=
  (show TwoNode u r s from .old (.old Fork.Node.root))

private noncomputable def rightZ (u r s : ℕ) : (Z u r s).tree :=
  (show TwoNode u r s from .old (.old (Fork.Node.r 0)))

private theorem root_lt_right (u r s : ℕ) : rootZ u r s < rightZ u r s := by
  exact lt_iff_le_not_ge.mpr ⟨True.intro, id⟩

private theorem z_branch_cases (u r s : ℕ) (v : (Z u r s).tree) :
    v = rootZ u r s ∨ leftZ u r s 0 ≤ v ∨ rightZ u r s ≤ v := by
  change TwoNode u r s at v
  cases v with
  | leaf i =>
    refine Or.inr (Or.inr ?_)
    change (0 : Fin 1) ≤ 0
    exact le_rfl
  | old v =>
    cases v with
    | old w =>
      cases w with
      | root => exact Or.inl rfl
      | l i =>
        refine Or.inr (Or.inl ?_)
        change (0 : Fin 3) ≤ i
        exact Nat.zero_le i.val
      | r i =>
        refine Or.inr (Or.inr ?_)
        change (0 : Fin 1) ≤ i
        exact Nat.zero_le i.val
    | leaf i =>
      cases i with
      | inl a =>
        refine Or.inr (Or.inl ?_)
        change (0 : Fin 3) ≤ 1
        decide
      | inr a =>
        refine Or.inr (Or.inr ?_)
        change (0 : Fin 1) ≤ 0
        exact le_rfl

private theorem nonleaf_b_eq_left (u r s : ℕ) {b : (Z u r s).tree}
    (h : NonleafB (Z u r s) b) : b = leftZ u r s 0 := by
  obtain ⟨hb, v, hlt⟩ := h
  rcases label_one_cases u r s hb with hleft | ⟨i, he⟩
  · exact hleft
  · rw [he] at hlt
    exact (rightB_no_lt u r s i v hlt).elim

private theorem eq_root_of_lt_left (u r s : ℕ) {v : (Z u r s).tree}
    (h : v < leftZ u r s 0) : v = rootZ u r s := by
  rcases z_branch_cases u r s v with hroot | hleft | hright
  · exact hroot
  · exact (not_le_of_gt h hleft).elim
  · have hle := hright.trans h.le
    change False at hle
    exact hle.elim

private theorem right_le_of_meet_root (u r s : ℕ) {v : (Z u r s).tree}
    (hv : rootZ u r s < v) (hm : leftZ u r s 0 ⊓ v = rootZ u r s) :
    rightZ u r s ≤ v := by
  rcases z_branch_cases u r s v with hroot | hleft | hright
  · exact ((ne_of_gt hv) hroot).elim
  · rw [inf_eq_left.mpr hleft] at hm
    have hle := le_of_eq hm
    change False at hle
    exact hle.elim
  · exact hright

theorem not_embeds_Z_of_obstruction {S : LTree} (h : ZObstruction S)
    (u r s : ℕ) : ¬ Embeds S (Z u r s) := by
  rintro ⟨f, hl, hi⟩
  have map_lt {x y : S.tree} (hxy : x < y) : f x < f y :=
    (Worker.map_lt_iff (S := S) (T := Z u r s) f hi).2 hxy
  have image_b {b : S.tree} (hb : NonleafB S b) : f b = leftZ u r s 0 := by
    obtain ⟨hc, v, hv⟩ := hb
    exact nonleaf_b_eq_left u r s ⟨(hl b).trans hc, f v, map_lt hv⟩
  have image_ancestor {t b : S.tree} (htb : t < b) (hb : NonleafB S b) :
      f t = rootZ u r s := by
    apply eq_root_of_lt_left u r s
    rw [← image_b hb]
    exact map_lt htb
  rcases h with
    ⟨a, t, b, hat, htb, hb⟩ | ⟨b, c, hne, hb, hc⟩ |
    ⟨t, b, x, y, htb, htx, hty, hbx, hby, hxy, hb⟩
  · have ha := image_ancestor (hat.trans htb) hb
    have ht := image_ancestor htb hb
    exact (ne_of_lt (map_lt hat)) (ha.trans ht.symm)
  · exact hne (f.injective ((image_b hb).trans (image_b hc).symm))
  · have ht := image_ancestor htb hb
    have hb' := image_b hb
    have right_le_image (v : S.tree) (htv : t < v) (hbv : b ⊓ v = t) :
        rightZ u r s ≤ f v := by
      apply right_le_of_meet_root u r s
      · rw [← ht]
        exact map_lt htv
      · rw [← hb', ← hi b v, hbv, ht]
    have hmeet : f x ⊓ f y = rootZ u r s := by
      rw [← hi x y, hxy, ht]
    have hle := le_inf (right_le_image x htx hbx) (right_le_image y hty hby)
    rw [hmeet] at hle
    exact (not_le_of_gt (root_lt_right u r s)) hle

theorem noCrossEmbeds_Z_of_obstruction {xs : List LTree}
    (h : ∀ x ∈ xs, ZObstruction x) (u r s : ℕ) :
    NoCrossEmbeds xs [Z u r s] := by
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  subst y
  exact not_embeds_Z_of_obstruction (h x hx) u r s

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

inductive KNode (T : LTree) where
  | root
  | tip
  | body (x : T.tree)

private def kRel {T : LTree} : KNode T → KNode T → Prop
  | .root, _ => True
  | .tip, .tip => True
  | .body x, .body y => x ≤ y
  | _, _ => False

private def kMeet {T : LTree} : KNode T → KNode T → KNode T
  | .tip, .tip => .tip
  | .body x, .body y => .body (x ⊓ y)
  | _, _ => .root

private theorem kRootRel {T : LTree} (x : KNode T) : kRel KNode.root x := by
  cases x <;> exact True.intro

instance {T : LTree} : SemilatticeInf (KNode T) where
  le := kRel
  le_refl x := by
    cases x <;> first | exact True.intro | exact le_rfl
  le_trans x y z hxy hyz := by
    change kRel x y at hxy
    change kRel y z at hyz
    cases x <;> cases y <;> cases z <;>
      first
      | exact True.intro
      | exact False.elim hxy
      | exact False.elim hyz
      | exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    change kRel x y at hxy
    change kRel y x at hyx
    cases x <;> cases y <;>
      first
      | rfl
      | exact False.elim hxy
      | exact False.elim hyx
      | exact congrArg (fun v : T.tree => (KNode.body v : KNode T)) (le_antisymm hxy hyx)
  inf := kMeet
  inf_le_left x y := by
    cases x <;> cases y <;> first | exact True.intro | exact inf_le_left
  inf_le_right x y := by
    cases x <;> cases y <;> first | exact True.intro | exact inf_le_right
  le_inf z x y hzx hzy := by
    change kRel z x at hzx
    change kRel z y at hzy
    cases z <;> cases x <;> cases y <;>
      first
      | exact True.intro
      | exact False.elim hzx
      | exact False.elim hzy
      | exact le_inf hzx hzy

instance {T : LTree} : OrderBot (KNode T) where
  bot := .root
  bot_le x := kRootRel x

private noncomputable def kPred {T : LTree} : KNode T → KNode T
  | .root => .root
  | .tip => .root
  | .body x => by
    classical
    exact if x = ⊥ then .root else .body ((inferInstance : PredOrder T.tree).pred x)

noncomputable instance {T : LTree} : PredOrder (KNode T) where
  pred := kPred
  pred_le x := by
    change kRel (kPred x) x
    cases x with
    | root => exact True.intro
    | tip => exact True.intro
    | body x =>
      classical
      by_cases hx : x = ⊥
      · rw [kPred, if_pos hx]
        exact True.intro
      · rw [kPred, if_neg hx]
        exact (inferInstance : PredOrder T.tree).pred_le x
  min_of_le_pred := by
    intro x h
    change kRel x (kPred x) at h
    cases x with
    | root =>
      intro y _
      exact kRootRel y
    | tip => exact False.elim h
    | body x =>
      classical
      by_cases hx : x = ⊥
      · rw [kPred, if_pos hx] at h
        exact False.elim h
      · rw [kPred, if_neg hx] at h
        change x ≤ (inferInstance : PredOrder T.tree).pred x at h
        have hm : IsMin x :=
          (inferInstance : PredOrder T.tree).min_of_le_pred (a := x) h
        have hb : (⊥ : T.tree) ≤ x := bot_le
        exact (hx (le_antisymm (hm hb) hb)).elim
  le_pred_of_lt := by
    intro x y h
    obtain ⟨hxy, hyx⟩ := lt_iff_le_not_ge.mp h
    change kRel x y at hxy
    change ¬ kRel y x at hyx
    change kRel x (kPred y)
    cases y with
    | root => exact False.elim (hyx (kRootRel x))
    | tip =>
      cases x with
      | root => exact True.intro
      | tip => exact False.elim (hyx True.intro)
      | body x => exact False.elim hxy
    | body y =>
      cases x with
      | root => exact kRootRel _
      | tip => exact False.elim hxy
      | body x =>
        classical
        by_cases hy : y = ⊥
        · have hb : y ≤ x := by
            rw [hy]
            exact bot_le
          exact False.elim (hyx hb)
        · rw [kPred, if_neg hy]
          have hlt : x < y := lt_iff_le_not_ge.mpr ⟨hxy, hyx⟩
          exact (inferInstance : PredOrder T.tree).le_pred_of_lt hlt

private def kNodeEquiv (T : LTree) : KNode T ≃ Option (Option T.tree) where
  toFun
    | .root => none
    | .tip => some none
    | .body x => some (some x)
  invFun
    | none => .root
    | some none => .tip
    | some (some x) => .body x
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some x => cases x <;> rfl

noncomputable instance {T : LTree} : Fintype (KNode T) := by
  letI : Finite T.tree := T.finite
  letI : Fintype T.tree := Fintype.ofFinite T.tree
  exact Fintype.ofEquiv (Option (Option T.tree)) (kNodeEquiv T).symm

instance {T : LTree} : WellFoundedLT (KNode T) where
  wf := by
    classical
    let below (x : KNode T) : Finset (KNode T) :=
      Finset.univ.filter (fun y => y < x)
    apply Subrelation.wf _ (measure (fun x => (below x).card)).wf
    intro x y h
    change (below x).card < (below y).card
    apply Finset.card_lt_card
    have hsub : below x ⊆ below y := by
      intro z hz
      change z ∈ Finset.univ.filter (fun w => w < x) at hz
      change z ∈ Finset.univ.filter (fun w => w < y)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, lt_trans (Finset.mem_filter.mp hz).2 h⟩
    have hmem : x ∈ below y := by
      change x ∈ Finset.univ.filter (fun w => w < y)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
    have hnmem : x ∉ below x := by
      intro hx
      change x ∈ Finset.univ.filter (fun w => w < x) at hx
      exact lt_irrefl x (Finset.mem_filter.mp hx).2
    change below x < below y
    exact lt_of_le_not_ge hsub (fun hrev => hnmem (hrev hmem))

noncomputable def wrapK (T : LTree) : LTree where
  tree := { α := KNode T }
  finite := inferInstanceAs (Finite (KNode T))
  label := fun v =>
    match (show KNode T from v) with
    | .root => 2
    | .tip => 1
    | .body x => T.label x

theorem card_wrapK (T : LTree) : Nat.card (wrapK T).tree = Nat.card T.tree + 2 := by
  let : Finite T.tree := T.finite
  let : Fintype T.tree := Fintype.ofFinite T.tree
  change Nat.card (KNode T) = Nat.card T.tree + 2
  calc
    Nat.card (KNode T) = Fintype.card (KNode T) := by
      rw [Nat.card_eq_fintype_card]
    _ = Fintype.card (Option (Option T.tree)) := Fintype.card_congr (kNodeEquiv T)
    _ = Nat.card T.tree + 2 := by
      rw [Fintype.card_option, Fintype.card_option, Nat.card_eq_fintype_card]

private theorem kBodyOfColor {T : LTree} {u v : KNode T}
    (h : u < v) (hc : (wrapK T).label v = 2) :
    ∃ x : T.tree, v = KNode.body x := by
  cases v with
  | root => exact (not_lt_of_ge (kRootRel u) h).elim
  | tip =>
    change (1 : Fin 3) = 2 at hc
    have hne : (1 : Fin 3) ≠ 2 := by decide
    exact (hne hc).elim
  | body x => exact ⟨x, rfl⟩

private theorem kBodyOfLe {T : LTree} {x : T.tree} {v : KNode T}
    (h : (KNode.body x : KNode T) ≤ v) :
    ∃ y : T.tree, v = KNode.body y := by
  change kRel (KNode.body x) v at h
  cases v with
  | root => exact False.elim h
  | tip => exact False.elim h
  | body y => exact ⟨y, rfl⟩

theorem embeds_of_wrapK {R S : LTree} (hR : R.label ⊥ = 2)
    (h : Embeds (wrapK R) (wrapK S)) : Embeds R S := by
  obtain ⟨f, hlabel, hinf⟩ := h
  have hstep : (KNode.root : (wrapK R).tree) < KNode.body (⊥ : R.tree) := by
    refine lt_iff_le_not_ge.mpr ⟨kRootRel _, ?_⟩
    intro hle
    exact hle
  have hlt := (Worker.map_lt_iff (S := wrapK R) (T := wrapK S) f hinf).2 hstep
  have hcolor : (wrapK S).label (f (KNode.body (⊥ : R.tree))) = 2 :=
    (hlabel (KNode.body (⊥ : R.tree))).trans hR
  obtain ⟨u, hu⟩ := kBodyOfColor (T := S) hlt hcolor
  have himage (x : R.tree) : ∃ y : S.tree, f (KNode.body x) = KNode.body y := by
    have hx : (KNode.body (⊥ : R.tree) : (wrapK R).tree) ≤ KNode.body x := by
      change (⊥ : R.tree) ≤ x
      exact bot_le
    have hle := (Worker.map_le_iff (S := wrapK R) (T := wrapK S) f hinf).2 hx
    rw [hu] at hle
    exact kBodyOfLe (T := S) (x := u) hle
  let g : R.tree ↪ S.tree :=
    ⟨fun x => (himage x).choose, by
      intro x y hxy
      have he : f (KNode.body x) = f (KNode.body y) :=
        (himage x).choose_spec.trans
          ((congrArg (fun z : S.tree => (KNode.body z : KNode S)) hxy).trans
            (himage y).choose_spec.symm)
      exact KNode.body.inj (f.injective he)⟩
  have hg (x : R.tree) : f (KNode.body x) = KNode.body (g x) :=
    (himage x).choose_spec
  refine ⟨g, ?_, ?_⟩
  · intro x
    have hx := hlabel (KNode.body x)
    rw [hg x] at hx
    exact hx
  · intro x y
    have hmeet := hinf (KNode.body x) (KNode.body y)
    change f (KNode.body (x ⊓ y)) = f (KNode.body x) ⊓ f (KNode.body y) at hmeet
    rw [hg (x ⊓ y), hg x, hg y] at hmeet
    change (KNode.body (g (x ⊓ y)) : KNode S) = KNode.body (g x ⊓ g y) at hmeet
    exact KNode.body.inj hmeet

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable section

private def relabelFork (p q leftB : ℕ) (rightB : Option ℕ) : LTree where
  tree := (Fork.D p q).tree
  finite := (Fork.D p q).finite
  label := fun v =>
    match (show Fork.Node p q from v) with
    | .root => 2
    | .l i => if i.val = leftB then 1 else 2
    | .r i => if some i.val = rightB then 1 else 2

private theorem card_relabelFork (p q leftB : ℕ) (rightB : Option ℕ) :
    Nat.card (relabelFork p q leftB rightB).tree = p + q + 1 :=
  Fork.card_D p q

private theorem fork_left_lt {p q : ℕ} {i j : Fin p} (h : i < j) :
    (Fork.Node.l i : Fork.Node p q) < Fork.Node.l j := by
  apply lt_iff_le_not_ge.mpr
  change i ≤ j ∧ ¬ j ≤ i
  exact lt_iff_le_not_ge.mp h

private theorem fork_right_lt {p q : ℕ} {i j : Fin q} (h : i < j) :
    (Fork.Node.r i : Fork.Node p q) < Fork.Node.r j := by
  apply lt_iff_le_not_ge.mpr
  change i ≤ j ∧ ¬ j ≤ i
  exact lt_iff_le_not_ge.mp h

private theorem fork_root_lt_left {p q : ℕ} (i : Fin p) :
    (Fork.Node.root : Fork.Node p q) < Fork.Node.l i :=
  lt_iff_le_not_ge.mpr ⟨True.intro, id⟩

private theorem fork_root_lt_right {p q : ℕ} (i : Fin q) :
    (Fork.Node.root : Fork.Node p q) < Fork.Node.r i :=
  lt_iff_le_not_ge.mpr ⟨True.intro, id⟩

private def sixthAnchor (_ : Fin 1) : Fork.Node 4 0 := .l 2

private def leftOrRoot {q n : ℕ} (i : Fin n) : Fork.Node 3 q :=
  if i.val = 0 then .l 1 else .root

private def seventhColor (i : Fin 2) : Fin 3 :=
  if i.val = 0 then 2 else 1

private def ninthAnchor (i : Fin 2) : Fork.Node 3 3 :=
  if i.val = 0 then .l 1 else .r 1

private def tenthAnchor (i : Fin 3) : Fork.Node 3 2 :=
  if i.val = 0 then .l 1 else if i.val = 1 then .r 0 else .root

private def extendC (T : LTree) (v : T.tree) : LTree :=
  Leaves.grow T (fun _ : Fin 1 => v) (fun _ => 2)

private theorem card_extendC (T : LTree) (v : T.tree) :
    Nat.card (extendC T v).tree = Nat.card T.tree + 1 := by
  rw [extendC, Leaves.card_grow, Fintype.card_fin]

private theorem embeds_extendC (T : LTree) (v : T.tree) : Embeds T (extendC T v) :=
  Leaves.embeds_grow T (fun _ : Fin 1 => v) (fun _ => 2)

def sixthTree : LTree :=
  Leaves.grow (relabelFork 4 0 1 none) sixthAnchor (fun _ => 2)

def seventhTree : LTree :=
  Leaves.grow (relabelFork 3 1 0 (some 0)) (leftOrRoot (q := 1) (n := 2))
    seventhColor

def eighthTree : LTree :=
  Leaves.grow (relabelFork 3 1 0 none) (leftOrRoot (q := 1) (n := 3))
    (fun _ => 2)

def ninthTree : LTree :=
  Leaves.grow (relabelFork 3 3 0 (some 0)) ninthAnchor (fun _ => 2)

private def tenthLayer : LTree :=
  Leaves.grow (relabelFork 3 2 0 none) tenthAnchor (fun _ => 2)

private def eleventhLayer : LTree :=
  Leaves.grow (relabelFork 3 4 0 (some 3)) (leftOrRoot (q := 4) (n := 2))
    (fun _ => 2)

def tenthTree : LTree :=
  extendC tenthLayer (Leaves.Node.leaf (T := relabelFork 3 2 0 none) (atNode := tenthAnchor) (2 : Fin 3))

def eleventhTree : LTree :=
  extendC eleventhLayer
    (Leaves.Node.leaf (T := relabelFork 3 4 0 (some 3)) (atNode := leftOrRoot (q := 4) (n := 2)) (1 : Fin 2))

def fixedSix : List LTree :=
  [sixthTree, seventhTree, eighthTree, ninthTree, tenthTree, eleventhTree]

theorem fixedSix_length : fixedSix.length = 6 := rfl

theorem card_sixthTree : Nat.card sixthTree.tree = 6 := by
  erw [sixthTree, Leaves.card_grow, card_relabelFork, Fintype.card_fin]

theorem card_seventhTree : Nat.card seventhTree.tree = 7 := by
  erw [seventhTree, Leaves.card_grow, card_relabelFork, Fintype.card_fin]

theorem card_eighthTree : Nat.card eighthTree.tree = 8 := by
  erw [eighthTree, Leaves.card_grow, card_relabelFork, Fintype.card_fin]

theorem card_ninthTree : Nat.card ninthTree.tree = 9 := by
  erw [ninthTree, Leaves.card_grow, card_relabelFork, Fintype.card_fin]

theorem card_tenthTree : Nat.card tenthTree.tree = 10 := by
  erw [tenthTree, card_extendC, tenthLayer, Leaves.card_grow, card_relabelFork,
    Fintype.card_fin]

theorem card_eleventhTree : Nat.card eleventhTree.tree = 11 := by
  erw [eleventhTree, card_extendC, eleventhLayer, Leaves.card_grow, card_relabelFork,
    Fintype.card_fin]

private theorem grow_has_B4 {T : LTree} {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3)
    {b hub x : T.tree} {i : ι}
    (hb : T.label b = 1) (hhub : T.label hub = 2) (hx : T.label x = 2)
    (hi : color i = 2) (hbh : b < hub) (hhx : hub < x) (ha : anchor i = hub) :
    Embeds (Worker.Star.B 2) (Leaves.grow T anchor color) := by
  let old : T.tree → (Leaves.grow T anchor color).tree :=
    Leaves.Node.old (atNode := anchor)
  let leaf : (Leaves.grow T anchor color).tree :=
    Leaves.Node.leaf (atNode := anchor) i
  refine Worker.embeds_B4_iff.mpr ⟨old b, old hub, old x, leaf, hb, hhub, hx, hi,
    (old_lt_old_iff T anchor b hub).2 hbh, (old_lt_old_iff T anchor hub x).2 hhx,
    (Leaves.old_lt_leaf_iff (atNode := anchor) hub i).2 (le_of_eq ha.symm), ?_⟩
  change old (x ⊓ anchor i) = old hub
  rw [ha, inf_eq_right.mpr hhx.le]

private theorem fork_grow_has_B4 {q : ℕ} {d : Option ℕ} {ι : Type} [Fintype ι]
    (anchor : ι → (relabelFork 3 q 0 d).tree) (color : ι → Fin 3)
    (i : ι) (ha : anchor i = Fork.Node.l 1) (hc : color i = 2) :
    Embeds (Worker.Star.B 2) (Leaves.grow (relabelFork 3 q 0 d) anchor color) :=
  grow_has_B4 (T := relabelFork 3 q 0 d) anchor color
    (b := Fork.Node.l 0) (hub := Fork.Node.l 1) (x := Fork.Node.l 2) (i := i)
    rfl rfl rfl hc
    (fork_left_lt (q := q) (by decide : (0 : Fin 3) < 1))
    (fork_left_lt (q := q) (by decide : (1 : Fin 3) < 2)) ha

private theorem sixth_has_B4 : Embeds (Worker.Star.B 2) sixthTree :=
  grow_has_B4 (T := relabelFork 4 0 1 none) sixthAnchor (fun _ => 2)
    (b := Fork.Node.l 1) (hub := Fork.Node.l 2) (x := Fork.Node.l 3) (i := 0)
    rfl rfl rfl rfl
    (fork_left_lt (q := 0) (by decide : (1 : Fin 4) < 2))
    (fork_left_lt (q := 0) (by decide : (2 : Fin 4) < 3)) rfl

private theorem tenthLayer_has_B4 : Embeds (Worker.Star.B 2) tenthLayer :=
  fork_grow_has_B4 (q := 2) (d := none) tenthAnchor (fun _ => 2) 0 rfl rfl

private theorem eleventhLayer_has_B4 : Embeds (Worker.Star.B 2) eleventhLayer :=
  fork_grow_has_B4 (q := 4) (d := some 3) (leftOrRoot (q := 4) (n := 2))
    (fun _ => 2) 0 rfl rfl

private theorem grow_three_branches {T : LTree} {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3)
    {t b x v : T.tree} {i : ι}
    (hb : T.label b = 1) (hbv : b < v) (htb : t < b) (htx : t < x)
    (hbx : b ⊓ x = t) (ha : anchor i = t) :
    ZObstruction (Leaves.grow T anchor color) := by
  let old : T.tree → (Leaves.grow T anchor color).tree :=
    Leaves.Node.old (atNode := anchor)
  let leaf : (Leaves.grow T anchor color).tree :=
    Leaves.Node.leaf (atNode := anchor) i
  refine Or.inr (Or.inr ⟨old t, old b, old x, leaf,
    (old_lt_old_iff T anchor t b).2 htb, (old_lt_old_iff T anchor t x).2 htx,
    (Leaves.old_lt_leaf_iff (atNode := anchor) t i).2 (le_of_eq ha.symm),
    congrArg old hbx, ?_, ?_, ⟨hb, old v, (old_lt_old_iff T anchor b v).2 hbv⟩⟩)
  · change old (b ⊓ anchor i) = old t
    rw [ha, inf_eq_right.mpr htb.le]
  · change old (x ⊓ anchor i) = old t
    rw [ha, inf_eq_right.mpr htx.le]

private theorem fork_grow_obstruction {q : ℕ} {d : Option ℕ} {ι : Type} [Fintype ι]
    (anchor : ι → (relabelFork 3 q 0 d).tree) (color : ι → Fin 3)
    (i : ι) (j : Fin q) (ha : anchor i = Fork.Node.root) :
    ZObstruction (Leaves.grow (relabelFork 3 q 0 d) anchor color) :=
  grow_three_branches (T := relabelFork 3 q 0 d) anchor color
    (t := Fork.Node.root) (b := Fork.Node.l 0) (x := Fork.Node.r j)
    (v := Fork.Node.l 1) (i := i) rfl
    (fork_left_lt (q := q) (by decide : (0 : Fin 3) < 1))
    (fork_root_lt_left (q := q) (0 : Fin 3)) (fork_root_lt_right (p := 3) j)
    rfl ha

private theorem obstruction_of_embedding {S T : LTree}
    (h : ZObstruction S) (he : Embeds S T) : ZObstruction T := by
  obtain ⟨f, hl, hi⟩ := he
  have mapStrict {x y : S.tree} (hlt : x < y) : f x < f y :=
    (Worker.map_lt_iff (S := S) (T := T) f hi).2 hlt
  have mapNonleaf {b : S.tree} (hb : NonleafB S b) : NonleafB T (f b) := by
    obtain ⟨hc, v, hv⟩ := hb
    exact ⟨(hl b).trans hc, f v, mapStrict hv⟩
  have mapMeet {x y t : S.tree} (hm : x ⊓ y = t) : f x ⊓ f y = f t :=
    (hi x y).symm.trans (congrArg (fun z : S.tree => f z) hm)
  rcases h with
    ⟨a, t, b, hat, htb, hb⟩ | ⟨b, c, hne, hb, hc⟩ |
    ⟨t, b, x, y, htb, htx, hty, hbx, hby, hxy, hb⟩
  · exact Or.inl ⟨f a, f t, f b, mapStrict hat, mapStrict htb, mapNonleaf hb⟩
  · exact Or.inr (Or.inl ⟨f b, f c, fun e => hne (f.injective e),
      mapNonleaf hb, mapNonleaf hc⟩)
  · exact Or.inr (Or.inr ⟨f t, f b, f x, f y, mapStrict htb, mapStrict htx,
      mapStrict hty, mapMeet hbx, mapMeet hby, mapMeet hxy, mapNonleaf hb⟩)

private theorem sixth_obstruction : ZObstruction sixthTree := by
  let old : (relabelFork 4 0 1 none).tree → sixthTree.tree :=
    Leaves.Node.old (T := relabelFork 4 0 1 none) (atNode := sixthAnchor)
  refine Or.inl ⟨old Fork.Node.root, old (Fork.Node.l 0), old (Fork.Node.l 1),
    ?_, ?_, ⟨rfl, old (Fork.Node.l 2), ?_⟩⟩
  · exact (old_lt_old_iff (relabelFork 4 0 1 none) sixthAnchor _ _).2
      (fork_root_lt_left (q := 0) (0 : Fin 4))
  · exact (old_lt_old_iff (relabelFork 4 0 1 none) sixthAnchor _ _).2
      (fork_left_lt (q := 0) (by decide : (0 : Fin 4) < 1))
  · exact (old_lt_old_iff (relabelFork 4 0 1 none) sixthAnchor _ _).2
      (fork_left_lt (q := 0) (by decide : (1 : Fin 4) < 2))

private theorem seventh_obstruction : ZObstruction seventhTree :=
  fork_grow_obstruction (q := 1) (d := some 0) (leftOrRoot (q := 1) (n := 2))
    seventhColor 1 0 rfl

private theorem eighth_obstruction : ZObstruction eighthTree :=
  fork_grow_obstruction (q := 1) (d := none) (leftOrRoot (q := 1) (n := 3))
    (fun _ => 2) 1 0 rfl

private theorem ninth_obstruction : ZObstruction ninthTree := by
  let old : (relabelFork 3 3 0 (some 0)).tree → ninthTree.tree :=
    Leaves.Node.old (T := relabelFork 3 3 0 (some 0)) (atNode := ninthAnchor)
  refine Or.inr (Or.inl ⟨old (Fork.Node.l 0), old (Fork.Node.r 0), ?_,
    ⟨rfl, old (Fork.Node.l 1), ?_⟩, ⟨rfl, old (Fork.Node.r 1), ?_⟩⟩)
  · intro h
    have e : (Fork.Node.l 0 : Fork.Node 3 3) = Fork.Node.r 0 :=
      Leaves.Node.old.inj h
    cases e
  · exact (old_lt_old_iff (relabelFork 3 3 0 (some 0)) ninthAnchor _ _).2
      (fork_left_lt (q := 3) (by decide : (0 : Fin 3) < 1))
  · exact (old_lt_old_iff (relabelFork 3 3 0 (some 0)) ninthAnchor _ _).2
      (fork_right_lt (p := 3) (by decide : (0 : Fin 3) < 1))

private theorem tenth_obstruction : ZObstruction tenthTree :=
  obstruction_of_embedding
    (fork_grow_obstruction (q := 2) (d := none) tenthAnchor (fun _ => 2) 2 0 rfl)
    (embeds_extendC tenthLayer
      (Leaves.Node.leaf (T := relabelFork 3 2 0 none) (atNode := tenthAnchor) (2 : Fin 3)))

private theorem eleventh_obstruction : ZObstruction eleventhTree :=
  obstruction_of_embedding
    (fork_grow_obstruction (q := 4) (d := some 3) (leftOrRoot (q := 4) (n := 2))
      (fun _ => 2) 1 0 rfl)
    (embeds_extendC eleventhLayer
      (Leaves.Node.leaf (T := relabelFork 3 4 0 (some 3)) (atNode := leftOrRoot (q := 4) (n := 2)) (1 : Fin 2)))

private theorem fixedSix_forall {P : LTree → Prop}
    (h6 : P sixthTree) (h7 : P seventhTree) (h8 : P eighthTree)
    (h9 : P ninthTree) (h10 : P tenthTree) (h11 : P eleventhTree) :
    ∀ x ∈ fixedSix, P x := by
  intro x hx
  simp only [fixedSix, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

theorem fixedSix_noCrossEmbeds_Z (u r s : ℕ) :
    NoCrossEmbeds fixedSix [Z u r s] :=
  noCrossEmbeds_Z_of_obstruction (xs := fixedSix)
    (fixedSix_forall (P := ZObstruction) sixth_obstruction seventh_obstruction
      eighth_obstruction ninth_obstruction tenth_obstruction eleventh_obstruction)
    u r s

theorem fixedSix_has_B4 : ∀ x ∈ fixedSix, Embeds (Worker.Star.B 2) x := by
  refine fixedSix_forall (P := fun x => Embeds (Worker.Star.B 2) x)
    sixth_has_B4 ?_ ?_ ?_ ?_ ?_
  · exact fork_grow_has_B4 (q := 1) (d := some 0) (leftOrRoot (q := 1) (n := 2))
      seventhColor 0 rfl rfl
  · exact fork_grow_has_B4 (q := 1) (d := none) (leftOrRoot (q := 1) (n := 3))
      (fun _ => 2) 0 rfl rfl
  · exact fork_grow_has_B4 (q := 3) (d := some 0) ninthAnchor (fun _ => 2) 0 rfl rfl
  · exact Worker.embeds_trans tenthLayer_has_B4
      (embeds_extendC tenthLayer (Leaves.Node.leaf (T := relabelFork 3 2 0 none) (atNode := tenthAnchor) (2 : Fin 3)))
  · exact Worker.embeds_trans eleventhLayer_has_B4
      (embeds_extendC eleventhLayer
        (Leaves.Node.leaf (T := relabelFork 3 4 0 (some 3)) (atNode := leftOrRoot (q := 4) (n := 2)) (1 : Fin 2)))

end

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

private structure FixedBranch (T : LTree) (b hub x y : T.tree) : Prop where
  hub_above : b < hub
  left_above : hub < x
  right_above : hub < y
  hub_color : T.label hub = 2
  left_color : T.label x = 2
  right_color : T.label y = 2
  covers : ∀ v : T.tree, b < v → v = hub ∨ v = x ∨ v = y
  left_not_le : ¬ x ≤ y
  right_not_le : ¬ y ≤ x

private def FixedBShape (T : LTree) (b : T.tree) : Prop :=
  (∀ v : T.tree, ¬ b < v) ∨
    ∃ hub x y : T.tree, FixedBranch T b hub x y

private def FixedFrontShape (T : LTree) : Prop :=
  (∀ v : T.tree, T.label v ≠ 0) ∧
    ∀ b : T.tree, T.label b = 1 → FixedBShape T b

private theorem branch_color {T : LTree} {b hub x y v : T.tree}
    (h : FixedBranch T b hub x y) (hv : b < v) : T.label v = 2 := by
  rcases h.covers v hv with e | e | e
  · exact (congrArg T.label e).trans h.hub_color
  · exact (congrArg T.label e).trans h.left_color
  · exact (congrArg T.label e).trans h.right_color

private theorem branch_lower {T : LTree} {b hub x y v : T.tree}
    (h : FixedBranch T b hub x y) (hv : b < v) : hub ≤ v := by
  rcases h.covers v hv with e | e | e
  · exact le_of_eq e.symm
  · exact h.left_above.le.trans (le_of_eq e.symm)
  · exact h.right_above.le.trans (le_of_eq e.symm)

private theorem branch_start {T : LTree} {b hub x y v w : T.tree}
    (h : FixedBranch T b hub x y) (hv : b < v) (hvw : v < w) : v = hub := by
  have hw := h.covers w (hv.trans hvw)
  rcases h.covers v hv with ev | ev | ev
  · exact ev
  · rw [ev] at hvw
    rcases hw with ew | ew | ew <;> rw [ew] at hvw
    · exact (not_le_of_gt h.left_above hvw.le).elim
    · exact (lt_irrefl _ hvw).elim
    · exact (h.left_not_le hvw.le).elim
  · rw [ev] at hvw
    rcases hw with ew | ew | ew <;> rw [ew] at hvw
    · exact (not_le_of_gt h.right_above hvw.le).elim
    · exact (h.right_not_le hvw.le).elim
    · exact (lt_irrefl _ hvw).elim

private theorem covered_descendant_card {T : LTree} {b hub x y : T.tree}
    (h : ∀ v : T.tree, b < v → v = hub ∨ v = x ∨ v = y) :
    Nat.card {v : T.tree // b < v} ≤ 3 := by
  let vertex : Fin 3 → T.tree := fun i =>
    if i = 0 then hub else if i = 1 then x else y
  have hit (v : {w : T.tree // b < w}) : ∃ i, vertex i = v.val := by
    rcases h v.val v.property with e | e | e
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩
  let f : {v : T.tree // b < v} → Fin 3 := fun v => Classical.choose (hit v)
  have hf (v : {w : T.tree // b < w}) : vertex (f v) = v.val :=
    Classical.choose_spec (hit v)
  have hinj : Function.Injective f := by
    intro v w e
    apply Subtype.ext
    exact (hf v).symm.trans ((congrArg vertex e).trans (hf w))
  let _ : Finite T.tree := T.finite
  let _ : Fintype {v : T.tree // b < v} := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_le_of_injective f hinj

private theorem fixed_five_blocked {T : LTree} (hs : FixedFrontShape T) :
    NoCrossEmbeds Worker.fixedFive [T] := by
  apply Worker.noCrossEmbeds_fixedFive_singleton (T := T) hs.1
  · intro b hb v hv hc
    rcases hs.2 b hb with hnone | ⟨hub, x, y, h⟩
    · exact hnone v hv
    · exact (by decide : (2 : Fin 3) ≠ 1) ((branch_color h hv).symm.trans hc)
  · intro b v w hb _ _ hv hw hm
    rcases hs.2 b hb with hnone | ⟨hub, x, y, h⟩
    · exact hnone v hv
    · exact not_le_of_gt h.hub_above
        ((le_inf (branch_lower h hv) (branch_lower h hw)).trans (le_of_eq hm))
  · intro b v hb hv
    rintro ⟨_, w, z, hvw, hwz, _, _⟩
    rcases hs.2 b hb with hnone | ⟨hub, x, y, h⟩
    · exact hnone v hv
    · exact (ne_of_lt hvw)
        ((branch_start h hv hvw).trans (branch_start h (hv.trans hvw) hwz).symm)
  · intro b hb
    rcases hs.2 b hb with hnone | ⟨hub, x, y, h⟩
    · exact covered_descendant_card (T := T) (b := b) (hub := b) (x := b) (y := b)
        (fun v hv => (hnone v hv).elim)
    · exact covered_descendant_card (T := T) (b := b) h.covers

private theorem new_leaf_terminal (T : LTree) {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3) (i : ι) :
    ∀ v : (Leaves.grow T anchor color).tree,
      ¬ Leaves.Node.leaf (atNode := anchor) i < v := by
  intro v h
  change Leaves.Node T anchor at v
  cases v with
  | old x => exact Leaves.not_leaf_le_old (atNode := anchor) i x h.le
  | leaf j =>
    have e : i = j := h.le
    subst j
    exact lt_irrefl _ h

private theorem old_vertex_terminal {T : LTree} {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3) (b : T.tree)
    (hbelow : ∀ v : T.tree, ¬ b < v) (hanchor : ∀ i, ¬ b ≤ anchor i) :
    FixedBShape (Leaves.grow T anchor color) (Leaves.Node.old (atNode := anchor) b) := by
  apply Or.inl
  intro v h
  change Leaves.Node T anchor at v
  cases v with
  | old x => exact hbelow x ((old_lt_old_iff T anchor b x).1 h)
  | leaf i => exact hanchor i ((Leaves.old_lt_leaf_iff (atNode := anchor) b i).1 h)

private theorem grow_branch {T : LTree} {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3) {b hub x : T.tree} {j : ι}
    (ha : anchor j = hub) (hc : color j = 2)
    (hhub : T.label hub = 2) (hx : T.label x = 2)
    (hbh : b < hub) (hhx : hub < x)
    (hbelow : ∀ v : T.tree, b < v → v = hub ∨ v = x)
    (honly : ∀ i, b ≤ anchor i → i = j) :
    FixedBShape (Leaves.grow T anchor color) (Leaves.Node.old (atNode := anchor) b) := by
  let old : T.tree → (Leaves.grow T anchor color).tree :=
    Leaves.Node.old (atNode := anchor)
  let leaf : (Leaves.grow T anchor color).tree := Leaves.Node.leaf (atNode := anchor) j
  refine Or.inr ⟨old hub, old x, leaf, ⟨
    (old_lt_old_iff T anchor b hub).2 hbh,
    (old_lt_old_iff T anchor hub x).2 hhx,
    (Leaves.old_lt_leaf_iff (atNode := anchor) hub j).2 (le_of_eq ha.symm),
    hhub, hx, hc, ?_, ?_, ?_⟩⟩
  · intro v hv
    change Leaves.Node T anchor at v
    cases v with
    | old v =>
      rcases hbelow v ((old_lt_old_iff T anchor b v).1 hv) with e | e
      · exact Or.inl (congrArg old e)
      · exact Or.inr (Or.inl (congrArg old e))
    | leaf i =>
      have e := honly i ((Leaves.old_lt_leaf_iff (atNode := anchor) b i).1 hv)
      subst i
      exact Or.inr (Or.inr rfl)
  · intro hle
    change x ≤ anchor j at hle
    exact (not_le_of_gt hhx) (hle.trans (le_of_eq ha))
  · exact Leaves.not_leaf_le_old (atNode := anchor) j x

private theorem grow_front_shape {T : LTree} {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3)
    (hnoA : ∀ v : T.tree, T.label v ≠ 0) (hcolors : ∀ i, color i ≠ 0)
    (hshape : ∀ b : T.tree, T.label b = 1 →
      FixedBShape (Leaves.grow T anchor color) (Leaves.Node.old (atNode := anchor) b)) :
    FixedFrontShape (Leaves.grow T anchor color) := by
  constructor
  · intro v
    change Leaves.Node T anchor at v
    cases v with
    | old x => exact hnoA x
    | leaf i => exact hcolors i
  · intro b hb
    change Leaves.Node T anchor at b
    cases b with
    | old x => exact hshape x hb
    | leaf i => exact Or.inl (new_leaf_terminal T anchor color i)

private theorem protected_grow_front_shape {T : LTree} {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3)
    (hs : FixedFrontShape T) (hcolors : ∀ i, color i ≠ 0)
    (hp : ∀ b : T.tree, T.label b = 1 → ∀ i, ¬ b ≤ anchor i) :
    FixedFrontShape (Leaves.grow T anchor color) := by
  apply grow_front_shape (T := T) anchor color hs.1 hcolors
  intro b hb
  rcases hs.2 b hb with hnone | ⟨hub, x, y, h⟩
  · exact old_vertex_terminal (T := T) anchor color b hnone (hp b hb)
  · let old : T.tree → (Leaves.grow T anchor color).tree :=
      Leaves.Node.old (atNode := anchor)
    refine Or.inr ⟨old hub, old x, old y, ⟨
      (old_lt_old_iff T anchor b hub).2 h.hub_above,
      (old_lt_old_iff T anchor hub x).2 h.left_above,
      (old_lt_old_iff T anchor hub y).2 h.right_above,
      h.hub_color, h.left_color, h.right_color, ?_,
      fun hle => h.left_not_le hle, fun hle => h.right_not_le hle⟩⟩
    intro v hv
    change Leaves.Node T anchor at v
    cases v with
    | old v =>
      rcases h.covers v ((old_lt_old_iff T anchor b v).1 hv) with e | e | e
      · exact Or.inl (congrArg old e)
      · exact Or.inr (Or.inl (congrArg old e))
      · exact Or.inr (Or.inr (congrArg old e))
    | leaf i =>
      exact (hp b hb i ((Leaves.old_lt_leaf_iff (atNode := anchor) b i).1 hv)).elim

private theorem root_leaf_above_no_b {T : LTree} {ι : Type} [Fintype ι]
    (anchor : ι → T.tree) (color : ι → Fin 3) (i : ι)
    (ha : anchor i = ⊥) (hc : color i = 2) (hroot : T.label ⊥ ≠ 1)
    (b : (Leaves.grow T anchor color).tree) (hb : (Leaves.grow T anchor color).label b = 1) :
    ¬ b ≤ Leaves.Node.leaf (atNode := anchor) i := by
  intro hle
  change Leaves.Node T anchor at b
  cases b with
  | old x =>
    have hx : x ≤ anchor i := hle
    have e : x = (⊥ : T.tree) := le_antisymm (hx.trans (le_of_eq ha)) bot_le
    exact hroot ((congrArg T.label e).symm.trans hb)
  | leaf j =>
    have e : j = i := hle
    exact (by decide : (2 : Fin 3) ≠ 1)
      (hc.symm.trans ((congrArg color e).symm.trans hb))

private theorem fork_grow_front_shape {p q m : ℕ} {d : Option ℕ}
    {ι : Type} [Fintype ι]
    (anchor : ι → (relabelFork p q m d).tree) (color : ι → Fin 3)
    (hcolors : ∀ i, color i ≠ 0)
    (hleft : ∀ i : Fin p, i.val = m → FixedBShape (Leaves.grow (relabelFork p q m d)
      anchor color) (Leaves.Node.old (atNode := anchor) (Fork.Node.l i)))
    (hright : ∀ i : Fin q, some i.val = d → FixedBShape (Leaves.grow (relabelFork p q m d)
      anchor color) (Leaves.Node.old (atNode := anchor) (Fork.Node.r i))) :
    FixedFrontShape (Leaves.grow (relabelFork p q m d) anchor color) := by
  apply grow_front_shape (T := relabelFork p q m d) anchor color
  · intro v
    change Fork.Node p q at v
    cases v with
    | root => exact (by decide : (2 : Fin 3) ≠ 0)
    | l i =>
      change (if i.val = m then (1 : Fin 3) else 2) ≠ 0
      split <;> decide
    | r i =>
      change (if some i.val = d then (1 : Fin 3) else 2) ≠ 0
      split <;> decide
  · exact hcolors
  · intro b hb
    change Fork.Node p q at b
    have hne : (2 : Fin 3) ≠ 1 := by decide
    cases b with
    | root => exact (hne hb).elim
    | l i =>
      change (if i.val = m then (1 : Fin 3) else 2) = 1 at hb
      by_cases hi : i.val = m
      · exact hleft i hi
      · rw [if_neg hi] at hb
        exact (hne hb).elim
    | r i =>
      change (if some i.val = d then (1 : Fin 3) else 2) = 1 at hb
      by_cases hi : some i.val = d
      · exact hright i hi
      · rw [if_neg hi] at hb
        exact (hne hb).elim

private theorem left_grow_shape {m q : ℕ} {d : Option ℕ} {ι : Type} [Fintype ι]
    (anchor : ι → (relabelFork (m + 3) q m d).tree) (color : ι → Fin 3)
    (j : ι) (ha : anchor j = Fork.Node.l ⟨m + 1, by omega⟩)
    (hc : color j = 2)
    (honly : ∀ i, (Fork.Node.l ⟨m, by omega⟩ : Fork.Node (m + 3) q) ≤ anchor i →
      i = j) :
    FixedBShape (Leaves.grow (relabelFork (m + 3) q m d) anchor color)
      (Leaves.Node.old (atNode := anchor) (Fork.Node.l ⟨m, by omega⟩)) := by
  let b : Fin (m + 3) := ⟨m, by omega⟩
  let h : Fin (m + 3) := ⟨m + 1, by omega⟩
  let x : Fin (m + 3) := ⟨m + 2, by omega⟩
  refine grow_branch (T := relabelFork (m + 3) q m d) anchor color
    (b := Fork.Node.l b) (hub := Fork.Node.l h) (x := Fork.Node.l x) (j := j)
    ha hc ?_ ?_ ?_ ?_ ?_ honly
  · change (if m + 1 = m then (1 : Fin 3) else 2) = 2
    rw [if_neg (show m + 1 ≠ m by omega)]
  · change (if m + 2 = m then (1 : Fin 3) else 2) = 2
    rw [if_neg (show m + 2 ≠ m by omega)]
  · apply fork_left_lt (q := q)
    change m < m + 1
    omega
  · apply fork_left_lt (q := q)
    change m + 1 < m + 2
    omega
  · intro v hv
    change Fork.Node (m + 3) q at v
    cases v with
    | root => exact False.elim hv.le
    | r k => exact False.elim hv.le
    | l k =>
      have hnot : ¬ k.val ≤ m := (lt_iff_le_not_ge.mp hv).2
      have hk := k.isLt
      have he : k.val = m + 1 ∨ k.val = m + 2 := by omega
      rcases he with e | e
      · have e' : k = h := Fin.ext e
        exact Or.inl (congrArg (fun i => (Fork.Node.l i : Fork.Node (m + 3) q)) e')
      · have e' : k = x := Fin.ext e
        exact Or.inr (congrArg (fun i => (Fork.Node.l i : Fork.Node (m + 3) q)) e')

private theorem right_grow_shape {p m : ℕ} {ι : Type} [Fintype ι]
    (anchor : ι → (relabelFork p 3 m (some 0)).tree) (color : ι → Fin 3)
    (j : ι) (ha : anchor j = Fork.Node.r 1) (hc : color j = 2)
    (honly : ∀ i, (Fork.Node.r 0 : Fork.Node p 3) ≤ anchor i → i = j) :
    FixedBShape (Leaves.grow (relabelFork p 3 m (some 0)) anchor color)
      (Leaves.Node.old (atNode := anchor) (Fork.Node.r 0)) := by
  refine grow_branch (T := relabelFork p 3 m (some 0)) anchor color
    (b := Fork.Node.r 0) (hub := Fork.Node.r 1) (x := Fork.Node.r 2) (j := j)
    ha hc rfl rfl
    (fork_right_lt (p := p) (by decide : (0 : Fin 3) < 1))
    (fork_right_lt (p := p) (by decide : (1 : Fin 3) < 2)) ?_ honly
  intro v hv
  change Fork.Node p 3 at v
  cases v with
  | root => exact False.elim hv.le
  | l k => exact False.elim hv.le
  | r k =>
    fin_cases k
    · exact (lt_irrefl _ hv).elim
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem right_top_grow_shape {p q m : ℕ} {d : Option ℕ} {ι : Type} [Fintype ι]
    (anchor : ι → (relabelFork p q m d).tree) (color : ι → Fin 3)
    (j : Fin q) (htop : j.val + 1 = q)
    (hanchor : ∀ i, ¬ (Fork.Node.r j : Fork.Node p q) ≤ anchor i) :
    FixedBShape (Leaves.grow (relabelFork p q m d) anchor color)
      (Leaves.Node.old (atNode := anchor) (Fork.Node.r j)) := by
  refine old_vertex_terminal (T := relabelFork p q m d) anchor color (Fork.Node.r j)
    ?_ hanchor
  intro v hv
  change Fork.Node p q at v
  cases v with
  | root => exact hv.le
  | l k => exact hv.le
  | r k =>
    have hnot : ¬ k.val ≤ j.val := (lt_iff_le_not_ge.mp hv).2
    have hk := k.isLt
    omega

private theorem sixth_front_shape : FixedFrontShape sixthTree := by
  apply fork_grow_front_shape (p := 4) (q := 0) (m := 1) (d := none)
    sixthAnchor (fun _ => 2)
  · intro _
    decide
  · intro i hi
    have e : i = (1 : Fin 4) := Fin.ext hi
    subst i
    exact left_grow_shape (m := 1) (q := 0) (d := none) sixthAnchor (fun _ => 2)
      0 rfl rfl (fun i _ => Subsingleton.elim i 0)
  · intro i h
    cases h

private theorem seventh_front_shape : FixedFrontShape seventhTree := by
  apply fork_grow_front_shape (p := 3) (q := 1) (m := 0) (d := some 0)
    (leftOrRoot (q := 1) (n := 2)) seventhColor
  · intro i
    fin_cases i <;> decide
  · intro i hi
    have e : i = (0 : Fin 3) := Fin.ext hi
    subst i
    refine left_grow_shape (m := 0) (q := 1) (d := some 0)
      (leftOrRoot (q := 1) (n := 2)) seventhColor 0 rfl rfl ?_
    intro k hk
    fin_cases k
    · rfl
    · exact False.elim hk
  · intro i hi
    have e : i = (0 : Fin 1) := Fin.ext (Option.some.inj hi)
    subst i
    refine right_top_grow_shape (p := 3) (q := 1) (m := 0) (d := some 0)
      (leftOrRoot (q := 1) (n := 2)) seventhColor 0 rfl ?_
    intro k hk
    fin_cases k <;> exact hk

private theorem eighth_front_shape : FixedFrontShape eighthTree := by
  apply fork_grow_front_shape (p := 3) (q := 1) (m := 0) (d := none)
    (leftOrRoot (q := 1) (n := 3)) (fun _ => 2)
  · intro _
    decide
  · intro i hi
    have e : i = (0 : Fin 3) := Fin.ext hi
    subst i
    refine left_grow_shape (m := 0) (q := 1) (d := none)
      (leftOrRoot (q := 1) (n := 3)) (fun _ => 2) 0 rfl rfl ?_
    intro k hk
    fin_cases k
    · rfl
    · exact False.elim hk
    · exact False.elim hk
  · intro i h
    cases h

private theorem ninth_front_shape : FixedFrontShape ninthTree := by
  apply fork_grow_front_shape (p := 3) (q := 3) (m := 0) (d := some 0)
    ninthAnchor (fun _ => 2)
  · intro _
    decide
  · intro i hi
    have e : i = (0 : Fin 3) := Fin.ext hi
    subst i
    refine left_grow_shape (m := 0) (q := 3) (d := some 0) ninthAnchor
      (fun _ => 2) 0 rfl rfl ?_
    intro k hk
    fin_cases k
    · rfl
    · exact False.elim hk
  · intro i hi
    have e : i = (0 : Fin 3) := Fin.ext (Option.some.inj hi)
    subst i
    refine right_grow_shape (p := 3) (m := 0) ninthAnchor (fun _ => 2) 1 rfl rfl ?_
    intro k hk
    fin_cases k
    · exact False.elim hk
    · rfl

private theorem tenth_layer_front_shape : FixedFrontShape tenthLayer := by
  apply fork_grow_front_shape (p := 3) (q := 2) (m := 0) (d := none)
    tenthAnchor (fun _ => 2)
  · intro _
    decide
  · intro i hi
    have e : i = (0 : Fin 3) := Fin.ext hi
    subst i
    refine left_grow_shape (m := 0) (q := 2) (d := none) tenthAnchor
      (fun _ => 2) 0 rfl rfl ?_
    intro k hk
    fin_cases k
    · rfl
    · exact False.elim hk
    · exact False.elim hk
  · intro i h
    cases h

private theorem eleventh_layer_front_shape : FixedFrontShape eleventhLayer := by
  apply fork_grow_front_shape (p := 3) (q := 4) (m := 0) (d := some 3)
    (leftOrRoot (q := 4) (n := 2)) (fun _ => 2)
  · intro _
    decide
  · intro i hi
    have e : i = (0 : Fin 3) := Fin.ext hi
    subst i
    refine left_grow_shape (m := 0) (q := 4) (d := some 3)
      (leftOrRoot (q := 4) (n := 2)) (fun _ => 2) 0 rfl rfl ?_
    intro k hk
    fin_cases k
    · rfl
    · exact False.elim hk
  · intro i hi
    have e : i = (3 : Fin 4) := Fin.ext (Option.some.inj hi)
    subst i
    refine right_top_grow_shape (p := 3) (q := 4) (m := 0) (d := some 3)
      (leftOrRoot (q := 4) (n := 2)) (fun _ => 2) 3 rfl ?_
    intro k hk
    fin_cases k <;> exact hk

private theorem tenth_front_shape : FixedFrontShape tenthTree := by
  unfold tenthTree extendC
  refine protected_grow_front_shape (T := tenthLayer) _ _ tenth_layer_front_shape
    (fun _ => (by decide : (2 : Fin 3) ≠ 0)) ?_
  intro b hb _
  exact root_leaf_above_no_b (T := relabelFork 3 2 0 none) tenthAnchor (fun _ => 2)
    (2 : Fin 3) rfl rfl (by decide) b hb

private theorem eleventh_front_shape : FixedFrontShape eleventhTree := by
  unfold eleventhTree extendC
  refine protected_grow_front_shape (T := eleventhLayer) _ _ eleventh_layer_front_shape
    (fun _ => (by decide : (2 : Fin 3) ≠ 0)) ?_
  intro b hb _
  exact root_leaf_above_no_b (T := relabelFork 3 4 0 (some 3))
    (leftOrRoot (q := 4) (n := 2)) (fun _ => 2) (1 : Fin 2) rfl rfl (by decide) b hb

theorem fixedFive_noCross_fixedSix : NoCrossEmbeds Worker.fixedFive fixedSix := by
  intro x hx y hy
  have hs := fixedSix_forall (P := FixedFrontShape) sixth_front_shape seventh_front_shape
    eighth_front_shape ninth_front_shape tenth_front_shape eleventh_front_shape y hy
  exact fixed_five_blocked hs x hx y (by simp)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable section

private structure FixedOrderTable (T : LTree) where
  vertices : List T.tree
  complete : ∀ v, v ∈ vertices
  leTest : T.tree → T.tree → Bool
  le_spec : ∀ x y, leTest x y = true ↔ x ≤ y

private def fixedFinVertices : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (fixedFinVertices n).map Fin.succ

private theorem mem_fixedFinVertices (n : ℕ) : ∀ i : Fin n, i ∈ fixedFinVertices n := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.cases (motive := fun j => j ∈ fixedFinVertices (n + 1)) ?_ ?_ i
    · exact List.mem_cons.mpr (Or.inl rfl)
    · intro j
      exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j, ih j, rfl⟩))

private def fixedForkLe {p q : ℕ} : Fork.Node p q → Fork.Node p q → Bool
  | .root, _ => true
  | .l i, .l j => decide (i.val ≤ j.val)
  | .r i, .r j => decide (i.val ≤ j.val)
  | _, _ => false

private def fixedForkTable (p q m : ℕ) (d : Option ℕ) :
    FixedOrderTable (relabelFork p q m d) where
  vertices := Fork.Node.root ::
    ((fixedFinVertices p).map Fork.Node.l ++ (fixedFinVertices q).map Fork.Node.r)
  complete := by
    intro v
    change Fork.Node p q at v
    cases v with
    | root => exact List.mem_cons.mpr (Or.inl rfl)
    | l i =>
      exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr
        (Or.inl (List.mem_map.mpr ⟨i, mem_fixedFinVertices p i, rfl⟩))))
    | r i =>
      exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr
        (Or.inr (List.mem_map.mpr ⟨i, mem_fixedFinVertices q i, rfl⟩))))
  leTest := fixedForkLe
  le_spec := by
    intro x y
    change Fork.Node p q at x y
    change fixedForkLe x y = true ↔ Fork.Rel x y
    cases x <;> cases y <;> first
    | change true = true ↔ True
      decide
    | change false = true ↔ False
      decide
    | rename_i i j
      change decide (i.val ≤ j.val) = true ↔ i.val ≤ j.val
      simp only [decide_eq_true_eq]

private def fixedGrowTable {T : LTree} {n : ℕ} (base : FixedOrderTable T)
    (anchor : Fin n → T.tree) (color : Fin n → Fin 3) :
    FixedOrderTable (Leaves.grow T anchor color) where
  vertices := base.vertices.map (Leaves.Node.old (atNode := anchor)) ++
    (fixedFinVertices n).map (Leaves.Node.leaf (atNode := anchor))
  complete := by
    intro v
    change Leaves.Node T anchor at v
    cases v with
    | old x =>
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x, base.complete x, rfl⟩))
    | leaf i =>
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i, mem_fixedFinVertices n i, rfl⟩))
  leTest := fun x y =>
    match (show Leaves.Node T anchor from x), (show Leaves.Node T anchor from y) with
    | .old u, .old v => base.leTest u v
    | .old u, .leaf j => base.leTest u (anchor j)
    | .leaf _, .old _ => false
    | .leaf i, .leaf j => decide (i = j)
  le_spec := by
    intro x y
    change Leaves.Node T anchor at x y
    cases x with
    | old x =>
      cases y with
      | old y => exact base.le_spec x y
      | leaf j => exact base.le_spec x (anchor j)
    | leaf i =>
      cases y with
      | old y =>
        change false = true ↔ False
        simp
      | leaf j =>
        change decide (i = j) = true ↔ i = j
        simp

private def sixthOrderTable : FixedOrderTable sixthTree :=
  fixedGrowTable (fixedForkTable 4 0 1 none) sixthAnchor (fun _ => 2)

private def seventhOrderTable : FixedOrderTable seventhTree :=
  fixedGrowTable (fixedForkTable 3 1 0 (some 0)) (leftOrRoot (q := 1) (n := 2))
    seventhColor

private def eighthOrderTable : FixedOrderTable eighthTree :=
  fixedGrowTable (fixedForkTable 3 1 0 none) (leftOrRoot (q := 1) (n := 3)) (fun _ => 2)

private def ninthOrderTable : FixedOrderTable ninthTree :=
  fixedGrowTable (fixedForkTable 3 3 0 (some 0)) ninthAnchor (fun _ => 2)

private def tenthOrderTable : FixedOrderTable tenthTree :=
  fixedGrowTable (T := tenthLayer)
    (fixedGrowTable (fixedForkTable 3 2 0 none) tenthAnchor (fun _ => 2))
    (fun _ : Fin 1 =>
      Leaves.Node.leaf (T := relabelFork 3 2 0 none) (atNode := tenthAnchor) (2 : Fin 3))
    (fun _ => 2)

private def eleventhOrderTable : FixedOrderTable eleventhTree :=
  fixedGrowTable (T := eleventhLayer)
    (fixedGrowTable (fixedForkTable 3 4 0 (some 3))
      (leftOrRoot (q := 4) (n := 2)) (fun _ => 2))
    (fun _ : Fin 1 =>
      Leaves.Node.leaf (T := relabelFork 3 4 0 (some 3))
        (atNode := leftOrRoot (q := 4) (n := 2)) (1 : Fin 2))
    (fun _ => 2)

private def fixedAny {T : LTree} (a : FixedOrderTable T) (p : T.tree → Bool) : Bool :=
  a.vertices.any p

private theorem fixedAny_spec {T : LTree} (a : FixedOrderTable T) (p : T.tree → Bool) :
    fixedAny a p = true ↔ ∃ x, p x = true := by
  rw [fixedAny, List.any_eq_true]
  exact ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, a.complete x, hx⟩⟩

private theorem fixed_not_spec (b : Bool) : (!b) = true ↔ ¬ (b = true) := by
  cases b <;> decide

private def fixedStrict {T : LTree} (a : FixedOrderTable T) (x y : T.tree) : Bool :=
  a.leTest x y && !a.leTest y x

private theorem fixedStrict_spec {T : LTree} (a : FixedOrderTable T) (x y : T.tree) :
    fixedStrict a x y = true ↔ x < y := by
  simp only [fixedStrict, Bool.and_eq_true, fixed_not_spec, a.le_spec, lt_iff_le_not_ge]

private def fixedUnequal {T : LTree} (a : FixedOrderTable T) (x y : T.tree) : Bool :=
  !(a.leTest x y && a.leTest y x)

private theorem fixedUnequal_spec {T : LTree} (a : FixedOrderTable T) (x y : T.tree) :
    fixedUnequal a x y = true ↔ x ≠ y := by
  simp only [fixedUnequal, fixed_not_spec, Bool.and_eq_true, a.le_spec]
  exact ⟨fun h e => h ⟨le_of_eq e, le_of_eq e.symm⟩, fun h e => h (le_antisymm e.1 e.2)⟩

private def fixedApart {T : LTree} (a : FixedOrderTable T) (x y : T.tree) : Bool :=
  !a.leTest x y && !a.leTest y x

private theorem fixedApart_spec {T : LTree} (a : FixedOrderTable T) (x y : T.tree) :
    fixedApart a x y = true ↔ (¬ x ≤ y) ∧ (¬ y ≤ x) := by
  simp only [fixedApart, Bool.and_eq_true, fixed_not_spec, a.le_spec]

private def fixedMeet {T : LTree} (a : FixedOrderTable T) (x y t : T.tree) : Bool :=
  a.leTest t x && a.leTest t y &&
    !(fixedAny a fun w => fixedStrict a t w && a.leTest w x && a.leTest w y)

private theorem fixedMeet_spec {T : LTree} (a : FixedOrderTable T) (x y t : T.tree) :
    fixedMeet a x y t = true ↔ x ⊓ y = t := by
  simp only [fixedMeet, Bool.and_eq_true, fixed_not_spec, fixedAny_spec, fixedStrict_spec,
    a.le_spec, and_assoc]
  constructor
  · rintro ⟨hx, hy, habove⟩
    have ht : t ≤ x ⊓ y := le_inf hx hy
    refine le_antisymm ?_ ht
    by_contra h
    exact habove ⟨x ⊓ y, lt_iff_le_not_ge.mpr ⟨ht, h⟩, inf_le_left, inf_le_right⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← h]
      exact inf_le_left
    · rw [← h]
      exact inf_le_right
    · rintro ⟨w, hw, hx, hy⟩
      exact (not_le_of_gt hw) ((le_inf hx hy).trans (le_of_eq h))

private def fixedNonleaf {T : LTree} (a : FixedOrderTable T) (b : T.tree) : Bool :=
  decide (T.label b = 1) && fixedAny a (fun v => fixedStrict a b v)

private theorem fixedNonleaf_spec {T : LTree} (a : FixedOrderTable T) (b : T.tree) :
    fixedNonleaf a b = true ↔ NonleafB T b := by
  simp only [fixedNonleaf, NonleafB, Bool.and_eq_true, decide_eq_true_eq,
    fixedAny_spec, fixedStrict_spec]

private def fixedSplits {T : LTree} (t : T.tree) : Prop :=
  ∃ x y : T.tree, t < x ∧ t < y ∧ (¬ x ≤ y) ∧ (¬ y ≤ x)

private def fixedSplitTest {T : LTree} (a : FixedOrderTable T) (t : T.tree) : Bool :=
  fixedAny a fun x =>
    fixedStrict a t x && fixedAny a (fun y => fixedStrict a t y && fixedApart a x y)

private theorem fixedSplit_spec {T : LTree} (a : FixedOrderTable T) (t : T.tree) :
    fixedSplitTest a t = true ↔ fixedSplits t := by
  simp only [fixedSplitTest, fixedAny_spec, Bool.and_eq_true, fixedStrict_spec, fixedApart_spec]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hyx⟩
    exact ⟨x, y, hx, hy, hxy, hyx⟩
  · rintro ⟨x, y, hx, hy, hxy, hyx⟩
    exact ⟨x, hx, y, hy, hxy, hyx⟩

private inductive FixedWitness
  | deepB
  | threeB
  | fourBranches
  | twoNonleafB
  | apartSplits

private def fixedWitness (T : LTree) : FixedWitness → Prop
  | .deepB =>
    ∃ b : T.tree, NonleafB T b ∧ ∃ t : T.tree, t < b ∧ ∃ x : T.tree, x < t
  | .threeB =>
    ∃ b : T.tree, T.label b = 1 ∧
      ∃ c : T.tree, T.label c = 1 ∧ b ≠ c ∧
        ∃ d : T.tree, T.label d = 1 ∧ b ≠ d ∧ c ≠ d
  | .fourBranches =>
    ∃ t b : T.tree, NonleafB T b ∧ t < b ∧
      ∃ x : T.tree, t < x ∧ b ⊓ x = t ∧
        ∃ y : T.tree, t < y ∧ b ⊓ y = t ∧ x ⊓ y = t ∧
          ∃ z : T.tree, t < z ∧ b ⊓ z = t ∧ x ⊓ z = t ∧ y ⊓ z = t
  | .twoNonleafB =>
    ∃ b : T.tree, NonleafB T b ∧ ∃ c : T.tree, NonleafB T c ∧ b ≠ c
  | .apartSplits =>
    ∃ x : T.tree, fixedSplits (T := T) x ∧
      ∃ y : T.tree, (¬ x ≤ y) ∧ (¬ y ≤ x) ∧ fixedSplits (T := T) y

private def fixedWitnessTest {T : LTree} (a : FixedOrderTable T) : FixedWitness → Bool
  | .deepB =>
    fixedAny a fun b =>
      fixedNonleaf a b &&
        fixedAny a (fun t => fixedStrict a t b && fixedAny a (fun x => fixedStrict a x t))
  | .threeB =>
    fixedAny a fun b =>
      decide (T.label b = 1) &&
        fixedAny a (fun c => decide (T.label c = 1) && fixedUnequal a b c &&
          fixedAny a (fun d => decide (T.label d = 1) &&
            fixedUnequal a b d && fixedUnequal a c d))
  | .fourBranches =>
    fixedAny a fun t =>
      fixedAny a fun b =>
        fixedNonleaf a b && fixedStrict a t b &&
          fixedAny a (fun x => fixedStrict a t x && fixedMeet a b x t &&
            fixedAny a (fun y => fixedStrict a t y && fixedMeet a b y t && fixedMeet a x y t &&
              fixedAny a (fun z => fixedStrict a t z && fixedMeet a b z t &&
                fixedMeet a x z t && fixedMeet a y z t)))
  | .twoNonleafB =>
    fixedAny a fun b =>
      fixedNonleaf a b && fixedAny a (fun c => fixedNonleaf a c && fixedUnequal a b c)
  | .apartSplits =>
    fixedAny a fun x =>
      fixedSplitTest a x && fixedAny a (fun y => fixedApart a x y && fixedSplitTest a y)

private theorem fixedWitness_spec {T : LTree} (a : FixedOrderTable T) (w : FixedWitness) :
    fixedWitnessTest a w = true ↔ fixedWitness T w := by
  cases w <;> simp only [fixedWitnessTest, fixedWitness, fixedAny_spec, Bool.and_eq_true,
    decide_eq_true_eq, fixedStrict_spec, fixedNonleaf_spec, fixedUnequal_spec, fixedMeet_spec,
    fixedApart_spec, fixedSplit_spec, and_assoc]

private theorem fixedWitness_map {S T : LTree} (w : FixedWitness)
    (he : Embeds S T) : fixedWitness S w → fixedWitness T w := by
  obtain ⟨f, hl, hi⟩ := he
  have mlt {x y : S.tree} (h : x < y) : f x < f y :=
    (Worker.map_lt_iff (S := S) (T := T) f hi).2 h
  have mnotle {x y : S.tree} (h : ¬ x ≤ y) : ¬ f x ≤ f y :=
    fun hle => h ((Worker.map_le_iff (S := S) (T := T) f hi).1 hle)
  have mne {x y : S.tree} (h : x ≠ y) : f x ≠ f y :=
    fun e => h (f.injective e)
  have mb {x : S.tree} (h : S.label x = 1) : T.label (f x) = 1 :=
    (hl x).trans h
  have mn {x : S.tree} (h : NonleafB S x) : NonleafB T (f x) := by
    obtain ⟨hx, y, hy⟩ := h
    exact ⟨mb hx, f y, mlt hy⟩
  have mm {x y t : S.tree} (h : x ⊓ y = t) : f x ⊓ f y = f t :=
    (hi x y).symm.trans (congrArg (fun v : S.tree => f v) h)
  have ms {t : S.tree} (h : fixedSplits (T := S) t) : fixedSplits (T := T) (f t) := by
    obtain ⟨x, y, hx, hy, hxy, hyx⟩ := h
    exact ⟨f x, f y, mlt hx, mlt hy, mnotle hxy, mnotle hyx⟩
  cases w <;> simp only [fixedWitness]
  · rintro ⟨b, hb, t, ht, x, hx⟩
    exact ⟨f b, mn hb, f t, mlt ht, f x, mlt hx⟩
  · rintro ⟨b, hb, c, hc, hbc, d, hd, hbd, hcd⟩
    exact ⟨f b, mb hb, f c, mb hc, mne hbc, f d, mb hd, mne hbd, mne hcd⟩
  · rintro ⟨t, b, hb, htb, x, htx, hbx, y, hty, hby, hxy, z, htz, hbz, hxz, hyz⟩
    exact ⟨f t, f b, mn hb, mlt htb, f x, mlt htx, mm hbx, f y, mlt hty, mm hby,
      mm hxy, f z, mlt htz, mm hbz, mm hxz, mm hyz⟩
  · rintro ⟨b, hb, c, hc, hbc⟩
    exact ⟨f b, mn hb, f c, mn hc, mne hbc⟩
  · rintro ⟨x, hx, y, hxy, hyx, hy⟩
    exact ⟨f x, ms hx, f y, mnotle hxy, mnotle hyx, ms hy⟩

private theorem fixedWitness_blocks {S T : LTree}
    (a : FixedOrderTable S) (b : FixedOrderTable T) (w : FixedWitness)
    (ha : fixedWitnessTest a w = true) (hb : fixedWitnessTest b w = false) :
    ¬ Embeds S T := by
  intro h
  have ht := (fixedWitness_spec b w).2 (fixedWitness_map w h ((fixedWitness_spec a w).1 ha))
  rw [hb] at ht
  cases ht

private theorem sixth_blocks_tail :
    ∀ T ∈ [seventhTree, eighthTree, ninthTree, tenthTree, eleventhTree], ¬ Embeds sixthTree T := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  have h : fixedWitnessTest sixthOrderTable .deepB = true := rfl
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · exact fixedWitness_blocks sixthOrderTable seventhOrderTable .deepB h rfl
  · exact fixedWitness_blocks sixthOrderTable eighthOrderTable .deepB h rfl
  · exact fixedWitness_blocks sixthOrderTable ninthOrderTable .deepB h rfl
  · exact fixedWitness_blocks sixthOrderTable tenthOrderTable .deepB h rfl
  · exact fixedWitness_blocks sixthOrderTable eleventhOrderTable .deepB h rfl

private theorem seventh_blocks_tail :
    ∀ T ∈ [eighthTree, ninthTree, tenthTree, eleventhTree], ¬ Embeds seventhTree T := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  have h : fixedWitnessTest seventhOrderTable .threeB = true := rfl
  rcases hT with rfl | rfl | rfl | rfl
  · exact fixedWitness_blocks seventhOrderTable eighthOrderTable .threeB h rfl
  · exact fixedWitness_blocks seventhOrderTable ninthOrderTable .threeB h rfl
  · exact fixedWitness_blocks seventhOrderTable tenthOrderTable .threeB h rfl
  · exact fixedWitness_blocks seventhOrderTable eleventhOrderTable .threeB h rfl

private theorem eighth_witness : fixedWitnessTest eighthOrderTable .fourBranches = true := rfl

private theorem eighth_blocks_ninth : ¬ Embeds eighthTree ninthTree :=
  fixedWitness_blocks eighthOrderTable ninthOrderTable .fourBranches eighth_witness rfl

private theorem eighth_blocks_tenth : ¬ Embeds eighthTree tenthTree :=
  fixedWitness_blocks eighthOrderTable tenthOrderTable .fourBranches eighth_witness rfl

private theorem eighth_blocks_eleventh : ¬ Embeds eighthTree eleventhTree :=
  fixedWitness_blocks eighthOrderTable eleventhOrderTable .fourBranches eighth_witness rfl

private theorem eighth_blocks_tail :
    ∀ T ∈ [ninthTree, tenthTree, eleventhTree], ¬ Embeds eighthTree T := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact eighth_blocks_ninth
  · exact eighth_blocks_tenth
  · exact eighth_blocks_eleventh

private theorem ninth_blocks_tail :
    ∀ T ∈ [tenthTree, eleventhTree], ¬ Embeds ninthTree T := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  have h : fixedWitnessTest ninthOrderTable .twoNonleafB = true := rfl
  rcases hT with rfl | rfl
  · exact fixedWitness_blocks ninthOrderTable tenthOrderTable .twoNonleafB h rfl
  · exact fixedWitness_blocks ninthOrderTable eleventhOrderTable .twoNonleafB h rfl

private theorem tenth_blocks_eleventh : ¬ Embeds tenthTree eleventhTree :=
  fixedWitness_blocks tenthOrderTable eleventhOrderTable .apartSplits rfl rfl

private theorem fixedSix_pairwise : fixedSix.Pairwise (fun x y => ¬ Embeds x y) := by
  unfold fixedSix
  refine List.pairwise_cons.mpr ⟨sixth_blocks_tail, ?_⟩
  refine List.pairwise_cons.mpr ⟨seventh_blocks_tail, ?_⟩
  refine List.pairwise_cons.mpr ⟨eighth_blocks_tail, ?_⟩
  refine List.pairwise_cons.mpr ⟨ninth_blocks_tail, ?_⟩
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩⟩
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  subst T
  exact tenth_blocks_eleventh

theorem fixedSix_segment : Segment 5 fixedSix := by
  refine ⟨fixedSix_pairwise, ?_⟩
  intro i
  change Fin 6 at i
  fin_cases i
  · change Nat.card sixthTree.tree ≤ 6
    exact card_sixthTree.le
  · change Nat.card seventhTree.tree ≤ 7
    exact card_seventhTree.le
  · change Nat.card eighthTree.tree ≤ 8
    exact card_eighthTree.le
  · change Nat.card ninthTree.tree ≤ 9
    exact card_ninthTree.le
  · change Nat.card tenthTree.tree ≤ 10
    exact card_tenthTree.le
  · change Nat.card eleventhTree.tree ≤ 11
    exact card_eleventhTree.le

end

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

inductive UNode (T : LTree) where
  | root
  | body (x : T.tree)

private def uRel {T : LTree} : UNode T → UNode T → Prop
  | .root, _ => True
  | .body x, .body y => x ≤ y
  | .body _, .root => False

private def uMeet {T : LTree} : UNode T → UNode T → UNode T
  | .body x, .body y => .body (x ⊓ y)
  | _, _ => .root

private theorem uRootRel {T : LTree} (x : UNode T) : uRel UNode.root x := by
  cases x <;> exact True.intro

instance {T : LTree} : SemilatticeInf (UNode T) where
  le := uRel
  le_refl x := by
    cases x <;> first | exact True.intro | exact le_rfl
  le_trans x y z hxy hyz := by
    change uRel x y at hxy
    change uRel y z at hyz
    cases x <;> cases y <;> cases z <;>
      first
      | exact True.intro
      | exact False.elim hxy
      | exact False.elim hyz
      | exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    change uRel x y at hxy
    change uRel y x at hyx
    cases x <;> cases y <;>
      first
      | rfl
      | exact False.elim hxy
      | exact False.elim hyx
      | exact congrArg (fun v : T.tree => (UNode.body v : UNode T)) (le_antisymm hxy hyx)
  inf := uMeet
  inf_le_left x y := by
    cases x <;> cases y <;> first | exact True.intro | exact inf_le_left
  inf_le_right x y := by
    cases x <;> cases y <;> first | exact True.intro | exact inf_le_right
  le_inf z x y hzx hzy := by
    change uRel z x at hzx
    change uRel z y at hzy
    cases z <;> cases x <;> cases y <;>
      first
      | exact True.intro
      | exact False.elim hzx
      | exact False.elim hzy
      | exact le_inf hzx hzy

instance {T : LTree} : OrderBot (UNode T) where
  bot := .root
  bot_le x := uRootRel x

private noncomputable def uPred {T : LTree} : UNode T → UNode T
  | .root => .root
  | .body x => by
    classical
    exact if x = ⊥ then .root else .body ((inferInstance : PredOrder T.tree).pred x)

noncomputable instance {T : LTree} : PredOrder (UNode T) where
  pred := uPred
  pred_le x := by
    change uRel (uPred x) x
    cases x with
    | root => exact True.intro
    | body x =>
      classical
      by_cases hx : x = ⊥
      · rw [uPred, if_pos hx]
        exact True.intro
      · rw [uPred, if_neg hx]
        exact (inferInstance : PredOrder T.tree).pred_le x
  min_of_le_pred := by
    intro x h
    change uRel x (uPred x) at h
    cases x with
    | root =>
      intro y _
      exact uRootRel y
    | body x =>
      classical
      by_cases hx : x = ⊥
      · rw [uPred, if_pos hx] at h
        exact False.elim h
      · rw [uPred, if_neg hx] at h
        change x ≤ (inferInstance : PredOrder T.tree).pred x at h
        have hm : IsMin x :=
          (inferInstance : PredOrder T.tree).min_of_le_pred (a := x) h
        have hb : (⊥ : T.tree) ≤ x := bot_le
        exact (hx (le_antisymm (hm hb) hb)).elim
  le_pred_of_lt := by
    intro x y h
    obtain ⟨hxy, hyx⟩ := lt_iff_le_not_ge.mp h
    change uRel x y at hxy
    change ¬ uRel y x at hyx
    change uRel x (uPred y)
    cases y with
    | root => exact False.elim (hyx (uRootRel x))
    | body y =>
      cases x with
      | root => exact uRootRel _
      | body x =>
        classical
        by_cases hy : y = ⊥
        · have hb : y ≤ x := by
            rw [hy]
            exact bot_le
          exact False.elim (hyx hb)
        · rw [uPred, if_neg hy]
          have hlt : x < y := lt_iff_le_not_ge.mpr ⟨hxy, hyx⟩
          exact (inferInstance : PredOrder T.tree).le_pred_of_lt hlt

private def uNodeEquiv (T : LTree) : UNode T ≃ Option T.tree where
  toFun
    | .root => none
    | .body x => some x
  invFun
    | none => .root
    | some x => .body x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

noncomputable instance {T : LTree} : Fintype (UNode T) := by
  letI : Finite T.tree := T.finite
  letI : Fintype T.tree := Fintype.ofFinite T.tree
  exact Fintype.ofEquiv (Option T.tree) (uNodeEquiv T).symm

instance {T : LTree} : WellFoundedLT (UNode T) where
  wf := by
    classical
    let below (x : UNode T) : Finset (UNode T) :=
      Finset.univ.filter (fun y => y < x)
    apply Subrelation.wf _ (measure (fun x => (below x).card)).wf
    intro x y h
    change (below x).card < (below y).card
    apply Finset.card_lt_card
    have hsub : below x ⊆ below y := by
      intro z hz
      change z ∈ Finset.univ.filter (fun w => w < x) at hz
      change z ∈ Finset.univ.filter (fun w => w < y)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, lt_trans (Finset.mem_filter.mp hz).2 h⟩
    have hmem : x ∈ below y := by
      change x ∈ Finset.univ.filter (fun w => w < y)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
    have hnmem : x ∉ below x := by
      intro hx
      change x ∈ Finset.univ.filter (fun w => w < x) at hx
      exact lt_irrefl x (Finset.mem_filter.mp hx).2
    change below x < below y
    exact lt_of_le_not_ge hsub (fun hrev => hnmem (hrev hmem))

noncomputable def unaryC (T : LTree) : LTree where
  tree := { α := UNode T }
  finite := inferInstanceAs (Finite (UNode T))
  label := fun v =>
    match (show UNode T from v) with
    | .root => 2
    | .body x => T.label x

theorem card_unaryC (T : LTree) : Nat.card (unaryC T).tree = Nat.card T.tree + 1 := by
  let : Finite T.tree := T.finite
  let : Fintype T.tree := Fintype.ofFinite T.tree
  change Nat.card (UNode T) = Nat.card T.tree + 1
  calc
    Nat.card (UNode T) = Fintype.card (UNode T) := by
      rw [Nat.card_eq_fintype_card]
    _ = Fintype.card (Option T.tree) := Fintype.card_congr (uNodeEquiv T)
    _ = Nat.card T.tree + 1 := by
      rw [Fintype.card_option, Nat.card_eq_fintype_card]

theorem label_unaryC_root (T : LTree) : (unaryC T).label ⊥ = 2 := rfl

private theorem uRootLtBody {T : LTree} (x : T.tree) :
    (UNode.root : (unaryC T).tree) < UNode.body x := by
  refine lt_iff_le_not_ge.mpr ⟨uRootRel _, ?_⟩
  intro h
  exact h

private theorem uBodyOfLt {T : LTree} {u v : UNode T} (h : u < v) :
    ∃ x : T.tree, v = UNode.body x := by
  cases v with
  | root => exact (not_lt_of_ge (uRootRel u) h).elim
  | body x => exact ⟨x, rfl⟩

private theorem uBodyOfLe {T : LTree} {x : T.tree} {v : UNode T}
    (h : (UNode.body x : UNode T) ≤ v) :
    ∃ y : T.tree, v = UNode.body y := by
  change uRel (UNode.body x) v at h
  cases v with
  | root => exact False.elim h
  | body y => exact ⟨y, rfl⟩

private def uRestrictSource {S T : LTree}
    (f : (unaryC S).tree ↪ T.tree) : S.tree ↪ T.tree :=
  ⟨fun x => f (UNode.body x), by
    intro x y h
    exact UNode.body.inj (f.injective h)⟩

private theorem uRestrictTarget {S T : LTree} (f : S.tree ↪ (unaryC T).tree)
    (hl : ∀ x : S.tree, (unaryC T).label (f x) = S.label x)
    (hf : ∀ x y : S.tree, f (x ⊓ y) = f x ⊓ f y)
    (hbody : ∀ x : S.tree, ∃ y : T.tree, f x = UNode.body y) :
    Embeds S T := by
  let g : S.tree ↪ T.tree :=
    ⟨fun x => (hbody x).choose, by
      intro x y hxy
      apply f.injective
      exact (hbody x).choose_spec.trans
        ((congrArg (fun z : T.tree => (UNode.body z : UNode T)) hxy).trans
          (hbody y).choose_spec.symm)⟩
  have hg (x : S.tree) : f x = UNode.body (g x) := (hbody x).choose_spec
  refine ⟨g, ?_, ?_⟩
  · intro x
    have hx := hl x
    rw [hg x] at hx
    exact hx
  · intro x y
    have hm := hf x y
    rw [hg (x ⊓ y), hg x, hg y] at hm
    change (UNode.body (g (x ⊓ y)) : UNode T) = UNode.body (g x ⊓ g y) at hm
    exact UNode.body.inj hm

theorem embeds_of_unaryC_source {S T : LTree}
    (h : Embeds (unaryC S) T) : Embeds S T := by
  obtain ⟨f, hl, hf⟩ := h
  refine ⟨uRestrictSource (S := S) (T := T) f, ?_, ?_⟩
  · intro x
    exact hl (UNode.body x)
  · intro x y
    exact hf (UNode.body x) (UNode.body y)

theorem embeds_of_unaryC {X Y : LTree}
    (h : Embeds (unaryC X) (unaryC Y)) : Embeds X Y := by
  obtain ⟨f, hl, hf⟩ := h
  refine uRestrictTarget (S := X) (T := Y)
    (uRestrictSource (S := X) (T := unaryC Y) f) ?_ ?_ ?_
  · intro x
    exact hl (UNode.body x)
  · intro x y
    exact hf (UNode.body x) (UNode.body y)
  · intro x
    have hlt := (Worker.map_lt_iff (S := unaryC X) (T := unaryC Y) f hf).2
      (uRootLtBody x)
    exact uBodyOfLt (T := Y) hlt

theorem embeds_of_unaryC_target {S T : LTree}
    (hbranch : ∃ x y : S.tree, ⊥ < x ∧ ⊥ < y ∧ x ⊓ y = ⊥)
    (h : Embeds S (unaryC T)) : Embeds S T := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hbranch
  obtain ⟨f, hl, hf⟩ := h
  have hfx := (Worker.map_lt_iff (S := S) (T := unaryC T) f hf).2 hx
  have hfy := (Worker.map_lt_iff (S := S) (T := unaryC T) f hf).2 hy
  obtain ⟨a, ha⟩ := uBodyOfLt (T := T) hfx
  obtain ⟨b, hb⟩ := uBodyOfLt (T := T) hfy
  have hroot : f (⊥ : S.tree) = UNode.body (a ⊓ b) := by
    have hm := hf x y
    rw [hxy, ha, hb] at hm
    exact hm
  refine uRestrictTarget (S := S) (T := T) f hl hf ?_
  intro v
  have hv : f (⊥ : S.tree) ≤ f v :=
    (Worker.map_le_iff (S := S) (T := unaryC T) f hf).2 bot_le
  rw [hroot] at hv
  exact uBodyOfLe (T := T) (x := a ⊓ b) hv

theorem wrapK_root_branches (R : LTree) :
    ∃ x y : (wrapK R).tree, ⊥ < x ∧ ⊥ < y ∧ x ⊓ y = ⊥ := by
  refine ⟨KNode.tip, KNode.body (⊥ : R.tree), ?_, ?_, ?_⟩
  · refine lt_iff_le_not_ge.mpr ⟨bot_le, ?_⟩
    intro h
    exact h
  · refine lt_iff_le_not_ge.mpr ⟨bot_le, ?_⟩
    intro h
    exact h
  · rfl

private theorem uStripSource (S T : LTree) (i : ℕ) :
    Embeds (Nat.iterate unaryC i S) T → Embeds S T := by
  induction i with
  | zero => exact fun h => h
  | succ i ih =>
    intro h
    rw [Function.iterate_succ_apply'] at h
    exact ih (embeds_of_unaryC_source (S := Nat.iterate unaryC i S) h)

private theorem uStripTarget (S T : LTree)
    (hbranch : ∃ x y : S.tree, ⊥ < x ∧ ⊥ < y ∧ x ⊓ y = ⊥) (j : ℕ) :
    Embeds S (Nat.iterate unaryC j T) → Embeds S T := by
  induction j with
  | zero => exact fun h => h
  | succ j ih =>
    intro h
    rw [Function.iterate_succ_apply'] at h
    exact ih (embeds_of_unaryC_target (T := Nat.iterate unaryC j T) hbranch h)

theorem embeds_of_iterated_unaryC {X Y : LTree} (i j : ℕ)
    (h : Embeds (Nat.iterate unaryC i (wrapK (unaryC X)))
      (Nat.iterate unaryC j (wrapK (unaryC Y)))) : Embeds X Y := by
  have hsource : Embeds (wrapK (unaryC X))
      (Nat.iterate unaryC j (wrapK (unaryC Y))) :=
    uStripSource (wrapK (unaryC X)) (Nat.iterate unaryC j (wrapK (unaryC Y))) i h
  have hwrap : Embeds (wrapK (unaryC X)) (wrapK (unaryC Y)) :=
    uStripTarget (wrapK (unaryC X)) (wrapK (unaryC Y))
      (wrapK_root_branches (unaryC X)) j hsource
  exact embeds_of_unaryC (embeds_of_wrapK (label_unaryC_root X) hwrap)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def MixedTail (T : LTree) : Prop :=
  (∀ x : T.tree, T.label x ≠ 0) ∧
    (∀ b x : T.tree, T.label b = 1 → b < x → T.label x = 1)

theorem mixed_tail_of_bad {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    {T : LTree} (hT : T ∈ tail) : MixedTail T := by
  have hzero (x : T.tree) : T.label x ≠ 0 := by
    intro hx
    exact (List.pairwise_cons.mp hbad.1).1 T (List.mem_cons.mpr (Or.inr hT))
      (Worker.embeds_firstTree_of_label_zero (T := T) (v := x) hx)
  refine ⟨hzero, ?_⟩
  intro b x hb hbx
  have htwo : T.label x ≠ 2 := Worker.tail_no_colored_descendant hbad hT hbx hb
  have hcolor (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  rcases hcolor (T.label x) with hx | hx | hx
  · exact (hzero x hx).elim
  · exact hx
  · exact (htwo hx).elim

def Keep (T : LTree) (x : T.tree) : Prop :=
  ∀ b : T.tree, b < x → T.label b ≠ 1

theorem keep_of_le (T : LTree) {x y : T.tree}
    (hxy : x ≤ y) (hy : Keep T y) : Keep T x :=
  fun b hb => hy b (lt_of_lt_of_le hb hxy)

theorem keep_bot (T : LTree) : Keep T (⊥ : T.tree) := by
  intro b hb
  exact (not_lt_of_ge (bot_le : (⊥ : T.tree) ≤ b) hb).elim

private abbrev skeletonInf (T : LTree) : SemilatticeInf (Subtype (Keep T)) where
  toPartialOrder := inferInstance
  inf x y := ⟨x.val ⊓ y.val, keep_of_le T inf_le_left x.property⟩
  inf_le_left x y := show x.val ⊓ y.val ≤ x.val from inf_le_left
  inf_le_right x y := show x.val ⊓ y.val ≤ y.val from inf_le_right
  le_inf z x y hzx hzy :=
    show z.val ≤ x.val ⊓ y.val from
      le_inf (show z.val ≤ x.val from hzx) (show z.val ≤ y.val from hzy)

private abbrev skeletonBot (T : LTree) : OrderBot (Subtype (Keep T)) where
  bot := ⟨⊥, keep_bot T⟩
  bot_le x := show (⊥ : T.tree) ≤ x.val from bot_le

private abbrev skeletonPred (T : LTree) : PredOrder (Subtype (Keep T)) where
  pred x :=
    ⟨(inferInstance : PredOrder T.tree).pred x.val,
      keep_of_le T ((inferInstance : PredOrder T.tree).pred_le x.val) x.property⟩
  pred_le x := (inferInstance : PredOrder T.tree).pred_le x.val
  min_of_le_pred := by
    intro x hx
    have hm : IsMin x.val :=
      (inferInstance : PredOrder T.tree).min_of_le_pred (a := x.val) hx
    intro y hy
    exact hm (show y.val ≤ x.val from hy)
  le_pred_of_lt := by
    intro x y h
    obtain ⟨hxy, hyx⟩ := lt_iff_le_not_ge.mp h
    have hlt : x.val < y.val := lt_iff_le_not_ge.mpr ⟨hxy, hyx⟩
    exact (inferInstance : PredOrder T.tree).le_pred_of_lt hlt

private theorem skeletonFiniteWellFounded (α : Type) [PartialOrder α] [Finite α] :
    WellFounded ((· < ·) : α → α → Prop) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let below (x : α) : Finset α := Finset.univ.filter (fun y => y < x)
  have mem_below (x y : α) : y ∈ below x ↔ y < x := by
    change y ∈ Finset.univ.filter (fun z => z < x) ↔ y < x
    simp
  apply Subrelation.wf _ (measure (fun x => (below x).card)).wf
  intro x y h
  change (below x).card < (below y).card
  apply Finset.card_lt_card
  have hsub : below x ⊆ below y := by
    intro z hz
    exact (mem_below y z).2 (lt_trans ((mem_below x z).1 hz) h)
  change below x < below y
  refine lt_of_le_not_ge hsub ?_
  intro hrev
  exact lt_irrefl x ((mem_below x x).1 (hrev ((mem_below y x).2 h)))

noncomputable def skeletonTree (T : LTree) : LTree := by
  letI : Finite T.tree := T.finite
  letI : Finite (Subtype (Keep T)) := inferInstance
  letI : SemilatticeInf (Subtype (Keep T)) := skeletonInf T
  letI : OrderBot (Subtype (Keep T)) := skeletonBot T
  letI : PredOrder (Subtype (Keep T)) := skeletonPred T
  letI : WellFoundedLT (Subtype (Keep T)) :=
    ⟨skeletonFiniteWellFounded (Subtype (Keep T))⟩
  let R : RootedTree :=
    { α := Subtype (Keep T)
      semilatticeInf := skeletonInf T
      orderBot := inferInstanceAs (OrderBot (Subtype (Keep T)))
      predOrder := skeletonPred T
      isPredArchimedean := WellFoundedLT.toIsPredArchimedean }
  exact
    { tree := R
      finite := inferInstanceAs (Finite (Subtype (Keep T)))
      label := fun x => T.label (show Subtype (Keep T) from x).val }

theorem skeleton_card_le (T : LTree) :
    Nat.card (skeletonTree T).tree ≤ Nat.card T.tree := by
  let : Finite T.tree := T.finite
  change Nat.card (Subtype (Keep T)) ≤ Nat.card T.tree
  exact Nat.card_le_card_of_injective
    (fun x : Subtype (Keep T) => x.val) Subtype.val_injective

theorem skeleton_b_maximal {T : LTree} {b : (skeletonTree T).tree}
    (hb : (skeletonTree T).label b = 1) : IsMax b := by
  intro x hbx
  let b' : Subtype (Keep T) := b
  let x' : Subtype (Keep T) := x
  have hle : b'.val ≤ x'.val := hbx
  have hcolor : T.label b'.val = 1 := hb
  show x'.val ≤ b'.val
  by_contra hnot
  exact x'.property b'.val (lt_iff_le_not_ge.mpr ⟨hle, hnot⟩) hcolor

private theorem core_exists (T : LTree) (x : T.tree) :
    ∃ r : T.tree, r ≤ x ∧ Keep T r ∧ (r = x ∨ T.label r = 1) := by
  classical
  let : Finite T.tree := T.finite
  refine (skeletonFiniteWellFounded T.tree).induction (C := fun x => ∃ r : T.tree, r ≤ x ∧ Keep T r ∧ (r = x ∨ T.label r = 1)) x ?_
  intro y ih
  by_cases hy : Keep T y
  · exact ⟨y, le_rfl, hy, Or.inl rfl⟩
  · have h : ∃ b : T.tree, b < y ∧ T.label b = 1 := by
      by_contra hnone
      exact hy (fun b hby hb => hnone ⟨b, hby, hb⟩)
    obtain ⟨b, hby, hb⟩ := h
    obtain ⟨r, hrb, hrkeep, hr⟩ := ih b hby
    refine ⟨r, le_trans hrb hby.le, hrkeep, Or.inr ?_⟩
    rcases hr with hr | hr
    · exact (congrArg T.label hr).trans hb
    · exact hr

noncomputable def coreOf (T : LTree) (x : T.tree) : T.tree :=
  (core_exists T x).choose

theorem core_le (T : LTree) (x : T.tree) : coreOf T x ≤ x :=
  (core_exists T x).choose_spec.1

theorem core_keep (T : LTree) (x : T.tree) : Keep T (coreOf T x) :=
  (core_exists T x).choose_spec.2.1

theorem core_eq_or_b (T : LTree) (x : T.tree) :
    coreOf T x = x ∨ T.label (coreOf T x) = 1 :=
  (core_exists T x).choose_spec.2.2

private theorem core_candidate_le (T : LTree) {x r s : T.tree}
    (hrx : r ≤ x) (hr : r = x ∨ T.label r = 1)
    (hsx : s ≤ x) (hs : Keep T s) : s ≤ r := by
  rcases hr with rfl | hb
  · exact hsx
  · rcases lt_or_le_of_directed hrx hsx with hlt | hle
    · exact (hs r hlt hb).elim
    · exact hle

theorem core_unique (T : LTree) {x r : T.tree}
    (hrx : r ≤ x) (hrkeep : Keep T r) (hr : r = x ∨ T.label r = 1) :
    coreOf T x = r :=
  le_antisymm
    (core_candidate_le T hrx hr (core_le T x) (core_keep T x))
    (core_candidate_le T (core_le T x) (core_eq_or_b T x) hrx hrkeep)

theorem core_eq_of_keep (T : LTree) {x : T.tree} (hx : Keep T x) :
    coreOf T x = x :=
  core_unique T le_rfl hx (Or.inl rfl)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

theorem le_core_of_keep (T : LTree) {r x : T.tree}
    (hrx : r ≤ x) (hr : Keep T r) : r ≤ coreOf T x :=
  core_candidate_le T (core_le T x) (core_eq_or_b T x) hrx hr

theorem inf_eq_core_inf (T : LTree) {x y : T.tree}
    (hxy : coreOf T x ≠ coreOf T y) :
    x ⊓ y = coreOf T x ⊓ coreOf T y ∧ Keep T (x ⊓ y) := by
  have hm : Keep T (x ⊓ y) := by
    rcases core_eq_or_b T (x ⊓ y) with he | hb
    · rw [← he]
      exact core_keep T (x ⊓ y)
    · have hx : coreOf T x = coreOf T (x ⊓ y) :=
        core_unique T (le_trans (core_le T (x ⊓ y)) inf_le_left)
          (core_keep T (x ⊓ y)) (Or.inr hb)
      have hy : coreOf T y = coreOf T (x ⊓ y) :=
        core_unique T (le_trans (core_le T (x ⊓ y)) inf_le_right)
          (core_keep T (x ⊓ y)) (Or.inr hb)
      exact (hxy (hx.trans hy.symm)).elim
  refine ⟨le_antisymm ?_ (inf_le_inf (core_le T x) (core_le T y)), hm⟩
  exact le_inf (le_core_of_keep T inf_le_left hm) (le_core_of_keep T inf_le_right hm)

def CoreLift (T U : LTree) : Prop :=
  ∃ f : (skeletonTree T).tree ↪ (skeletonTree U).tree,
    (∀ r, (skeletonTree U).label (f r) = (skeletonTree T).label r) ∧
    (∀ r s, f (r ⊓ s) = f r ⊓ f s) ∧
    ∀ (r : Subtype (Keep T)), T.label r.val = 1 →
      ∃ g : T.tree → U.tree,
        g r.val = (show Subtype (Keep U) from f r).val ∧
        (∀ x : T.tree, r.val ≤ x → (show Subtype (Keep U) from f r).val ≤ g x) ∧
        (∀ x y : T.tree, r.val ≤ x → r.val ≤ y → g (x ⊓ y) = g x ⊓ g y) ∧
        (∀ x y : T.tree, r.val ≤ x → r.val ≤ y → g x = g y → x = y)

theorem embeds_of_core_map {T U : LTree}
    (f : (skeletonTree T).tree ↪ (skeletonTree U).tree)
    (hf : ∀ r s, f (r ⊓ s) = f r ⊓ f s)
    (g : T.tree → U.tree)
    (hkeep : ∀ r : Subtype (Keep T), g r.val = (show Subtype (Keep U) from f r).val)
    (hcore : ∀ x : T.tree, coreOf U (g x) =
      (show Subtype (Keep U) from f (⟨coreOf T x, core_keep T x⟩ : Subtype (Keep T))).val)
    (hlabel : ∀ x : T.tree, U.label (g x) = T.label x)
    (hinf : ∀ x y : T.tree, coreOf T x = coreOf T y → g (x ⊓ y) = g x ⊓ g y)
    (hinj : ∀ x y : T.tree, coreOf T x = coreOf T y → g x = g y → x = y) :
    Embeds T U := by
  classical
  have same_core (x y : T.tree) (h : coreOf U (g x) = coreOf U (g y)) :
      coreOf T x = coreOf T y := by
    let r : Subtype (Keep T) := ⟨coreOf T x, core_keep T x⟩
    let s : Subtype (Keep T) := ⟨coreOf T y, core_keep T y⟩
    have he : (show Subtype (Keep U) from f r) = (show Subtype (Keep U) from f s) :=
      Subtype.ext ((hcore x).symm.trans (h.trans (hcore y)))
    have hrs : r = s := f.injective he
    exact congrArg (fun z : Subtype (Keep T) => z.val) hrs
  refine ⟨⟨g, ?_⟩, hlabel, ?_⟩
  · intro x y h
    exact hinj x y (same_core x y (congrArg (coreOf U) h)) h
  · intro x y
    change g (x ⊓ y) = g x ⊓ g y
    by_cases hxy : coreOf T x = coreOf T y
    · exact hinf x y hxy
    · have hne : coreOf U (g x) ≠ coreOf U (g y) :=
        fun h => hxy (same_core x y h)
      obtain ⟨hv, hk⟩ := inf_eq_core_inf T hxy
      let r : (skeletonTree T).tree := (⟨coreOf T x, core_keep T x⟩ : Subtype (Keep T))
      let s : (skeletonTree T).tree := (⟨coreOf T y, core_keep T y⟩ : Subtype (Keep T))
      let m : (skeletonTree T).tree := r ⊓ s
      have hm : (⟨x ⊓ y, hk⟩ : Subtype (Keep T)) = (show Subtype (Keep T) from m) :=
        Subtype.ext hv
      calc
        g (x ⊓ y) =
            (show Subtype (Keep U) from f (⟨x ⊓ y, hk⟩ : Subtype (Keep T))).val :=
          hkeep ⟨x ⊓ y, hk⟩
        _ = (show Subtype (Keep U) from f m).val :=
          congrArg (fun z : Subtype (Keep T) => (show Subtype (Keep U) from f z).val) hm
        _ = (show Subtype (Keep U) from f r).val ⊓ (show Subtype (Keep U) from f s).val :=
          congrArg (fun z : (skeletonTree U).tree => (show Subtype (Keep U) from z).val)
            (hf r s)
        _ = coreOf U (g x) ⊓ coreOf U (g y) := by rw [hcore x, hcore y]
        _ = g x ⊓ g y := (inf_eq_core_inf U hne).1.symm

private theorem label_one_of_le {T : LTree} (hT : MixedTail T) {r x : T.tree}
    (hr : T.label r = 1) (hrx : r ≤ x) : T.label x = 1 := by
  rcases lt_or_eq_of_le hrx with hlt | rfl
  · exact hT.2 r x hr hlt
  · exact hr

theorem embeds_of_core_lift {T U : LTree} (hT : MixedTail T) (hU : MixedTail U)
    (h : CoreLift T U) : Embeds T U := by
  obtain ⟨f, hl, hf, hblocks⟩ := h
  let root (x : T.tree) : Subtype (Keep T) := ⟨coreOf T x, core_keep T x⟩
  let image (r : Subtype (Keep T)) : Subtype (Keep U) := f r
  let g (x : T.tree) : U.tree :=
    if hx : T.label (root x).val = 1 then (hblocks (root x) hx).choose x
    else (image (root x)).val
  have g_on_one (r : Subtype (Keep T)) (hr : T.label r.val = 1)
      {x : T.tree} (hx : root x = r) : g x = (hblocks r hr).choose x := by
    subst r
    simp only [g, dif_pos hr]
  have g_on_other (r : Subtype (Keep T)) (hr : T.label r.val ≠ 1)
      {x : T.tree} (hx : root x = r) : g x = (image r).val := by
    subst r
    simp only [g, dif_neg hr]
  have image_label (r : Subtype (Keep T)) : U.label (image r).val = T.label r.val := hl r
  have hkeep (r : Subtype (Keep T)) : g r.val = (image r).val := by
    have he : root r.val = r := Subtype.ext (core_eq_of_keep T r.property)
    by_cases hr : T.label r.val = 1
    · exact (g_on_one r hr he).trans (hblocks r hr).choose_spec.1
    · exact g_on_other r hr he
  have hmap (x : T.tree) :
      coreOf U (g x) = (image (root x)).val ∧ U.label (g x) = T.label x := by
    let r : Subtype (Keep T) := root x
    have he : root x = r := rfl
    have hx : r.val ≤ x := core_le T x
    change coreOf U (g x) = (image r).val ∧ U.label (g x) = T.label x
    by_cases hr : T.label r.val = 1
    · rw [g_on_one r hr he]
      have hle : (image r).val ≤ (hblocks r hr).choose x :=
        (hblocks r hr).choose_spec.2.1 x hx
      have hr' : U.label (image r).val = 1 := (image_label r).trans hr
      exact ⟨core_unique U hle (image r).property (Or.inr hr'),
        (label_one_of_le hU hr' hle).trans (label_one_of_le hT hr hx).symm⟩
    · rw [g_on_other r hr he]
      have hrx : r.val = x := (core_eq_or_b T x).resolve_right hr
      exact ⟨core_eq_of_keep U (image r).property, (image_label r).trans (congrArg T.label hrx)⟩
  have hfiber (x y : T.tree) (hxy : coreOf T x = coreOf T y) :
      g (x ⊓ y) = g x ⊓ g y ∧ (g x = g y → x = y) := by
    let r : Subtype (Keep T) := root x
    have hex : root x = r := rfl
    have hey : root y = r := Subtype.ext hxy.symm
    have hx : r.val ≤ x := core_le T x
    have hy : r.val ≤ y := by
      change coreOf T x ≤ y
      rw [hxy]
      exact core_le T y
    by_cases hr : T.label r.val = 1
    · have hm : root (x ⊓ y) = r :=
        Subtype.ext (core_unique T (le_inf hx hy) r.property (Or.inr hr))
      rw [g_on_one r hr hm, g_on_one r hr hex, g_on_one r hr hey]
      have hs := (hblocks r hr).choose_spec
      exact ⟨hs.2.2.1 x y hx hy, hs.2.2.2 x y hx hy⟩
    · have hrx : r.val = x := (core_eq_or_b T x).resolve_right hr
      have hry : r.val = y := hxy.trans ((core_eq_or_b T y).resolve_right
        (fun hb => hr ((congrArg T.label hxy).trans hb)))
      have he : x = y := hrx.symm.trans hry
      refine ⟨?_, fun _ => he⟩
      simp only [← he, inf_idem]
  exact embeds_of_core_map f hf g hkeep (fun x => (hmap x).1) (fun x => (hmap x).2)
    (fun x y he => (hfiber x y he).1) (fun x y he => (hfiber x y he).2)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable section

abbrev ShortRouteFirstIndex (S : LTree) (h : S.tree → ℕ) :=
  {x : S.tree // 1 ≤ h x}

abbrev ShortRouteSecondIndex (S : LTree) (h : S.tree → ℕ) :=
  {i : ShortRouteFirstIndex S h // 2 ≤ h i.val}

abbrev shortRouteFirstFintype (S : LTree) (h : S.tree → ℕ) :
    Fintype (ShortRouteFirstIndex S h) := by
  letI : Finite S.tree := S.finite
  exact Fintype.ofFinite (ShortRouteFirstIndex S h)

abbrev shortRouteSecondFintype (S : LTree) (h : S.tree → ℕ) :
    Fintype (ShortRouteSecondIndex S h) := by
  letI : Finite S.tree := S.finite
  exact Fintype.ofFinite (ShortRouteSecondIndex S h)

abbrev shortRouteBase (S : LTree) (h : S.tree → ℕ)
    (i : ShortRouteFirstIndex S h) : S.tree :=
  i.val

abbrev shortRouteFirst (S : LTree) (h : S.tree → ℕ) : LTree :=
  @Leaves.grow S (ShortRouteFirstIndex S h) (shortRouteFirstFintype S h)
    (shortRouteBase S h) (fun _ => 2)

abbrev shortRouteAnchor (S : LTree) (h : S.tree → ℕ)
    (j : ShortRouteSecondIndex S h) : (shortRouteFirst S h).tree :=
  Leaves.Node.leaf (atNode := shortRouteBase S h) j.val

abbrev shortRouteE (S : LTree) (h : S.tree → ℕ) : LTree :=
  @Leaves.grow (shortRouteFirst S h) (ShortRouteSecondIndex S h)
    (shortRouteSecondFintype S h) (shortRouteAnchor S h) (fun _ => 2)

abbrev shortRouteOld (S : LTree) (h : S.tree → ℕ) :
    S.tree ↪ (shortRouteE S h).tree where
  toFun x :=
    Leaves.Node.old (atNode := shortRouteAnchor S h)
      (Leaves.Node.old (atNode := shortRouteBase S h) x)
  inj' := by
    intro x y e
    exact Leaves.Node.old.inj (Leaves.Node.old.inj e)

abbrev shortRouteFirstLeaf (S : LTree) (h : S.tree → ℕ) :
    ShortRouteFirstIndex S h ↪ (shortRouteE S h).tree where
  toFun i :=
    Leaves.Node.old (atNode := shortRouteAnchor S h)
      (Leaves.Node.leaf (atNode := shortRouteBase S h) i)
  inj' := by
    intro i k e
    exact Leaves.Node.leaf.inj (Leaves.Node.old.inj e)

abbrev shortRouteSecondLeaf (S : LTree) (h : S.tree → ℕ) :
    ShortRouteSecondIndex S h ↪ (shortRouteE S h).tree where
  toFun j := Leaves.Node.leaf (atNode := shortRouteAnchor S h) j
  inj' := by
    intro j k e
    exact Leaves.Node.leaf.inj e

theorem short_route_card (S : LTree) (h : S.tree → ℕ) :
    Nat.card (shortRouteE S h).tree ≤ 3 * Nat.card S.tree := by
  let : Finite S.tree := S.finite
  let : Fintype S.tree := Fintype.ofFinite S.tree
  let : Fintype (ShortRouteFirstIndex S h) := shortRouteFirstFintype S h
  let : Fintype (ShortRouteSecondIndex S h) := shortRouteSecondFintype S h
  have first_le : Fintype.card (ShortRouteFirstIndex S h) ≤ Nat.card S.tree := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (shortRouteBase S h) Subtype.val_injective
  have second_le :
      Fintype.card (ShortRouteSecondIndex S h) ≤ Fintype.card (ShortRouteFirstIndex S h) :=
    Fintype.card_le_of_injective
      (fun j : ShortRouteSecondIndex S h => j.val) Subtype.val_injective
  have first_card :
      Nat.card (shortRouteFirst S h).tree =
        Nat.card S.tree + Fintype.card (ShortRouteFirstIndex S h) :=
    @Leaves.card_grow S (ShortRouteFirstIndex S h) (shortRouteFirstFintype S h)
      (shortRouteBase S h) (fun _ => 2)
  have second_card :
      Nat.card (shortRouteE S h).tree =
        Nat.card (shortRouteFirst S h).tree + Fintype.card (ShortRouteSecondIndex S h) :=
    @Leaves.card_grow (shortRouteFirst S h) (ShortRouteSecondIndex S h)
      (shortRouteSecondFintype S h) (shortRouteAnchor S h) (fun _ => 2)
  rw [second_card, first_card]
  omega

theorem short_route_old_label (S : LTree) (h : S.tree → ℕ) (x : S.tree) :
    (shortRouteE S h).label (shortRouteOld S h x) = S.label x :=
  rfl

theorem short_route_first_label (S : LTree) (h : S.tree → ℕ)
    (i : ShortRouteFirstIndex S h) :
    (shortRouteE S h).label (shortRouteFirstLeaf S h i) = 2 :=
  rfl

theorem short_route_second_label (S : LTree) (h : S.tree → ℕ)
    (j : ShortRouteSecondIndex S h) :
    (shortRouteE S h).label (shortRouteSecondLeaf S h j) = 2 :=
  rfl

theorem short_route_old_inf (S : LTree) (h : S.tree → ℕ) (x y : S.tree) :
    shortRouteOld S h (x ⊓ y) = shortRouteOld S h x ⊓ shortRouteOld S h y :=
  rfl

theorem short_route_embeds (S : LTree) (h : S.tree → ℕ) :
    Embeds S (shortRouteE S h) :=
  ⟨shortRouteOld S h, short_route_old_label S h, short_route_old_inf S h⟩

theorem short_route_cases (S : LTree) (h : S.tree → ℕ) (v : (shortRouteE S h).tree) :
    (∃ x : S.tree, v = shortRouteOld S h x) ∨
      (∃ i : ShortRouteFirstIndex S h, v = shortRouteFirstLeaf S h i) ∨
        (∃ j : ShortRouteSecondIndex S h, v = shortRouteSecondLeaf S h j) := by
  change Leaves.Node (shortRouteFirst S h) (shortRouteAnchor S h) at v
  cases v with
  | old w =>
    change Leaves.Node S (shortRouteBase S h) at w
    cases w with
    | old x => exact Or.inl ⟨x, rfl⟩
    | leaf i => exact Or.inr (Or.inl ⟨i, rfl⟩)
  | leaf j => exact Or.inr (Or.inr ⟨j, rfl⟩)

theorem short_route_elim (S : LTree) (h : S.tree → ℕ)
    {P : (shortRouteE S h).tree → Prop} (v : (shortRouteE S h).tree)
    (old : ∀ x, P (shortRouteOld S h x))
    (first : ∀ i, P (shortRouteFirstLeaf S h i))
    (second : ∀ j, P (shortRouteSecondLeaf S h j)) : P v := by
  rcases short_route_cases S h v with ⟨x, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact old x
  · exact first i
  · exact second j

theorem short_route_old_le_old (S : LTree) (h : S.tree → ℕ) (x y : S.tree) :
    shortRouteOld S h x ≤ shortRouteOld S h y ↔ x ≤ y :=
  Iff.rfl

theorem short_route_old_le_first (S : LTree) (h : S.tree → ℕ)
    (x : S.tree) (i : ShortRouteFirstIndex S h) :
    shortRouteOld S h x ≤ shortRouteFirstLeaf S h i ↔ x ≤ i.val :=
  Iff.rfl

theorem short_route_old_le_second (S : LTree) (h : S.tree → ℕ)
    (x : S.tree) (j : ShortRouteSecondIndex S h) :
    shortRouteOld S h x ≤ shortRouteSecondLeaf S h j ↔ x ≤ j.val.val :=
  Iff.rfl

theorem short_route_first_le_first (S : LTree) (h : S.tree → ℕ)
    (i k : ShortRouteFirstIndex S h) :
    shortRouteFirstLeaf S h i ≤ shortRouteFirstLeaf S h k ↔ i = k :=
  Iff.rfl

theorem short_route_first_le_second (S : LTree) (h : S.tree → ℕ)
    (i : ShortRouteFirstIndex S h) (j : ShortRouteSecondIndex S h) :
    shortRouteFirstLeaf S h i ≤ shortRouteSecondLeaf S h j ↔ i = j.val :=
  Iff.rfl

theorem short_route_second_le_second (S : LTree) (h : S.tree → ℕ)
    (j k : ShortRouteSecondIndex S h) :
    shortRouteSecondLeaf S h j ≤ shortRouteSecondLeaf S h k ↔ j = k :=
  Iff.rfl

theorem not_short_route_first_le_old (S : LTree) (h : S.tree → ℕ)
    (i : ShortRouteFirstIndex S h) (x : S.tree) :
    ¬ shortRouteFirstLeaf S h i ≤ shortRouteOld S h x :=
  fun e => e

theorem not_short_route_second_le_old (S : LTree) (h : S.tree → ℕ)
    (j : ShortRouteSecondIndex S h) (x : S.tree) :
    ¬ shortRouteSecondLeaf S h j ≤ shortRouteOld S h x :=
  fun e => e

theorem not_short_route_second_le_first (S : LTree) (h : S.tree → ℕ)
    (j : ShortRouteSecondIndex S h) (i : ShortRouteFirstIndex S h) :
    ¬ shortRouteSecondLeaf S h j ≤ shortRouteFirstLeaf S h i :=
  fun e => e

theorem short_route_old_lt_first (S : LTree) (h : S.tree → ℕ)
    (x : S.tree) (i : ShortRouteFirstIndex S h) :
    shortRouteOld S h x < shortRouteFirstLeaf S h i ↔ x ≤ i.val := by
  constructor
  · intro e
    exact (short_route_old_le_first S h x i).mp (lt_iff_le_not_ge.mp e).1
  · intro e
    exact lt_iff_le_not_ge.mpr
      ⟨(short_route_old_le_first S h x i).mpr e, not_short_route_first_le_old S h i x⟩

theorem short_route_old_lt_second (S : LTree) (h : S.tree → ℕ)
    (x : S.tree) (j : ShortRouteSecondIndex S h) :
    shortRouteOld S h x < shortRouteSecondLeaf S h j ↔ x ≤ j.val.val := by
  constructor
  · intro e
    exact (short_route_old_le_second S h x j).mp (lt_iff_le_not_ge.mp e).1
  · intro e
    exact lt_iff_le_not_ge.mpr
      ⟨(short_route_old_le_second S h x j).mpr e, not_short_route_second_le_old S h j x⟩

theorem short_route_first_lt_second (S : LTree) (h : S.tree → ℕ)
    (i : ShortRouteFirstIndex S h) (j : ShortRouteSecondIndex S h) :
    shortRouteFirstLeaf S h i < shortRouteSecondLeaf S h j ↔ i = j.val := by
  constructor
  · intro e
    exact (short_route_first_le_second S h i j).mp (lt_iff_le_not_ge.mp e).1
  · intro e
    exact lt_iff_le_not_ge.mpr
      ⟨(short_route_first_le_second S h i j).mpr e, not_short_route_second_le_first S h j i⟩

theorem short_route_old_marker (S : LTree) (h : S.tree → ℕ) (x : S.tree)
    (nonzero : S.label x ≠ 0) (height : S.label x = 2 → h x = 2) :
    Worker.SkeletonMarker (shortRouteE S h) (shortRouteOld S h x) := by
  have labels (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases labels (S.label x) with zero | one | two
  · exact (nonzero zero).elim
  · exact Or.inr ((short_route_old_label S h x).trans one)
  · have hx := height two
    let i : ShortRouteFirstIndex S h := ⟨x, by omega⟩
    let j : ShortRouteSecondIndex S h := ⟨i, by
      change 2 ≤ h x
      omega⟩
    exact Or.inl (Or.inr
      ⟨(short_route_old_label S h x).trans two,
        shortRouteFirstLeaf S h i, shortRouteSecondLeaf S h j,
        (short_route_old_lt_first S h x i).mpr (show x ≤ x from le_rfl),
        (short_route_first_lt_second S h i j).mpr rfl,
        short_route_first_label S h i, short_route_second_label S h j⟩)

end

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

theorem short_route_above_first (S : LTree) (h : S.tree → ℕ)
    (i : ShortRouteFirstIndex S h) {v : (shortRouteE S h).tree}
    (hv : shortRouteFirstLeaf S h i < v) :
    ∃ j : ShortRouteSecondIndex S h, i = j.val ∧ v = shortRouteSecondLeaf S h j := by
  rcases short_route_cases S h v with ⟨x, rfl⟩ | ⟨q, rfl⟩ | ⟨j, rfl⟩
  · exact (not_short_route_first_le_old S h i x (le_of_lt hv)).elim
  · have hiq := (short_route_first_le_first S h i q).mp (le_of_lt hv)
    exact (ne_of_lt hv (congrArg (fun p => shortRouteFirstLeaf S h p) hiq)).elim
  · exact ⟨j, (short_route_first_lt_second S h i j).mp hv, rfl⟩

theorem short_route_second_not_lt (S : LTree) (h : S.tree → ℕ)
    (j : ShortRouteSecondIndex S h) {v : (shortRouteE S h).tree} :
    ¬ shortRouteSecondLeaf S h j < v := by
  intro hv
  rcases short_route_cases S h v with ⟨x, rfl⟩ | ⟨i, rfl⟩ | ⟨q, rfl⟩
  · exact not_short_route_second_le_old S h j x (le_of_lt hv)
  · exact not_short_route_second_le_first S h j i (le_of_lt hv)
  · have hjq := (short_route_second_le_second S h j q).mp (le_of_lt hv)
    exact ne_of_lt hv (congrArg (fun p => shortRouteSecondLeaf S h p) hjq)

theorem short_route_first_not_marker (S : LTree) (h : S.tree → ℕ)
    (i : ShortRouteFirstIndex S h) :
    ¬ Worker.SkeletonMarker (shortRouteE S h) (shortRouteFirstLeaf S h i) := by
  have hne : (2 : Fin 3) ≠ 1 := by decide
  rintro (hc | hb)
  · rcases hc with ⟨_, v, hv, hl⟩ | ⟨_, v, w, hv, hw, _, _⟩
    · obtain ⟨j, _, rfl⟩ := short_route_above_first S h i hv
      exact hne ((short_route_second_label S h j).symm.trans hl)
    · obtain ⟨j, _, rfl⟩ := short_route_above_first S h i hv
      exact short_route_second_not_lt S h j hw
  · exact hne ((short_route_first_label S h i).symm.trans hb)

theorem short_route_second_not_marker (S : LTree) (h : S.tree → ℕ)
    (j : ShortRouteSecondIndex S h) :
    ¬ Worker.SkeletonMarker (shortRouteE S h) (shortRouteSecondLeaf S h j) := by
  rintro (hc | hb)
  · rcases hc with ⟨_, _, hv, _⟩ | ⟨_, _, _, hv, _, _, _⟩
    · exact short_route_second_not_lt S h j hv
    · exact short_route_second_not_lt S h j hv
  · have hne : (2 : Fin 3) ≠ 1 := by decide
    exact hne ((short_route_second_label S h j).symm.trans hb)

noncomputable def shortRouteMarkedCopy (S : LTree) (h : S.tree → ℕ)
    (nonzero : ∀ x, S.label x ≠ 0) (cHeight : ∀ x, S.label x = 2 → h x = 2) :
    Worker.MarkedCopy S (shortRouteE S h) (Worker.SkeletonMarker (shortRouteE S h)) where
  map := shortRouteOld S h
  map_label := short_route_old_label S h
  map_inf := short_route_old_inf S h
  marked_iff := by
    intro v
    constructor
    · intro hm
      rcases short_route_cases S h v with ⟨x, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨x, rfl⟩
      · exact (short_route_first_not_marker S h i hm).elim
      · exact (short_route_second_not_marker S h j hm).elim
    · rintro ⟨x, rfl⟩
      exact short_route_old_marker S h x (nonzero x) (cHeight x)

theorem short_route_above_max (S : LTree) (h : S.tree → ℕ)
    (x : S.tree) (hmax : IsMax x) {v : (shortRouteE S h).tree}
    (hv : shortRouteOld S h x < v) :
    (∃ i : ShortRouteFirstIndex S h, i.val = x ∧ v = shortRouteFirstLeaf S h i) ∨
      (∃ j : ShortRouteSecondIndex S h, j.val.val = x ∧ v = shortRouteSecondLeaf S h j) := by
  rcases short_route_cases S h v with ⟨y, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have hxy := (short_route_old_le_old S h x y).mp (le_of_lt hv)
    have hyx := (short_route_old_le_old S h y x).mpr (hmax hxy)
    exact (not_le_of_gt hv hyx).elim
  · have hxi := (short_route_old_lt_first S h x i).mp hv
    exact Or.inl ⟨i, le_antisymm (hmax hxi) hxi, rfl⟩
  · have hxj := (short_route_old_lt_second S h x j).mp hv
    exact Or.inr ⟨j, le_antisymm (hmax hxj) hxj, rfl⟩

theorem short_route_height_one (S : LTree) (h : S.tree → ℕ)
    (x : S.tree) (hmax : IsMax x) {v : (shortRouteE S h).tree}
    (hv : shortRouteOld S h x < v) : 1 ≤ h x := by
  rcases short_route_above_max S h x hmax hv with ⟨i, hi, _⟩ | ⟨j, hj, _⟩
  · have hh : 1 ≤ h i.val := i.property
    rw [hi] at hh
    exact hh
  · have hh : 1 ≤ h j.val.val := j.val.property
    rw [hj] at hh
    exact hh

theorem short_route_height_two (S : LTree) (h : S.tree → ℕ)
    (x : S.tree) (hmax : IsMax x) {v w : (shortRouteE S h).tree}
    (hv : shortRouteOld S h x < v) (hw : v < w) : 2 ≤ h x := by
  rcases short_route_above_max S h x hmax hv with ⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩
  · obtain ⟨j, hij, _⟩ := short_route_above_first S h i hw
    have hj : j.val.val = x :=
      (congrArg (fun q : ShortRouteFirstIndex S h => q.val) hij.symm).trans hi
    have hh : 2 ≤ h j.val.val := j.property
    rw [hj] at hh
    exact hh
  · exact (short_route_second_not_lt S h j hw).elim

def WeightedMap (S U : LTree) (h : S.tree → ℕ) (k : U.tree → ℕ) : Prop :=
  ∃ f : S.tree ↪ U.tree,
    (∀ x, U.label (f x) = S.label x) ∧
      (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧
      ∀ x, S.label x = 1 → h x ≤ k (f x)

theorem short_route_weighted_map (S U : LTree) (h : S.tree → ℕ) (k : U.tree → ℕ)
    (sourceNonzero : ∀ x, S.label x ≠ 0)
    (targetNonzero : ∀ y, U.label y ≠ 0)
    (sourceCHeight : ∀ x, S.label x = 2 → h x = 2)
    (targetCHeight : ∀ y, U.label y = 2 → k y = 2)
    (_sourceBMax : ∀ x, S.label x = 1 → IsMax x)
    (targetBMax : ∀ y, U.label y = 1 → IsMax y)
    (sourceBound : ∀ x, h x ≤ 2)
    (_targetBound : ∀ y, k y ≤ 2)
    (he : Embeds (shortRouteE S h) (shortRouteE U k)) :
    WeightedMap S U h k := by
  obtain ⟨f, hl, hi⟩ := he
  let a := shortRouteMarkedCopy S h sourceNonzero sourceCHeight
  let b := shortRouteMarkedCopy U k targetNonzero targetCHeight
  have hit (x : S.tree) : ∃ y : U.tree,
      shortRouteOld U k y = f (shortRouteOld S h x) := by
    change ∃ y : U.tree, b.map y = f (a.map x)
    have hm := (a.marked_iff (a.map x)).mpr ⟨x, rfl⟩
    exact (b.marked_iff (f (a.map x))).mp
      (Worker.skeletonMarker_map (S := shortRouteE S h) (T := shortRouteE U k) f hl hi hm)
  let g : S.tree → U.tree := fun x => Classical.choose (hit x)
  have hg (x : S.tree) : shortRouteOld U k (g x) = f (shortRouteOld S h x) :=
    Classical.choose_spec (hit x)
  have hinj : Function.Injective g := by
    intro x y e
    apply (shortRouteOld S h).injective
    apply f.injective
    rw [← hg x, ← hg y, e]
  have hlabel (x : S.tree) : U.label (g x) = S.label x := by
    rw [← short_route_old_label U k (g x), hg x, hl (shortRouteOld S h x),
      short_route_old_label S h x]
  have hinf (x y : S.tree) : g (x ⊓ y) = g x ⊓ g y := by
    apply (shortRouteOld U k).injective
    rw [hg (x ⊓ y), short_route_old_inf U k (g x) (g y), hg x, hg y,
      short_route_old_inf S h x y, hi]
  have hweight (x : S.tree) (hx : S.label x = 1) : h x ≤ k (g x) := by
    have hmax := targetBMax (g x) ((hlabel x).trans hx)
    have hbound := sourceBound x
    by_cases hone : 1 ≤ h x
    · let i : ShortRouteFirstIndex S h := ⟨x, hone⟩
      have hv : shortRouteOld U k (g x) < f (shortRouteFirstLeaf S h i) := by
        rw [hg x]
        exact (Worker.map_lt_iff (S := shortRouteE S h) (T := shortRouteE U k) f hi).mpr
          ((short_route_old_lt_first S h x i).mpr (show x ≤ i.val from le_rfl))
      by_cases htwo : 2 ≤ h x
      · let j : ShortRouteSecondIndex S h := ⟨i, htwo⟩
        have hw : f (shortRouteFirstLeaf S h i) < f (shortRouteSecondLeaf S h j) :=
          (Worker.map_lt_iff (S := shortRouteE S h) (T := shortRouteE U k) f hi).mpr
            ((short_route_first_lt_second S h i j).mpr rfl)
        have hk := short_route_height_two U k (g x) hmax hv hw
        omega
      · have hk := short_route_height_one U k (g x) hmax hv
        omega
    · omega
  exact ⟨⟨g, hinj⟩, hlabel, hinf, hweight⟩

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def coneWeight (T : LTree) (r : T.tree) : ℕ :=
  Nat.card {x : T.tree // r < x}

def ConeShape (T : LTree) (r : T.tree) (chain : Bool) : Prop :=
  if chain then
    ∀ x y : T.tree, r < x → r < y → x ≤ y ∨ y ≤ x
  else
    ∀ x y : T.tree, r < x → r < y → x ≠ y → x ⊓ y = r

private theorem cone_embedding {T U : LTree} {r : T.tree} {s : U.tree}
    {chain : Bool} (hT : ConeShape T r chain) (hU : ConeShape U s chain)
    (hweight : coneWeight T r ≤ coneWeight U s) :
    ∃ f : {x : T.tree // r < x} ↪ {y : U.tree // s < y},
      chain = true → ∀ x y, x.val ≤ y.val → (f x).val ≤ (f y).val := by
  classical
  let : Finite T.tree := T.finite
  let : Finite U.tree := U.finite
  let : Fintype {x : T.tree // r < x} := Fintype.ofFinite _
  let : Fintype {y : U.tree // s < y} := Fintype.ofFinite _
  have hcard : Fintype.card {x : T.tree // r < x} ≤
      Fintype.card {y : U.tree // s < y} := by
    simpa only [coneWeight, Nat.card_eq_fintype_card] using hweight
  cases chain with
  | false =>
      have hn : Nonempty ({x : T.tree // r < x} ↪ {y : U.tree // s < y}) := by
        exact Function.Embedding.nonempty_of_card_le hcard
      obtain ⟨f⟩ := hn
      refine ⟨f, ?_⟩
      intro h
      cases h
  | true =>
      simp [ConeShape] at hT hU
      let : LinearOrder {x : T.tree // r < x} :=
        { (inferInstance : PartialOrder {x : T.tree // r < x}) with
          le_total := fun x y => hT x.val y.val x.property y.property
          toDecidableLE := fun _ _ => Classical.propDecidable _ }
      let : LinearOrder {y : U.tree // s < y} :=
        { (inferInstance : PartialOrder {y : U.tree // s < y}) with
          le_total := fun x y => hU x.val y.val x.property y.property
          toDecidableLE := fun _ _ => Classical.propDecidable _ }
      let eT : Fin (Fintype.card {x : T.tree // r < x}) ≃o {x : T.tree // r < x} :=
        Fintype.orderIsoFinOfCardEq _ rfl
      let eU : Fin (Fintype.card {y : U.tree // s < y}) ≃o {y : U.tree // s < y} :=
        Fintype.orderIsoFinOfCardEq _ rfl
      let f : {x : T.tree // r < x} ↪ {y : U.tree // s < y} :=
        ⟨fun x => eU (Fin.castLEEmb hcard (eT.symm x)),
          fun _ _ h => eT.symm.injective ((Fin.castLEEmb hcard).injective (eU.injective h))⟩
      refine ⟨f, ?_⟩
      intro _ x y hxy
      have hindex : eT.symm x ≤ eT.symm y := eT.symm.monotone hxy
      have hcast : Fin.castLEEmb hcard (eT.symm x) ≤
          Fin.castLEEmb hcard (eT.symm y) := hindex
      change eU (Fin.castLEEmb hcard (eT.symm x)) ≤
        eU (Fin.castLEEmb hcard (eT.symm y))
      exact eU.monotone hcast

theorem cone_lift {T U : LTree} {r : T.tree} {s : U.tree} {chain : Bool}
    (hT : ConeShape T r chain) (hU : ConeShape U s chain)
    (hweight : coneWeight T r ≤ coneWeight U s) :
    ∃ g : T.tree → U.tree,
      g r = s ∧
        (∀ x : T.tree, r ≤ x → s ≤ g x) ∧
        (∀ x y : T.tree, r ≤ x → r ≤ y → g (x ⊓ y) = g x ⊓ g y) ∧
        (∀ x y : T.tree, r ≤ x → r ≤ y → g x = g y → x = y) := by
  classical
  obtain ⟨f, hf⟩ := cone_embedding hT hU hweight
  let g (x : T.tree) : U.tree :=
    if hx : r < x then (f ⟨x, hx⟩).val else s
  have hroot : g r = s := by
    simp only [g, dif_neg (lt_irrefl r)]
  have hstrict (x : T.tree) (hx : r < x) : g x = (f ⟨x, hx⟩).val := by
    simp only [g, dif_pos hx]
  have habove (x : T.tree) (hx : r < x) : s < g x := by
    rw [hstrict x hx]
    exact (f ⟨x, hx⟩).property
  have hle (x : T.tree) (hx : r ≤ x) : s ≤ g x := by
    rcases lt_or_eq_of_le hx with hxr | he
    · exact (habove x hxr).le
    · subst x
      exact le_of_eq hroot.symm
  have hinj (x y : T.tree) (hx : r ≤ x) (hy : r ≤ y) (he : g x = g y) : x = y := by
    rcases lt_or_eq_of_le hx with hxr | hex
    · rcases lt_or_eq_of_le hy with hyr | hey
      · have himage : (f ⟨x, hxr⟩).val = (f ⟨y, hyr⟩).val :=
          (hstrict x hxr).symm.trans (he.trans (hstrict y hyr))
        have hsame : (⟨x, hxr⟩ : {v : T.tree // r < v}) = ⟨y, hyr⟩ :=
          f.injective (Subtype.ext himage)
        exact congrArg Subtype.val hsame
      · subst y
        exact (ne_of_gt (habove x hxr) (he.trans hroot)).elim
    · subst x
      rcases lt_or_eq_of_le hy with hyr | hey
      · exact (ne_of_gt (habove y hyr) (he.symm.trans hroot)).elim
      · exact hey
  refine ⟨g, hroot, hle, ?_, hinj⟩
  intro x y hx hy
  by_cases hxy : x = y
  · subst y
    simp only [inf_idem]
  rcases lt_or_eq_of_le hx with hxr | hex
  · rcases lt_or_eq_of_le hy with hyr | hey
    · cases chain with
      | false =>
          simp [ConeShape] at hT hU
          have himage : g x ≠ g y := fun he => hxy (hinj x y hx hy he)
          have hmeet : g x ⊓ g y = s :=
            hU (g x) (g y) (habove x hxr) (habove y hyr) himage
          exact (congrArg g (hT x y hxr hyr hxy)).trans (hroot.trans hmeet.symm)
      | true =>
          simp [ConeShape] at hT
          rcases hT x y hxr hyr with h | h
          · have himage : g x ≤ g y := by
              rw [hstrict x hxr, hstrict y hyr]
              exact hf rfl ⟨x, hxr⟩ ⟨y, hyr⟩ h
            rw [inf_eq_left.mpr h, inf_eq_left.mpr himage]
          · have himage : g y ≤ g x := by
              rw [hstrict y hyr, hstrict x hxr]
              exact hf rfl ⟨y, hyr⟩ ⟨x, hxr⟩ h
            rw [inf_eq_right.mpr h, inf_eq_right.mpr himage]
    · subst y
      rw [inf_eq_right.mpr hx, hroot, inf_eq_right.mpr (hle x hx)]
  · subst x
    rw [inf_eq_left.mpr hy, hroot, inf_eq_left.mpr (hle y hy)]

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def RouteSafe (T : LTree) : Prop :=
  (∀ v : T.tree, T.label v ≠ 0) ∧
    Worker.SmallBelow T ∧
      ∀ b v : T.tree, T.label b = 1 → b < v → ¬ Worker.StartsCChain T v

private theorem short_route_one_old (S : LTree) (h : S.tree → ℕ)
    {b : (shortRouteE S h).tree} (hb : (shortRouteE S h).label b = 1) :
    ∃ x : S.tree, b = shortRouteOld S h x := by
  rcases short_route_cases S h b with ⟨x, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨x, rfl⟩
  · exact (short_route_first_not_marker S h i (Or.inr hb)).elim
  · exact (short_route_second_not_marker S h j (Or.inr hb)).elim

theorem route_safe_short (S : LTree) (h : S.tree → ℕ)
    (nonzero : ∀ x : S.tree, S.label x ≠ 0)
    (bMax : ∀ x : S.tree, S.label x = 1 → IsMax x) :
    RouteSafe (shortRouteE S h) := by
  have htwozero : (2 : Fin 3) ≠ 0 := by decide
  have htwoone : (2 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rcases short_route_cases S h v with ⟨x, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · intro hv
      exact nonzero x ((short_route_old_label S h x).symm.trans hv)
    · intro hv
      exact htwozero ((short_route_first_label S h i).symm.trans hv)
    · intro hv
      exact htwozero ((short_route_second_label S h j).symm.trans hv)
  · intro b hb
    obtain ⟨x, rfl⟩ := short_route_one_old S h (b := b) hb
    have hx := bMax x ((short_route_old_label S h x).symm.trans hb)
    constructor
    · intro v hv hl
      rcases short_route_above_max S h x hx hv with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
      · exact htwoone ((short_route_first_label S h i).symm.trans hl)
      · exact htwoone ((short_route_second_label S h j).symm.trans hl)
    · intro v w hv hw _ _
      rcases short_route_above_max S h x hx hv with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · rcases short_route_above_max S h x hx hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · exact Or.inl ((short_route_first_le_first S h i k).mpr
            (Subtype.ext (hi.trans hk.symm)))
        · exact Or.inl ((short_route_first_le_second S h i k).mpr
            (Subtype.ext (hi.trans hk.symm)))
      · rcases short_route_above_max S h x hx hw with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
        · exact Or.inr ((short_route_first_le_second S h k j).mpr
            (Subtype.ext (hk.trans hj.symm)))
        · exact Or.inl ((short_route_second_le_second S h j k).mpr
            (Subtype.ext (Subtype.ext (hj.trans hk.symm))))
  · intro b v hb hv hc
    obtain ⟨x, rfl⟩ := short_route_one_old S h (b := b) hb
    have hx := bMax x ((short_route_old_label S h x).symm.trans hb)
    rcases short_route_above_max S h x hx hv with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact short_route_first_not_marker S h i (Or.inl (Or.inr hc))
    · exact short_route_second_not_marker S h j (Or.inl (Or.inr hc))

private theorem route_safe_from_body {S T : LTree} (hS : RouteSafe S)
    (body : S.tree → T.tree)
    (hlabel : ∀ x : S.tree, T.label (body x) = S.label x)
    (hle : ∀ x y : S.tree, body x ≤ body y ↔ x ≤ y)
    (hzero : ∀ v : T.tree, T.label v ≠ 0)
    (hbody : ∀ b v : T.tree, T.label b = 1 → b < v → ∃ x : S.tree, b = body x)
    (habove : ∀ (x : S.tree) (v : T.tree), body x ≤ v → ∃ y : S.tree, v = body y) :
    RouteSafe T := by
  rcases hS with ⟨_, hs, hc⟩
  have hlt (x y : S.tree) : body x < body y ↔ x < y := by
    simp only [lt_iff_le_not_ge, hle]
  refine ⟨hzero, ?_, ?_⟩
  · intro b hb
    constructor
    · intro v hbv hv
      obtain ⟨x, rfl⟩ := hbody b v hb hbv
      obtain ⟨y, rfl⟩ := habove x v (le_of_lt hbv)
      exact (hs x ((hlabel x).symm.trans hb)).1 y
        ((hlt x y).mp hbv) ((hlabel y).symm.trans hv)
    · intro v w hbv hbw hv hw
      obtain ⟨x, rfl⟩ := hbody b v hb hbv
      obtain ⟨y, rfl⟩ := habove x v (le_of_lt hbv)
      obtain ⟨z, rfl⟩ := habove x w (le_of_lt hbw)
      rcases (hs x ((hlabel x).symm.trans hb)).2 y z
          ((hlt x y).mp hbv) ((hlt x z).mp hbw)
          ((hlabel y).symm.trans hv) ((hlabel z).symm.trans hw) with hyz | hzy
      · exact Or.inl ((hle y z).mpr hyz)
      · exact Or.inr ((hle z y).mpr hzy)
  · intro b v hb hbv hchain
    obtain ⟨x, rfl⟩ := hbody b v hb hbv
    obtain ⟨y, rfl⟩ := habove x v (le_of_lt hbv)
    rcases hchain with ⟨hy, v₁, v₂, hyv₁, hv₁v₂, h₁, h₂⟩
    obtain ⟨z, rfl⟩ := habove y v₁ (le_of_lt hyv₁)
    obtain ⟨w, rfl⟩ := habove z v₂ (le_of_lt hv₁v₂)
    exact hc x y ((hlabel x).symm.trans hb) ((hlt x y).mp hbv)
      ⟨(hlabel y).symm.trans hy, z, w, (hlt y z).mp hyv₁, (hlt z w).mp hv₁v₂,
        (hlabel z).symm.trans h₁, (hlabel w).symm.trans h₂⟩

theorem route_safe_unary {T : LTree} (hT : RouteSafe T) :
    RouteSafe (unaryC T) := by
  have htwozero : (2 : Fin 3) ≠ 0 := by decide
  have htwoone : (2 : Fin 3) ≠ 1 := by decide
  refine route_safe_from_body (S := T) (T := unaryC T) hT
    (fun x => UNode.body x) (fun _ => rfl) (fun _ _ => Iff.rfl) ?_ ?_ ?_
  · intro v
    change UNode T at v
    cases v with
    | root => exact htwozero
    | body x => exact hT.1 x
  · intro b
    change UNode T at b
    intro _ hb _
    cases b with
    | root => exact (htwoone hb).elim
    | body x => exact ⟨x, rfl⟩
  · intro x v hv
    exact uBodyOfLe (T := T) (x := x) (v := v) hv

theorem route_safe_wrap {T : LTree} (hT : RouteSafe T) :
    RouteSafe (wrapK T) := by
  have htwozero : (2 : Fin 3) ≠ 0 := by decide
  have htwoone : (2 : Fin 3) ≠ 1 := by decide
  have honezero : (1 : Fin 3) ≠ 0 := by decide
  refine route_safe_from_body (S := T) (T := wrapK T) hT
    (fun x => KNode.body x) (fun _ => rfl) (fun _ _ => Iff.rfl) ?_ ?_ ?_
  · intro v
    change KNode T at v
    cases v with
    | root => exact htwozero
    | tip => exact honezero
    | body x => exact hT.1 x
  · intro b v
    change KNode T at b v
    intro hb hv
    cases b with
    | root => exact (htwoone hb).elim
    | tip =>
      exfalso
      obtain ⟨hle, hnle⟩ := lt_iff_le_not_ge.mp hv
      cases v with
      | root => exact hle
      | tip => exact hnle le_rfl
      | body _ => exact hle
    | body x => exact ⟨x, rfl⟩
  · intro x v hv
    exact kBodyOfLe (T := T) (x := x) (v := v) hv

theorem route_safe_output (S : LTree) (h : S.tree → ℕ)
    (nonzero : ∀ x : S.tree, S.label x ≠ 0)
    (bMax : ∀ x : S.tree, S.label x = 1 → IsMax x) :
    ∀ i : ℕ, RouteSafe (Nat.iterate unaryC i (wrapK (unaryC (shortRouteE S h)))) := by
  intro i
  induction i with
  | zero =>
    exact route_safe_wrap (route_safe_unary (route_safe_short S h nonzero bMax))
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact route_safe_unary ih

theorem no_cross_fixed_five_of_route_safe {ys : List LTree}
    (h : ∀ y ∈ ys, RouteSafe y) : NoCrossEmbeds Worker.fixedFive ys :=
  Worker.noCrossEmbeds_fixedFive_smallBelow
    (fun y hy => (h y hy).1)
    (fun y hy => (h y hy).2.1)
    (fun y hy => (h y hy).2.2)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def ShortInput (T : LTree) (chain : Bool) : Prop :=
  MixedTail T ∧
    ∀ b : T.tree, Keep T b → T.label b = 1 →
      coneWeight T b ≤ 2 ∧ ConeShape T b chain

noncomputable def shortHeight (T : LTree) (r : (skeletonTree T).tree) : ℕ :=
  if (skeletonTree T).label r = 1 then
    coneWeight T (show Subtype (Keep T) from r).val
  else
    2

noncomputable def shortE (T : LTree) : LTree :=
  shortRouteE (skeletonTree T) (shortHeight T)

noncomputable def shortOut (i : ℕ) (T : LTree) : LTree :=
  Nat.iterate unaryC i (wrapK (unaryC (shortE T)))

theorem card_shortE_le (T : LTree) :
    Nat.card (shortE T).tree ≤ 3 * Nat.card T.tree := by
  calc
    Nat.card (shortE T).tree ≤ 3 * Nat.card (skeletonTree T).tree :=
      short_route_card (skeletonTree T) (shortHeight T)
    _ ≤ 3 * Nat.card T.tree :=
      Nat.mul_le_mul_left 3 (skeleton_card_le T)

private theorem short_skeleton_nonzero {T : LTree} (hT : MixedTail T)
    (r : (skeletonTree T).tree) : (skeletonTree T).label r ≠ 0 :=
  hT.1 (show Subtype (Keep T) from r).val

private theorem short_height_two (T : LTree) (r : (skeletonTree T).tree)
    (hr : (skeletonTree T).label r = 2) : shortHeight T r = 2 := by
  have hne : (2 : Fin 3) ≠ 1 := by decide
  have hrne : (skeletonTree T).label r ≠ 1 := fun h => hne (hr.symm.trans h)
  simp only [shortHeight, if_neg hrne]

private theorem short_height_bound {T : LTree} {chain : Bool}
    (hT : ShortInput T chain) (r : (skeletonTree T).tree) : shortHeight T r ≤ 2 := by
  by_cases hr : (skeletonTree T).label r = 1
  · let b : Subtype (Keep T) := r
    have hb : T.label b.val = 1 := hr
    rw [shortHeight, if_pos hr]
    exact (hT.2 b.val b.property hb).1
  · have he : shortHeight T r = 2 := by simp only [shortHeight, if_neg hr]
    exact le_of_eq he

theorem embeds_of_shortE {T U : LTree} {chain : Bool}
    (hT : ShortInput T chain) (hU : ShortInput U chain)
    (he : Embeds (shortE T) (shortE U)) : Embeds T U := by
  obtain ⟨f, hl, hf, hw⟩ :=
    short_route_weighted_map (skeletonTree T) (skeletonTree U)
      (shortHeight T) (shortHeight U)
      (short_skeleton_nonzero hT.1) (short_skeleton_nonzero hU.1)
      (short_height_two T) (short_height_two U)
      (fun r hr => skeleton_b_maximal (T := T) (b := r) hr)
      (fun s hs => skeleton_b_maximal (T := U) (b := s) hs)
      (short_height_bound hT) (short_height_bound hU) he
  refine embeds_of_core_lift hT.1 hU.1 ⟨f, hl, hf, ?_⟩
  intro r hr
  let r' : (skeletonTree T).tree := r
  let s : Subtype (Keep U) := f r'
  have hr' : (skeletonTree T).label r' = 1 := hr
  have hs' : (skeletonTree U).label (f r') = 1 := (hl r').trans hr'
  have hs : U.label s.val = 1 := hs'
  have hweight : coneWeight T r.val ≤ coneWeight U s.val := by
    simpa only [shortHeight, if_pos hr', if_pos hs'] using (hw r' hr')
  exact cone_lift (T := T) (U := U) (r := r.val) (s := s.val)
    (hT.2 r.val r.property hr).2 (hU.2 s.val s.property hs).2 hweight

theorem embeds_of_shortOut {T U : LTree} {chain : Bool}
    (hT : ShortInput T chain) (hU : ShortInput U chain) (i j : ℕ)
    (he : Embeds (shortOut i T) (shortOut j U)) : Embeds T U :=
  embeds_of_shortE hT hU
    (embeds_of_iterated_unaryC (X := shortE T) (Y := shortE U) i j he)

theorem card_shortOut (i : ℕ) (T : LTree) :
    Nat.card (shortOut i T).tree = Nat.card (shortE T).tree + 3 + i := by
  induction i with
  | zero =>
    change Nat.card (wrapK (unaryC (shortE T))).tree = Nat.card (shortE T).tree + 3 + 0
    calc
      Nat.card (wrapK (unaryC (shortE T))).tree = Nat.card (shortE T).tree + 1 + 2 := by
        rw [card_wrapK, card_unaryC]
      _ = Nat.card (shortE T).tree + 3 + 0 := by omega
  | succ i ih =>
    have hstep : shortOut (Nat.succ i) T = unaryC (shortOut i T) := by
      unfold shortOut
      rw [Function.iterate_succ_apply']
    rw [hstep, card_unaryC]
    omega

theorem card_shortOut_le (i : ℕ) (T : LTree) :
    Nat.card (shortOut i T).tree ≤ 3 * Nat.card T.tree + 3 + i := by
  rw [card_shortOut]
  exact Nat.add_le_add_right (Nat.add_le_add_right (card_shortE_le T) 3) i

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def shortTriple (T : LTree) : List LTree :=
  [shortOut 2 T, shortOut 1 T, shortOut 0 T]

noncomputable def shortStream (xs : List LTree) : List LTree :=
  xs.flatMap shortTriple

private theorem short_card_le_of_embeds {T U : LTree} (h : Embeds T U) :
    Nat.card T.tree ≤ Nat.card U.tree := by
  obtain ⟨f, _, _⟩ := h
  let : Finite T.tree := T.finite
  let : Finite U.tree := U.finite
  exact Nat.card_le_card_of_injective f f.injective

theorem card_shortOut_lt {T : LTree} {i j : ℕ} (hij : i < j) :
    Nat.card (shortOut i T).tree < Nat.card (shortOut j T).tree := by
  simpa only [card_shortOut] using
    (Nat.add_lt_add_left hij (Nat.card (shortE T).tree + 3))

private theorem short_out_not_embeds {T : LTree} {i j : ℕ} (hji : j < i) :
    ¬ Embeds (shortOut i T) (shortOut j T) := by
  intro h
  exact (not_lt_of_ge (short_card_le_of_embeds h)) (card_shortOut_lt (T := T) hji)

theorem mem_shortTriple {T Y : LTree} (h : Y ∈ shortTriple T) :
    ∃ i : ℕ, i ≤ 2 ∧ Y = shortOut i T := by
  change Y ∈ [shortOut 2 T, shortOut 1 T, shortOut 0 T] at h
  rcases List.mem_cons.mp h with h | h
  · exact ⟨2, le_rfl, h⟩
  rcases List.mem_cons.mp h with h | h
  · exact ⟨1, by omega, h⟩
  rcases List.mem_cons.mp h with h | h
  · exact ⟨0, Nat.zero_le _, h⟩
  · cases h

theorem mem_shortStream {xs : List LTree} {Y : LTree} (h : Y ∈ shortStream xs) :
    ∃ T ∈ xs, ∃ i : ℕ, i ≤ 2 ∧ Y = shortOut i T := by
  change Y ∈ xs.flatMap shortTriple at h
  obtain ⟨T, hT, hY⟩ := List.mem_flatMap.mp h
  exact ⟨T, hT, mem_shortTriple hY⟩

theorem length_shortStream (xs : List LTree) :
    (shortStream xs).length = 3 * xs.length := by
  induction xs with
  | nil => simp [shortStream]
  | cons T xs ih =>
    rw [shortStream, List.flatMap_cons, List.length_append, List.length_cons]
    change 3 + (shortStream xs).length = 3 * (xs.length + 1)
    omega

private theorem short_segment_nil (n : ℕ) : Segment n [] := by
  refine ⟨List.Pairwise.nil, ?_⟩
  intro i
  exact Fin.elim0 i

theorem segment_shortTriple {n : ℕ} {T : LTree}
    (hT : Nat.card T.tree ≤ n + 1) : Segment (3 * n + 8) (shortTriple T) := by
  let m : ℕ := 3 * n + 8
  have hsize (i : ℕ) (hi : i ≤ 2) : Nat.card (shortOut i T).tree ≤ m + 1 := by
    refine Nat.le_trans (card_shortOut_le i T) ?_
    change 3 * Nat.card T.tree + 3 + i ≤ 3 * n + 8 + 1
    omega
  change Segment m [shortOut 2 T, shortOut 1 T, shortOut 0 T]
  refine segment_cons_iff.mpr ⟨?_, hsize 2 le_rfl, ?_⟩
  · intro Y hY
    rcases List.mem_cons.mp hY with hY | hY
    · subst Y
      exact short_out_not_embeds (T := T) (i := 2) (j := 1) (by omega)
    rcases List.mem_cons.mp hY with hY | hY
    · subst Y
      exact short_out_not_embeds (T := T) (i := 2) (j := 0) (by omega)
    · cases hY
  refine segment_cons_iff.mpr ⟨?_, Nat.le_trans (hsize 1 (by omega)) (by omega), ?_⟩
  · intro Y hY
    rcases List.mem_cons.mp hY with hY | hY
    · subst Y
      exact short_out_not_embeds (T := T) (i := 1) (j := 0) (by omega)
    · cases hY
  refine segment_cons_iff.mpr ⟨?_, Nat.le_trans (hsize 0 (Nat.zero_le _)) (by omega), ?_⟩
  · intro Y hY
    cases hY
  · exact short_segment_nil _

theorem segment_shortStream {chain : Bool} {n : ℕ} {xs : List LTree}
    (hxs : Segment n xs) (hinput : ∀ T ∈ xs, ShortInput T chain) :
    Segment (3 * n + 8) (shortStream xs) := by
  induction xs generalizing n with
  | nil =>
    change Segment (3 * n + 8) []
    exact short_segment_nil _
  | cons T xs ih =>
    obtain ⟨hhead, hsize, htail⟩ := segment_cons_iff.mp hxs
    let m : ℕ := 3 * n + 8
    have hT : ShortInput T chain := hinput T (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ U ∈ xs, ShortInput U chain := by
      intro U hU
      exact hinput U (List.mem_cons.mpr (Or.inr hU))
    have hfirst : Segment m (shortTriple T) := segment_shortTriple hsize
    have hnext : Segment (m + (shortTriple T).length) (shortStream xs) := by
      have hoff : m + (shortTriple T).length = 3 * (n + 1) + 8 := by
        change 3 * n + 8 + 3 = 3 * (n + 1) + 8
        omega
      rw [hoff]
      exact @ih (n + 1) htail hrest
    have hcross : NoCrossEmbeds (shortTriple T) (shortStream xs) := by
      intro X hX Y hY hXY
      obtain ⟨i, _, rfl⟩ := mem_shortTriple hX
      obtain ⟨U, hU, j, _, rfl⟩ := mem_shortStream hY
      exact hhead U hU (embeds_of_shortOut hT (hrest U hU) i j hXY)
    rw [shortStream, List.flatMap_cons]
    exact segment_append hfirst hnext hcross

theorem segment_shortStream_four {chain : Bool} {xs : List LTree}
    (hxs : Segment 4 xs) (hinput : ∀ T ∈ xs, ShortInput T chain) :
    Segment 20 (shortStream xs) :=
  segment_shortStream (n := 4) hxs hinput

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def ShortDomain (tail : List LTree) : Prop :=
  ∃ chain : Bool, ∀ T ∈ tail.drop 2, ShortInput T chain

def ShortConclusion (tail : List LTree) : Prop :=
  ∃ encoded : List LTree,
    Segment 20 encoded ∧
    NoCrossEmbeds (Worker.fixedFive ++ middleOfSix fixedSix) encoded ∧
    tail.length - 17 ≤ encoded.length

theorem short_conclusion {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hdomain : ShortDomain tail) : ShortConclusion tail := by
  have hfirst : Segment 0 (firstTree :: secondTree 2 :: tail) :=
    (segment_zero_iff_bad _).mpr hbad
  have hsecond : Segment 1 (secondTree 2 :: tail) :=
    (segment_cons_iff.mp hfirst).2.2
  have htail : Segment 2 tail :=
    (segment_cons_iff.mp hsecond).2.2
  have hdrop : Segment 4 (tail.drop 2) := by
    cases tail with
    | nil => exact short_segment_nil 4
    | cons T ts =>
      cases ts with
      | nil => exact short_segment_nil 4
      | cons U us =>
        have hrest : Segment 3 (U :: us) :=
          (segment_cons_iff.mp htail).2.2
        exact (segment_cons_iff.mp hrest).2.2
  unfold ShortDomain at hdomain
  obtain ⟨chain, hinput⟩ := hdomain
  have hsafe : ∀ Y ∈ shortStream (tail.drop 2), RouteSafe Y := by
    intro Y hY
    obtain ⟨T, hT, i, _, rfl⟩ := mem_shortStream hY
    exact route_safe_output (skeletonTree T) (shortHeight T)
      (short_skeleton_nonzero (hinput T hT).1)
      (fun r hr => skeleton_b_maximal (T := T) (b := r) hr) i
  have hsmall : ∀ Y ∈ shortStream (tail.drop 2), Worker.SmallBelow Y :=
    fun Y hY => (hsafe Y hY).2.1
  unfold ShortConclusion
  refine ⟨shortStream (tail.drop 2), segment_shortStream_four hdrop hinput, ?_, ?_⟩
  · unfold middleOfSix
    exact noCrossEmbeds_append_left
      (no_cross_fixed_five_of_route_safe hsafe)
      (noCrossEmbeds_append_left
        (Worker.noCrossEmbeds_B4_smallBelow fixedSix_has_B4 hsmall)
        (Worker.noCrossEmbeds_B4_smallBelow B4_in_bridgeNine hsmall))
  · rw [length_shortStream, List.length_drop]
    omega

def LongConclusion (tail : List LTree) : Prop :=
  ∃ encoded : List LTree,
    Segment (20 + padding.length) encoded ∧
    (∀ y ∈ encoded, Worker.SmallBelow y) ∧
    (∀ y ∈ encoded, ∀ v : y.tree, y.label v ≠ 0) ∧
    (∀ y ∈ encoded, ∀ b v : y.tree, y.label b = 1 → b < v →
      ¬ Worker.StartsCChain y v) ∧
    tail.length - (17 + padding.length) ≤ encoded.length

theorem no_joint_after_short
    (pending : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      ¬ ShortDomain tail → ShortConclusion tail ∨ LongConclusion tail) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  refine no_joint_maximum_of_six_and_routes fixedSix fixedSix_length
    fixedSix_segment fixedFive_noCross_fixedSix fixedSix_noCrossEmbeds_Z fixedSix_has_B4 ?_
  intro tail hbad hlarge hwitness
  change ShortConclusion tail ∨ LongConclusion tail
  classical
  by_cases hshort : ShortDomain tail
  · exact Or.inl (short_conclusion hbad hshort)
  · exact pending tail hbad hlarge hwitness hshort

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

private theorem label_of_b_ancestor {U : LTree} (hU : MixedTail U)
    {r x : U.tree} (hr : U.label r = 1) (hrx : r ≤ x) : U.label x = 1 := by
  rcases lt_or_eq_of_le hrx with hlt | heq
  · exact hU.2 r x hr hlt
  · exact (congrArg U.label heq.symm).trans hr

theorem embeds_pure_cone {T U : LTree} {chain : Bool} {r : U.tree}
    (hT : ∀ x : T.tree, T.label x = 1)
    (hshapeT : ConeShape T (⊥ : T.tree) chain)
    (hU : MixedTail U) (hr : U.label r = 1)
    (hshapeU : ConeShape U r chain)
    (hweight : coneWeight T (⊥ : T.tree) ≤ coneWeight U r) : Embeds T U := by
  obtain ⟨g, _, habove, hmeet, hinj⟩ :=
    cone_lift (T := T) (U := U) hshapeT hshapeU hweight
  refine ⟨⟨g, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    exact hinj x y bot_le bot_le hxy
  · intro x
    change U.label (g x) = T.label x
    rw [hT x]
    exact label_of_b_ancestor hU hr (habove x bot_le)
  · intro x y
    exact hmeet x y bot_le bot_le

theorem cone_weight_le_two_of_forbidden {Q U : LTree} {chain : Bool} {r : U.tree}
    (hQ : ∀ x : Q.tree, Q.label x = 1)
    (hshapeQ : ConeShape Q (⊥ : Q.tree) chain)
    (hcardQ : coneWeight Q (⊥ : Q.tree) = 3)
    (hU : MixedTail U) (hr : U.label r = 1)
    (hshapeU : ConeShape U r chain) (hno : ¬ Embeds Q U) :
    coneWeight U r ≤ 2 := by
  by_contra h
  have hweight : coneWeight Q (⊥ : Q.tree) ≤ coneWeight U r := by
    rw [hcardQ]
    omega
  exact hno (embeds_pure_cone hQ hshapeQ hU hr hshapeU hweight)

def Trio (P : LTree) (blockChain : Bool) : Prop :=
  (∀ x : P.tree, P.label x = 1) ∧
    ∃ u v w : P.tree,
      u < v ∧ u < w ∧ v ≠ w ∧
        (∀ x : P.tree, x = u ∨ x = v ∨ x = w) ∧
        (if blockChain then v ⊓ w = u else v < w)

private theorem embeds_three_points {P U : LTree}
    {u v w : P.tree} {a b c : U.tree}
    (hP : ∀ x : P.tree, P.label x = 1)
    (huv : u < v) (huw : u < w) (hvw : v ≠ w)
    (hall : ∀ x : P.tree, x = u ∨ x = v ∨ x = w)
    (hab : a < b) (hac : a < c) (hbc : b ≠ c)
    (ha : U.label a = 1) (hb : U.label b = 1) (hc : U.label c = 1)
    (hmatch : (v ⊓ w = u ∧ b ⊓ c = a) ∨ (v < w ∧ b < c)) :
    Embeds P U := by
  classical
  let f (x : P.tree) : U.tree := if x = u then a else if x = v then b else c
  have fu : f u = a := by
    change (if u = u then a else if u = v then b else c) = a
    exact if_pos rfl
  have fv : f v = b := by
    change (if v = u then a else if v = v then b else c) = b
    rw [if_neg (ne_of_gt huv), if_pos (show v = v from rfl)]
  have fw : f w = c := by
    change (if w = u then a else if w = v then b else c) = c
    rw [if_neg (ne_of_gt huw), if_neg hvw.symm]
  let g (y : U.tree) : P.tree := if y = a then u else if y = b then v else w
  have hleft : Function.LeftInverse g f := by
    intro x
    rcases hall x with hx | hx | hx
    · calc
        g (f x) = g a := congrArg g ((congrArg f hx).trans fu)
        _ = u := if_pos rfl
        _ = x := hx.symm
    · calc
        g (f x) = g b := congrArg g ((congrArg f hx).trans fv)
        _ = v := by
          change (if b = a then u else if b = b then v else w) = v
          rw [if_neg (ne_of_gt hab), if_pos (show b = b from rfl)]
        _ = x := hx.symm
    · calc
        g (f x) = g c := congrArg g ((congrArg f hx).trans fw)
        _ = w := by
          change (if c = a then u else if c = b then v else w) = w
          rw [if_neg (ne_of_gt hac), if_neg hbc.symm]
        _ = x := hx.symm
  have hmeetUV : f (u ⊓ v) = f u ⊓ f v := by
    rw [inf_eq_left.mpr huv.le, fu, fv, inf_eq_left.mpr hab.le]
  have hmeetUW : f (u ⊓ w) = f u ⊓ f w := by
    rw [inf_eq_left.mpr huw.le, fu, fw, inf_eq_left.mpr hac.le]
  have hmeetVW : f (v ⊓ w) = f v ⊓ f w := by
    rcases hmatch with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, fu, fv, fw, ht]
    · rw [inf_eq_left.mpr hs.le, fv, fw, inf_eq_left.mpr ht.le]
  have hswap (x y : P.tree) (h : f (x ⊓ y) = f x ⊓ f y) :
      f (y ⊓ x) = f y ⊓ f x := by
    calc
      f (y ⊓ x) = f (x ⊓ y) := congrArg f (inf_comm y x)
      _ = f x ⊓ f y := h
      _ = f y ⊓ f x := inf_comm _ _
  refine ⟨⟨f, hleft.injective⟩, ?_, ?_⟩
  · intro x
    change U.label (f x) = P.label x
    rw [hP x]
    rcases hall x with hx | hx | hx
    · rw [hx, fu]
      exact ha
    · rw [hx, fv]
      exact hb
    · rw [hx, fw]
      exact hc
  · intro x y
    change f (x ⊓ y) = f x ⊓ f y
    rcases hall x with hx | hx | hx <;> rcases hall y with hy | hy | hy <;>
      subst x <;> subst y
    · simp only [inf_idem]
    · exact hmeetUV
    · exact hmeetUW
    · exact hswap u v hmeetUV
    · simp only [inf_idem]
    · exact hmeetVW
    · exact hswap u w hmeetUW
    · exact hswap v w hmeetVW
    · simp only [inf_idem]

theorem cone_shape_of_forbidden_trio {P U : LTree} {blockChain : Bool}
    (hP : Trio P blockChain) (hU : MixedTail U) (hno : ¬ Embeds P U) :
    ∀ r : U.tree, U.label r = 1 → ConeShape U r blockChain := by
  classical
  unfold Trio at hP
  rcases hP with ⟨hlabels, u, v, w, huv, huw, hvw, hall, hkind⟩
  intro r hr
  cases blockChain with
  | false =>
    change v < w at hkind
    change ∀ x y : U.tree, r < x → r < y → x ≠ y → x ⊓ y = r
    intro x y hx hy hxy
    by_contra hmeet
    have hrm : r < x ⊓ y := lt_of_le_of_ne (le_inf hx.le hy.le) (Ne.symm hmeet)
    have hchain (z : U.tree) (hmz : x ⊓ y < z) : False := by
      have hrz : r < z := lt_trans hrm hmz
      exact hno (embeds_three_points (P := P) (U := U)
        hlabels huv huw hvw hall hrm hrz (ne_of_lt hmz) hr
        (label_of_b_ancestor hU hr hrm.le) (label_of_b_ancestor hU hr hrz.le)
        (Or.inr ⟨hkind, hmz⟩))
    rcases lt_or_eq_of_le (inf_le_left : x ⊓ y ≤ x) with hmx | he
    · exact hchain x hmx
    · have hmy : x ⊓ y < y :=
        lt_of_le_of_ne inf_le_right (fun hey => hxy (he.symm.trans hey))
      exact hchain y hmy
  | true =>
    change v ⊓ w = u at hkind
    change ∀ x y : U.tree, r < x → r < y → x ≤ y ∨ y ≤ x
    intro x y hx hy
    by_contra hxy
    have hnxy : ¬ x ≤ y := fun h => hxy (Or.inl h)
    have hnyx : ¬ y ≤ x := fun h => hxy (Or.inr h)
    have hmx : x ⊓ y < x :=
      lt_of_le_not_ge inf_le_left (fun h => hnxy (le_trans h inf_le_right))
    have hmy : x ⊓ y < y :=
      lt_of_le_not_ge inf_le_right (fun h => hnyx (le_trans h inf_le_left))
    have hne : x ≠ y := fun h => hnxy (le_of_eq h)
    exact hno (embeds_three_points (P := P) (U := U)
      hlabels huv huw hvw hall hmx hmy hne
      (label_of_b_ancestor hU hr (le_inf hx.le hy.le))
      (label_of_b_ancestor hU hr hx.le) (label_of_b_ancestor hU hr hy.le)
      (Or.inl ⟨hkind, rfl⟩))

theorem short_input_of_forbidden {P Q U : LTree} {blockChain : Bool}
    (hP : Trio P blockChain)
    (hQ : ∀ x : Q.tree, Q.label x = 1)
    (hshapeQ : ConeShape Q (⊥ : Q.tree) blockChain)
    (hcardQ : coneWeight Q (⊥ : Q.tree) = 3)
    (hU : MixedTail U) (hnoP : ¬ Embeds P U) (hnoQ : ¬ Embeds Q U) :
    ShortInput U blockChain := by
  unfold ShortInput
  refine ⟨hU, ?_⟩
  intro r _ hr
  have hshape := cone_shape_of_forbidden_trio hP hU hnoP r hr
  exact ⟨cone_weight_le_two_of_forbidden hQ hshapeQ hcardQ hU hr hshape hnoQ, hshape⟩

theorem short_input_of_bad_prefix {P Q U : LTree} {tail : List LTree}
    {blockChain : Bool}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: tail))
    (hP : Trio P blockChain)
    (hQ : ∀ x : Q.tree, Q.label x = 1)
    (hshapeQ : ConeShape Q (⊥ : Q.tree) blockChain)
    (hcardQ : coneWeight Q (⊥ : Q.tree) = 3) (hU : U ∈ tail) :
    ShortInput U blockChain := by
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  obtain ⟨havoidP, hafterThird⟩ := List.pairwise_cons.mp hafterSecond
  have havoidQ := (List.pairwise_cons.mp hafterThird).1
  have hmemQ : U ∈ Q :: tail := List.mem_cons.mpr (Or.inr hU)
  have hmemP : U ∈ P :: Q :: tail := List.mem_cons.mpr (Or.inr hmemQ)
  exact short_input_of_forbidden hP hQ hshapeQ hcardQ
    (mixed_tail_of_bad hbad hmemP) (havoidP U hmemQ) (havoidQ U hU)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

private def gtRootFinset (T : LTree) [Fintype T.tree] [DecidableEq T.tree] :
    Finset T.tree :=
  Finset.univ.erase (⊥ : T.tree)

private theorem mem_gt_root_finset (T : LTree) [Fintype T.tree] [DecidableEq T.tree]
    (x : T.tree) : x ∈ gtRootFinset T ↔ (⊥ : T.tree) < x := by
  simp only [gtRootFinset, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h => lt_of_le_of_ne bot_le h.symm, ne_of_gt⟩

private theorem root_finset_weight (T : LTree) [Fintype T.tree] [DecidableEq T.tree] :
    (gtRootFinset T).card = coneWeight T (⊥ : T.tree) := by
  let e : ↥(gtRootFinset T) ≃ {x : T.tree // (⊥ : T.tree) < x} :=
    { toFun := fun x => ⟨x.val, (mem_gt_root_finset T x.val).1 x.property⟩
      invFun := fun x => ⟨x.val, (mem_gt_root_finset T x.val).2 x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  calc
    (gtRootFinset T).card = Nat.card ↥(gtRootFinset T) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = coneWeight T (⊥ : T.tree) := Nat.card_congr e

theorem cone_weight_root_add_one (T : LTree) :
    coneWeight T (⊥ : T.tree) + 1 = Nat.card T.tree := by
  classical
  let : Finite T.tree := T.finite
  let : Fintype T.tree := Fintype.ofFinite _
  let : Nonempty T.tree := ⟨⊥⟩
  have hpos : 0 < Fintype.card T.tree := Fintype.card_pos
  have hcard : (gtRootFinset T).card = Fintype.card T.tree - 1 := by
    change (Finset.univ.erase (⊥ : T.tree)).card = Fintype.card T.tree - 1
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← root_finset_weight T, Nat.card_eq_fintype_card]
  omega

private theorem trio_of_card_three (P : LTree) (hp : ∀ x, P.label x = 1)
    (hcard : Nat.card P.tree = 3) : ∃ chain : Bool, Trio P chain := by
  classical
  let : Finite P.tree := P.finite
  let : Fintype P.tree := Fintype.ofFinite _
  have hadd := cone_weight_root_add_one P
  have htwo : (gtRootFinset P).card = 2 := by
    rw [root_finset_weight P]
    omega
  obtain ⟨v, w, hvw, hset⟩ := Finset.card_eq_two.mp htwo
  have hv : (⊥ : P.tree) < v := (mem_gt_root_finset P v).1 (by simp [hset])
  have hw : (⊥ : P.tree) < w := (mem_gt_root_finset P w).1 (by simp [hset])
  have hall (x : P.tree) : x = (⊥ : P.tree) ∨ x = v ∨ x = w := by
    by_cases hx : x = (⊥ : P.tree)
    · exact Or.inl hx
    · have hm := (mem_gt_root_finset P x).2 (lt_of_le_of_ne bot_le (Ne.symm hx))
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hm
      exact Or.inr hm
  by_cases hle : v ≤ w
  · exact ⟨false, hp, ⊥, v, w, hv, hw, hvw, hall, lt_of_le_of_ne hle hvw⟩
  by_cases hge : w ≤ v
  · have hswap (x : P.tree) : x = (⊥ : P.tree) ∨ x = w ∨ x = v := by
      rcases hall x with hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
      · exact Or.inr (Or.inl hx)
    exact ⟨false, hp, ⊥, w, v, hw, hv, hvw.symm, hswap, lt_of_le_of_ne hge hvw.symm⟩
  refine ⟨true, hp, ⊥, v, w, hv, hw, hvw, hall, ?_⟩
  change v ⊓ w = (⊥ : P.tree)
  rcases hall (v ⊓ w) with hm | hm | hm
  · exact hm
  · exact (hle (inf_eq_left.mp hm)).elim
  · exact (hge (inf_eq_right.mp hm)).elim

private theorem root_chain_of_card_le_two (P : LTree) (hcard : Nat.card P.tree ≤ 2) :
    ConeShape P (⊥ : P.tree) true := by
  classical
  let : Finite P.tree := P.finite
  let : Fintype P.tree := Fintype.ofFinite _
  have hadd := cone_weight_root_add_one P
  have hone : (gtRootFinset P).card ≤ 1 := by
    rw [root_finset_weight P]
    omega
  change ∀ x y : P.tree, (⊥ : P.tree) < x → (⊥ : P.tree) < y → x ≤ y ∨ y ≤ x
  intro x y hx hy
  by_cases hxy : x = y
  · exact Or.inl (le_of_eq hxy)
  · have hsub : ({x, y} : Finset P.tree) ⊆ gtRootFinset P := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_gt_root_finset P _).2 hx
      · exact (mem_gt_root_finset P _).2 hy
    have hpair : ({x, y} : Finset P.tree).card = 2 := Finset.card_pair hxy
    have hbound := Finset.card_le_card hsub
    omega

private theorem embeds_second_of_card_le_two (P : LTree) (hp : ∀ x, P.label x = 1)
    (hcard : Nat.card P.tree ≤ 2) : Embeds P (secondTree 1) := by
  have hcardS : Nat.card (secondTree 1).tree = 2 := by
    change Nat.card (Fin 2) = 2
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hb (x : (secondTree 1).tree) : (secondTree 1).label x = 1 := by
    change (if (show Fin 2 from x) = 0 then (1 : Fin 3) else 1) = 1
    split <;> rfl
  have hmixed : MixedTail (secondTree 1) := by
    refine ⟨?_, fun _ x _ _ => hb x⟩
    intro x hx
    have hne : (1 : Fin 3) ≠ 0 := by decide
    exact hne ((hb x).symm.trans hx)
  have haddP := cone_weight_root_add_one P
  have haddS := cone_weight_root_add_one (secondTree 1)
  have hweight : coneWeight P (⊥ : P.tree) ≤
      coneWeight (secondTree 1) (⊥ : (secondTree 1).tree) := by
    omega
  exact embeds_pure_cone hp (root_chain_of_card_le_two P hcard) hmixed (hb ⊥)
    (root_chain_of_card_le_two (secondTree 1) hcardS.le) hweight

theorem pure_pair_short_input (P Q : LTree) (xs : List LTree)
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hp : ∀ x, P.label x = 1) (hq : ∀ y, Q.label y = 1) :
    ∃ chain : Bool, ∀ T ∈ xs, ShortInput T chain := by
  classical
  have hpBound : Nat.card P.tree ≤ 3 := by
    let i : Fin (firstTree :: secondTree 2 :: P :: Q :: xs).length :=
      ⟨2, by
        simp only [List.length_cons]
        omega⟩
    exact hbad.2 i
  have hqBound : Nat.card Q.tree ≤ 4 := by
    let i : Fin (firstTree :: secondTree 2 :: P :: Q :: xs).length :=
      ⟨3, by
        simp only [List.length_cons]
        omega⟩
    exact hbad.2 i
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  obtain ⟨havoidP, hafterP⟩ := List.pairwise_cons.mp hafterSecond
  have havoidQ := (List.pairwise_cons.mp hafterP).1
  have hmixed {T : LTree} (hT : T ∈ Q :: xs) : MixedTail T :=
    mixed_tail_of_bad hbad (List.mem_cons.mpr (Or.inr hT))
  by_cases hsmall : Nat.card P.tree ≤ 2
  · have hsecond := embeds_second_of_card_le_two P hp hsmall
    refine ⟨true, ?_⟩
    intro T hT
    have hmem : T ∈ Q :: xs := List.mem_cons.mpr (Or.inr hT)
    have hmix := hmixed hmem
    refine ⟨hmix, ?_⟩
    intro r _ hr
    have hnone (v : T.tree) (hv : r < v) : False :=
      havoidP T hmem (Worker.embeds_trans hsecond
        ((Worker.embeds_second_iff 1 T).2 ⟨r, v, hv, hr, hmix.2 r v hr hv⟩))
    refine ⟨?_, ?_⟩
    · let : Finite T.tree := T.finite
      let : Fintype {v : T.tree // r < v} := Fintype.ofFinite _
      let : IsEmpty {v : T.tree // r < v} := ⟨fun v => hnone v.val v.property⟩
      change Nat.card {v : T.tree // r < v} ≤ 2
      rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
      exact Nat.zero_le 2
    · change ∀ x y : T.tree, r < x → r < y → x ≤ y ∨ y ≤ x
      intro x y hx _
      exact (hnone x hx).elim
  · have hpThree : Nat.card P.tree = 3 := by omega
    obtain ⟨chain, htrio⟩ := trio_of_card_three P hp hpThree
    have hmemQ : Q ∈ Q :: xs := List.mem_cons.mpr (Or.inl rfl)
    have hshapeQ : ConeShape Q (⊥ : Q.tree) chain :=
      cone_shape_of_forbidden_trio htrio (hmixed hmemQ) (havoidP Q hmemQ) ⊥ (hq ⊥)
    have hweightQ : coneWeight Q (⊥ : Q.tree) ≤ 3 := by
      have hadd := cone_weight_root_add_one Q
      omega
    refine ⟨chain, ?_⟩
    intro T hT
    have hmem : T ∈ Q :: xs := List.mem_cons.mpr (Or.inr hT)
    have hmix := hmixed hmem
    refine ⟨hmix, ?_⟩
    intro r _ hr
    have hshape := cone_shape_of_forbidden_trio htrio hmix (havoidP T hmem) r hr
    refine ⟨?_, hshape⟩
    by_contra hn
    have hweight : coneWeight Q (⊥ : Q.tree) ≤ coneWeight T r := by omega
    exact havoidQ T hT (embeds_pure_cone hq hshapeQ hmix hr hshape hweight)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def bleached (T : LTree) : LTree where
  tree := T.tree
  finite := T.finite
  label := fun _ => 2

noncomputable def pale (T : LTree) : LTree :=
  wrapK (bleached T)

noncomputable def paleCode (T : LTree) : LTree :=
  shortRouteE (pale T) (fun _ => 2)

def IsSingle (T : LTree) : Prop :=
  ∃ b : T.tree, T.label b = 1 ∧
    (∀ x : T.tree, T.label x = 1 → x = b) ∧
    ∃ u v : T.tree, b < u ∧ u < v

private theorem pale_nonzero (T : LTree) (x : (pale T).tree) :
    (pale T).label x ≠ 0 := by
  have hc : (2 : Fin 3) ≠ 0 := by decide
  have hb : (1 : Fin 3) ≠ 0 := by decide
  change KNode (bleached T) at x
  cases x with
  | root => exact hc
  | tip => exact hb
  | body _ => exact hc

theorem pale_one_iff (T : LTree) (x : (pale T).tree) :
    (pale T).label x = 1 ↔ x = (KNode.tip : KNode (bleached T)) := by
  change KNode (bleached T) at x
  constructor
  · intro hx
    have hne : (2 : Fin 3) ≠ 1 := by decide
    cases x with
    | root => exact (hne hx).elim
    | tip => rfl
    | body _ => exact (hne hx).elim
  · rintro rfl
    rfl

theorem pale_one_max (T : LTree) (x : (pale T).tree)
    (hx : (pale T).label x = 1) : IsMax x := by
  rw [(pale_one_iff T x).mp hx]
  intro y hy
  change KNode (bleached T) at y
  cases y with
  | root => exact False.elim hy
  | tip => exact le_rfl
  | body _ => exact False.elim hy

theorem embeds_of_pale_code {T U : LTree}
    (hT : ∀ x : T.tree, T.label x = 1)
    (hU : ∀ x : U.tree, U.label x = 1)
    (he : Embeds (paleCode T) (paleCode U)) : Embeds T U := by
  obtain ⟨f, hl, hi, _⟩ :=
    short_route_weighted_map (pale T) (pale U) (fun _ => 2) (fun _ => 2)
      (pale_nonzero T) (pale_nonzero U)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (pale_one_max T) (pale_one_max U)
      (fun _ => le_rfl) (fun _ => le_rfl) he
  have hw : Embeds (wrapK (bleached T)) (wrapK (bleached U)) :=
    ⟨f, hl, hi⟩
  obtain ⟨g, _, hg⟩ :=
    embeds_of_wrapK (R := bleached T) (S := bleached U) rfl hw
  refine ⟨g, ?_, hg⟩
  intro x
  exact (hU (g x)).trans (hT x).symm

theorem pale_code_safe (T : LTree) : RouteSafe (paleCode T) :=
  route_safe_short (pale T) (fun _ => 2) (pale_nonzero T) (pale_one_max T)

theorem pale_code_card (T : LTree) :
    Nat.card (paleCode T).tree ≤ 3 * Nat.card T.tree + 6 := by
  calc
    Nat.card (paleCode T).tree ≤ 3 * Nat.card (pale T).tree :=
      short_route_card (pale T) (fun _ => 2)
    _ = 3 * Nat.card T.tree + 6 := by
      change 3 * Nat.card (wrapK (bleached T)).tree = 3 * Nat.card T.tree + 6
      rw [card_wrapK (bleached T)]
      change 3 * (Nat.card T.tree + 2) = 3 * Nat.card T.tree + 6
      omega

theorem pale_code_single (T : LTree) : IsSingle (paleCode T) := by
  let tipPoint : (pale T).tree := (KNode.tip : KNode (bleached T))
  let height : (pale T).tree → ℕ := fun _ => 2
  let i : ShortRouteFirstIndex (pale T) height := ⟨tipPoint, by
    change 1 ≤ (2 : ℕ)
    decide⟩
  let j : ShortRouteSecondIndex (pale T) height := ⟨i, by
    change 2 ≤ (2 : ℕ)
    exact le_rfl⟩
  change IsSingle (shortRouteE (pale T) height)
  refine ⟨shortRouteOld (pale T) height tipPoint, ?_, ?_, ?_⟩
  · exact short_route_old_label (pale T) height tipPoint
  · intro x hx
    obtain ⟨y, rfl⟩ := short_route_one_old (pale T) height (b := x) hx
    have hy : (pale T).label y = 1 :=
      (short_route_old_label (pale T) height y).symm.trans hx
    have he : y = tipPoint := (pale_one_iff T y).mp hy
    rw [he]
  · exact ⟨shortRouteFirstLeaf (pale T) height i,
      shortRouteSecondLeaf (pale T) height j,
      (short_route_old_lt_first (pale T) height tipPoint i).mpr
        (show tipPoint ≤ i.val from le_rfl),
      (short_route_first_lt_second (pale T) height i j).mpr rfl⟩

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def ThinB (T : LTree) : Prop :=
  ∀ b x y : T.tree, T.label b = 1 → b < x → x < y → False

theorem thinB_short_route (S : LTree) (h : S.tree → ℕ)
    (hmax : ∀ b : S.tree, S.label b = 1 → IsMax b)
    (hheight : ∀ b : S.tree, S.label b = 1 → h b ≤ 1) :
    ThinB (shortRouteE S h) := by
  intro b x y hb hbx hxy
  obtain ⟨r, rfl⟩ := short_route_one_old S h (b := b) hb
  have hr : S.label r = 1 := (short_route_old_label S h r).symm.trans hb
  have hlower := short_route_height_two S h r (hmax r hr) hbx hxy
  have hupper := hheight r hr
  omega

theorem thinB_unaryC {T : LTree} (hT : ThinB T) : ThinB (unaryC T) := by
  intro b x y
  change UNode T at b x y
  intro hb hbx hxy
  cases b with
  | root =>
      have hne : (2 : Fin 3) ≠ 1 := by decide
      exact hne hb
  | body b =>
      obtain ⟨v, rfl⟩ := uBodyOfLe (T := T) (x := b) (v := x) (le_of_lt hbx)
      obtain ⟨w, rfl⟩ := uBodyOfLe (T := T) (x := v) (v := y) (le_of_lt hxy)
      have hbv := lt_iff_le_not_ge.mp hbx
      have hvw := lt_iff_le_not_ge.mp hxy
      exact hT b v w hb
        (lt_iff_le_not_ge.mpr (show b ≤ v ∧ ¬ v ≤ b from hbv))
        (lt_iff_le_not_ge.mpr (show v ≤ w ∧ ¬ w ≤ v from hvw))

theorem thinB_wrapK {T : LTree} (hT : ThinB T) : ThinB (wrapK T) := by
  intro b x y
  change KNode T at b x y
  intro hb hbx hxy
  cases b with
  | root =>
      have hne : (2 : Fin 3) ≠ 1 := by decide
      exact hne hb
  | tip =>
      obtain ⟨hle, hnle⟩ := lt_iff_le_not_ge.mp hbx
      cases x with
      | root => exact hle
      | tip => exact hnle le_rfl
      | body _ => exact hle
  | body b =>
      obtain ⟨v, rfl⟩ := kBodyOfLe (T := T) (x := b) (v := x) (le_of_lt hbx)
      obtain ⟨w, rfl⟩ := kBodyOfLe (T := T) (x := v) (v := y) (le_of_lt hxy)
      have hbv := lt_iff_le_not_ge.mp hbx
      have hvw := lt_iff_le_not_ge.mp hxy
      exact hT b v w hb
        (lt_iff_le_not_ge.mpr (show b ≤ v ∧ ¬ v ≤ b from hbv))
        (lt_iff_le_not_ge.mpr (show v ≤ w ∧ ¬ w ≤ v from hvw))

def Slim (T : LTree) : Prop :=
  MixedTail T ∧
    ∀ b : T.tree, Keep T b → T.label b = 1 → coneWeight T b ≤ 1

theorem short_input_of_slim {T : LTree} (hT : Slim T) : ShortInput T true := by
  classical
  refine ⟨hT.1, ?_⟩
  intro b hb hlabel
  have hweight := hT.2 b hb hlabel
  refine ⟨le_trans hweight (by decide : (1 : ℕ) ≤ 2), ?_⟩
  let : Finite T.tree := T.finite
  let : Fintype {x : T.tree // b < x} := Fintype.ofFinite _
  have hcard : Fintype.card {x : T.tree // b < x} ≤ 1 := by
    simpa only [coneWeight, Nat.card_eq_fintype_card] using hweight
  let : Subsingleton {x : T.tree // b < x} := by
    constructor
    intro x y
    by_contra hne
    let f : Bool → {x : T.tree // b < x} := fun flag =>
      match flag with
      | false => y
      | true => x
    have hf : Function.Injective f := by
      intro p q he
      cases p <;> cases q
      · rfl
      · have hyx : y = x := he
        exact (hne hyx.symm).elim
      · have hxy : x = y := he
        exact (hne hxy).elim
      · rfl
    have htwo : 2 ≤ Fintype.card {x : T.tree // b < x} := by
      simpa only [Fintype.card_bool] using Fintype.card_le_of_injective f hf
    omega
  change ∀ x y : T.tree, b < x → b < y → x ≤ y ∨ y ≤ x
  intro x y hx hy
  have hxy : (⟨x, hx⟩ : {z : T.tree // b < z}) = ⟨y, hy⟩ :=
    Subsingleton.elim _ _
  exact Or.inl (le_of_eq (congrArg Subtype.val hxy))

noncomputable def darkCode (T : LTree) : LTree :=
  wrapK (wrapK (unaryC (shortE T)))

theorem dark_code_route_safe {T : LTree} (hT : Slim T) : RouteSafe (darkCode T) := by
  have hE : RouteSafe (shortE T) :=
    route_safe_short (skeletonTree T) (shortHeight T)
      (short_skeleton_nonzero (T := T) hT.1)
      (fun r hr => skeleton_b_maximal (T := T) (b := r) hr)
  exact route_safe_wrap (route_safe_wrap (route_safe_unary hE))

theorem dark_code_thin {T : LTree} (hT : Slim T) : ThinB (darkCode T) := by
  have hE : ThinB (shortE T) := by
    refine thinB_short_route (skeletonTree T) (shortHeight T)
      (fun r hr => skeleton_b_maximal (T := T) (b := r) hr) ?_
    intro r hr
    let b : Subtype (Keep T) := r
    have hb : T.label b.val = 1 := hr
    rw [shortHeight, if_pos hr]
    exact hT.2 b.val b.property hb
  exact thinB_wrapK (thinB_wrapK (thinB_unaryC hE))

theorem dark_code_two_b (T : LTree) :
    ∃ x y : (darkCode T).tree, (darkCode T).label x = 1 ∧
      (darkCode T).label y = 1 ∧ x ≠ y := by
  let R : LTree := unaryC (shortE T)
  have hne : (KNode.tip : KNode (wrapK R)) ≠
      KNode.body (T := wrapK R) (KNode.tip : KNode R) := by
    intro he
    cases he
  exact ⟨(KNode.tip : KNode (wrapK R)),
    KNode.body (T := wrapK R) (KNode.tip : KNode R), rfl, rfl, hne⟩

theorem embeds_of_dark_code {T U : LTree} (hT : Slim T) (hU : Slim U)
    (he : Embeds (darkCode T) (darkCode U)) : Embeds T U := by
  change Embeds (wrapK (wrapK (unaryC (shortE T))))
    (wrapK (wrapK (unaryC (shortE U)))) at he
  have hroot : (wrapK (unaryC (shortE T))).label ⊥ = 2 := rfl
  have hwrap : Embeds (wrapK (unaryC (shortE T))) (wrapK (unaryC (shortE U))) :=
    embeds_of_wrapK hroot he
  have hunary : Embeds (unaryC (shortE T)) (unaryC (shortE U)) :=
    embeds_of_wrapK (label_unaryC_root (shortE T)) hwrap
  exact embeds_of_shortE (short_input_of_slim hT) (short_input_of_slim hU)
    (embeds_of_unaryC hunary)

theorem card_dark_code_le (T : LTree) :
    Nat.card (darkCode T).tree ≤ 3 * Nat.card T.tree + 5 := by
  unfold darkCode
  rw [card_wrapK, card_wrapK, card_unaryC]
  have hcard := card_shortE_le T
  omega

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def linearOut (R : LTree → LTree) (i : ℕ) (T : LTree) : LTree :=
  Nat.iterate unaryC i (wrapK (unaryC (R T)))

noncomputable def linearTriple (R : LTree → LTree) (T : LTree) : List LTree :=
  [linearOut R 2 T, linearOut R 1 T, linearOut R 0 T]

noncomputable def linearStream (R : LTree → LTree) (xs : List LTree) : List LTree :=
  xs.flatMap (linearTriple R)

private theorem linear_out_card (R : LTree → LTree) (i : ℕ) (T : LTree) :
    Nat.card (linearOut R i T).tree = Nat.card (R T).tree + 3 + i := by
  induction i with
  | zero =>
    change Nat.card (wrapK (unaryC (R T))).tree = Nat.card (R T).tree + 3 + 0
    calc
      Nat.card (wrapK (unaryC (R T))).tree = Nat.card (R T).tree + 1 + 2 := by
        rw [card_wrapK, card_unaryC]
      _ = Nat.card (R T).tree + 3 + 0 := by omega
  | succ i ih =>
    have hstep : linearOut R (Nat.succ i) T = unaryC (linearOut R i T) := by
      unfold linearOut
      rw [Function.iterate_succ_apply']
    rw [hstep, card_unaryC]
    omega

private theorem linear_out_not_embeds {R : LTree → LTree} {T : LTree} {i j : ℕ}
    (hji : j < i) : ¬ Embeds (linearOut R i T) (linearOut R j T) := by
  intro h
  have hcard := short_card_le_of_embeds h
  simp only [linear_out_card] at hcard
  omega

private theorem mem_linear_triple {R : LTree → LTree} {T Y : LTree}
    (hY : Y ∈ linearTriple R T) : ∃ i : ℕ, Y = linearOut R i T := by
  change Y ∈ [linearOut R 2 T, linearOut R 1 T, linearOut R 0 T] at hY
  rcases List.mem_cons.mp hY with hY | hY
  · exact ⟨2, hY⟩
  rcases List.mem_cons.mp hY with hY | hY
  · exact ⟨1, hY⟩
  rcases List.mem_cons.mp hY with hY | hY
  · exact ⟨0, hY⟩
  · cases hY

private theorem mem_linear_stream {R : LTree → LTree} {xs : List LTree} {Y : LTree}
    (hY : Y ∈ linearStream R xs) : ∃ T ∈ xs, ∃ i : ℕ, Y = linearOut R i T := by
  change Y ∈ xs.flatMap (linearTriple R) at hY
  obtain ⟨T, hT, hY⟩ := List.mem_flatMap.mp hY
  exact ⟨T, hT, mem_linear_triple hY⟩

private theorem segment_linear_triple {R : LTree → LTree} {T : LTree} {n offset : ℕ}
    (hsize : Nat.card T.tree ≤ n + 1)
    (hcard : Nat.card (R T).tree ≤ 3 * Nat.card T.tree + 6)
    (hoffset : 3 * n + 14 ≤ offset) : Segment offset (linearTriple R T) := by
  have hfit (i : ℕ) (hi : i ≤ 2) : Nat.card (linearOut R i T).tree ≤ offset + 1 := by
    rw [linear_out_card]
    omega
  change Segment offset [linearOut R 2 T, linearOut R 1 T, linearOut R 0 T]
  refine segment_cons_iff.mpr ⟨?_, hfit 2 le_rfl, ?_⟩
  · intro Y hY
    rcases List.mem_cons.mp hY with hY | hY
    · subst Y
      exact linear_out_not_embeds (R := R) (T := T) (i := 2) (j := 1) (by omega)
    rcases List.mem_cons.mp hY with hY | hY
    · subst Y
      exact linear_out_not_embeds (R := R) (T := T) (i := 2) (j := 0) (by omega)
    · cases hY
  refine segment_cons_iff.mpr ⟨?_, Nat.le_trans (hfit 1 (by omega)) (by omega), ?_⟩
  · intro Y hY
    rcases List.mem_cons.mp hY with hY | hY
    · subst Y
      exact linear_out_not_embeds (R := R) (T := T) (i := 1) (j := 0) (by omega)
    · cases hY
  refine segment_cons_iff.mpr ⟨?_, Nat.le_trans (hfit 0 (Nat.zero_le _)) (by omega), ?_⟩
  · intro Y hY
    cases hY
  · exact short_segment_nil _

theorem segment_linear_stream {R : LTree → LTree} {Good : LTree → Prop}
    (hcard : ∀ T, Good T → Nat.card (R T).tree ≤ 3 * Nat.card T.tree + 6)
    (hreflect : ∀ T U, Good T → Good U → Embeds (R T) (R U) → Embeds T U)
    {n offset : ℕ} {xs : List LTree}
    (hxs : Segment n xs) (hgood : ∀ T ∈ xs, Good T)
    (hoffset : 3 * n + 14 ≤ offset) : Segment offset (linearStream R xs) := by
  induction xs generalizing n offset with
  | nil =>
    change Segment offset []
    exact short_segment_nil _
  | cons T xs ih =>
    obtain ⟨hhead, hsize, htail⟩ := segment_cons_iff.mp hxs
    have hT : Good T := hgood T (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ U ∈ xs, Good U := by
      intro U hU
      exact hgood U (List.mem_cons.mpr (Or.inr hU))
    have hfirst : Segment offset (linearTriple R T) :=
      segment_linear_triple hsize (hcard T hT) hoffset
    have hnextOffset : 3 * (n + 1) + 14 ≤ offset + (linearTriple R T).length := by
      change 3 * (n + 1) + 14 ≤ offset + 3
      omega
    have hnext : Segment (offset + (linearTriple R T).length) (linearStream R xs) :=
      ih (n := n + 1) (offset := offset + (linearTriple R T).length) htail hrest hnextOffset
    have hcross : NoCrossEmbeds (linearTriple R T) (linearStream R xs) := by
      intro X hX Y hY hXY
      obtain ⟨i, rfl⟩ := mem_linear_triple hX
      obtain ⟨U, hU, j, rfl⟩ := mem_linear_stream hY
      have he : Embeds (R T) (R U) :=
        embeds_of_iterated_unaryC (X := R T) (Y := R U) i j hXY
      exact hhead U hU (hreflect T U hT (hrest U hU) he)
    rw [linearStream, List.flatMap_cons]
    exact segment_append hfirst hnext hcross

theorem length_linear_stream (R : LTree → LTree) (xs : List LTree) :
    (linearStream R xs).length = 3 * xs.length := by
  induction xs with
  | nil => simp [linearStream]
  | cons T xs ih =>
    rw [linearStream, List.flatMap_cons, List.length_append, List.length_cons]
    change 3 + (linearStream R xs).length = 3 * (xs.length + 1)
    omega

theorem route_safe_linear_stream {R : LTree → LTree} {Good : LTree → Prop}
    (hsafe : ∀ T, Good T → RouteSafe (R T))
    {xs : List LTree} (hgood : ∀ T ∈ xs, Good T) :
    ∀ Y ∈ linearStream R xs, RouteSafe Y := by
  have hout (T : LTree) (hT : Good T) (i : ℕ) : RouteSafe (linearOut R i T) := by
    induction i with
    | zero =>
      exact route_safe_wrap (route_safe_unary (hsafe T hT))
    | succ i ih =>
      unfold linearOut
      rw [Function.iterate_succ_apply']
      exact route_safe_unary ih
  intro Y hY
  obtain ⟨T, hT, i, rfl⟩ := mem_linear_stream hY
  exact hout T (hgood T hT) i

theorem long_conclusion_of_linear_stream {R : LTree → LTree} {Good : LTree → Prop}
    (hsafe : ∀ T, Good T → RouteSafe (R T))
    (hcard : ∀ T, Good T → Nat.card (R T).tree ≤ 3 * Nat.card T.tree + 6)
    (hreflect : ∀ T U, Good T → Good U → Embeds (R T) (R U) → Embeds T U)
    {tail : List LTree} (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hgood : ∀ T ∈ tail.drop 2, Good T) : LongConclusion tail := by
  have hfirst : Segment 0 (firstTree :: secondTree 2 :: tail) :=
    (segment_zero_iff_bad _).mpr hbad
  have hsecond : Segment 1 (secondTree 2 :: tail) :=
    (segment_cons_iff.mp hfirst).2.2
  have htail : Segment 2 tail := (segment_cons_iff.mp hsecond).2.2
  have hdrop : Segment 4 (tail.drop 2) := by
    cases tail with
    | nil => exact short_segment_nil 4
    | cons T ts =>
      cases ts with
      | nil => exact short_segment_nil 4
      | cons U us =>
        have hrest : Segment 3 (U :: us) := (segment_cons_iff.mp htail).2.2
        exact (segment_cons_iff.mp hrest).2.2
  have hpadding : 6 ≤ padding.length := by
    calc
      6 ≤ (10 : ℕ) ^ 60 := by norm_num
      _ ≤ padding.length := padding_length_ge
  have hoffset : 3 * 4 + 14 ≤ 20 + padding.length := by
    change 20 + 6 ≤ 20 + padding.length
    exact Nat.add_le_add_left hpadding 20
  let encoded : List LTree := linearStream R (tail.drop 2)
  have hsegment : Segment (20 + padding.length) encoded :=
    segment_linear_stream hcard hreflect hdrop hgood hoffset
  have hencodedSafe : ∀ Y ∈ encoded, RouteSafe Y :=
    route_safe_linear_stream hsafe hgood
  unfold LongConclusion
  refine ⟨encoded, hsegment, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (hencodedSafe y hy).2.1
  · intro y hy
    exact (hencodedSafe y hy).1
  · intro y hy
    exact (hencodedSafe y hy).2.2
  · change tail.length - (17 + padding.length) ≤
      (linearStream R (tail.drop 2)).length
    rw [length_linear_stream, List.length_drop]
    have hlen (p : ℕ) : tail.length - (17 + p) ≤ 3 * (tail.length - 2) := by
      omega
    exact hlen padding.length

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def Capped (T : LTree) : Prop :=
  (∀ v : T.tree, T.label v = 1) ∨ Slim T

private theorem pure_or_root_two {T : LTree} (hT : MixedTail T) :
    (∀ v : T.tree, T.label v = 1) ∨ T.label (⊥ : T.tree) = 2 := by
  have hcolors (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  rcases hcolors (T.label (⊥ : T.tree)) with hz | hb | hc
  · exact (hT.1 (⊥ : T.tree) hz).elim
  · exact Or.inl (fun v => label_of_b_ancestor hT hb
      (show (⊥ : T.tree) ≤ v from bot_le))
  · exact Or.inr hc

private theorem embeds_unary_of_pure {S T : LTree}
    (hS : ∀ x : S.tree, S.label x = 1)
    (hroot : T.label (⊥ : T.tree) = 2) (he : Embeds S T) :
    Embeds (unaryC S) T := by
  obtain ⟨f, hlabel, hmeet⟩ := he
  have hne (x : S.tree) : (⊥ : T.tree) ≠ f x := by
    intro hx
    have hcolor : (2 : Fin 3) = 1 :=
      hroot.symm.trans ((congrArg T.label hx).trans ((hlabel x).trans (hS x)))
    exact (by decide : (2 : Fin 3) ≠ 1) hcolor
  let g : UNode S → T.tree := fun x =>
    match x with
    | .root => ⊥
    | .body v => f v
  have hinj : Function.Injective g := by
    intro x y hxy
    cases x with
    | root =>
      cases y with
      | root => rfl
      | body y => exact (hne y hxy).elim
    | body x =>
      cases y with
      | root => exact (hne x hxy.symm).elim
      | body y =>
        change f x = f y at hxy
        exact congrArg (fun v : S.tree => (UNode.body v : UNode S)) (f.injective hxy)
  refine ⟨⟨g, hinj⟩, ?_, ?_⟩
  · intro x
    change UNode S at x
    cases x with
    | root => exact hroot
    | body x => exact hlabel x
  · intro x y
    change UNode S at x y
    cases x with
    | root =>
      cases y with
      | root =>
        change (⊥ : T.tree) = ⊥ ⊓ ⊥
        rw [inf_idem]
      | body y =>
        exact (inf_eq_left.mpr (bot_le : (⊥ : T.tree) ≤ f y)).symm
    | body x =>
      cases y with
      | root =>
        exact (inf_eq_right.mpr (bot_le : (⊥ : T.tree) ≤ f x)).symm
      | body y => exact hmeet x y

theorem capped_of_no_unary_second {T : LTree} (hT : MixedTail T)
    (hno : ¬ Embeds (unaryC (secondTree 1)) T) : Capped T := by
  classical
  rcases pure_or_root_two hT with hpure | hroot
  · exact Or.inl hpure
  · refine Or.inr ⟨hT, ?_⟩
    intro b _ hb
    have hpure (x : (secondTree 1).tree) : (secondTree 1).label x = 1 := by
      change (if (show Fin 2 from x) = 0 then (1 : Fin 3) else 1) = 1
      split <;> rfl
    have hnone (x : T.tree) (hx : b < x) : False := by
      have he : Embeds (secondTree 1) T :=
        (Worker.embeds_second_iff 1 T).2 ⟨b, x, hx, hb, hT.2 b x hb hx⟩
      exact hno (embeds_unary_of_pure hpure hroot he)
    let : Finite T.tree := T.finite
    let : Fintype {x : T.tree // b < x} := Fintype.ofFinite _
    let : IsEmpty {x : T.tree // b < x} := ⟨fun x => hnone x.val x.property⟩
    change Nat.card {x : T.tree // b < x} ≤ 1
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]
    exact Nat.zero_le 1

theorem capped_of_no_unary_cone {A T : LTree} {blockChain : Bool}
    (hT : MixedTail T)
    (hshape : ∀ r : T.tree, T.label r = 1 → ConeShape T r blockChain)
    (hA : ∀ x : A.tree, A.label x = 1)
    (hshapeA : ConeShape A (⊥ : A.tree) blockChain)
    (hweightA : coneWeight A (⊥ : A.tree) ≤ 2)
    (hno : ¬ Embeds (unaryC A) T) : Capped T := by
  rcases pure_or_root_two hT with hpure | hroot
  · exact Or.inl hpure
  · refine Or.inr ⟨hT, ?_⟩
    intro r _ hr
    by_contra hlarge
    have hweight : coneWeight A (⊥ : A.tree) ≤ coneWeight T r := by omega
    have he : Embeds A T := embeds_pure_cone hA hshapeA hT hr (hshape r hr) hweight
    exact hno (embeds_unary_of_pure hA hroot he)

theorem capped_of_bad_prefix_second {P Q U : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hP : Embeds P (unaryC (secondTree 1))) (hU : U ∈ xs) : Capped U := by
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  have havoidP := (List.pairwise_cons.mp hafterSecond).1
  have hmemQ : U ∈ Q :: xs := List.mem_cons.mpr (Or.inr hU)
  have hmemP : U ∈ P :: Q :: xs := List.mem_cons.mpr (Or.inr hmemQ)
  refine capped_of_no_unary_second (mixed_tail_of_bad hbad hmemP) ?_
  intro he
  exact havoidP U hmemQ (Worker.embeds_trans hP he)

theorem capped_of_bad_prefix_cone {P Q A U : LTree} {xs : List LTree}
    {blockChain : Bool}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hPQ : Trio P blockChain ∧ Embeds Q (unaryC A))
    (hA : ∀ x : A.tree, A.label x = 1)
    (hshapeA : ConeShape A (⊥ : A.tree) blockChain)
    (hweightA : coneWeight A (⊥ : A.tree) ≤ 2) (hU : U ∈ xs) : Capped U := by
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  obtain ⟨havoidP, hafterP⟩ := List.pairwise_cons.mp hafterSecond
  have havoidQ := (List.pairwise_cons.mp hafterP).1
  have hmemQ : U ∈ Q :: xs := List.mem_cons.mpr (Or.inr hU)
  have hmemP : U ∈ P :: Q :: xs := List.mem_cons.mpr (Or.inr hmemQ)
  have hmix := mixed_tail_of_bad hbad hmemP
  have hshape := cone_shape_of_forbidden_trio hPQ.1 hmix (havoidP U hmemQ)
  refine capped_of_no_unary_cone hmix hshape hA hshapeA hweightA ?_
  intro he
  exact havoidQ U hU (Worker.embeds_trans hPQ.2 he)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def typedCode (T : LTree) : LTree := by
  classical
  exact if (∀ x, T.label x = 1) then paleCode T else darkCode T

private theorem pale_not_embeds_dark {T U : LTree} (hU : Slim U) :
    ¬ Embeds (paleCode T) (darkCode U) := by
  rintro ⟨f, hl, hi⟩
  obtain ⟨b, hb, _, u, v, hbu, huv⟩ := pale_code_single T
  let hthin : ThinB (darkCode U) := dark_code_thin hU
  exact hthin (f b) (f u) (f v) ((hl b).trans hb)
    ((Worker.map_lt_iff (S := paleCode T) (T := darkCode U) f hi).2 hbu)
    ((Worker.map_lt_iff (S := paleCode T) (T := darkCode U) f hi).2 huv)

private theorem dark_not_embeds_pale (T U : LTree) :
    ¬ Embeds (darkCode T) (paleCode U) := by
  rintro ⟨f, hl, _⟩
  obtain ⟨x, y, hx, hy, hne⟩ := dark_code_two_b T
  obtain ⟨b, _, hunique, _⟩ := pale_code_single U
  have hfx : f x = b := hunique (f x) ((hl x).trans hx)
  have hfy : f y = b := hunique (f y) ((hl y).trans hy)
  exact hne (f.injective (hfx.trans hfy.symm))

theorem typed_code_safe {T : LTree} (hT : Capped T) :
    RouteSafe (typedCode T) := by
  classical
  by_cases hp : ∀ x : T.tree, T.label x = 1
  · rw [typedCode, if_pos hp]
    exact pale_code_safe T
  · rw [typedCode, if_neg hp]
    exact dark_code_route_safe (Or.resolve_left hT hp)

theorem typed_code_card (T : LTree) :
    Nat.card (typedCode T).tree ≤ 3 * Nat.card T.tree + 6 := by
  classical
  by_cases hp : ∀ x : T.tree, T.label x = 1
  · rw [typedCode, if_pos hp]
    exact pale_code_card T
  · rw [typedCode, if_neg hp]
    exact (card_dark_code_le T).trans (Nat.add_le_add_left (Nat.le_succ 5) _)

theorem embeds_of_typed_code {T U : LTree} (hT : Capped T) (hU : Capped U)
    (he : Embeds (typedCode T) (typedCode U)) : Embeds T U := by
  classical
  by_cases hp : ∀ x : T.tree, T.label x = 1 <;>
    by_cases hq : ∀ y : U.tree, U.label y = 1
  · simp only [typedCode, if_pos hp, if_pos hq] at he
    exact embeds_of_pale_code hp hq he
  · simp only [typedCode, if_pos hp, if_neg hq] at he
    exact False.elim (pale_not_embeds_dark (Or.resolve_left hU hq) he)
  · simp only [typedCode, if_neg hp, if_pos hq] at he
    exact False.elim (dark_not_embeds_pale T U he)
  · simp only [typedCode, if_neg hp, if_neg hq] at he
    exact embeds_of_dark_code (Or.resolve_left hT hp) (Or.resolve_left hU hq) he

def CappedDomain (tail : List LTree) : Prop :=
  ∀ T ∈ tail.drop 2, Capped T

theorem long_conclusion_of_typed {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hdomain : CappedDomain tail) : LongConclusion tail := by
  exact long_conclusion_of_linear_stream (R := typedCode) (Good := Capped)
    (fun _ hT => typed_code_safe hT)
    (fun T _ => typed_code_card T)
    (fun _ _ hT hU he => embeds_of_typed_code hT hU he)
    hbad hdomain

theorem pure_pair_short_conclusion {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hP : ∀ x : P.tree, P.label x = 1)
    (hQ : ∀ x : Q.tree, Q.label x = 1) :
    ShortConclusion (P :: Q :: xs) := by
  refine short_conclusion hbad ?_
  change ∃ chain : Bool, ∀ T ∈ xs, ShortInput T chain
  exact pure_pair_short_input P Q xs hbad hP hQ

theorem no_joint_after_typed
    (pending : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      ¬ ShortDomain tail → ¬ CappedDomain tail →
      ShortConclusion tail ∨ LongConclusion tail) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  refine no_joint_maximum_of_six_and_routes fixedSix fixedSix_length
    fixedSix_segment fixedFive_noCross_fixedSix fixedSix_noCrossEmbeds_Z fixedSix_has_B4 ?_
  intro tail hbad hlarge hwitness
  change ShortConclusion tail ∨ LongConclusion tail
  classical
  by_cases hshort : ShortDomain tail
  · exact Or.inl (short_conclusion hbad hshort)
  · by_cases hcapped : CappedDomain tail
    · exact Or.inr (long_conclusion_of_typed hbad hcapped)
    · exact pending tail hbad hlarge hwitness hshort hcapped

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def Apex (T : LTree) (r : T.tree) : Prop :=
  (∀ x : T.tree, T.label x = 1 ↔ r ≤ x) ∧
    (∀ x : T.tree, ¬ r ≤ x → T.label x = 2)

noncomputable def twin (T : LTree) (r : T.tree) : LTree :=
  Leaves.grow (bleached T) (fun _ : Fin 2 => r) (fun _ => 1)

private def twinOld (T : LTree) (r x : T.tree) : (twin T r).tree :=
  (Leaves.Node.old x : Leaves.Node (bleached T) (fun _ : Fin 2 => r))

private def twinLeaf (T : LTree) (r : T.tree) (i : Fin 2) : (twin T r).tree :=
  (Leaves.Node.leaf i : Leaves.Node (bleached T) (fun _ : Fin 2 => r))

private theorem twin_old_injective (T : LTree) (r : T.tree) :
    Function.Injective (twinOld T r) := by
  intro x y h
  change (Leaves.Node.old x : Leaves.Node (bleached T) (fun _ : Fin 2 => r)) =
    Leaves.Node.old (T := bleached T) (atNode := fun _ : Fin 2 => r) y at h
  exact Leaves.Node.old.inj (T := bleached T) (atNode := fun _ : Fin 2 => r) h

private theorem twin_old_inf (T : LTree) (r x y : T.tree) :
    twinOld T r (x ⊓ y) = twinOld T r x ⊓ twinOld T r y :=
  (Leaves.old_inf (T := bleached T) (atNode := fun _ : Fin 2 => r) x y).symm

private theorem twin_old_of_two (T : LTree) (r : T.tree) (z : (twin T r).tree)
    (hz : (twin T r).label z = 2) : ∃ x : T.tree, z = twinOld T r x := by
  change Leaves.Node (bleached T) (fun _ : Fin 2 => r) at z
  cases z with
  | old x => exact ⟨x, rfl⟩
  | leaf _ =>
    have hne : (1 : Fin 3) ≠ 2 := by decide
    exact (hne hz).elim

private theorem twin_leaf_of_one (T : LTree) (r : T.tree) (z : (twin T r).tree)
    (hz : (twin T r).label z = 1) : ∃ i : Fin 2, z = twinLeaf T r i := by
  change Leaves.Node (bleached T) (fun _ : Fin 2 => r) at z
  cases z with
  | old _ =>
    have hne : (2 : Fin 3) ≠ 1 := by decide
    exact (hne hz).elim
  | leaf i => exact ⟨i, rfl⟩

private theorem twin_leaf_inf (T : LTree) (r : T.tree) {i j : Fin 2}
    (hij : i ≠ j) : twinLeaf T r i ⊓ twinLeaf T r j = twinOld T r r := by
  classical
  change Leaves.meet
    (Leaves.Node.leaf i : Leaves.Node (bleached T) (fun _ : Fin 2 => r))
    (Leaves.Node.leaf j) = Leaves.Node.old (T := bleached T) (atNode := fun _ : Fin 2 => r) r
  simp only [Leaves.meet, if_neg hij]
  exact congrArg (twinOld T r) (show r ⊓ r = r from inf_idem r)

private theorem twin_one_inf (T : LTree) (r : T.tree) {x y : (twin T r).tree}
    (hx : (twin T r).label x = 1) (hy : (twin T r).label y = 1)
    (hxy : x ≠ y) : x ⊓ y = twinOld T r r := by
  obtain ⟨i, rfl⟩ := twin_leaf_of_one T r x hx
  obtain ⟨j, rfl⟩ := twin_leaf_of_one T r y hy
  apply twin_leaf_inf T r
  intro e
  exact hxy (congrArg (twinLeaf T r) e)

theorem twin_two_b (T : LTree) (r : T.tree) :
    ∃ x y : (twin T r).tree,
      (twin T r).label x = 1 ∧ (twin T r).label y = 1 ∧ x ≠ y := by
  refine ⟨twinLeaf T r 0, twinLeaf T r 1, rfl, rfl, ?_⟩
  intro h
  change (Leaves.Node.leaf 0 : Leaves.Node (bleached T) (fun _ : Fin 2 => r)) =
    Leaves.Node.leaf 1 at h
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne (Leaves.Node.leaf.inj h)

theorem embeds_of_twin {T U : LTree} {r : T.tree} {s : U.tree}
    (hT : Apex T r) (hU : Apex U s)
    (he : Embeds (twin T r) (twin U s)) : Embeds T U := by
  classical
  obtain ⟨f, hfl, hfi⟩ := he
  have hold (x : T.tree) : ∃ y : U.tree, f (twinOld T r x) = twinOld U s y :=
    twin_old_of_two U s (f (twinOld T r x)) (hfl (twinOld T r x))
  let oldImage : T.tree → U.tree := fun x => Classical.choose (hold x)
  have himage (x : T.tree) : f (twinOld T r x) = twinOld U s (oldImage x) :=
    Classical.choose_spec (hold x)
  let g : T.tree ↪ U.tree :=
    ⟨oldImage, by
      intro x y h
      apply twin_old_injective T r
      apply f.injective
      exact (himage x).trans ((congrArg (twinOld U s) h).trans (himage y).symm)⟩
  have hgi (x y : T.tree) : g (x ⊓ y) = g x ⊓ g y := by
    apply twin_old_injective U s
    calc
      twinOld U s (g (x ⊓ y)) = f (twinOld T r (x ⊓ y)) := (himage (x ⊓ y)).symm
      _ = f (twinOld T r x) ⊓ f (twinOld T r y) := by
        rw [twin_old_inf T r x y, hfi]
      _ = twinOld U s (g x) ⊓ twinOld U s (g y) := by
        rw [himage x, himage y]
        rfl
      _ = twinOld U s (g x ⊓ g y) := (twin_old_inf U s (g x) (g y)).symm
  obtain ⟨a, b, ha, hb, hab⟩ := twin_two_b T r
  have hr : g r = s := by
    apply twin_old_injective U s
    calc
      twinOld U s (g r) = f (twinOld T r r) := (himage r).symm
      _ = f (a ⊓ b) :=
        congrArg (fun v : (twin T r).tree => f v) (twin_one_inf T r ha hb hab).symm
      _ = f a ⊓ f b := hfi a b
      _ = twinOld U s s :=
        twin_one_inf U s ((hfl a).trans ha) ((hfl b).trans hb)
          (fun h => hab (f.injective h))
  refine ⟨g, ?_, hgi⟩
  intro x
  have hle : s ≤ g x ↔ r ≤ x := by
    rw [← hr]
    constructor
    · intro h
      exact inf_eq_left.mp (g.injective ((hgi r x).trans (inf_eq_left.mpr h)))
    · intro h
      exact inf_eq_left.mp
        ((hgi r x).symm.trans (congrArg (fun y : T.tree => g y) (inf_eq_left.mpr h)))
  by_cases hx : r ≤ x
  · exact ((hU.1 (g x)).mpr (hle.mpr hx)).trans ((hT.1 x).mpr hx).symm
  · have hy : ¬ s ≤ g x := fun h => hx (hle.mp h)
    exact (hU.2 (g x) hy).trans (hT.2 x hx).symm

theorem card_twin (T : LTree) (r : T.tree) :
    Nat.card (twin T r).tree = Nat.card T.tree + 2 := by
  calc
    Nat.card (twin T r).tree = Nat.card (bleached T).tree + Fintype.card (Fin 2) :=
      Leaves.card_grow (bleached T) (fun _ : Fin 2 => r) (fun _ => 1)
    _ = Nat.card T.tree + 2 := by
      change Nat.card T.tree + Fintype.card (Fin 2) = Nat.card T.tree + 2
      rw [Fintype.card_fin]

private theorem twin_leaf_max (T : LTree) (r : T.tree) (i : Fin 2) :
    IsMax (twinLeaf T r i) := by
  intro z hz
  change Leaves.Node (bleached T) (fun _ : Fin 2 => r) at z
  cases z with
  | old x =>
    exact (Leaves.not_leaf_le_old (T := bleached T)
      (atNode := fun _ : Fin 2 => r) i x hz).elim
  | leaf j =>
    have e : i = j := hz
    subst j
    exact le_rfl

private theorem twin_no_above (T : LTree) (r : T.tree) {b z : (twin T r).tree}
    (hb : (twin T r).label b = 1) (h : b < z) : False := by
  obtain ⟨i, rfl⟩ := twin_leaf_of_one T r b hb
  exact (lt_iff_le_not_ge.mp h).2 (twin_leaf_max T r i (le_of_lt h))

theorem twin_route_safe (T : LTree) (r : T.tree) : RouteSafe (twin T r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    change Leaves.Node (bleached T) (fun _ : Fin 2 => r) at v
    cases v with
    | old _ => exact (by decide : (2 : Fin 3) ≠ 0)
    | leaf _ => exact (by decide : (1 : Fin 3) ≠ 0)
  · intro b hb
    constructor
    · intro _ hv
      exact (twin_no_above T r hb hv).elim
    · intro _ _ hx
      exact (twin_no_above T r hb hx).elim
  · intro b v hb hv
    exact (twin_no_above T r hb hv).elim

theorem twin_thin (T : LTree) (r : T.tree) : ThinB (twin T r) := by
  intro _ _ _ hb hx
  exact (twin_no_above T r hb hx).elim

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def RootAtom (T : LTree) (x : T.tree) : Prop :=
  ⊥ < x ∧ ∀ y : T.tree, y < x → y = ⊥

abbrev AtomSlots (T : LTree) :=
  {p : T.tree × Bool // RootAtom T p.1 ∧ (p.2 = false ∨ T.label p.1 = 2)}

noncomputable abbrev atomSlotsFintype (T : LTree) : Fintype (AtomSlots T) := by
  letI : Finite T.tree := T.finite
  exact Fintype.ofFinite (AtomSlots T)

def atomAnchor (T : LTree) (p : AtomSlots T) : (bleached T).tree :=
  p.val.1

noncomputable def atomBase (T : LTree) : LTree :=
  @Leaves.grow (bleached T) (AtomSlots T) (atomSlotsFintype T)
    (atomAnchor T) (fun _ => 1)

noncomputable def oldAtom (T : LTree) : T.tree ↪ (atomBase T).tree where
  toFun x := Leaves.Node.old (T := bleached T) (atNode := atomAnchor T) x
  inj' := by
    intro x y h
    exact Leaves.Node.old.inj (T := bleached T) (atNode := atomAnchor T) h

noncomputable def tipAtom (T : LTree) : AtomSlots T ↪ (atomBase T).tree where
  toFun p := Leaves.Node.leaf (T := bleached T) (atNode := atomAnchor T) p
  inj' := by
    intro p q h
    exact Leaves.Node.leaf.inj h

noncomputable def atomHeight (T : LTree) (v : (atomBase T).tree) : ℕ :=
  match (show Leaves.Node (bleached T) (atomAnchor T) from v) with
  | .old _ => 2
  | .leaf p => if T.label p.val.1 = 1 then 1 else 0

noncomputable def atomShell (T : LTree) : LTree :=
  shortRouteE (atomBase T) (atomHeight T)

theorem atom_base_cases (T : LTree) (v : (atomBase T).tree) :
    (∃ x : T.tree, v = oldAtom T x) ∨ (∃ p : AtomSlots T, v = tipAtom T p) := by
  change Leaves.Node (bleached T) (atomAnchor T) at v
  cases v with
  | old x => exact Or.inl ⟨x, rfl⟩
  | leaf p => exact Or.inr ⟨p, rfl⟩

theorem atom_old_label (T : LTree) (x : T.tree) :
    (atomBase T).label (oldAtom T x) = 2 :=
  rfl

theorem atom_tip_label (T : LTree) (p : AtomSlots T) :
    (atomBase T).label (tipAtom T p) = 1 :=
  rfl

theorem atom_old_bot (T : LTree) : oldAtom T ⊥ = ⊥ :=
  rfl

theorem atom_old_le_old (T : LTree) (x y : T.tree) :
    oldAtom T x ≤ oldAtom T y ↔ x ≤ y :=
  Iff.rfl

theorem atom_old_le_tip (T : LTree) (x : T.tree) (p : AtomSlots T) :
    oldAtom T x ≤ tipAtom T p ↔ x ≤ p.val.1 :=
  Iff.rfl

theorem atom_not_tip_le_old (T : LTree) (p : AtomSlots T) (x : T.tree) :
    ¬ tipAtom T p ≤ oldAtom T x :=
  fun h => h

theorem atom_old_lt_tip (T : LTree) (x : T.tree) (p : AtomSlots T) :
    oldAtom T x < tipAtom T p ↔ x ≤ p.val.1 := by
  constructor
  · intro h
    exact (atom_old_le_tip T x p).mp (le_of_lt h)
  · intro h
    exact lt_iff_le_not_ge.mpr
      ⟨(atom_old_le_tip T x p).mpr h, atom_not_tip_le_old T p x⟩

theorem atom_tip_le_tip (T : LTree) (p q : AtomSlots T) :
    tipAtom T p ≤ tipAtom T q ↔ p = q :=
  Iff.rfl

theorem atom_old_inf (T : LTree) (x y : T.tree) :
    oldAtom T (x ⊓ y) = oldAtom T x ⊓ oldAtom T y :=
  rfl

theorem atom_tip_max (T : LTree) (p : AtomSlots T) : IsMax (tipAtom T p) := by
  intro v hv
  rcases atom_base_cases T v with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · exact (atom_not_tip_le_old T p x hv).elim
  · exact (atom_tip_le_tip T q p).mpr ((atom_tip_le_tip T p q).mp hv).symm

theorem atom_old_height (T : LTree) (x : T.tree) :
    atomHeight T (oldAtom T x) = 2 :=
  rfl

theorem atom_tip_height (T : LTree) (p : AtomSlots T) :
    atomHeight T (tipAtom T p) = (if T.label p.val.1 = 1 then 1 else 0) :=
  rfl

theorem atom_tip_height_le (T : LTree) (p : AtomSlots T) :
    atomHeight T (tipAtom T p) ≤ 1 := by
  rw [atom_tip_height]
  split <;> decide

theorem atom_base_one (T : LTree) {v : (atomBase T).tree}
    (hv : (atomBase T).label v = 1) : ∃ p : AtomSlots T, v = tipAtom T p := by
  rcases atom_base_cases T v with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · have hne : (2 : Fin 3) ≠ 1 := by decide
    exact (hne ((atom_old_label T x).symm.trans hv)).elim
  · exact ⟨p, rfl⟩

theorem atom_base_nonzero (T : LTree) (v : (atomBase T).tree) :
    (atomBase T).label v ≠ 0 := by
  intro hv
  rcases atom_base_cases T v with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · have hne : (2 : Fin 3) ≠ 0 := by decide
    exact hne ((atom_old_label T x).symm.trans hv)
  · have hne : (1 : Fin 3) ≠ 0 := by decide
    exact hne ((atom_tip_label T p).symm.trans hv)

theorem atom_base_b_max (T : LTree) (v : (atomBase T).tree)
    (hv : (atomBase T).label v = 1) : IsMax v := by
  obtain ⟨p, rfl⟩ := atom_base_one T hv
  exact atom_tip_max T p

theorem atom_base_b_height (T : LTree) (v : (atomBase T).tree)
    (hv : (atomBase T).label v = 1) : atomHeight T v ≤ 1 := by
  obtain ⟨p, rfl⟩ := atom_base_one T hv
  exact atom_tip_height_le T p

theorem atom_base_c_height (T : LTree) (v : (atomBase T).tree)
    (hv : (atomBase T).label v = 2) : atomHeight T v = 2 := by
  rcases atom_base_cases T v with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · exact atom_old_height T x
  · have hne : (1 : Fin 3) ≠ 2 := by decide
    exact (hne ((atom_tip_label T p).symm.trans hv)).elim

theorem atom_base_height_le (T : LTree) (v : (atomBase T).tree) :
    atomHeight T v ≤ 2 := by
  rcases atom_base_cases T v with ⟨x, rfl⟩ | ⟨p, rfl⟩
  · exact le_of_eq (atom_old_height T x)
  · exact le_trans (atom_tip_height_le T p) (by decide : (1 : ℕ) ≤ 2)

theorem atom_base_card (T : LTree) :
    Nat.card (atomBase T).tree ≤ 3 * Nat.card T.tree := by
  let : Finite T.tree := T.finite
  let : Fintype T.tree := Fintype.ofFinite T.tree
  let : Fintype (AtomSlots T) := atomSlotsFintype T
  have hslots : Fintype.card (AtomSlots T) ≤ Nat.card T.tree * 2 := by
    calc
      Fintype.card (AtomSlots T) ≤ Fintype.card (T.tree × Bool) :=
        Fintype.card_le_of_injective
          (fun p : AtomSlots T => p.val) Subtype.val_injective
      _ = Nat.card T.tree * 2 := by
        rw [Fintype.card_prod, Fintype.card_bool, Nat.card_eq_fintype_card]
  have hcard : Nat.card (atomBase T).tree =
      Nat.card T.tree + Fintype.card (AtomSlots T) :=
    @Leaves.card_grow (bleached T) (AtomSlots T) (atomSlotsFintype T)
      (atomAnchor T) (fun _ => 1)
  omega

theorem atom_shell_card (T : LTree) :
    Nat.card (atomShell T).tree ≤ 9 * Nat.card T.tree := by
  calc
    Nat.card (atomShell T).tree ≤ 3 * Nat.card (atomBase T).tree :=
      short_route_card (atomBase T) (atomHeight T)
    _ ≤ 9 * Nat.card T.tree := by
      have hcard := atom_base_card T
      omega

theorem atom_shell_safe (T : LTree) : RouteSafe (atomShell T) :=
  route_safe_short (atomBase T) (atomHeight T) (atom_base_nonzero T) (atom_base_b_max T)

theorem atom_shell_thin (T : LTree) : ThinB (atomShell T) :=
  thinB_short_route (atomBase T) (atomHeight T) (atom_base_b_max T) (atom_base_b_height T)

theorem atom_shell_weighted_map {T U : LTree}
    (he : Embeds (atomShell T) (atomShell U)) :
    WeightedMap (atomBase T) (atomBase U) (atomHeight T) (atomHeight U) :=
  short_route_weighted_map (atomBase T) (atomBase U) (atomHeight T) (atomHeight U)
    (atom_base_nonzero T) (atom_base_nonzero U)
    (atom_base_c_height T) (atom_base_c_height U)
    (atom_base_b_max T) (atom_base_b_max U)
    (atom_base_height_le T) (atom_base_height_le U) he

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def linearPack (R : LTree → LTree) (T : LTree) : ℕ → List LTree
  | 0 => []
  | k + 1 => linearOut R k T :: linearPack R T k

private theorem linear_pack_length (R : LTree → LTree) (T : LTree) (k : ℕ) :
    (linearPack R T k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (linearPack R T k).length + 1 = k + 1
    rw [ih]

private theorem mem_linear_pack {R : LTree → LTree} {T Y : LTree} {k : ℕ}
    (hY : Y ∈ linearPack R T k) :
    ∃ i : ℕ, i < k ∧ Y = linearOut R i T := by
  induction k with
  | zero =>
    change Y ∈ ([] : List LTree) at hY
    cases hY
  | succ k ih =>
    change Y ∈ linearOut R k T :: linearPack R T k at hY
    rcases List.mem_cons.mp hY with hhead | hrest
    · exact ⟨k, Nat.lt_succ_self k, hhead⟩
    · obtain ⟨i, hi, heq⟩ := ih hrest
      exact ⟨i, lt_trans hi (Nat.lt_succ_self k), heq⟩

private theorem segment_linear_pack {R : LTree → LTree} {T : LTree} {k offset : ℕ}
    (hfit : Nat.card (R T).tree + 3 + k ≤ offset + 1) :
    Segment offset (linearPack R T k) := by
  induction k generalizing offset with
  | zero => exact short_segment_nil offset
  | succ k ih =>
    change Segment offset (linearOut R k T :: linearPack R T k)
    refine segment_cons_iff.mpr ⟨?_, ?_, ?_⟩
    · intro Y hY
      obtain ⟨i, hi, rfl⟩ := mem_linear_pack hY
      exact linear_out_not_embeds (R := R) (T := T) hi
    · rw [linear_out_card]
      omega
    · apply ih
      omega

private theorem segment_nine_stream {R : LTree → LTree} {Good : LTree → Prop}
    (hcard : ∀ T, Good T → Nat.card (R T).tree ≤ 9 * Nat.card T.tree + 12)
    (hreflect : ∀ T U, Good T → Good U → Embeds (R T) (R U) → Embeds T U)
    {n offset : ℕ} {xs : List LTree}
    (hxs : Segment n xs) (hgood : ∀ T ∈ xs, Good T)
    (hoffset : 9 * n + 32 ≤ offset) :
    Segment offset (xs.flatMap (fun T => linearPack R T 9)) := by
  induction xs generalizing n offset with
  | nil => exact short_segment_nil offset
  | cons T xs ih =>
    obtain ⟨hhead, hsize, htail⟩ := segment_cons_iff.mp hxs
    have hT : Good T := hgood T (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ U ∈ xs, Good U := by
      intro U hU
      exact hgood U (List.mem_cons.mpr (Or.inr hU))
    have hfirst : Segment offset (linearPack R T 9) := by
      apply segment_linear_pack
      have hR := hcard T hT
      omega
    have hnextOffset : 9 * (n + 1) + 32 ≤ offset + (linearPack R T 9).length := by
      rw [linear_pack_length]
      omega
    have hnext : Segment (offset + (linearPack R T 9).length)
        (xs.flatMap (fun U => linearPack R U 9)) :=
      ih (n := n + 1) (offset := offset + (linearPack R T 9).length)
        htail hrest hnextOffset
    have hcross : NoCrossEmbeds (linearPack R T 9)
        (xs.flatMap (fun U => linearPack R U 9)) := by
      intro X hX Y hY hXY
      obtain ⟨i, _, rfl⟩ := mem_linear_pack hX
      obtain ⟨U, hU, hYU⟩ := List.mem_flatMap.mp hY
      obtain ⟨j, _, rfl⟩ := mem_linear_pack hYU
      have he : Embeds (R T) (R U) :=
        embeds_of_iterated_unaryC (X := R T) (Y := R U) i j hXY
      exact hhead U hU (hreflect T U hT (hrest U hU) he)
    rw [List.flatMap_cons]
    exact segment_append hfirst hnext hcross

private theorem length_nine_stream (R : LTree → LTree) (xs : List LTree) :
    (xs.flatMap (fun T => linearPack R T 9)).length = 9 * xs.length := by
  induction xs with
  | nil => rfl
  | cons T xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, linear_pack_length R T 9]
    change 9 + (xs.flatMap (fun U => linearPack R U 9)).length = 9 * (xs.length + 1)
    omega

theorem long_conclusion_of_nine {R : LTree → LTree} {Good : LTree → Prop}
    (hsafe : ∀ T, Good T → RouteSafe (R T))
    (hcard : ∀ T, Good T → Nat.card (R T).tree ≤ 9 * Nat.card T.tree + 12)
    (hreflect : ∀ T U, Good T → Good U → Embeds (R T) (R U) → Embeds T U)
    {tail : List LTree} (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hgood : ∀ T ∈ tail.drop 2, Good T) : LongConclusion tail := by
  have hfirst : Segment 0 (firstTree :: secondTree 2 :: tail) :=
    (segment_zero_iff_bad _).mpr hbad
  have hsecond : Segment 1 (secondTree 2 :: tail) := (segment_cons_iff.mp hfirst).2.2
  have htail : Segment 2 tail := (segment_cons_iff.mp hsecond).2.2
  have hdrop : Segment 4 (tail.drop 2) := by
    cases tail with
    | nil => exact short_segment_nil 4
    | cons T ts =>
      cases ts with
      | nil => exact short_segment_nil 4
      | cons U us =>
        have hrest : Segment 3 (U :: us) := (segment_cons_iff.mp htail).2.2
        exact (segment_cons_iff.mp hrest).2.2
  have hpadding : 48 ≤ padding.length := by
    calc
      48 ≤ (10 : ℕ) ^ 60 := by norm_num
      _ ≤ padding.length := padding_length_ge
  have hoffset : 9 * 4 + 32 ≤ 20 + padding.length := by
    change 20 + 48 ≤ 20 + padding.length
    exact Nat.add_le_add_left hpadding 20
  let encoded : List LTree := (tail.drop 2).flatMap (fun T => linearPack R T 9)
  have hsegment : Segment (20 + padding.length) encoded :=
    segment_nine_stream hcard hreflect hdrop hgood hoffset
  have hout (T : LTree) (hT : Good T) (i : ℕ) : RouteSafe (linearOut R i T) := by
    induction i with
    | zero => exact route_safe_wrap (route_safe_unary (hsafe T hT))
    | succ _ ih =>
      unfold linearOut
      rw [Function.iterate_succ_apply']
      exact route_safe_unary ih
  have hencodedSafe : ∀ Y ∈ encoded, RouteSafe Y := by
    intro Y hY
    change Y ∈ (tail.drop 2).flatMap (fun T => linearPack R T 9) at hY
    obtain ⟨T, hT, hYT⟩ := List.mem_flatMap.mp hY
    obtain ⟨i, _, rfl⟩ := mem_linear_pack hYT
    exact hout T (hgood T hT) i
  unfold LongConclusion
  refine ⟨encoded, hsegment, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact (hencodedSafe y hy).2.1
  · intro y hy
    exact (hencodedSafe y hy).1
  · intro y hy
    exact (hencodedSafe y hy).2.2
  · change tail.length - (17 + padding.length) ≤
      ((tail.drop 2).flatMap (fun T => linearPack R T 9)).length
    rw [length_nine_stream, List.length_drop]
    have hlen (p : ℕ) : tail.length - (17 + p) ≤ 9 * (tail.length - 2) := by
      omega
    exact hlen padding.length

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def SingleRegion (T : LTree) : Prop :=
  (∀ x : T.tree, T.label x = 2) ∨ ∃ r : T.tree, Apex T r

def NoMixedFork (T : LTree) : Prop :=
  ∀ x y : T.tree, T.label x = 1 → T.label y = 1 →
    T.label (x ⊓ y) ≠ 2

private theorem single_region_color_cases (i : Fin 3) :
    i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

theorem single_region_of_no_mixed_fork {T : LTree}
    (hT : MixedTail T) (hfork : NoMixedFork T) : SingleRegion T := by
  classical
  unfold SingleRegion
  by_cases hex : ∃ x : T.tree, T.label x = 1
  · obtain ⟨x, hx⟩ := hex
    let r : T.tree := coreOf T x
    have hrkeep : Keep T r := core_keep T x
    have hr : T.label r = 1 := by
      rcases core_eq_or_b T x with heq | hlabel
      · exact (congrArg T.label heq).trans hx
      · exact hlabel
    have hrle (y : T.tree) (hy : T.label y = 1) : r ≤ y := by
      have hmeet : T.label (r ⊓ y) = 1 := by
        rcases single_region_color_cases (T.label (r ⊓ y)) with hzero | hone | htwo
        · exact (hT.1 (r ⊓ y) hzero).elim
        · exact hone
        · exact (hfork r y hr hy htwo).elim
      rcases lt_or_eq_of_le (inf_le_left : r ⊓ y ≤ r) with hlt | heq
      · exact (hrkeep (r ⊓ y) hlt hmeet).elim
      · exact le_trans (le_of_eq heq.symm) inf_le_right
    refine Or.inr ⟨r, ⟨?_, ?_⟩⟩
    · intro y
      refine ⟨hrle y, ?_⟩
      intro hy
      rcases lt_or_eq_of_le hy with hlt | heq
      · exact hT.2 r y hr hlt
      · exact (congrArg T.label heq.symm).trans hr
    · intro y hy
      rcases single_region_color_cases (T.label y) with hzero | hone | htwo
      · exact (hT.1 y hzero).elim
      · exact (hy (hrle y hone)).elim
      · exact htwo
  · refine Or.inl ?_
    intro y
    rcases single_region_color_cases (T.label y) with hzero | hone | htwo
    · exact (hT.1 y hzero).elim
    · exact (hex ⟨y, hone⟩).elim
    · exact htwo

def MixedForkTemplate (P : LTree) : Prop :=
  ∃ u v w : P.tree,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∀ z : P.tree, z = u ∨ z = v ∨ z = w) ∧
      P.label u = 2 ∧ P.label v = 1 ∧ P.label w = 1 ∧ u = v ⊓ w

theorem no_mixed_fork_of_forbidden {P T : LTree}
    (hP : MixedForkTemplate P) (hno : ¬ Embeds P T) : NoMixedFork T := by
  classical
  unfold MixedForkTemplate at hP
  obtain ⟨u, v, w, huv, huw, hvw, hall, hu, hv, hw, hroot⟩ := hP
  intro x y hx hy hxy
  let a : T.tree := x ⊓ y
  have ha : T.label a = 2 := hxy
  have hne : (2 : Fin 3) ≠ 1 := by decide
  have hax : a ≠ x := by
    intro h
    exact hne (ha.symm.trans ((congrArg T.label h).trans hx))
  have hay : a ≠ y := by
    intro h
    exact hne (ha.symm.trans ((congrArg T.label h).trans hy))
  have hxyne : x ≠ y := by
    intro h
    apply hax
    change x ⊓ y = x
    rw [← h, inf_idem]
  let f (z : P.tree) : T.tree := if z = u then a else if z = v then x else y
  have fu : f u = a := by simp [f]
  have fv : f v = x := by simp [f, huv.symm]
  have fw : f w = y := by simp [f, huw.symm, hvw.symm]
  let g (z : T.tree) : P.tree := if z = a then u else if z = x then v else w
  have ga : g a = u := by simp [g]
  have gx : g x = v := by simp [g, hax.symm]
  have gy : g y = w := by simp [g, hay.symm, hxyne.symm]
  have hleft : Function.LeftInverse g f := by
    intro z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, ga]
    · rw [hz, fv, gx]
    · rw [hz, fw, gy]
  have huvle : u ≤ v := le_trans (le_of_eq hroot) inf_le_left
  have huwle : u ≤ w := le_trans (le_of_eq hroot) inf_le_right
  have haxle : a ≤ x := inf_le_left
  have hayle : a ≤ y := inf_le_right
  have hmeetUV : f (u ⊓ v) = f u ⊓ f v := by
    rw [inf_eq_left.mpr huvle, fu, fv, inf_eq_left.mpr haxle]
  have hmeetUW : f (u ⊓ w) = f u ⊓ f w := by
    rw [inf_eq_left.mpr huwle, fu, fw, inf_eq_left.mpr hayle]
  have hmeetVW : f (v ⊓ w) = f v ⊓ f w := by
    rw [← hroot, fu, fv, fw]
  have hswap (s t : P.tree) (h : f (s ⊓ t) = f s ⊓ f t) :
      f (t ⊓ s) = f t ⊓ f s := by
    calc
      f (t ⊓ s) = f (s ⊓ t) := congrArg f (inf_comm t s)
      _ = f s ⊓ f t := h
      _ = f t ⊓ f s := inf_comm _ _
  apply hno
  refine ⟨⟨f, hleft.injective⟩, ?_, ?_⟩
  · intro z
    change T.label (f z) = P.label z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, hu, ha]
    · rw [hz, fv, hv, hx]
    · rw [hz, fw, hw, hy]
  · intro s t
    change f (s ⊓ t) = f s ⊓ f t
    rcases hall s with hs | hs | hs <;> rcases hall t with ht | ht | ht <;>
      subst s <;> subst t
    · simp only [inf_idem]
    · exact hmeetUV
    · exact hmeetUW
    · exact hswap u v hmeetUV
    · simp only [inf_idem]
    · exact hmeetVW
    · exact hswap u w hmeetUW
    · exact hswap v w hmeetVW
    · simp only [inf_idem]

theorem single_region_of_bad_mixed_fork_prefix {P T : LTree} {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: tail))
    (hP : MixedForkTemplate P) (hT : T ∈ tail) : SingleRegion T := by
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  have havoidP := (List.pairwise_cons.mp hafterSecond).1
  have hmem : T ∈ P :: tail := List.mem_cons.mpr (Or.inr hT)
  exact single_region_of_no_mixed_fork (mixed_tail_of_bad hbad hmem)
    (no_mixed_fork_of_forbidden hP (havoidP T hT))

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

theorem atom_shell_reflect {T U : LTree}
    (sourceNonzero : ∀ x : T.tree, T.label x ≠ 0)
    (he : Embeds (atomShell T) (atomShell U)) :
    ∃ g : T.tree ↪ U.tree,
      (∀ x y : T.tree, g (x ⊓ y) = g x ⊓ g y) ∧
        ∀ x : T.tree, RootAtom T x →
          RootAtom U (g x) ∧ U.label (g x) = T.label x := by
  classical
  obtain ⟨e, hlabel, hinf, hweight⟩ := atom_shell_weighted_map he
  have oldHit (x : T.tree) : ∃ y : U.tree, e (oldAtom T x) = oldAtom U y := by
    have hl : (atomBase U).label (e (oldAtom T x)) = 2 :=
      (hlabel (oldAtom T x)).trans (atom_old_label T x)
    rcases atom_base_cases U (e (oldAtom T x)) with ⟨y, hy⟩ | ⟨p, hp⟩
    · exact ⟨y, hy⟩
    · rw [hp, atom_tip_label U p] at hl
      exact ((by decide : (1 : Fin 3) ≠ 2) hl).elim
  let oldImage : T.tree → U.tree := fun x => Classical.choose (oldHit x)
  have oldImageEq (x : T.tree) : e (oldAtom T x) = oldAtom U (oldImage x) :=
    Classical.choose_spec (oldHit x)
  let g : T.tree ↪ U.tree :=
    ⟨oldImage, by
      intro x y h
      apply (oldAtom T).injective
      apply e.injective
      exact (oldImageEq x).trans
        ((congrArg (fun v : U.tree => oldAtom U v) h).trans (oldImageEq y).symm)⟩
  have hg (x : T.tree) : e (oldAtom T x) = oldAtom U (g x) := oldImageEq x
  have hgInf (x y : T.tree) : g (x ⊓ y) = g x ⊓ g y := by
    apply (oldAtom U).injective
    calc
      oldAtom U (g (x ⊓ y)) = e (oldAtom T (x ⊓ y)) := (hg (x ⊓ y)).symm
      _ = e (oldAtom T x) ⊓ e (oldAtom T y) := by
        rw [atom_old_inf T x y, hinf]
      _ = oldAtom U (g x) ⊓ oldAtom U (g y) := by
        rw [hg x, hg y]
      _ = oldAtom U (g x ⊓ g y) := (atom_old_inf U (g x) (g y)).symm
  have tipHit (p : AtomSlots T) : ∃ q : AtomSlots U, e (tipAtom T p) = tipAtom U q :=
    atom_base_one U ((hlabel (tipAtom T p)).trans (atom_tip_label T p))
  let tipImage : AtomSlots T → AtomSlots U := fun p => Classical.choose (tipHit p)
  have tipImageEq (p : AtomSlots T) : e (tipAtom T p) = tipAtom U (tipImage p) :=
    Classical.choose_spec (tipHit p)
  let f : AtomSlots T ↪ AtomSlots U :=
    ⟨tipImage, by
      intro p q h
      apply (tipAtom T).injective
      apply e.injective
      exact (tipImageEq p).trans
        ((congrArg (fun s : AtomSlots U => tipAtom U s) h).trans (tipImageEq q).symm)⟩
  have hf (p : AtomSlots T) : e (tipAtom T p) = tipAtom U (f p) := tipImageEq p
  have anchorEq (p : AtomSlots T) : g p.val.1 = (f p).val.1 := by
    have hp : oldAtom T p.val.1 ≤ tipAtom T p :=
      (atom_old_le_tip T p.val.1 p).mpr le_rfl
    have hm : e (oldAtom T p.val.1) ≤ e (tipAtom T p) :=
      (Worker.map_le_iff (S := atomBase T) (T := atomBase U) e hinf).mpr hp
    rw [hg p.val.1, hf p] at hm
    have hle : g p.val.1 ≤ (f p).val.1 :=
      (atom_old_le_tip U (g p.val.1) (f p)).mp hm
    have hlt : g (⊥ : T.tree) < g p.val.1 :=
      (Worker.map_lt_iff (S := T) (T := U) g hgInf).mpr p.property.1.1
    have hpos : (⊥ : U.tree) < g p.val.1 := lt_of_le_of_lt bot_le hlt
    by_contra hne
    exact (ne_of_gt hpos) ((f p).property.1.2 _ (lt_of_le_of_ne hle hne))
  refine ⟨g, hgInf, ?_⟩
  intro x hx
  let p : AtomSlots T := ⟨(x, false), hx, Or.inl rfl⟩
  have hp : g x = (f p).val.1 := anchorEq p
  constructor
  · rw [hp]
    exact (f p).property.1
  · have colorCases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> decide
    rcases colorCases (T.label x) with hz | hb | hc
    · exact (sourceNonzero x hz).elim
    · have hw : (if T.label x = 1 then 1 else 0 : ℕ) ≤
          (if U.label (f p).val.1 = 1 then 1 else 0) := by
        have h := hweight (tipAtom T p) (atom_tip_label T p)
        rw [hf p, atom_tip_height T p, atom_tip_height U (f p)] at h
        exact h
      have ht : U.label (f p).val.1 = 1 := by
        by_contra h
        rw [if_pos hb, if_neg h] at hw
        exact (by decide : ¬ ((1 : ℕ) ≤ 0)) hw
      exact (congrArg U.label hp).trans (ht.trans hb.symm)
    · let q : AtomSlots T := ⟨(x, true), hx, Or.inr hc⟩
      have hq : g x = (f q).val.1 := anchorEq q
      have hpq : p ≠ q := by
        intro h
        have hbool : false = true := congrArg (fun s : AtomSlots T => s.val.2) h
        cases hbool
      have ht : U.label (g x) = 2 := by
        by_contra h
        have slotFalse (s : AtomSlots U) (hs : g x = s.val.1) : s.val.2 = false := by
          rcases s.property.2 with hfals | htwo
          · exact hfals
          · exact (h ((congrArg U.label hs).trans htwo)).elim
        have hval : (f p).val = (f q).val :=
          Prod.ext (hp.symm.trans hq)
            ((slotFalse (f p) hp).trans (slotFalse (f q) hq).symm)
        exact hpq (f.injective (Subtype.ext hval))
      exact ht.trans hc.symm

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

theorem single_not_embeds_thin {S T : LTree} (hS : IsSingle S) (hT : ThinB T) :
    ¬ Embeds S T := by
  rintro ⟨f, hl, hi⟩
  obtain ⟨b, hb, _, u, v, hbu, huv⟩ := hS
  exact hT (f b) (f u) (f v) ((hl b).trans hb)
    ((Worker.map_lt_iff (S := S) (T := T) f hi).2 hbu)
    ((Worker.map_lt_iff (S := S) (T := T) f hi).2 huv)

theorem two_b_not_embeds_single {S T : LTree}
    (hS : ∃ x y : S.tree, S.label x = 1 ∧ S.label y = 1 ∧ x ≠ y)
    (hT : IsSingle T) : ¬ Embeds S T := by
  rintro ⟨f, hl, _⟩
  obtain ⟨x, y, hx, hy, hne⟩ := hS
  obtain ⟨b, _, hunique, _⟩ := hT
  have hfx : f x = b := hunique (f x) ((hl x).trans hx)
  have hfy : f y = b := hunique (f y) ((hl y).trans hy)
  exact hne (f.injective (hfx.trans hfy.symm))

noncomputable def regionCode (T : LTree) : LTree := by
  classical
  exact if hr : ∃ r : T.tree, Apex T r then twin T (Classical.choose hr) else paleCode T

private theorem embeds_of_pale_code_two {T U : LTree}
    (hT : ∀ x : T.tree, T.label x = 2)
    (hU : ∀ x : U.tree, U.label x = 2)
    (he : Embeds (paleCode T) (paleCode U)) : Embeds T U := by
  obtain ⟨f, hl, hi, _⟩ :=
    short_route_weighted_map (pale T) (pale U) (fun _ => 2) (fun _ => 2)
      (pale_nonzero T) (pale_nonzero U)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (pale_one_max T) (pale_one_max U)
      (fun _ => le_rfl) (fun _ => le_rfl) he
  have hw : Embeds (wrapK (bleached T)) (wrapK (bleached U)) := ⟨f, hl, hi⟩
  obtain ⟨g, _, hg⟩ :=
    embeds_of_wrapK (R := bleached T) (S := bleached U) rfl hw
  refine ⟨g, ?_, hg⟩
  intro x
  exact (hU (g x)).trans (hT x).symm

theorem region_code_safe (T : LTree) : RouteSafe (regionCode T) := by
  classical
  by_cases hr : ∃ r : T.tree, Apex T r
  · rw [regionCode, dif_pos hr]
    exact twin_route_safe T (Classical.choose hr)
  · rw [regionCode, dif_neg hr]
    exact pale_code_safe T

theorem region_code_card (T : LTree) :
    Nat.card (regionCode T).tree ≤ 3 * Nat.card T.tree + 6 := by
  classical
  by_cases hr : ∃ r : T.tree, Apex T r
  · rw [regionCode, dif_pos hr, card_twin]
    omega
  · rw [regionCode, dif_neg hr]
    exact pale_code_card T

theorem embeds_of_region_code {T U : LTree} (hT : SingleRegion T) (hU : SingleRegion U)
    (he : Embeds (regionCode T) (regionCode U)) : Embeds T U := by
  classical
  by_cases hr : ∃ r : T.tree, Apex T r <;>
    by_cases hs : ∃ s : U.tree, Apex U s
  · simp only [regionCode, dif_pos hr, dif_pos hs] at he
    let r : T.tree := Classical.choose hr
    let s : U.tree := Classical.choose hs
    have hTr : Apex T r := Classical.choose_spec hr
    have hUs : Apex U s := Classical.choose_spec hs
    exact embeds_of_twin hTr hUs he
  · simp only [regionCode, dif_pos hr, dif_neg hs] at he
    exact (two_b_not_embeds_single (twin_two_b T (Classical.choose hr))
      (pale_code_single U) he).elim
  · simp only [regionCode, dif_neg hr, dif_pos hs] at he
    exact (single_not_embeds_thin (pale_code_single T)
      (twin_thin U (Classical.choose hs)) he).elim
  · simp only [regionCode, dif_neg hr, dif_neg hs] at he
    exact embeds_of_pale_code_two (Or.resolve_right hT hr) (Or.resolve_right hU hs) he

def RegionDomain (tail : List LTree) : Prop :=
  ∀ T ∈ tail.drop 2, SingleRegion T

theorem long_conclusion_of_region {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hdomain : RegionDomain tail) : LongConclusion tail := by
  exact long_conclusion_of_linear_stream (R := regionCode) (Good := SingleRegion)
    (fun T _ => region_code_safe T)
    (fun T _ => region_code_card T)
    (fun _ _ hT hU he => embeds_of_region_code hT hU he)
    hbad hdomain

theorem long_conclusion_of_mixed_fork {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hP : MixedForkTemplate P) : LongConclusion (P :: Q :: xs) := by
  refine long_conclusion_of_region hbad ?_
  change ∀ T ∈ xs, SingleRegion T
  intro T hT
  exact single_region_of_bad_mixed_fork_prefix hbad hP
    (List.mem_cons.mpr (Or.inr hT))

theorem no_joint_after_region
    (pending : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      ¬ ShortDomain tail → ¬ CappedDomain tail → ¬ RegionDomain tail →
      ShortConclusion tail ∨ LongConclusion tail) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  refine no_joint_after_typed ?_
  intro tail hbad hlarge hwitness hshort hcapped
  classical
  by_cases hregion : RegionDomain tail
  · exact Or.inr (long_conclusion_of_region hbad hregion)
  · exact pending tail hbad hlarge hwitness hshort hcapped hregion

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

def BranchMono (T : LTree) : Prop :=
  T.label (⊥ : T.tree) = 2 ∧
    (∀ x : T.tree, T.label x ≠ 0) ∧
      ∀ x y : T.tree, (⊥ : T.tree) < x → x ≤ y → T.label y = T.label x

theorem branch_atom_below (T : LTree) {x : T.tree} (hx : (⊥ : T.tree) < x) :
    ∃ a : T.tree, RootAtom T a ∧ a ≤ x := by
  classical
  let : Finite T.tree := T.finite
  refine (skeletonFiniteWellFounded T.tree).induction
    (C := fun v : T.tree => (⊥ : T.tree) < v →
      ∃ a : T.tree, RootAtom T a ∧ a ≤ v) x ?_ hx
  intro v ih hv
  by_cases hatom : RootAtom T v
  · exact ⟨v, hatom, le_rfl⟩
  · have hsmaller : ∃ y : T.tree, y < v ∧ y ≠ ⊥ := by
      by_contra hnone
      apply hatom
      refine ⟨hv, ?_⟩
      intro y hyv
      by_contra hy
      exact hnone ⟨y, hyv, hy⟩
    obtain ⟨y, hyv, hy⟩ := hsmaller
    have hypos : (⊥ : T.tree) < y := lt_of_le_of_ne bot_le hy.symm
    obtain ⟨a, ha, hay⟩ := ih y hyv hypos
    exact ⟨a, ha, le_trans hay hyv.le⟩

theorem embeds_of_atom_shell {T U : LTree} (hT : BranchMono T) (hU : BranchMono U)
    (he : Embeds (atomShell T) (atomShell U)) : Embeds T U := by
  classical
  by_cases hpos : ∃ x : T.tree, (⊥ : T.tree) < x
  · obtain ⟨g, hmeet, hatom⟩ := atom_shell_reflect hT.2.1 he
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨a, ha, _⟩ := branch_atom_below T hx
    have hbot : g (⊥ : T.tree) = (⊥ : U.tree) :=
      (hatom a ha).1.2 _ ((Worker.map_lt_iff (S := T) (T := U) g hmeet).2 ha.1)
    refine ⟨g, ?_, hmeet⟩
    intro y
    rcases lt_or_eq_of_le (bot_le : (⊥ : T.tree) ≤ y) with hy | hy
    · obtain ⟨b, hb, hby⟩ := branch_atom_below T hy
      obtain ⟨hgb, hlabel⟩ := hatom b hb
      have hgle : g b ≤ g y :=
        (Worker.map_le_iff (S := T) (T := U) g hmeet).2 hby
      exact (hU.2.2 (g b) (g y) hgb.1 hgle).trans
        (hlabel.trans (hT.2.2 b y hb.1 hby).symm)
    · rw [← hy, hbot, hU.1, hT.1]
  · have hall (x : T.tree) : x = (⊥ : T.tree) := by
      rcases lt_or_eq_of_le (bot_le : (⊥ : T.tree) ≤ x) with hx | hx
      · exact (hpos ⟨x, hx⟩).elim
      · exact hx.symm
    let f : T.tree ↪ U.tree := ⟨fun _ => ⊥, by
      intro x y _
      exact (hall x).trans (hall y).symm⟩
    refine ⟨f, ?_, ?_⟩
    · intro x
      change U.label (⊥ : U.tree) = T.label x
      rw [hall x, hU.1, hT.1]
    · intro x y
      change (⊥ : U.tree) = ⊥ ⊓ ⊥
      rw [inf_idem]

def BranchType (T : LTree) : Prop :=
  (∀ v : T.tree, T.label v = 1) ∨ BranchMono T

def MixedChainTemplate (P : LTree) : Prop :=
  ∃ u v w : P.tree,
    u < v ∧ v < w ∧
      (∀ z : P.tree, z = u ∨ z = v ∨ z = w) ∧
        P.label u = 2 ∧ P.label v = 2 ∧ P.label w = 1

theorem no_mixed_chain_of_forbidden {P T : LTree}
    (hP : MixedChainTemplate P) (hno : ¬ Embeds P T)
    {a b c : T.tree} (hab : a < b) (hbc : b < c)
    (ha : T.label a = 2) (hb : T.label b = 2) (hc : T.label c = 1) : False := by
  classical
  obtain ⟨u, v, w, huv, hvw, hall, hu, hv, hw⟩ := hP
  have huw : u < w := lt_trans huv hvw
  have hac : a < c := lt_trans hab hbc
  let f (z : P.tree) : T.tree := if z = u then a else if z = v then b else c
  have fu : f u = a := by simp [f]
  have fv : f v = b := by simp [f, ne_of_gt huv]
  have fw : f w = c := by simp [f, ne_of_gt huw, ne_of_gt hvw]
  let g (z : T.tree) : P.tree := if z = a then u else if z = b then v else w
  have ga : g a = u := by simp [g]
  have gb : g b = v := by simp [g, ne_of_gt hab]
  have gc : g c = w := by simp [g, ne_of_gt hac, ne_of_gt hbc]
  have hleft : Function.LeftInverse g f := by
    intro z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, ga]
    · rw [hz, fv, gb]
    · rw [hz, fw, gc]
  apply hno
  refine ⟨⟨f, hleft.injective⟩, ?_, ?_⟩
  · intro z
    change T.label (f z) = P.label z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, ha, hu]
    · rw [hz, fv, hb, hv]
    · rw [hz, fw, hc, hw]
  · intro s t
    change f (s ⊓ t) = f s ⊓ f t
    rcases hall s with hs | hs | hs <;> rcases hall t with ht | ht | ht
    · simp only [hs, ht, inf_idem]
    · rw [hs, ht, inf_eq_left.mpr huv.le, fu, fv, inf_eq_left.mpr hab.le]
    · rw [hs, ht, inf_eq_left.mpr huw.le, fu, fw, inf_eq_left.mpr hac.le]
    · rw [hs, ht, inf_eq_right.mpr huv.le, fv, fu, inf_eq_right.mpr hab.le]
    · simp only [hs, ht, inf_idem]
    · rw [hs, ht, inf_eq_left.mpr hvw.le, fv, fw, inf_eq_left.mpr hbc.le]
    · rw [hs, ht, inf_eq_right.mpr huw.le, fw, fu, inf_eq_right.mpr hac.le]
    · rw [hs, ht, inf_eq_right.mpr hvw.le, fw, fv, inf_eq_right.mpr hbc.le]
    · simp only [hs, ht, inf_idem]

theorem branch_type_of_forbidden_chain {P T : LTree}
    (hT : MixedTail T) (hP : MixedChainTemplate P) (hno : ¬ Embeds P T) :
    BranchType T := by
  rcases pure_or_root_two hT with hpure | hroot
  · exact Or.inl hpure
  · refine Or.inr ⟨hroot, hT.1, ?_⟩
    intro x y hx hxy
    rcases lt_or_eq_of_le hxy with hlt | heq
    · have hcolor (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
        fin_cases i <;> decide
      rcases hcolor (T.label x) with hxzero | hxone | hxtwo
      · exact (hT.1 x hxzero).elim
      · exact (hT.2 x y hxone hlt).trans hxone.symm
      · rcases hcolor (T.label y) with hyzero | hyone | hytwo
        · exact (hT.1 y hyzero).elim
        · exact (no_mixed_chain_of_forbidden hP hno hx hlt hroot hxtwo hyone).elim
        · exact hytwo.trans hxtwo.symm
    · exact congrArg T.label heq.symm

theorem branch_type_of_bad_chain_prefix {P T : LTree} {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: tail))
    (hP : MixedChainTemplate P) (hT : T ∈ tail) : BranchType T := by
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  have havoidP := (List.pairwise_cons.mp hafterSecond).1
  have hmem : T ∈ P :: tail := List.mem_cons.mpr (Or.inr hT)
  exact branch_type_of_forbidden_chain (mixed_tail_of_bad hbad hmem) hP (havoidP T hT)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable def branchMarked (T : LTree) : LTree :=
  wrapK (wrapK (unaryC (atomShell T)))

theorem branch_marked_card (T : LTree) :
    Nat.card (branchMarked T).tree ≤ 9 * Nat.card T.tree + 5 := by
  unfold branchMarked
  rw [card_wrapK, card_wrapK, card_unaryC]
  have hcard := atom_shell_card T
  omega

theorem branch_marked_safe (T : LTree) : RouteSafe (branchMarked T) :=
  route_safe_wrap (route_safe_wrap (route_safe_unary (atom_shell_safe T)))

theorem branch_marked_thin (T : LTree) : ThinB (branchMarked T) :=
  thinB_wrapK (thinB_wrapK (thinB_unaryC (atom_shell_thin T)))

theorem branch_marked_two_b (T : LTree) :
    ∃ x y : (branchMarked T).tree, (branchMarked T).label x = 1 ∧
      (branchMarked T).label y = 1 ∧ x ≠ y := by
  let R : LTree := unaryC (atomShell T)
  have hne : (KNode.tip : KNode (wrapK R)) ≠
      KNode.body (T := wrapK R) (KNode.tip : KNode R) := by
    intro he
    cases he
  exact ⟨(KNode.tip : KNode (wrapK R)),
    KNode.body (T := wrapK R) (KNode.tip : KNode R), rfl, rfl, hne⟩

theorem embeds_of_branch_marked {T U : LTree} (hT : BranchMono T) (hU : BranchMono U)
    (he : Embeds (branchMarked T) (branchMarked U)) : Embeds T U := by
  change Embeds (wrapK (wrapK (unaryC (atomShell T))))
    (wrapK (wrapK (unaryC (atomShell U)))) at he
  have hroot : (wrapK (unaryC (atomShell T))).label ⊥ = 2 := rfl
  have hwrap : Embeds (wrapK (unaryC (atomShell T))) (wrapK (unaryC (atomShell U))) :=
    embeds_of_wrapK hroot he
  have hunary : Embeds (unaryC (atomShell T)) (unaryC (atomShell U)) :=
    embeds_of_wrapK (label_unaryC_root (atomShell T)) hwrap
  exact embeds_of_atom_shell hT hU (embeds_of_unaryC hunary)

noncomputable def branchCode (T : LTree) : LTree := by
  classical
  exact if (∀ x : T.tree, T.label x = 1) then paleCode T else branchMarked T

theorem branch_code_safe (T : LTree) : RouteSafe (branchCode T) := by
  classical
  by_cases hp : ∀ x : T.tree, T.label x = 1
  · rw [branchCode, if_pos hp]
    exact pale_code_safe T
  · rw [branchCode, if_neg hp]
    exact branch_marked_safe T

theorem branch_code_card (T : LTree) :
    Nat.card (branchCode T).tree ≤ 9 * Nat.card T.tree + 12 := by
  classical
  by_cases hp : ∀ x : T.tree, T.label x = 1
  · rw [branchCode, if_pos hp]
    have hcard := pale_code_card T
    omega
  · rw [branchCode, if_neg hp]
    have hcard := branch_marked_card T
    omega

theorem embeds_of_branch_code {T U : LTree} (hT : BranchType T) (hU : BranchType U)
    (he : Embeds (branchCode T) (branchCode U)) : Embeds T U := by
  classical
  by_cases hp : ∀ x : T.tree, T.label x = 1 <;>
    by_cases hq : ∀ y : U.tree, U.label y = 1
  · simp only [branchCode, if_pos hp, if_pos hq] at he
    exact embeds_of_pale_code hp hq he
  · simp only [branchCode, if_pos hp, if_neg hq] at he
    exact (single_not_embeds_thin (pale_code_single T) (branch_marked_thin U) he).elim
  · simp only [branchCode, if_neg hp, if_pos hq] at he
    exact (two_b_not_embeds_single (branch_marked_two_b T) (pale_code_single U) he).elim
  · simp only [branchCode, if_neg hp, if_neg hq] at he
    exact embeds_of_branch_marked (Or.resolve_left hT hp) (Or.resolve_left hU hq) he

def BranchDomain (tail : List LTree) : Prop :=
  ∀ T ∈ tail.drop 2, BranchType T

theorem long_conclusion_of_branch {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hdomain : BranchDomain tail) : LongConclusion tail := by
  exact long_conclusion_of_nine (R := branchCode) (Good := BranchType)
    (fun T _ => branch_code_safe T)
    (fun T _ => branch_code_card T)
    (fun _ _ hT hU he => embeds_of_branch_code hT hU he)
    hbad hdomain

theorem long_conclusion_of_mixed_chain {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hP : MixedChainTemplate P) : LongConclusion (P :: Q :: xs) := by
  refine long_conclusion_of_branch hbad ?_
  change ∀ T ∈ xs, BranchType T
  intro T hT
  exact branch_type_of_bad_chain_prefix hbad hP (List.mem_cons.mpr (Or.inr hT))

theorem no_joint_after_branch
    (pending : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      ¬ ShortDomain tail → ¬ CappedDomain tail → ¬ RegionDomain tail →
      ¬ BranchDomain tail → ShortConclusion tail ∨ LongConclusion tail) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  refine no_joint_after_region ?_
  intro tail hbad hlarge hwitness hshort hcapped hregion
  classical
  by_cases hbranch : BranchDomain tail
  · exact Or.inr (long_conclusion_of_branch hbad hbranch)
  · exact pending tail hbad hlarge hwitness hshort hcapped hregion hbranch

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

theorem shallow_label_of_b_ancestor {U : LTree} (hU : MixedTail U)
    {r x : U.tree} (hr : U.label r = 1) (hrx : r ≤ x) : U.label x = 1 := by
  rcases lt_or_eq_of_le hrx with hlt | heq
  · exact hU.2 r x hr hlt
  · exact (congrArg U.label heq.symm).trans hr

theorem shallow_pure_or_root_two {T : LTree} (hT : MixedTail T) :
    (∀ v : T.tree, T.label v = 1) ∨ T.label (⊥ : T.tree) = 2 := by
  have hcolors (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  rcases hcolors (T.label (⊥ : T.tree)) with hz | hb | hc
  · exact (hT.1 (⊥ : T.tree) hz).elim
  · exact Or.inl (fun v => shallow_label_of_b_ancestor hT hb
      (show (⊥ : T.tree) ≤ v from bot_le))
  · exact Or.inr hc

def Shallow (T : LTree) : Prop :=
  T.label (⊥ : T.tree) = 2 ∧
    (∀ x : T.tree, T.label x ≠ 0) ∧
      ∀ x y : T.tree, (⊥ : T.tree) < x → x < y → T.label y = 1

theorem embeds_of_shallow_atom_shell {T U : LTree} (hT : Shallow T) (hU : Shallow U)
    (he : Embeds (atomShell T) (atomShell U)) : Embeds T U := by
  classical
  by_cases hpos : ∃ x : T.tree, (⊥ : T.tree) < x
  · obtain ⟨g, hmeet, hatom⟩ := atom_shell_reflect hT.2.1 he
    obtain ⟨x, hx⟩ := hpos
    obtain ⟨a, ha, _⟩ := branch_atom_below T hx
    have hbot : g (⊥ : T.tree) = (⊥ : U.tree) :=
      (hatom a ha).1.2 _ ((Worker.map_lt_iff (S := T) (T := U) g hmeet).2 ha.1)
    refine ⟨g, ?_, hmeet⟩
    intro y
    rcases lt_or_eq_of_le (bot_le : (⊥ : T.tree) ≤ y) with hy | hy
    · obtain ⟨b, hb, hby⟩ := branch_atom_below T hy
      obtain ⟨hgb, hlabel⟩ := hatom b hb
      rcases lt_or_eq_of_le hby with hlt | heq
      · have hgl : g b < g y :=
          (Worker.map_lt_iff (S := T) (T := U) g hmeet).2 hlt
        exact (hU.2.2 (g b) (g y) hgb.1 hgl).trans (hT.2.2 b y hb.1 hlt).symm
      · rw [← heq]
        exact hlabel
    · rw [← hy, hbot, hU.1, hT.1]
  · have hall (x : T.tree) : x = (⊥ : T.tree) := by
      rcases lt_or_eq_of_le (bot_le : (⊥ : T.tree) ≤ x) with hx | hx
      · exact (hpos ⟨x, hx⟩).elim
      · exact hx.symm
    let f : T.tree ↪ U.tree := ⟨fun _ => ⊥, by
      intro x y _
      exact (hall x).trans (hall y).symm⟩
    refine ⟨f, ?_, ?_⟩
    · intro x
      change U.label (⊥ : U.tree) = T.label x
      rw [hall x, hU.1, hT.1]
    · intro x y
      change (⊥ : U.tree) = ⊥ ⊓ ⊥
      rw [inf_idem]

def ShallowType (T : LTree) : Prop :=
  (∀ v : T.tree, T.label v = 1) ∨ Shallow T

def TripleCTemplate (P : LTree) : Prop :=
  ∃ u v w : P.tree,
    u < v ∧ v < w ∧
      (∀ z : P.tree, z = u ∨ z = v ∨ z = w) ∧
        P.label u = 2 ∧ P.label v = 2 ∧ P.label w = 2

theorem no_triple_c_of_forbidden {P T : LTree}
    (hP : TripleCTemplate P) (hno : ¬ Embeds P T)
    {a b c : T.tree} (hab : a < b) (hbc : b < c)
    (ha : T.label a = 2) (hb : T.label b = 2) (hc : T.label c = 2) : False := by
  classical
  obtain ⟨u, v, w, huv, hvw, hall, hu, hv, hw⟩ := hP
  have huw : u < w := lt_trans huv hvw
  have hac : a < c := lt_trans hab hbc
  let f (z : P.tree) : T.tree := if z = u then a else if z = v then b else c
  have fu : f u = a := by simp [f]
  have fv : f v = b := by simp [f, ne_of_gt huv]
  have fw : f w = c := by simp [f, ne_of_gt huw, ne_of_gt hvw]
  let g (z : T.tree) : P.tree := if z = a then u else if z = b then v else w
  have ga : g a = u := by simp [g]
  have gb : g b = v := by simp [g, ne_of_gt hab]
  have gc : g c = w := by simp [g, ne_of_gt hac, ne_of_gt hbc]
  have hleft : Function.LeftInverse g f := by
    intro z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, ga]
    · rw [hz, fv, gb]
    · rw [hz, fw, gc]
  apply hno
  refine ⟨⟨f, hleft.injective⟩, ?_, ?_⟩
  · intro z
    change T.label (f z) = P.label z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, ha, hu]
    · rw [hz, fv, hb, hv]
    · rw [hz, fw, hc, hw]
  · intro s t
    change f (s ⊓ t) = f s ⊓ f t
    rcases hall s with hs | hs | hs <;> rcases hall t with ht | ht | ht
    · simp only [hs, ht, inf_idem]
    · rw [hs, ht, inf_eq_left.mpr huv.le, fu, fv, inf_eq_left.mpr hab.le]
    · rw [hs, ht, inf_eq_left.mpr huw.le, fu, fw, inf_eq_left.mpr hac.le]
    · rw [hs, ht, inf_eq_right.mpr huv.le, fv, fu, inf_eq_right.mpr hab.le]
    · simp only [hs, ht, inf_idem]
    · rw [hs, ht, inf_eq_left.mpr hvw.le, fv, fw, inf_eq_left.mpr hbc.le]
    · rw [hs, ht, inf_eq_right.mpr huw.le, fw, fu, inf_eq_right.mpr hac.le]
    · rw [hs, ht, inf_eq_right.mpr hvw.le, fw, fv, inf_eq_right.mpr hbc.le]
    · simp only [hs, ht, inf_idem]

theorem shallow_type_of_forbidden_triple {P T : LTree}
    (hT : MixedTail T) (hP : TripleCTemplate P) (hno : ¬ Embeds P T) :
    ShallowType T := by
  rcases shallow_pure_or_root_two hT with hpure | hroot
  · exact Or.inl hpure
  · refine Or.inr ⟨hroot, hT.1, ?_⟩
    intro x y hx hxy
    have hcolor (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
      fin_cases i <;> decide
    rcases hcolor (T.label x) with hxzero | hxone | hxtwo
    · exact (hT.1 x hxzero).elim
    · exact hT.2 x y hxone hxy
    · rcases hcolor (T.label y) with hyzero | hyone | hytwo
      · exact (hT.1 y hyzero).elim
      · exact hyone
      · exact (no_triple_c_of_forbidden hP hno hx hxy hroot hxtwo hytwo).elim

theorem shallow_type_of_bad_triple_prefix {P T : LTree} {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: tail))
    (hP : TripleCTemplate P) (hT : T ∈ tail) : ShallowType T := by
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  have havoidP := (List.pairwise_cons.mp hafterSecond).1
  have hmem : T ∈ P :: tail := List.mem_cons.mpr (Or.inr hT)
  exact shallow_type_of_forbidden_triple (mixed_tail_of_bad hbad hmem) hP (havoidP T hT)

theorem embeds_of_shallow_marked {T U : LTree} (hT : Shallow T) (hU : Shallow U)
    (he : Embeds (branchMarked T) (branchMarked U)) : Embeds T U := by
  change Embeds (wrapK (wrapK (unaryC (atomShell T))))
    (wrapK (wrapK (unaryC (atomShell U)))) at he
  have hroot : (wrapK (unaryC (atomShell T))).label ⊥ = 2 := rfl
  have hwrap : Embeds (wrapK (unaryC (atomShell T))) (wrapK (unaryC (atomShell U))) :=
    embeds_of_wrapK hroot he
  have hunary : Embeds (unaryC (atomShell T)) (unaryC (atomShell U)) :=
    embeds_of_wrapK (label_unaryC_root (atomShell T)) hwrap
  exact embeds_of_shallow_atom_shell hT hU (embeds_of_unaryC hunary)

theorem embeds_of_shallow_code {T U : LTree} (hT : ShallowType T) (hU : ShallowType U)
    (he : Embeds (branchCode T) (branchCode U)) : Embeds T U := by
  classical
  by_cases hp : ∀ x : T.tree, T.label x = 1 <;>
    by_cases hq : ∀ y : U.tree, U.label y = 1
  · simp only [branchCode, if_pos hp, if_pos hq] at he
    exact embeds_of_pale_code hp hq he
  · simp only [branchCode, if_pos hp, if_neg hq] at he
    exact (single_not_embeds_thin (pale_code_single T) (branch_marked_thin U) he).elim
  · simp only [branchCode, if_neg hp, if_pos hq] at he
    exact (two_b_not_embeds_single (branch_marked_two_b T) (pale_code_single U) he).elim
  · simp only [branchCode, if_neg hp, if_neg hq] at he
    exact embeds_of_shallow_marked (Or.resolve_left hT hp) (Or.resolve_left hU hq) he

def ShallowDomain (tail : List LTree) : Prop :=
  ∀ T ∈ tail.drop 2, ShallowType T

theorem long_conclusion_of_shallow {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hdomain : ShallowDomain tail) : LongConclusion tail := by
  exact long_conclusion_of_nine (R := branchCode) (Good := ShallowType)
    (fun T _ => branch_code_safe T)
    (fun T _ => branch_code_card T)
    (fun _ _ hT hU he => embeds_of_shallow_code hT hU he)
    hbad hdomain

theorem long_conclusion_of_triple_c {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hP : TripleCTemplate P) : LongConclusion (P :: Q :: xs) := by
  refine long_conclusion_of_shallow hbad ?_
  change ∀ T ∈ xs, ShallowType T
  intro T hT
  exact shallow_type_of_bad_triple_prefix hbad hP (List.mem_cons.mpr (Or.inr hT))

theorem no_joint_after_shallow
    (pending : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      ¬ ShortDomain tail → ¬ CappedDomain tail → ¬ RegionDomain tail →
      ¬ BranchDomain tail → ¬ ShallowDomain tail → ShortConclusion tail ∨ LongConclusion tail) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  refine no_joint_after_branch ?_
  intro tail hbad hlarge hwitness hshort hcapped hregion hbranch
  classical
  by_cases hshallow : ShallowDomain tail
  · exact Or.inr (long_conclusion_of_shallow hbad hshallow)
  · exact pending tail hbad hlarge hwitness hshort hcapped hregion hbranch hshallow

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

private theorem spine_skeletonFiniteWellFounded (α : Type) [PartialOrder α] [Finite α] :
    WellFounded ((· < ·) : α → α → Prop) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let below (x : α) : Finset α := Finset.univ.filter (fun y => y < x)
  have mem_below (x y : α) : y ∈ below x ↔ y < x := by
    change y ∈ Finset.univ.filter (fun z => z < x) ↔ y < x
    simp
  apply Subrelation.wf _ (measure (fun x => (below x).card)).wf
  intro x y h
  change (below x).card < (below y).card
  apply Finset.card_lt_card
  have hsub : below x ⊆ below y := by
    intro z hz
    exact (mem_below y z).2 (lt_trans ((mem_below x z).1 hz) h)
  change below x < below y
  refine lt_of_le_not_ge hsub ?_
  intro hrev
  exact lt_irrefl x ((mem_below x x).1 (hrev ((mem_below y x).2 h)))

private theorem spine_uRootLtBody {T : LTree} (x : T.tree) :
    (UNode.root : (unaryC T).tree) < UNode.body x := by
  refine lt_iff_le_not_ge.mpr ⟨True.intro, ?_⟩
  intro h
  exact h

private def spine_twinOld (T : LTree) (r x : T.tree) : (twin T r).tree :=
  (Leaves.Node.old x : Leaves.Node (bleached T) (fun _ : Fin 2 => r))

private def spine_twinLeaf (T : LTree) (r : T.tree) (i : Fin 2) : (twin T r).tree :=
  (Leaves.Node.leaf i : Leaves.Node (bleached T) (fun _ : Fin 2 => r))

private theorem spine_twin_old_injective (T : LTree) (r : T.tree) :
    Function.Injective (spine_twinOld T r) := by
  intro x y h
  change (Leaves.Node.old x : Leaves.Node (bleached T) (fun _ : Fin 2 => r)) =
    Leaves.Node.old (T := bleached T) (atNode := fun _ : Fin 2 => r) y at h
  exact Leaves.Node.old.inj (T := bleached T) (atNode := fun _ : Fin 2 => r) h

private theorem spine_twin_old_inf (T : LTree) (r x y : T.tree) :
    spine_twinOld T r (x ⊓ y) = spine_twinOld T r x ⊓ spine_twinOld T r y :=
  (Leaves.old_inf (T := bleached T) (atNode := fun _ : Fin 2 => r) x y).symm

private theorem spine_twin_old_of_two (T : LTree) (r : T.tree) (z : (twin T r).tree)
    (hz : (twin T r).label z = 2) : ∃ x : T.tree, z = spine_twinOld T r x := by
  change Leaves.Node (bleached T) (fun _ : Fin 2 => r) at z
  cases z with
  | old x => exact ⟨x, rfl⟩
  | leaf _ =>
    have hne : (1 : Fin 3) ≠ 2 := by decide
    exact (hne hz).elim

private theorem spine_twin_leaf_of_one (T : LTree) (r : T.tree) (z : (twin T r).tree)
    (hz : (twin T r).label z = 1) : ∃ i : Fin 2, z = spine_twinLeaf T r i := by
  change Leaves.Node (bleached T) (fun _ : Fin 2 => r) at z
  cases z with
  | old _ =>
    have hne : (2 : Fin 3) ≠ 1 := by decide
    exact (hne hz).elim
  | leaf i => exact ⟨i, rfl⟩

private theorem spine_twin_leaf_inf (T : LTree) (r : T.tree) {i j : Fin 2}
    (hij : i ≠ j) : spine_twinLeaf T r i ⊓ spine_twinLeaf T r j = spine_twinOld T r r := by
  classical
  change Leaves.meet
    (Leaves.Node.leaf i : Leaves.Node (bleached T) (fun _ : Fin 2 => r))
    (Leaves.Node.leaf j) = Leaves.Node.old (T := bleached T) (atNode := fun _ : Fin 2 => r) r
  simp only [Leaves.meet, if_neg hij]
  exact congrArg (spine_twinOld T r) (show r ⊓ r = r from inf_idem r)

private theorem spine_twin_one_inf (T : LTree) (r : T.tree) {x y : (twin T r).tree}
    (hx : (twin T r).label x = 1) (hy : (twin T r).label y = 1)
    (hxy : x ≠ y) : x ⊓ y = spine_twinOld T r r := by
  obtain ⟨i, rfl⟩ := spine_twin_leaf_of_one T r x hx
  obtain ⟨j, rfl⟩ := spine_twin_leaf_of_one T r y hy
  apply spine_twin_leaf_inf T r
  intro e
  exact hxy (congrArg (spine_twinLeaf T r) e)

private theorem spine_pale_nonzero (T : LTree) (x : (pale T).tree) :
    (pale T).label x ≠ 0 := by
  have hc : (2 : Fin 3) ≠ 0 := by decide
  have hb : (1 : Fin 3) ≠ 0 := by decide
  change KNode (bleached T) at x
  cases x with
  | root => exact hc
  | tip => exact hb
  | body _ => exact hc

private theorem spine_embeds_of_pale_code_two {T U : LTree}
    (hT : ∀ x : T.tree, T.label x = 2)
    (hU : ∀ x : U.tree, U.label x = 2)
    (he : Embeds (paleCode T) (paleCode U)) : Embeds T U := by
  obtain ⟨f, hl, hi, _⟩ :=
    short_route_weighted_map (pale T) (pale U) (fun _ => 2) (fun _ => 2)
      (spine_pale_nonzero T) (spine_pale_nonzero U)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (pale_one_max T) (pale_one_max U)
      (fun _ => le_rfl) (fun _ => le_rfl) he
  have hw : Embeds (wrapK (bleached T)) (wrapK (bleached U)) := ⟨f, hl, hi⟩
  obtain ⟨g, _, hg⟩ :=
    embeds_of_wrapK (R := bleached T) (S := bleached U) rfl hw
  refine ⟨g, ?_, hg⟩
  intro x
  exact (hU (g x)).trans (hT x).symm

def CSpine (T : LTree) : Prop :=
  ∀ x y : T.tree, T.label x = 2 → T.label y = 2 → x ≤ y ∨ y ≤ x

def SpineEnd (T : LTree) (r : T.tree) : Prop :=
  (∀ x : T.tree, T.label x = 2 ↔ x ≤ r) ∧
    (∀ x : T.tree, ¬ x ≤ r → T.label x = 1)

theorem spine_end_exists {T : LTree} (hT : MixedTail T) (hsp : CSpine T)
    (hr : T.label (⊥ : T.tree) = 2) : ∃ r : T.tree, SpineEnd T r := by
  classical
  let : Finite T.tree := T.finite
  have hwf : WellFounded (fun x y : T.tree => y < x) :=
    spine_skeletonFiniteWellFounded (OrderDual T.tree)
  have hlast : ∃ r : T.tree, T.label r = 2 ∧ ∀ x : T.tree, T.label x = 2 → x ≤ r := by
    refine hwf.induction (C := fun y => T.label y = 2 →
      ∃ r : T.tree, T.label r = 2 ∧ ∀ x : T.tree, T.label x = 2 → x ≤ r) ⊥ ?_ hr
    intro y ih hy
    by_cases hc : ∃ x : T.tree, T.label x = 2 ∧ y < x
    · obtain ⟨x, hx, hlt⟩ := hc
      exact ih x hlt hx
    · refine ⟨y, hy, ?_⟩
      intro x hx
      rcases hsp x y hx hy with hle | hle
      · exact hle
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact (hc ⟨x, hx, hlt⟩).elim
        · exact heq.symm.le
  obtain ⟨r, hl, hmax⟩ := hlast
  have hcases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  refine ⟨r, ?_, ?_⟩
  · intro x
    refine ⟨hmax x, ?_⟩
    intro hxr
    rcases hcases (T.label x) with hz | hb | htwo
    · exact (hT.1 x hz).elim
    · have hne : (2 : Fin 3) ≠ 1 := by decide
      exact (hne (hl.symm.trans (shallow_label_of_b_ancestor hT hb hxr))).elim
    · exact htwo
  · intro x hxr
    rcases hcases (T.label x) with hz | hb | htwo
    · exact (hT.1 x hz).elim
    · exact hb
    · exact (hxr (hmax x htwo)).elim

theorem spine_end_unary {T : LTree} (hT : MixedTail T) (hsp : CSpine T) :
    ∃ r : (unaryC T).tree, SpineEnd (unaryC T) r := by
  rcases shallow_pure_or_root_two hT with hpure | hroot
  · refine ⟨(⊥ : (unaryC T).tree), ?_, ?_⟩
    · intro v
      change UNode T at v
      cases v with
      | root => exact ⟨fun _ => le_rfl, fun _ => rfl⟩
      | body x =>
        have hne : (1 : Fin 3) ≠ 2 := by decide
        exact ⟨fun h => (hne ((hpure x).symm.trans h)).elim,
          fun h => (not_le_of_gt (spine_uRootLtBody (T := T) x) h).elim⟩
    · intro v
      change UNode T at v
      cases v with
      | root => exact fun h => (h le_rfl).elim
      | body x => exact fun _ => hpure x
  · obtain ⟨r, hr⟩ := spine_end_exists hT hsp hroot
    refine ⟨UNode.body r, ?_, ?_⟩
    · intro v
      change UNode T at v
      cases v with
      | root => exact ⟨fun _ => (spine_uRootLtBody (T := T) r).le, fun _ => rfl⟩
      | body x => exact hr.1 x
    · intro v
      change UNode T at v
      cases v with
      | root => exact fun h => (h (spine_uRootLtBody (T := T) r).le).elim
      | body x => exact hr.2 x

theorem embeds_of_spine_twin {T U : LTree} {r : T.tree} {s : U.tree}
    (hT : SpineEnd T r) (hU : SpineEnd U s)
    (he : Embeds (twin T r) (twin U s)) : Embeds T U := by
  classical
  obtain ⟨f, hfl, hfi⟩ := he
  have hold (x : T.tree) : ∃ y : U.tree, f (spine_twinOld T r x) = spine_twinOld U s y :=
    spine_twin_old_of_two U s (f (spine_twinOld T r x)) (hfl (spine_twinOld T r x))
  let oldImage : T.tree → U.tree := fun x => Classical.choose (hold x)
  have himage (x : T.tree) : f (spine_twinOld T r x) = spine_twinOld U s (oldImage x) :=
    Classical.choose_spec (hold x)
  let g : T.tree ↪ U.tree :=
    ⟨oldImage, by
      intro x y h
      apply spine_twin_old_injective T r
      apply f.injective
      exact (himage x).trans ((congrArg (spine_twinOld U s) h).trans (himage y).symm)⟩
  have hgi (x y : T.tree) : g (x ⊓ y) = g x ⊓ g y := by
    apply spine_twin_old_injective U s
    calc
      spine_twinOld U s (g (x ⊓ y)) = f (spine_twinOld T r (x ⊓ y)) := (himage (x ⊓ y)).symm
      _ = f (spine_twinOld T r x) ⊓ f (spine_twinOld T r y) := by
        rw [spine_twin_old_inf T r x y, hfi]
      _ = spine_twinOld U s (g x) ⊓ spine_twinOld U s (g y) := by
        rw [himage x, himage y]
        rfl
      _ = spine_twinOld U s (g x ⊓ g y) := (spine_twin_old_inf U s (g x) (g y)).symm
  obtain ⟨a, b, ha, hb, hab⟩ := twin_two_b T r
  have hr : g r = s := by
    apply spine_twin_old_injective U s
    calc
      spine_twinOld U s (g r) = f (spine_twinOld T r r) := (himage r).symm
      _ = f (a ⊓ b) :=
        congrArg (fun v : (twin T r).tree => f v) (spine_twin_one_inf T r ha hb hab).symm
      _ = f a ⊓ f b := hfi a b
      _ = spine_twinOld U s s :=
        spine_twin_one_inf U s ((hfl a).trans ha) ((hfl b).trans hb)
          (fun h => hab (f.injective h))
  refine ⟨g, ?_, hgi⟩
  intro x
  have hle : g x ≤ s ↔ x ≤ r := by
    rw [← hr]
    exact Worker.map_le_iff (S := T) (T := U) g hgi
  by_cases hx : x ≤ r
  · exact ((hU.1 (g x)).mpr (hle.mpr hx)).trans ((hT.1 x).mpr hx).symm
  · have hy : ¬ g x ≤ s := fun h => hx (hle.mp h)
    exact (hU.2 (g x) hy).trans (hT.2 x hx).symm

def SpineType (T : LTree) : Prop :=
  (∀ x : T.tree, T.label x = 2) ∨ ∃ r : (unaryC T).tree, SpineEnd (unaryC T) r

noncomputable def spineCode (T : LTree) : LTree := by
  classical
  exact if hr : ∃ r : (unaryC T).tree, SpineEnd (unaryC T) r then twin (unaryC T) (Classical.choose hr) else paleCode T

theorem spine_code_safe (T : LTree) : RouteSafe (spineCode T) := by
  classical
  by_cases hr : ∃ r : (unaryC T).tree, SpineEnd (unaryC T) r
  · rw [spineCode, dif_pos hr]
    exact twin_route_safe (unaryC T) (Classical.choose hr)
  · rw [spineCode, dif_neg hr]
    exact pale_code_safe T

theorem spine_code_card (T : LTree) :
    Nat.card (spineCode T).tree ≤ 3 * Nat.card T.tree + 6 := by
  classical
  by_cases hr : ∃ r : (unaryC T).tree, SpineEnd (unaryC T) r
  · rw [spineCode, dif_pos hr, card_twin, card_unaryC]
    omega
  · rw [spineCode, dif_neg hr]
    exact pale_code_card T

theorem embeds_of_spine_code {T U : LTree} (hT : SpineType T) (hU : SpineType U)
    (he : Embeds (spineCode T) (spineCode U)) : Embeds T U := by
  classical
  by_cases hr : ∃ r : (unaryC T).tree, SpineEnd (unaryC T) r <;>
    by_cases hs : ∃ s : (unaryC U).tree, SpineEnd (unaryC U) s
  · simp only [spineCode, dif_pos hr, dif_pos hs] at he
    let r : (unaryC T).tree := Classical.choose hr
    let s : (unaryC U).tree := Classical.choose hs
    have hTr : SpineEnd (unaryC T) r := Classical.choose_spec hr
    have hUs : SpineEnd (unaryC U) s := Classical.choose_spec hs
    exact embeds_of_unaryC (embeds_of_spine_twin hTr hUs he)
  · simp only [spineCode, dif_pos hr, dif_neg hs] at he
    exact (two_b_not_embeds_single (twin_two_b (unaryC T) (Classical.choose hr))
      (pale_code_single U) he).elim
  · simp only [spineCode, dif_neg hr, dif_pos hs] at he
    exact (single_not_embeds_thin (pale_code_single T)
      (twin_thin (unaryC U) (Classical.choose hs)) he).elim
  · simp only [spineCode, dif_neg hr, dif_neg hs] at he
    exact spine_embeds_of_pale_code_two (Or.resolve_right hT hr) (Or.resolve_right hU hs) he

def SpineDomain (tail : List LTree) : Prop :=
  ∀ T ∈ tail.drop 2, SpineType T

theorem long_conclusion_of_spine {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hdomain : SpineDomain tail) : LongConclusion tail := by
  exact long_conclusion_of_linear_stream (R := spineCode) (Good := SpineType)
    (fun T _ => spine_code_safe T)
    (fun T _ => spine_code_card T)
    (fun _ _ hT hU he => embeds_of_spine_code hT hU he)
    hbad hdomain

def CForkTemplate (P : LTree) (i : Fin 3) : Prop :=
  ∃ u v w : P.tree,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      (∀ z : P.tree, z = u ∨ z = v ∨ z = w) ∧
      P.label u = 2 ∧ P.label v = i ∧ P.label w = 2 ∧ u = v ⊓ w

theorem comparable_of_forbidden_c_fork {P T : LTree} {i : Fin 3}
    (hT : MixedTail T) (hP : CForkTemplate P i) (hno : ¬ Embeds P T)
    (x y : T.tree) (hx : T.label x = i) (hy : T.label y = 2) : x ≤ y ∨ y ≤ x := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, hall, hu, hv, hw, hroot⟩ := hP
  by_contra hinc
  let a : T.tree := x ⊓ y
  have hax : a ≠ x := fun h => hinc (Or.inl (inf_eq_left.mp h))
  have hay : a ≠ y := fun h => hinc (Or.inr (inf_eq_right.mp h))
  have hxyne : x ≠ y := fun h => hinc (Or.inl h.le)
  have ha : T.label a = 2 := by
    have hcases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
      fin_cases j <;> decide
    rcases hcases (T.label a) with hz | hb | htwo
    · exact (hT.1 a hz).elim
    · have hne : (2 : Fin 3) ≠ 1 := by decide
      have hle : a ≤ y := inf_le_right
      exact (hne (hy.symm.trans (shallow_label_of_b_ancestor hT hb hle))).elim
    · exact htwo
  let f (z : P.tree) : T.tree := if z = u then a else if z = v then x else y
  have fu : f u = a := by simp [f]
  have fv : f v = x := by simp [f, huv.symm]
  have fw : f w = y := by simp [f, huw.symm, hvw.symm]
  let g (z : T.tree) : P.tree := if z = a then u else if z = x then v else w
  have ga : g a = u := by simp [g]
  have gx : g x = v := by simp [g, hax.symm]
  have gy : g y = w := by simp [g, hay.symm, hxyne.symm]
  have hleft : Function.LeftInverse g f := by
    intro z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, ga]
    · rw [hz, fv, gx]
    · rw [hz, fw, gy]
  have huvle : u ≤ v := le_trans (le_of_eq hroot) inf_le_left
  have huwle : u ≤ w := le_trans (le_of_eq hroot) inf_le_right
  have haxle : a ≤ x := inf_le_left
  have hayle : a ≤ y := inf_le_right
  have hmeetUV : f (u ⊓ v) = f u ⊓ f v := by
    rw [inf_eq_left.mpr huvle, fu, fv, inf_eq_left.mpr haxle]
  have hmeetUW : f (u ⊓ w) = f u ⊓ f w := by
    rw [inf_eq_left.mpr huwle, fu, fw, inf_eq_left.mpr hayle]
  have hmeetVW : f (v ⊓ w) = f v ⊓ f w := by
    rw [← hroot, fu, fv, fw]
  have hswap (s t : P.tree) (h : f (s ⊓ t) = f s ⊓ f t) :
      f (t ⊓ s) = f t ⊓ f s := by
    calc
      f (t ⊓ s) = f (s ⊓ t) := congrArg f (inf_comm t s)
      _ = f s ⊓ f t := h
      _ = f t ⊓ f s := inf_comm _ _
  apply hno
  refine ⟨⟨f, hleft.injective⟩, ?_, ?_⟩
  · intro z
    change T.label (f z) = P.label z
    rcases hall z with hz | hz | hz
    · rw [hz, fu, hu, ha]
    · rw [hz, fv, hv, hx]
    · rw [hz, fw, hw, hy]
  · intro s t
    change f (s ⊓ t) = f s ⊓ f t
    rcases hall s with hs | hs | hs <;> rcases hall t with ht | ht | ht <;>
      subst s <;> subst t
    · simp only [inf_idem]
    · exact hmeetUV
    · exact hmeetUW
    · exact hswap u v hmeetUV
    · simp only [inf_idem]
    · exact hmeetVW
    · exact hswap u w hmeetUW
    · exact hswap v w hmeetVW
    · simp only [inf_idem]

theorem spine_type_of_forbidden_c_fork {P T : LTree}
    (hT : MixedTail T) (hP : CForkTemplate P 2 ∨ CForkTemplate P 1)
    (hno : ¬ Embeds P T) : SpineType T := by
  classical
  rcases hP with hcc | hbc
  · exact Or.inr (spine_end_unary hT (comparable_of_forbidden_c_fork hT hcc hno))
  · by_cases hex : ∃ b : T.tree, T.label b = 1
    · obtain ⟨b, hb⟩ := hex
      have hle (x : T.tree) (hx : T.label x = 2) : x ≤ b := by
        rcases comparable_of_forbidden_c_fork hT hbc hno b x hb hx with h | h
        · have hne : (2 : Fin 3) ≠ 1 := by decide
          exact (hne (hx.symm.trans (shallow_label_of_b_ancestor hT hb h))).elim
        · exact h
      refine Or.inr (spine_end_unary hT ?_)
      intro x y hx hy
      rcases lt_or_le_of_directed (hle x hx) (hle y hy) with h | h
      · exact Or.inl h.le
      · exact Or.inr h
    · refine Or.inl ?_
      intro x
      have hcases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
        fin_cases i <;> decide
      rcases hcases (T.label x) with hz | hb | htwo
      · exact (hT.1 x hz).elim
      · exact (hex ⟨x, hb⟩).elim
      · exact htwo

theorem long_conclusion_of_c_fork {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hP : CForkTemplate P 2 ∨ CForkTemplate P 1) : LongConclusion (P :: Q :: xs) := by
  refine long_conclusion_of_spine hbad ?_
  change ∀ T ∈ xs, SpineType T
  intro T hT
  have hafterFirst := (List.pairwise_cons.mp hbad.1).2
  have hafterSecond := (List.pairwise_cons.mp hafterFirst).2
  have havoidP := (List.pairwise_cons.mp hafterSecond).1
  have hmem : T ∈ Q :: xs := List.mem_cons.mpr (Or.inr hT)
  have hmem' : T ∈ P :: Q :: xs := List.mem_cons.mpr (Or.inr hmem)
  exact spine_type_of_forbidden_c_fork (mixed_tail_of_bad hbad hmem') hP (havoidP T hmem)

theorem no_joint_after_spine
    (pending : ∀ tail : List LTree,
      Bad (firstTree :: secondTree 2 :: tail) →
      (10 : ℕ) ^ 60 ≤ tail.length + 2 →
      (∃ T ∈ tail, ∃ b w : T.tree, b < w ∧ T.label b = 1 ∧ T.label w = 1 ∧
        ∀ v : T.tree, b < v → T.label v = 1) →
      ¬ ShortDomain tail → ¬ CappedDomain tail → ¬ RegionDomain tail →
      ¬ BranchDomain tail → ¬ ShallowDomain tail → ¬ SpineDomain tail →
       ShortConclusion tail ∨ LongConclusion tail) :
    ¬ (∃ n : ℕ, PrefixLength 1 n ∧ PrefixLength 2 n ∧
      ∀ s : List LTree, Bad s → s.length ≤ n) := by
  refine no_joint_after_shallow ?_
  intro tail hbad hlarge hwitness hshort hcapped hregion hbranch hshallow
  classical
  by_cases hspine : SpineDomain tail
  · exact Or.inr (long_conclusion_of_spine hbad hspine)
  · exact pending tail hbad hlarge hwitness hshort hcapped hregion hbranch hshallow hspine

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

/-- The two path bounds suffice even when the tips have different depths. -/
theorem block_weight_of_path {w v H : ℕ} (hw : 3 ≤ w) (hv : 3 ≤ v)
    (hpath : 1 + H * (w - 3) ≤ H + H * (v - 3)) : w ≤ v := by
  by_contra hn
  have hg : v - 3 + 1 ≤ w - 3 := by omega
  have hm := Nat.mul_le_mul_left H hg
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

/-- Counting a copy of the fourth tree and one terminal chain per leaf. -/
theorem fixed_fourth_block_bound {q H l w : ℕ}
    (hq : q ≤ 4) (hH : 1 ≤ H) (hl : 1 ≤ l)
    (hl3 : l ≤ 3) (hsum : H + l ≤ 5) (hw : 3 ≤ w) :
    q + l * (H * (w - 3) + 3) ≤ 6 * w - 5 := by
  have hprod : l * H ≤ 6 := by
    interval_cases l <;> omega
  have hp := Nat.mul_le_mul_right (w - 3) hprod
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

/-- A colour and meet preserving map of skeletons need only separate non-b vertices. -/
theorem projected_core_injective {T U : LTree}
    (g : (skeletonTree T).tree → (skeletonTree U).tree)
    (hl : ∀ x, (skeletonTree U).label (g x) = (skeletonTree T).label x)
    (hm : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (hs : ∀ x y, (skeletonTree T).label x ≠ 1 → (skeletonTree T).label y ≠ 1 →
      g x = g y → x = y) : Function.Injective g := by
  intro x y hxy
  have hcolor : (skeletonTree T).label x = (skeletonTree T).label y :=
    (hl x).symm.trans ((congrArg (skeletonTree U).label hxy).trans (hl y))
  by_cases hb : (skeletonTree T).label x = 1
  · have he : g (x ⊓ y) = g x := by
      rw [hm, ← hxy, inf_idem]
    have hmB : (skeletonTree T).label (x ⊓ y) = 1 :=
      (hl _).symm.trans ((congrArg (skeletonTree U).label he).trans ((hl x).trans hb))
    have hmax := skeleton_b_maximal (T := T) (b := x ⊓ y) hmB
    exact le_antisymm (le_trans (hmax inf_le_left) inf_le_right)
      (le_trans (hmax inf_le_right) inf_le_left)
  · exact hs x y hb (fun hy => hb (hcolor.trans hy)) hxy

/-- Used both for recovering a forbidden Q and for decoding a pair of source trees. -/
theorem embeds_of_projected_core {T U P : LTree} {chain : Bool}
    (hP : Trio P chain) (hT : MixedTail T) (hU : MixedTail U)
    (hPT : ¬ Embeds P T) (hPU : ¬ Embeds P U)
    (g : (skeletonTree T).tree → (skeletonTree U).tree)
    (hl : ∀ x, (skeletonTree U).label (g x) = (skeletonTree T).label x)
    (hm : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (hs : ∀ x y, (skeletonTree T).label x ≠ 1 → (skeletonTree T).label y ≠ 1 →
      g x = g y → x = y)
    (hw : ∀ r : Subtype (Keep T), T.label r.val = 1 →
      coneWeight T r.val ≤ coneWeight U (show Subtype (Keep U) from g r).val) :
    Embeds T U := by
  have hi := projected_core_injective (T := T) (U := U) g hl hm hs
  refine embeds_of_core_lift hT hU ⟨⟨g, hi⟩, hl, hm, ?_⟩
  intro r hr
  let s : Subtype (Keep U) := g r
  have hsB : U.label s.val = 1 := (hl r).trans hr
  exact cone_lift (T := T) (U := U) (r := r.val) (s := s.val)
    (cone_shape_of_forbidden_trio hP hT hPT r.val hr)
    (cone_shape_of_forbidden_trio hP hU hPU s.val hsB)
    (hw r hr)

/-- The two nontrivial hypotheses on the rest of the sequence are shared by all pairs. -/
def FourthAvoid (P Q T : LTree) : Prop :=
  MixedTail T ∧ ¬ Embeds P T ∧ ¬ Embeds Q T

theorem long_of_fourth_code {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (R : LTree → LTree)
    (hsafe : ∀ T, FourthAvoid P Q T → RouteSafe (R T))
    (hcard : ∀ T, FourthAvoid P Q T → Nat.card (R T).tree ≤ 9 * Nat.card T.tree + 12)
    (hreflect : ∀ T U, FourthAvoid P Q T → FourthAvoid P Q U →
      Embeds (R T) (R U) → Embeds T U) : LongConclusion (P :: Q :: xs) := by
  refine long_conclusion_of_nine (R := R) (Good := FourthAvoid P Q)
    hsafe hcard hreflect hbad ?_
  change ∀ T ∈ xs, FourthAvoid P Q T
  intro T hT
  have h1 := (List.pairwise_cons.mp hbad.1).2
  have h2 := (List.pairwise_cons.mp h1).2
  obtain ⟨hP, hpairs⟩ := List.pairwise_cons.mp h2
  have hQ := (List.pairwise_cons.mp hpairs).1
  have ht : T ∈ Q :: xs := List.mem_cons.mpr (Or.inr hT)
  exact ⟨mixed_tail_of_bad hbad (List.mem_cons.mpr (Or.inr ht)), hP T ht, hQ T hT⟩

theorem fourth_fan_card_bound {q l w : ℕ}
    (hq : q ≤ 4) (hl : l ≤ q) (hw : 3 ≤ w) : q + l * (w + 2) ≤ 9 * w := by
  have hm := Nat.mul_le_mul_right (w + 2) (le_trans hl hq)
  omega

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

private theorem bc_colors {T : LTree} (hT : MixedTail T) (x : T.tree) :
    T.label x = 1 ∨ T.label x = 2 := by
  have h (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  exact (h (T.label x)).resolve_left (hT.1 x)

private theorem embeds_of_chain_map {P T : LTree} (f : P.tree → T.tree)
    (hlinear : ∀ x y : P.tree, x ≤ y ∨ y ≤ x)
    (hf : StrictMono f) (hc : ∀ x, T.label (f x) = P.label x) : Embeds P T := by
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases hlinear x y with h | h
    · rcases lt_or_eq_of_le h with hlt | he
      · exact (ne_of_lt (hf hlt) hxy).elim
      · exact he
    · rcases lt_or_eq_of_le h with hlt | he
      · exact (ne_of_lt (hf hlt) hxy.symm).elim
      · exact he.symm
  refine ⟨⟨f, hinj⟩, hc, ?_⟩
  intro x y
  change f (x ⊓ y) = f x ⊓ f y
  rcases hlinear x y with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (hf.monotone h)]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (hf.monotone h)]

private theorem embeds_single_point {P T : LTree} {a : T.tree}
    (hall : ∀ x : P.tree, x = ⊥) (ha : T.label a = P.label ⊥) : Embeds P T := by
  refine ⟨⟨fun _ => a, fun {x y} _ => (hall x).trans (hall y).symm⟩, ?_, ?_⟩
  · intro x
    exact ha.trans (congrArg P.label (hall x)).symm
  · intro x y
    exact (inf_idem a).symm

private theorem embeds_pair_points {P T : LTree} {u v : P.tree} {a b : T.tree}
    (huv : u < v) (hall : ∀ x : P.tree, x = u ∨ x = v)
    (hab : a < b) (ha : T.label a = P.label u) (hb : T.label b = P.label v) :
    Embeds P T := by
  classical
  let f (x : P.tree) := if x = u then a else b
  have fu : f u = a := if_pos rfl
  have fv : f v = b := if_neg (ne_of_gt huv)
  refine embeds_of_chain_map f ?_ ?_ ?_
  · intro x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    all_goals first | exact Or.inl le_rfl | exact Or.inl huv.le | exact Or.inr huv.le
  · intro x y hxy
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    all_goals first | exact (lt_irrefl _ hxy).elim | exact (not_lt_of_ge huv.le hxy).elim |
      simpa only [fu, fv] using hab
  · intro x
    rcases hall x with rfl | rfl
    · exact fu ▸ ha
    · exact fv ▸ hb

private theorem embeds_chain_points {P T : LTree} {u v w : P.tree} {a b c : T.tree}
    (huv : u < v) (hvw : v < w) (hall : ∀ x : P.tree, x = u ∨ x = v ∨ x = w)
    (hab : a < b) (hbc : b < c)
    (ha : T.label a = P.label u) (hb : T.label b = P.label v) (hc : T.label c = P.label w) :
    Embeds P T := by
  classical
  have huw := huv.trans hvw
  let f (x : P.tree) := if x = u then a else if x = v then b else c
  have fu : f u = a := if_pos rfl
  have fv : f v = b := by simp only [f, if_neg (ne_of_gt huv), if_true]
  have fw : f w = c := by simp only [f, if_neg (ne_of_gt huw), if_neg (ne_of_gt hvw)]
  refine embeds_of_chain_map f ?_ ?_ ?_
  · intro x y
    rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
    all_goals first | exact Or.inl le_rfl |
      exact Or.inl huv.le | exact Or.inl hvw.le | exact Or.inl huw.le |
      exact Or.inr huv.le | exact Or.inr hvw.le | exact Or.inr huw.le
  · intro x y hxy
    rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
    all_goals first | exact (lt_irrefl _ hxy).elim |
      exact (not_lt_of_ge huv.le hxy).elim | exact (not_lt_of_ge hvw.le hxy).elim |
      exact (not_lt_of_ge huw.le hxy).elim |
      simp only [fu, fv, fw]; first | exact hab | exact hbc | exact hab.trans hbc
  · intro x
    rcases hall x with rfl | rfl | rfl
    · exact fu ▸ ha
    · exact fv ▸ hb
    · exact fw ▸ hc

private noncomputable abbrev cap := unaryC (secondTree 1)
private noncomputable abbrev capRoot : cap.tree := UNode.root
private noncomputable abbrev capMid : cap.tree := UNode.body (0 : Fin 2)
private noncomputable abbrev capTip : cap.tree := UNode.body (1 : Fin 2)

private theorem cap_root_lt_mid : capRoot < capMid := by
  exact lt_iff_le_not_ge.mpr ⟨True.intro, id⟩

private theorem cap_mid_lt_tip : capMid < capTip := by
  refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
  · change (0 : Fin 2) ≤ 1
    decide
  · change ¬ (1 : Fin 2) ≤ 0
    decide

/-- The point sets of rooted trees on at most three vertices. -/
private theorem small_tree_points (P : LTree) (hP : Nat.card P.tree ≤ 3) :
    (∀ x : P.tree, x = ⊥) ∨
    (∃ v : P.tree, ⊥ < v ∧ ∀ x : P.tree, x = ⊥ ∨ x = v) ∨
    (∃ v w : P.tree, ⊥ < v ∧ ⊥ < w ∧ v ≠ w ∧
      (∀ x : P.tree, x = ⊥ ∨ x = v ∨ x = w)) := by
  classical
  let : Finite P.tree := P.finite
  let : Fintype P.tree := Fintype.ofFinite _
  let t := (Finset.univ : Finset P.tree).erase ⊥
  have hcard : t.card ≤ 2 := by
    change ((Finset.univ : Finset P.tree).erase ⊥).card ≤ 2
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    omega
  have hmem (x : P.tree) : x ∈ t ↔ x ≠ ⊥ := by simp [t]
  rcases (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 by omega) with h | h | h
  · left
    intro x
    by_contra hx
    have hm := (hmem x).2 hx
    rw [Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty x hm
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    have hm : v ∈ t := by simp [hv]
    right
    left
    refine ⟨v, lt_of_le_of_ne bot_le ((hmem v).1 hm).symm, ?_⟩
    intro x
    by_cases hx : x = ⊥
    · exact Or.inl hx
    · have hh := (hmem x).2 hx
      exact Or.inr (by simpa [hv] using hh)
  · obtain ⟨v, w, hvw, hv⟩ := Finset.card_eq_two.mp h
    have hm : v ∈ t := by simp [hv]
    have hn : w ∈ t := by simp [hv]
    right
    right
    refine ⟨v, w, lt_of_le_of_ne bot_le ((hmem v).1 hm).symm,
      lt_of_le_of_ne bot_le ((hmem w).1 hn).symm, hvw, ?_⟩
    intro x
    by_cases hx : x = ⊥
    · exact Or.inl hx
    · have hh := (hmem x).2 hx
      exact Or.inr (by simpa [hv] using hh)

/-- The templates needed for the third tree. -/
theorem classify_third_tree {P : LTree} (hp : MixedTail P) (hcard : Nat.card P.tree ≤ 3) :
    Embeds P (unaryC (secondTree 1)) ∨
    (∃ u v : P.tree, u < v ∧ (∀ x : P.tree, x = u ∨ x = v) ∧
      P.label u = 2 ∧ P.label v = 2) ∨
    (∃ chain : Bool, Trio P chain) ∨
    MixedChainTemplate P ∨ TripleCTemplate P ∨ MixedForkTemplate P ∨
    CForkTemplate P 2 ∨ CForkTemplate P 1 := by
  rcases small_tree_points P hcard with hall | ⟨v, hv, hall⟩ | ⟨v, w, hv, hw, hvw, hall⟩
  · left
    rcases bc_colors hp (⊥ : P.tree) with hb | hc
    · exact embeds_single_point (T := cap) (a := capMid) hall hb.symm
    · exact embeds_single_point (T := cap) (a := capRoot) hall hc.symm
  · rcases bc_colors hp (⊥ : P.tree) with hb | hc
    · left
      exact embeds_pair_points (T := cap) (a := capMid) (b := capTip) hv hall
        cap_mid_lt_tip hb.symm (hp.2 _ _ hb hv).symm
    · rcases bc_colors hp v with h | h
      · left
        exact embeds_pair_points (T := cap) (a := capRoot) (b := capMid) hv hall
          cap_root_lt_mid hc.symm h.symm
      · exact Or.inr (Or.inl ⟨⊥, v, hv, hall, hc, h⟩)
  · have hchain (x y : P.tree) (hx : ⊥ < x) (hxy : x < y)
        (hcover : ∀ z : P.tree, z = ⊥ ∨ z = x ∨ z = y) :
        Embeds P (unaryC (secondTree 1)) ∨ (∃ chain : Bool, Trio P chain) ∨
        MixedChainTemplate P ∨ TripleCTemplate P := by
      rcases shallow_pure_or_root_two hp with h | h
      · exact Or.inr (Or.inl ⟨false, h, ⊥, x, y, hx, hx.trans hxy, ne_of_lt hxy, hcover, hxy⟩)
      · rcases bc_colors hp x with hxb | hxc
        · exact Or.inl (embeds_chain_points (T := cap) (a := capRoot) (b := capMid)
            (c := capTip) hx hxy hcover cap_root_lt_mid cap_mid_lt_tip
            h.symm hxb.symm (hp.2 _ _ hxb hxy).symm)
        · rcases bc_colors hp y with hyb | hyc
          · exact Or.inr (Or.inr (Or.inl ⟨⊥, x, y, hx, hxy, hcover, h, hxc, hyb⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⊥, x, y, hx, hxy, hcover, h, hxc, hyc⟩))
    have hall' (x : P.tree) : x = ⊥ ∨ x = w ∨ x = v := by
      exact (hall x).imp_right (fun h => h.symm)
    by_cases hle : v ≤ w
    · rcases hchain v w hv (lt_of_le_of_ne hle hvw) hall with h | h | h | h <;> tauto
    by_cases hge : w ≤ v
    · rcases hchain w v hw (lt_of_le_of_ne hge hvw.symm) hall' with h | h | h | h <;> tauto
    have hmeet : v ⊓ w = (⊥ : P.tree) := by
      rcases hall (v ⊓ w) with h | h | h
      · exact h
      · exact (hle (inf_eq_left.mp h)).elim
      · exact (hge (inf_eq_right.mp h)).elim
    rcases shallow_pure_or_root_two hp with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨true, h, ⊥, v, w, hv, hw, hvw, hall, hmeet⟩))
    · rcases bc_colors hp v with hvb | hvc <;> rcases bc_colors hp w with hwb | hwc
      · have ht : MixedForkTemplate P := ⟨⊥, v, w, ne_of_lt hv, ne_of_lt hw, hvw, hall, h, hvb, hwb, hmeet.symm⟩
        tauto
      · have ht : CForkTemplate P 1 := ⟨⊥, v, w, ne_of_lt hv, ne_of_lt hw, hvw, hall, h, hvb, hwc, hmeet.symm⟩
        tauto
      · have ht : CForkTemplate P 1 := ⟨⊥, w, v, ne_of_lt hw, ne_of_lt hv, hvw.symm, hall', h, hwb, hvc, by rw [inf_comm, hmeet]⟩
        tauto
      · have ht : CForkTemplate P 2 := ⟨⊥, v, w, ne_of_lt hv, ne_of_lt hw, hvw, hall, h, hvc, hwc, hmeet.symm⟩
        tauto

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

theorem shallow_type_of_forbidden_cc {P T : LTree}
    (hT : MixedTail T)
    (hP : ∃ u v : P.tree, u < v ∧ (∀ x : P.tree, x = u ∨ x = v) ∧
      P.label u = 2 ∧ P.label v = 2)
    (hno : ¬ Embeds P T) : ShallowType T := by
  rcases shallow_pure_or_root_two hT with hpure | hroot
  · exact Or.inl hpure
  obtain ⟨u, v, huv, hall, hu, hv⟩ := hP
  refine Or.inr ⟨hroot, hT.1, ?_⟩
  intro x y hx hxy
  rcases bc_colors hT y with hb | hc
  · exact hb
  · have hlt : (⊥ : T.tree) < y := hx.trans hxy
    exact (hno (embeds_pair_points huv hall hlt (hroot.trans hu.symm) (hc.trans hv.symm))).elim

theorem long_conclusion_of_cc {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hP : ∃ u v : P.tree, u < v ∧ (∀ x : P.tree, x = u ∨ x = v) ∧
      P.label u = 2 ∧ P.label v = 2) : LongConclusion (P :: Q :: xs) := by
  refine long_conclusion_of_shallow hbad ?_
  change ∀ T ∈ xs, ShallowType T
  intro T hT
  have hpairs := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad.1).2).2
  have hmem : T ∈ Q :: xs := List.mem_cons.mpr (Or.inr hT)
  have hmix := mixed_tail_of_bad hbad (List.mem_cons.mpr (Or.inr hmem))
  exact shallow_type_of_forbidden_cc hmix hP ((List.pairwise_cons.mp hpairs).1 T hmem)

/-- The small-third-tree cases leave only a pure b trio followed by a tree containing c. -/
theorem third_prefix_cases {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs)) :
    ShortConclusion (P :: Q :: xs) ∨ LongConclusion (P :: Q :: xs) ∨
      ((∃ chain : Bool, Trio P chain) ∧ Q.label (⊥ : Q.tree) = 2 ∧
        MixedTail Q ∧ Nat.card Q.tree ≤ 4 ∧ ¬ Embeds P Q) := by
  have hp : MixedTail P := mixed_tail_of_bad hbad (by simp)
  have hq : MixedTail Q := mixed_tail_of_bad hbad (by simp)
  have hpc : Nat.card P.tree ≤ 3 := by
    let i : Fin (firstTree :: secondTree 2 :: P :: Q :: xs).length :=
      ⟨2, by simp only [List.length_cons]; omega⟩
    exact hbad.2 i
  rcases classify_third_tree hp hpc with h | h | h | h | h | h | h | h
  · right
    left
    refine long_conclusion_of_typed hbad ?_
    change ∀ T ∈ xs, Capped T
    intro T hT
    exact capped_of_bad_prefix_second hbad h hT
  · exact Or.inr (Or.inl (long_conclusion_of_cc hbad h))
  · rcases shallow_pure_or_root_two hq with hqb | hqc
    · obtain ⟨chain, hc⟩ := h
      exact Or.inl (pure_pair_short_conclusion hbad hc.1 hqb)
    · have hqc' : Nat.card Q.tree ≤ 4 := by
        let i : Fin (firstTree :: secondTree 2 :: P :: Q :: xs).length :=
          ⟨3, by simp only [List.length_cons]; omega⟩
        exact hbad.2 i
      have hpairs := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad.1).2).2
      have hno : ¬ Embeds P Q := (List.pairwise_cons.mp hpairs).1 Q (by simp)
      exact Or.inr (Or.inr ⟨h, hqc, hq, hqc', hno⟩)
  · exact Or.inr (Or.inl (long_conclusion_of_mixed_chain hbad h))
  · exact Or.inr (Or.inl (long_conclusion_of_triple_c hbad h))
  · exact Or.inr (Or.inl (long_conclusion_of_mixed_fork hbad h))
  · exact Or.inr (Or.inl (long_conclusion_of_c_fork hbad (Or.inl h)))
  · exact Or.inr (Or.inl (long_conclusion_of_c_fork hbad (Or.inr h)))

/-- State the residual branch directly for tails meeting the original length threshold. -/
theorem remaining_fourth_prefix {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hlarge : (10 : ℕ) ^ 60 ≤ tail.length + 2) :
    ShortConclusion tail ∨ LongConclusion tail ∨
      ∃ (P Q : LTree) (xs : List LTree) (chain : Bool),
        tail = P :: Q :: xs ∧ Trio P chain ∧ Q.label (⊥ : Q.tree) = 2 ∧
          MixedTail Q ∧ Nat.card Q.tree ≤ 4 ∧ ¬ Embeds P Q := by
  cases tail with
  | nil => simp at hlarge
  | cons P ts =>
    cases ts with
    | nil => simp at hlarge
    | cons Q xs =>
      rcases third_prefix_cases hbad with h | h | ⟨⟨chain, hP⟩, hQ, hm, hc, he⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨P, Q, xs, chain, rfl, hP, hQ, hm, hc, he⟩)

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill.Replacement

variable {S : RootedTree} {F : S → RootedTree}

/-- Vertices obtained by inserting one fibre at each skeleton vertex. -/
abbrev Vertex (F : S → RootedTree) : Type := Lex (Σ i : S, F i)

/-- Non-maximal skeleton vertices retain exactly one vertex. -/
def LeafFibres (F : S → RootedTree) : Prop :=
  ∀ i j : S, i < j → ∀ a : F i, a = ⊥

private theorem le_index {a b : Vertex F} (h : a ≤ b) : a.1 ≤ b.1 := by
  rcases Sigma.Lex.le_def.mp h with hlt | ⟨he, _⟩
  · exact hlt.le
  · exact he.le

private theorem le_of_index_lt {a b : Vertex F} (h : a.1 < b.1) : a ≤ b :=
  Sigma.Lex.le_def.mpr (Or.inl h)

private theorem lt_of_index_lt {a b : Vertex F} (h : a.1 < b.1) : a < b :=
  Sigma.Lex.lt_def.mpr (Or.inl h)

private def point (i : S) (a : F i) : Vertex F := toLex ⟨i, a⟩

private theorem le_same {i : S} {a b : F i} :
    point i a ≤ point i b ↔ a ≤ b := by
  constructor
  · intro h
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨_, hle⟩
    · exact (lt_irrefl i hlt).elim
    · exact hle
  · intro h
    exact Sigma.Lex.le_def.mpr (Or.inr ⟨rfl, h⟩)

private theorem lt_same {i : S} {a b : F i} :
    point i a < point i b ↔ a < b := by
  constructor
  · intro h
    rcases Sigma.Lex.lt_def.mp h with hlt | ⟨_, hlt⟩
    · exact (lt_irrefl i hlt).elim
    · exact hlt
  · intro h
    exact Sigma.Lex.lt_def.mpr (Or.inr ⟨rfl, h⟩)

private def base (i : S) : Vertex F := ⟨i, ⊥⟩

private theorem base_le {i : S} {x : Vertex F} (h : i ≤ x.1) : base i ≤ x := by
  obtain ⟨j, a⟩ := x
  rcases lt_or_eq_of_le h with hlt | he
  · exact le_of_index_lt hlt
  · change i = j at he
    subst j
    exact le_same.mpr bot_le

private theorem le_base (hF : LeafFibres F) {x : Vertex F} {i j : S}
    (hx : x.1 ≤ i) (hij : i < j) : x ≤ base i := by
  obtain ⟨k, a⟩ := x
  rcases lt_or_eq_of_le hx with hlt | he
  · exact le_of_index_lt hlt
  · change k = i at he
    subst k
    exact le_same.mpr ((hF i j hij a).le)

private noncomputable def meet (a b : Vertex F) : Vertex F := by
  classical
  exact if h : a.1 = b.1 then ⟨b.1, h.rec a.2 ⊓ b.2⟩ else base (a.1 ⊓ b.1)

private theorem meet_same {i : S} (a b : F i) :
    meet (⟨i, a⟩ : Vertex F) ⟨i, b⟩ = ⟨i, a ⊓ b⟩ := by
  unfold meet
  exact dif_pos rfl

private theorem meet_distinct {a b : Vertex F} (h : a.1 ≠ b.1) :
    meet a b = base (a.1 ⊓ b.1) := by
  unfold meet
  exact dif_neg h

private theorem meet_glb (hF : LeafFibres F) (a b : Vertex F) :
    meet a b ≤ a ∧ meet a b ≤ b ∧ ∀ c : Vertex F, c ≤ a → c ≤ b → c ≤ meet a b := by
  obtain ⟨i, u⟩ := a
  obtain ⟨j, v⟩ := b
  by_cases h : i = j
  · subst j
    with_unfolding_all rw [meet_same]
    refine ⟨le_same.mpr inf_le_left, le_same.mpr inf_le_right, ?_⟩
    rintro ⟨k, w⟩ hca hcb
    rcases lt_or_eq_of_le (le_index hca) with hlt | he
    · exact le_of_index_lt hlt
    · change k = i at he
      subst k
      exact le_same.mpr (le_inf (le_same.mp hca) (le_same.mp hcb))
  · have hm := meet_distinct (a := point i u) (b := point j v) h
    refine ⟨hm ▸ base_le inf_le_left, hm ▸ base_le inf_le_right, ?_⟩
    intro c hca hcb
    have hle : c.1 ≤ i ⊓ j := le_inf (le_index hca) (le_index hcb)
    by_cases he : i ⊓ j = i
    · exact hm ▸ le_base hF hle (lt_of_le_of_ne inf_le_right (by change i ⊓ j ≠ j; rwa [he]))
    · exact hm ▸ le_base hF hle (lt_of_le_of_ne inf_le_left he)

private noncomputable abbrev infOrder (hF : LeafFibres F) : SemilatticeInf (Vertex F) where
  toPartialOrder := inferInstance
  inf := meet
  inf_le_left a b := (meet_glb hF a b).1
  inf_le_right a b := (meet_glb hF a b).2.1
  le_inf _ a b ha hb := (meet_glb hF a b).2.2 _ ha hb

private noncomputable def parent (a : Vertex F) : Vertex F := by
  classical
  exact if a.2 = ⊥ then base (Order.pred a.1) else ⟨a.1, Order.pred a.2⟩

private theorem parent_zero {a : Vertex F} (h : a.2 = ⊥) :
    parent a = base (Order.pred a.1) := by
  unfold parent
  exact if_pos h

private theorem parent_nonzero {a : Vertex F} (h : a.2 ≠ ⊥) :
    parent a = point a.1 (Order.pred a.2) := by
  unfold parent
  exact if_neg h

private theorem parent_le (a : Vertex F) : parent a ≤ a := by
  classical
  by_cases h : a.2 = ⊥
  · exact parent_zero h ▸ base_le (Order.pred_le a.1)
  · exact parent_nonzero h ▸ (le_same (F := F)).mpr (Order.pred_le a.2)

private theorem fibre_le_pred {i : S} {u v : F i} (h : u < v) :
    u ≤ Order.pred v := Order.le_pred_of_lt h

private theorem parent_of_lt (hF : LeafFibres F) {a b : Vertex F} (hab : a < b) :
    a ≤ parent b := by
  classical
  obtain ⟨i, u⟩ := a
  obtain ⟨j, v⟩ := b
  by_cases h : i = j
  · subst j
    have huv := (lt_same (F := F) (i := i) (a := u) (b := v)).mp hab
    have hv : v ≠ ⊥ := fun he => not_lt_of_ge (he ▸ bot_le) huv
    exact parent_nonzero (a := point i v) hv ▸
      (le_same (F := F) (i := i)).mpr (fibre_le_pred (F := F) (i := i) huv)
  · have hij : i < j := lt_of_le_of_ne (le_index hab.le) h
    by_cases hv : v = ⊥
    · have hh : point i u ≤ base (Order.pred j) := by
        have hu : point i u = base i := congrArg (point i) (hF i j hij u)
        exact hu ▸ base_le (Order.le_pred_of_lt hij)
      exact parent_zero (a := point j v) hv ▸ hh
    · exact parent_nonzero (a := point j v) hv ▸ le_of_index_lt hij

private noncomputable abbrev predOrder (hF : LeafFibres F) : PredOrder (Vertex F) where
  pred := parent
  pred_le := parent_le
  le_pred_of_lt := parent_of_lt hF
  min_of_le_pred := by
    classical
    rintro ⟨i, a⟩ ha x _
    by_cases h : a = ⊥
    · by_cases hi : i = ⊥
      · subst a
        subst i
        exact bot_le
      · have hmin : ¬ IsMin i := not_isMin_of_lt (bot_lt_iff_ne_bot.mpr hi)
        have hh : parent (point i a) < point i a :=
          parent_zero (a := point i a) h ▸ lt_of_index_lt (Order.pred_lt_of_not_isMin hmin)
        exact (not_lt_of_ge ha hh).elim
    · have hmin : ¬ IsMin a := not_isMin_of_lt (bot_lt_iff_ne_bot.mpr h)
      have hh : parent (point i a) < point i a :=
        parent_nonzero (a := point i a) h ▸ (lt_same (F := F)).mpr (Order.pred_lt_of_not_isMin hmin)
      exact (not_lt_of_ge ha hh).elim

private theorem finite_wf (α : Type) [PartialOrder α] [Finite α] :
    WellFounded ((· < ·) : α → α → Prop) := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let below (x : α) := Finset.univ.filter (fun y => y < x)
  have hmem (x y : α) : y ∈ below x ↔ y < x := by simp [below]
  apply Subrelation.wf _ (measure (fun x => (below x).card)).wf
  intro x y h
  change (below x).card < (below y).card
  apply Finset.card_lt_card
  have hsub : below x ⊆ below y :=
    fun z hz => (hmem y z).2 (((hmem x z).1 hz).trans h)
  exact lt_of_le_not_ge hsub (fun hh => (lt_irrefl x) ((hmem x x).1 (hh ((hmem y x).2 h))))

/-- Replace each maximal skeleton vertex by its prescribed rooted tree. -/
noncomputable def tree (F : S → RootedTree) (hF : LeafFibres F)
    (hfS : Finite S) (hfF : ∀ i, Finite (F i)) : RootedTree := by
  letI : Finite S := hfS
  letI (i : S) : Finite (F i) := hfF i
  letI : Finite (Vertex F) := inferInstanceAs (Finite (Σ i : S, F i))
  letI : SemilatticeInf (Vertex F) := infOrder hF
  letI : PredOrder (Vertex F) := predOrder hF
  letI : WellFoundedLT (Vertex F) := ⟨finite_wf (Vertex F)⟩
  exact {
    α := Vertex F
    orderBot := { bot := base ⊥, bot_le := fun _ => base_le bot_le }
    isPredArchimedean := WellFoundedLT.toIsPredArchimedean }

/-- Fibre index, forgetting the inserted tree. -/
def project {hF : LeafFibres F} {hS : Finite S} {h : ∀ i, Finite (F i)}
    (x : tree F hF hS h) : S :=
  (show Vertex F from x).1

theorem project_inf {hF : LeafFibres F} {hS : Finite S} {h : ∀ i, Finite (F i)}
    (x y : tree F hF hS h) :
    project (x ⊓ y) = project x ⊓ project y := by
  change Vertex F at x y
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  change (meet (⟨i, a⟩ : Vertex F) ⟨j, b⟩).1 = i ⊓ j
  by_cases he : i = j
  · subst j
    with_unfolding_all rw [meet_same, inf_idem]
  · with_unfolding_all rw [meet_distinct (a := (⟨i, a⟩ : Vertex F)) (b := ⟨j, b⟩) he]
    rfl

/-- Choosing one representative in each fibre gives a section preserving meets. -/
def sectionOf {hF : LeafFibres F} {hS : Finite S} {h : ∀ i, Finite (F i)}
    (r : ∀ i : S, F i) (i : S) : tree F hF hS h :=
  (⟨i, r i⟩ : Vertex F)

theorem sectionOf_project {hF : LeafFibres F} {hS : Finite S} {h : ∀ i, Finite (F i)}
    (r : ∀ i : S, F i) (i : S) :
    project (sectionOf (hF := hF) (hS := hS) (h := h) r i) = i := rfl

theorem sectionOf_inf {hF : LeafFibres F} {hS : Finite S} {h : ∀ i, Finite (F i)}
    (r : ∀ i : S, F i) (i j : S) :
    sectionOf (hF := hF) (hS := hS) (h := h) r (i ⊓ j) =
      sectionOf r i ⊓ sectionOf r j := by
  change (⟨i ⊓ j, r (i ⊓ j)⟩ : Vertex F) = meet ⟨i, r i⟩ ⟨j, r j⟩
  by_cases he : i = j
  · subst j
    with_unfolding_all rw [meet_same, inf_idem, inf_idem]
  · with_unfolding_all rw [meet_distinct (a := (⟨i, r i⟩ : Vertex F)) (b := ⟨j, r j⟩) he]
    have hh : r (i ⊓ j) = ⊥ := by
      by_cases hi : i ⊓ j = i
      · exact hF _ j (lt_of_le_of_ne inf_le_right (by rwa [hi])) _
      · exact hF _ i (lt_of_le_of_ne inf_le_left hi) _
    change (⟨i ⊓ j, r (i ⊓ j)⟩ : Vertex F) = ⟨i ⊓ j, ⊥⟩
    with_unfolding_all rw [hh]

theorem card_tree (F : S → RootedTree) (hF : LeafFibres F) (hfS : Finite S)
    (hfF : ∀ i, Finite (F i)) :
    letI : Finite S := hfS
    letI : Fintype S := Fintype.ofFinite S
    Nat.card (tree F hF hfS hfF) = ∑ i : S, Nat.card (F i) := by
  let : Finite S := hfS
  let : Fintype S := Fintype.ofFinite S
  let (i : S) : Finite (F i) := hfF i
  let (i : S) : Fintype (F i) := Fintype.ofFinite (F i)
  change Nat.card (Σ i : S, F i) = ∑ i : S, Nat.card (F i)
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

end OMA.S_mo_515469.Fill.Replacement

namespace OMA.S_mo_515469.Fill

noncomputable section

abbrev FanSlot (Q : LTree) (w : ℕ) :=
  {q : Q.tree // IsMax q} × Fin w

private abbrev fanSlots (Q : LTree) (w : ℕ) : Fintype (FanSlot Q w) := by
  letI : Finite Q.tree := Q.finite
  exact Fintype.ofFinite _

private abbrev fanAnchor (Q : LTree) (w : ℕ) (p : FanSlot Q w) : Q.tree := p.1.val

/-- Copy a bleached prefix and add a fan of b children below each of its leaves. -/
abbrev fanBase (Q : LTree) (w : ℕ) : LTree :=
  @Leaves.grow (bleached Q) (FanSlot Q w) (fanSlots Q w) (fanAnchor Q w) (fun _ => 1)

abbrev fanHeight (Q : LTree) (w : ℕ) (x : (fanBase Q w).tree) : ℕ :=
  match (show Leaves.Node (bleached Q) (fanAnchor Q w) from x) with
  | .old _ => 0
  | .leaf p => if p.2.val = 0 then 2 else 0

/-- At each fan, the child indexed by zero receives a two-vertex c tail. -/
abbrev fanBlock (Q : LTree) (w : ℕ) : LTree := shortRouteE (fanBase Q w) (fanHeight Q w)

theorem fan_block_safe (Q : LTree) (w : ℕ) : RouteSafe (fanBlock Q w) := by
  refine route_safe_short (fanBase Q w) (fanHeight Q w) ?_ ?_
  · intro x
    change Leaves.Node (bleached Q) (fanAnchor Q w) at x
    cases x
    · exact (by decide : (2 : Fin 3) ≠ 0)
    · exact (by decide : (1 : Fin 3) ≠ 0)
  · intro x hx y hxy
    change Leaves.Node (bleached Q) (fanAnchor Q w) at x y
    cases x with
    | old _ => exact ((by decide : (2 : Fin 3) ≠ 1) hx).elim
    | leaf i =>
      cases y with
      | old y => exact (Leaves.not_leaf_le_old _ _ hxy).elim
      | leaf j => exact (Leaves.leaf_le_leaf_iff j i).2 ((Leaves.leaf_le_leaf_iff i j).1 hxy).symm

private abbrev fanLeafCount (Q : LTree) := Nat.card {q : Q.tree // IsMax q}

private theorem fan_slot_card (Q : LTree) (w : ℕ) :
    @Fintype.card (FanSlot Q w) (fanSlots Q w) = fanLeafCount Q * w := by
  let : Finite Q.tree := Q.finite
  let : Fintype (FanSlot Q w) := fanSlots Q w
  change Fintype.card (FanSlot Q w) = fanLeafCount Q * w
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_fin]

private theorem fan_first_card (Q : LTree) (w : ℕ) :
    @Fintype.card (ShortRouteFirstIndex (fanBase Q w) (fanHeight Q w))
      (shortRouteFirstFintype (fanBase Q w) (fanHeight Q w)) ≤ fanLeafCount Q := by
  let : Finite Q.tree := Q.finite
  let : Finite (fanBase Q w).tree := (fanBase Q w).finite
  let : Fintype (ShortRouteFirstIndex (fanBase Q w) (fanHeight Q w)) :=
    shortRouteFirstFintype (fanBase Q w) (fanHeight Q w)
  rw [← Nat.card_eq_fintype_card]
  have hslot (x : ShortRouteFirstIndex (fanBase Q w) (fanHeight Q w)) :
      ∃ p : FanSlot Q w, x.val = Leaves.Node.leaf p ∧ p.2.val = 0 := by
    obtain ⟨x, hx⟩ := x
    change 1 ≤ fanHeight Q w x at hx
    cases x with
    | old _ => simp at hx
    | leaf p =>
      refine ⟨p, rfl, ?_⟩
      change 1 ≤ (if p.2.val = 0 then 2 else 0) at hx
      by_contra hp
      simp [hp] at hx
  let f (x : ShortRouteFirstIndex (fanBase Q w) (fanHeight Q w)) :
      {q : Q.tree // IsMax q} := (hslot x).choose.1
  apply Nat.card_le_card_of_injective f
  intro x y hxy
  refine Subtype.ext ((hslot x).choose_spec.1.trans ?_)
  have he : (hslot x).choose = (hslot y).choose :=
    Prod.ext hxy (Fin.ext ((hslot x).choose_spec.2.trans (hslot y).choose_spec.2.symm))
  rw [he]
  exact (hslot y).choose_spec.1.symm

theorem fan_block_card (Q : LTree) {w : ℕ} (hq : Nat.card Q.tree ≤ 4) (hw : 3 ≤ w) :
    Nat.card (fanBlock Q w).tree ≤ 9 * w := by
  let : Finite Q.tree := Q.finite
  let S := fanBase Q w
  let h := fanHeight Q w
  let : Fintype (FanSlot Q w) := fanSlots Q w
  let : Fintype (ShortRouteFirstIndex S h) := shortRouteFirstFintype S h
  let : Fintype (ShortRouteSecondIndex S h) := shortRouteSecondFintype S h
  have hbase : Nat.card S.tree = Nat.card Q.tree + fanLeafCount Q * w := by
    change Nat.card (fanBase Q w).tree = _
    exact (@Leaves.card_grow (bleached Q) (FanSlot Q w) (fanSlots Q w)
      (fanAnchor Q w) (fun _ => 1)).trans (congrArg (Nat.card Q.tree + ·) (fan_slot_card Q w))
  have hfirst := fan_first_card Q w
  have hsecond : Fintype.card (ShortRouteSecondIndex S h) ≤ Fintype.card (ShortRouteFirstIndex S h) :=
    Fintype.card_le_of_injective (fun x => x.val) Subtype.val_injective
  have hcount : fanLeafCount Q ≤ Nat.card Q.tree :=
    Nat.card_le_card_of_injective (fun x : {q : Q.tree // IsMax q} => x.val) Subtype.val_injective
  change Nat.card (shortRouteE S h).tree ≤ _
  have hcard : Nat.card (shortRouteE S h).tree = Nat.card S.tree +
      Fintype.card (ShortRouteFirstIndex S h) + Fintype.card (ShortRouteSecondIndex S h) := by
    unfold shortRouteE shortRouteFirst
    rw [Leaves.card_grow, Leaves.card_grow]
  rw [hcard, hbase]
  have hlw : fanLeafCount Q * w + fanLeafCount Q + fanLeafCount Q =
      fanLeafCount Q * (w + 2) := by rw [Nat.mul_add, Nat.mul_succ, Nat.mul_one]; omega
  have hbound := fourth_fan_card_bound hq hcount hw
  change Fintype.card (ShortRouteFirstIndex S h) ≤ fanLeafCount Q at hfirst
  omega

end

end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill

noncomputable section
open scoped BigOperators

namespace Replacement

variable {S : RootedTree} {F : S → RootedTree}
variable {hF : LeafFibres F} {hS : Finite S} {hf : ∀ i, Finite (F i)}

def pointOf (i : S) (a : F i) : tree F hF hS hf :=
  (⟨i, a⟩ : Vertex F)

theorem pointOf_le_iff {i : S} {a b : F i} :
    pointOf (hF := hF) (hS := hS) (hf := hf) i a ≤ pointOf i b ↔ a ≤ b := by
  show (toLex (⟨i, a⟩ : Σ j : S, F j)) ≤ toLex ⟨i, b⟩ ↔ a ≤ b
  constructor
  · intro h
    rcases Sigma.Lex.le_def.mp h with hlt | ⟨_, hle⟩
    · exact (lt_irrefl i hlt).elim
    · exact hle
  · exact fun h => Sigma.Lex.le_def.mpr (Or.inr ⟨rfl, h⟩)

theorem pointOf_lt_iff {i : S} {a b : F i} :
    pointOf (hF := hF) (hS := hS) (hf := hf) i a < pointOf i b ↔ a < b := by
  simp only [lt_iff_le_not_ge, pointOf_le_iff]

@[simp] theorem project_pointOf (i : S) (a : F i) :
    project (pointOf (hF := hF) (hS := hS) (hf := hf) i a) = i := rfl

theorem project_mono : Monotone (project (hF := hF) (hS := hS) (h := hf)) := by
  intro x y hx
  exact inf_eq_left.mp ((project_inf x y).symm.trans (congrArg project (inf_eq_left.mpr hx)))

theorem pointOf_lt_of_lt {i j : S} {a : F i} {b : F j} (h : i < j) :
    pointOf (hF := hF) (hS := hS) (hf := hf) i a < pointOf j b := by
  show (toLex (⟨i, a⟩ : Σ k : S, F k)) < toLex ⟨j, b⟩
  exact Sigma.Lex.lt_def.mpr (Or.inl h)

theorem pointOf_inf {i : S} (a b : F i) :
    pointOf (hF := hF) (hS := hS) (hf := hf) i (a ⊓ b) =
      pointOf i a ⊓ pointOf i b := by
  apply le_antisymm
  · exact le_inf (pointOf_le_iff.mpr inf_le_left) (pointOf_le_iff.mpr inf_le_right)
  · have hi : project (pointOf (hF := hF) (hS := hS) (hf := hf) i a ⊓ pointOf i b) = i := by
      rw [project_inf, project_pointOf, project_pointOf, inf_idem]
    generalize he : pointOf (hF := hF) (hS := hS) (hf := hf) i a ⊓ pointOf i b = x at hi ⊢
    obtain ⟨j, u⟩ := x
    change j = i at hi
    subst j
    have hl : pointOf (hF := hF) (hS := hS) (hf := hf) i u ≤ pointOf i a := by
      exact le_of_eq (show pointOf i u = _ from he.symm) |>.trans inf_le_left
    have hr : pointOf (hF := hF) (hS := hS) (hf := hf) i u ≤ pointOf i b := by
      exact le_of_eq (show pointOf i u = _ from he.symm) |>.trans inf_le_right
    exact pointOf_le_iff.mpr (le_inf (pointOf_le_iff.mp hl) (pointOf_le_iff.mp hr))

def assemble (L : S → LTree) (h : LeafFibres (fun i => (L i).tree)) (hs : Finite S) : LTree where
  tree := tree (fun i => (L i).tree) h hs (fun i => (L i).finite)
  finite := by
    let : Finite S := hs
    let (i : S) : Finite (L i).tree := (L i).finite
    exact inferInstanceAs (Finite (Σ i : S, (L i).tree))
  label := fun x => (L (project x)).label (show Vertex (fun i => (L i).tree) from x).2

/-- Safety is inherited when the only fibres containing b lie over maximal vertices. -/
theorem assemble_safe (L : S → LTree) (h : LeafFibres (fun i => (L i).tree)) (hs : Finite S)
    (safe : ∀ i, RouteSafe (L i))
    (maximal : ∀ i x, (L i).label x = 1 → IsMax i) : RouteSafe (assemble L h hs) := by
  let pt (i : S) (a : (L i).tree) : (assemble L h hs).tree :=
    pointOf (hF := h) (hS := hs) (hf := fun i => (L i).finite) i a
  have restrict {i : S} {a : (L i).tree} {y : (assemble L h hs).tree}
      (hi : IsMax i) (hy : pt i a < y) :
      ∃ b : (L i).tree, y = pt i b ∧ a < b := by
    have hp : i ≤ project (hF := h) (hS := hs) (h := fun j => (L j).finite) y :=
      project_mono (hF := h) (hS := hs) (hf := fun j => (L j).finite) hy.le
    obtain ⟨j, b⟩ := y
    change i ≤ j at hp
    have he : i = j := le_antisymm hp (hi hp)
    subst j
    exact ⟨b, rfl, (pointOf_lt_iff (hF := h) (hS := hs) (hf := fun j => (L j).finite)).mp hy⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, a⟩
    exact (safe i).1 a
  · rintro ⟨i, a⟩ ha
    have hi := maximal i a ha
    obtain ⟨hn, hc⟩ := (safe i).2.1 a ha
    constructor
    · intro x hx
      obtain ⟨b, rfl, hb⟩ := restrict hi hx
      exact hn b hb
    · intro x y hx hy hcx hcy
      obtain ⟨b, rfl, hb⟩ := restrict hi hx
      obtain ⟨c, rfl, hc'⟩ := restrict hi hy
      rcases hc b c hb hc' hcx hcy with hbc | hcb
      · exact Or.inl (pointOf_le_iff.mpr hbc)
      · exact Or.inr (pointOf_le_iff.mpr hcb)
  · rintro ⟨i, a⟩ v ha hv ⟨hc, x, y, hx, hy, hcx, hcy⟩
    have hi := maximal i a ha
    obtain ⟨b, rfl, hb⟩ := restrict hi hv
    obtain ⟨c, rfl, hcc⟩ := restrict hi hx
    obtain ⟨d, rfl, hd⟩ := restrict hi hy
    exact (safe i).2.2 a b ha hb ⟨hc, c, d, hcc, hd, hcx, hcy⟩

end Replacement

namespace FourthFan

abbrev S (T : LTree) : LTree := skeletonTree T

abbrev OriginalC (T : LTree) := {i : (S T).tree // (S T).label i = 2}
abbrev MarkerSlot (T : LTree) := OriginalC T × Fin 4

private abbrev markerSlots (T : LTree) : Fintype (MarkerSlot T) := by
  letI : Finite (S T).tree := (S T).finite
  exact Fintype.ofFinite _

abbrev markerAnchor (T : LTree) (p : MarkerSlot T) : (S T).tree := p.1.val

abbrev scaffold (T : LTree) : LTree :=
  @Leaves.grow (S T) (MarkerSlot T) (markerSlots T) (markerAnchor T) (fun _ => 2)

def singleton (color : Fin 3) : LTree := { firstTree with label := fun _ => color }

def markerBlock (i : Fin 4) : LTree :=
  if i = 0 then unaryC (unaryC (singleton 2)) else singleton 2

def bBlock (Q : LTree) (n : ℕ) : LTree :=
  if n = 0 then singleton 1 else if n = 1 then secondTree 2 else fanBlock (S Q) (n + 1)

def weight (T : LTree) (i : (S T).tree) : ℕ :=
  coneWeight T (show Subtype (Keep T) from i).val

def blocks (Q T : LTree) (i : (scaffold T).tree) : LTree :=
  match (show Leaves.Node (S T) (markerAnchor T) from i) with
  | .old x => if (S T).label x = 1 then bBlock Q (weight T x) else singleton 2
  | .leaf p => markerBlock p.2

theorem old_b_max (T : LTree) {i : (S T).tree} (hi : (S T).label i = 1) :
    IsMax (show (scaffold T).tree from Leaves.Node.old i) := by
  intro x hx
  change Leaves.Node (S T) (markerAnchor T) at x
  cases x with
  | old j => exact skeleton_b_maximal (T := T) hi hx
  | leaf p =>
    have h : i ≤ p.1.val := hx
    have he := le_antisymm h (skeleton_b_maximal (T := T) hi h)
    exact ((by decide : (2 : Fin 3) ≠ 1) (p.1.property.symm.trans ((congrArg (S T).label he).symm.trans hi))).elim

theorem leaf_max (T : LTree) (p : MarkerSlot T) :
    IsMax (show (scaffold T).tree from Leaves.Node.leaf p) := by
  intro x hx
  change Leaves.Node (S T) (markerAnchor T) at x
  cases x with
  | old _ => exact hx.elim
  | leaf q =>
    have h : p = q := hx
    exact h.symm

theorem leafFibres (Q T : LTree) : Replacement.LeafFibres (fun i => (blocks Q T i).tree) := by
  intro i j hij a
  change Leaves.Node (S T) (markerAnchor T) at i
  cases i with
  | old x =>
    by_cases hx : (S T).label x = 1
    · exact ((not_le_of_gt hij) (old_b_max T hx hij.le)).elim
    · revert a
      change ∀ a : (if (S T).label x = 1 then bBlock Q (weight T x) else singleton 2).tree, a = ⊥
      rw [if_neg hx]
      intro a
      exact Subsingleton.elim (show Fin 1 from a) 0
  | leaf p => exact ((not_le_of_gt hij) (leaf_max T p hij.le)).elim

/-- The fixed-fourth-tree encoding, with one fibre per vertex of the decorated skeleton. -/
def code (Q T : LTree) : LTree :=
  Replacement.assemble (blocks Q T) (leafFibres Q T) (scaffold T).finite

def vertex (Q T : LTree) (i : (scaffold T).tree) (x : (blocks Q T i).tree) : (code Q T).tree :=
  Replacement.pointOf (hF := leafFibres Q T) (hS := (scaffold T).finite)
    (hf := fun i => (blocks Q T i).finite) i x

def index (Q T : LTree) (x : (code Q T).tree) : (scaffold T).tree :=
  Replacement.project (hF := leafFibres Q T) (hS := (scaffold T).finite)
    (h := fun i => (blocks Q T i).finite) x

def project (Q T : LTree) (x : (code Q T).tree) : (S T).tree :=
  Leaves.anchor (show Leaves.Node (S T) (markerAnchor T) from index Q T x)

@[simp] theorem label_vertex (Q T : LTree) (i : (scaffold T).tree) (x : (blocks Q T i).tree) :
    (code Q T).label (vertex Q T i x) = (blocks Q T i).label x := rfl

@[simp] theorem index_vertex (Q T : LTree) (i : (scaffold T).tree) (x : (blocks Q T i).tree) :
    index Q T (vertex Q T i x) = i := rfl

theorem anchor_inf (T : LTree) (x y : (scaffold T).tree) :
    Leaves.anchor (show Leaves.Node (S T) (markerAnchor T) from x ⊓ y) =
      Leaves.anchor (show Leaves.Node (S T) (markerAnchor T) from x) ⊓ Leaves.anchor y := by
  classical
  change Leaves.Node (S T) (markerAnchor T) at x y
  cases x with
  | old x => rfl
  | leaf p =>
    cases y with
    | old y => rfl
    | leaf q =>
      change Leaves.anchor (Leaves.meet (.leaf p) (.leaf q)) = _
      by_cases h : p = q
      · subst q
        simp [Leaves.meet, Leaves.anchor]
      · simp [Leaves.meet, Leaves.anchor, h]

theorem project_inf (Q T : LTree) (x y : (code Q T).tree) :
    project Q T (x ⊓ y) = project Q T x ⊓ project Q T y := by
  have hm : index Q T (x ⊓ y) = index Q T x ⊓ index Q T y :=
    Replacement.project_inf (hF := leafFibres Q T) (hS := (scaffold T).finite)
      (h := fun i => (blocks Q T i).finite) x y
  exact (congrArg (fun i : (scaffold T).tree => Leaves.anchor
    (show Leaves.Node (S T) (markerAnchor T) from i)) hm).trans (anchor_inf T _ _)

theorem representative_inf (Q T : LTree)
    (r : ∀ i : (S T).tree, (blocks Q T (Leaves.Node.old i)).tree) (i j : (S T).tree) :
    vertex Q T (.old (i ⊓ j)) (r (i ⊓ j)) =
      vertex Q T (.old i) (r i) ⊓ vertex Q T (.old j) (r j) := by
  let a (x : (scaffold T).tree) : (blocks Q T x).tree :=
    match (show Leaves.Node (S T) (markerAnchor T) from x) with
    | .old s => r s
    | .leaf _ => ⊥
  exact Replacement.sectionOf_inf (hF := leafFibres Q T) (hS := (scaffold T).finite)
    (h := fun x => (blocks Q T x).finite) a (.old i) (.old j)

private theorem singleton_safe {c : Fin 3} (hc : c ≠ 0) : RouteSafe (singleton c) := by
  have hs (x y : (singleton c).tree) : ¬ x < y := by
    change Fin 1 at x y
    exact not_lt_of_ge (le_of_eq (Subsingleton.elim y x))
  exact ⟨fun _ => hc, fun b _ => ⟨fun x h => (hs b x h).elim,
    fun x _ h => (hs b x h).elim⟩, fun b v _ h => (hs b v h).elim⟩

private theorem small_two_safe : RouteSafe (secondTree 2) := by
  have top_of_lt {b v : (secondTree 2).tree} (h : b < v) : (show Fin 2 from v) = (1 : Fin 2) := by
    change Fin 2 at b v
    apply Fin.ext
    change b.val < v.val at h
    have hv := v.isLt
    change v.val = 1
    omega
  have not_above {v x : (secondTree 2).tree} (hv : (show Fin 2 from v) = (1 : Fin 2)) : ¬ v < x := by
    intro h
    change (v : Fin 2).val < (x : Fin 2).val at h
    rw [hv] at h
    have hx := (x : Fin 2).isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro v
    change (if (show Fin 2 from v) = (0 : Fin 2) then (1 : Fin 3) else 2) ≠ 0
    split <;> decide
  · intro b _
    constructor
    · intro v hb
      have hv := top_of_lt hb
      change (if (show Fin 2 from v) = (0 : Fin 2) then (1 : Fin 3) else 2) ≠ 1
      rw [hv]
      decide
    · intro x y hx hy _ _
      exact Or.inl (le_of_eq ((top_of_lt hx).trans (top_of_lt hy).symm))
  · rintro b v _ hb ⟨_, x, _, hx, _⟩
    exact not_above (top_of_lt hb) hx

private theorem bBlock_safe (Q : LTree) (n : ℕ) : RouteSafe (bBlock Q n) := by
  unfold bBlock
  split
  · exact singleton_safe (by decide)
  · split
    · exact small_two_safe
    · exact fan_block_safe (S Q) (n + 1)

private theorem markerBlock_safe (i : Fin 4) : RouteSafe (markerBlock i) := by
  unfold markerBlock
  split
  · exact route_safe_unary (route_safe_unary (singleton_safe (by decide)))
  · exact singleton_safe (by decide)

theorem code_safe (Q T : LTree) : RouteSafe (code Q T) := by
  apply Replacement.assemble_safe
  · intro i
    change Leaves.Node (S T) (markerAnchor T) at i
    cases i with
    | old x =>
      change RouteSafe (if (S T).label x = 1 then bBlock Q (weight T x) else singleton 2)
      split
      · exact bBlock_safe Q (weight T x)
      · exact singleton_safe (by decide)
    | leaf p => exact markerBlock_safe p.2
  · intro i
    change Leaves.Node (S T) (markerAnchor T) at i
    cases i with
    | old x =>
      by_cases hx : (S T).label x = 1
      · exact fun _ _ => old_b_max T hx
      · change ∀ a : (if (S T).label x = 1 then bBlock Q (weight T x) else singleton 2).tree,
          (if (S T).label x = 1 then bBlock Q (weight T x) else singleton 2).label a = 1 → _
        rw [if_neg hx]
        exact fun _ ha => ((by decide : (2 : Fin 3) ≠ 1) ha).elim
    | leaf p => exact fun _ _ => leaf_max T p

end FourthFan
end
end OMA.S_mo_515469.Fill

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section
open scoped BigOperators

def originalIndex (T : LTree) (x : T.tree) : (S T).tree :=
  (⟨coreOf T x, core_keep T x⟩ : Subtype (Keep T))

abbrev OriginalFiber (T : LTree) (i : (S T).tree) := {x : T.tree // originalIndex T x = i}

private theorem card_originalFiber_b (T : LTree) (i : (S T).tree)
    (hi : (S T).label i = 1) : Nat.card (OriginalFiber T i) = weight T i + 1 := by
  classical
  let : Finite T.tree := T.finite
  let r : Subtype (Keep T) := i
  have h (x : T.tree) : originalIndex T x = i ↔ r.val ≤ x := by
    constructor
    · intro hx
      have he : coreOf T x = r.val := congrArg (fun z : Subtype (Keep T) => z.val) hx
      exact he ▸ core_le T x
    · intro hx
      exact Subtype.ext (core_unique T hx r.property (Or.inr hi))
  let e : {x : T.tree // r.val ≤ x} ≃ Unit ⊕ {x : T.tree // r.val < x} :=
    { toFun := fun x =>
        if he : r.val = x.val then .inl () else .inr ⟨x.val, lt_of_le_of_ne x.property he⟩
      invFun := fun
        | .inl _ => ⟨r.val, le_rfl⟩
        | .inr x => ⟨x.val, x.property.le⟩
      left_inv := by
        intro x
        by_cases he : r.val = x.val
        · simp only [dif_pos he]
          exact Subtype.ext he
        · simp only [dif_neg he]
      right_inv := by
        intro x
        cases x with
        | inl a => cases a; simp
        | inr a => simp [ne_of_lt a.property] }
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans e), Nat.card_sum]
  change Nat.card Unit + weight T i = weight T i + 1
  simp [Nat.add_comm]

private theorem card_originalFiber_other (T : LTree) (i : (S T).tree)
    (hi : (S T).label i ≠ 1) : Nat.card (OriginalFiber T i) = 1 := by
  let r : Subtype (Keep T) := i
  have h (x : T.tree) : originalIndex T x = i ↔ x = r.val := by
    constructor
    · intro hx
      have he : coreOf T x = r.val := congrArg (fun z : Subtype (Keep T) => z.val) hx
      rcases core_eq_or_b T x with hh | hb
      · exact hh.symm.trans he
      · exact (hi ((congrArg T.label he).symm.trans hb)).elim
    · rintro rfl
      exact Subtype.ext (core_eq_of_keep T r.property)
  let e : {x : T.tree // x = r.val} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨r.val, rfl⟩
      left_inv := fun x => Subtype.ext x.property.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr ((Equiv.subtypeEquivRight h).trans e)]
  simp

private theorem card_singleton (c : Fin 3) : Nat.card (singleton c).tree = 1 := by
  change Nat.card (Fin 1) = 1
  exact Nat.card_fin 1

private theorem card_markerBlock (i : Fin 4) :
    Nat.card (markerBlock i).tree = if i = 0 then 3 else 1 := by
  unfold markerBlock
  split
  · rw [card_unaryC, card_unaryC, card_singleton]
  · exact card_singleton 2

private theorem card_bBlock (Q : LTree) (n : ℕ) (hq : Nat.card Q.tree ≤ 4) :
    Nat.card (bBlock Q n).tree ≤ 9 * (n + 1) := by
  unfold bBlock
  split
  · rw [card_singleton]
    omega
  · split
    · change Nat.card (Fin 2) ≤ _
      rw [Nat.card_fin]
      omega
    · apply fan_block_card
      · exact (skeleton_card_le Q).trans hq
      · omega

private theorem card_old_with_markers (Q T : LTree) (i : (S T).tree) (hq : Nat.card Q.tree ≤ 4) :
    Nat.card (blocks Q T (.old i)).tree + (if (S T).label i = 2 then 6 else 0) ≤
      9 * Nat.card (OriginalFiber T i) := by
  have h (h : (S T).label i = 1) : (S T).label i ≠ 2 :=
    fun he => (by decide : (1 : Fin 3) ≠ 2) (h.symm.trans he)
  change Nat.card (if (S T).label i = 1 then bBlock Q (weight T i) else singleton 2).tree +
    (if (S T).label i = 2 then 6 else 0) ≤ _
  by_cases hi : (S T).label i = 1
  · rw [if_pos hi, if_neg (h hi), Nat.add_zero, card_originalFiber_b T i hi]
    exact card_bBlock Q (weight T i) hq
  · rw [if_neg hi, card_singleton, card_originalFiber_other T i hi]
    split <;> decide

/-- The whole encoding fits in nine times the size of its input. -/
theorem code_card (Q T : LTree) (hq : Nat.card Q.tree ≤ 4) :
    Nat.card (code Q T).tree ≤ 9 * Nat.card T.tree := by
  classical
  let : Finite T.tree := T.finite
  let : Finite (S T).tree := (S T).finite
  let : Fintype (S T).tree := Fintype.ofFinite _
  let : Fintype (OriginalC T) := Fintype.ofFinite _
  let : Fintype (MarkerSlot T) := inferInstanceAs (Fintype (OriginalC T × Fin 4))
  let : Finite (scaffold T).tree := (scaffold T).finite
  let : Fintype (scaffold T).tree := Fintype.ofFinite _
  let (i : (S T).tree) : Fintype (OriginalFiber T i) := Fintype.ofFinite _
  have htotal : (∑ i : (S T).tree, Nat.card (OriginalFiber T i)) = Nat.card T.tree := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (originalIndex T))]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsplit : Nat.card (code Q T).tree =
      (∑ i : (S T).tree, Nat.card (blocks Q T (.old i)).tree) +
        ∑ p : MarkerSlot T, Nat.card (markerBlock p.2).tree := by
    let g : (S T).tree ⊕ MarkerSlot T → ℕ :=
      Sum.elim (fun i => Nat.card (blocks Q T (.old i)).tree)
        (fun p => Nat.card (markerBlock p.2).tree)
    let e : (scaffold T).tree ≃ (S T).tree ⊕ MarkerSlot T :=
      Leaves.nodeEquiv (S T) (markerAnchor T)
    calc
      Nat.card (code Q T).tree = ∑ i : (scaffold T).tree, Nat.card (blocks Q T i).tree :=
        Replacement.card_tree (fun i => (blocks Q T i).tree) (leafFibres Q T)
          (scaffold T).finite (fun i => (blocks Q T i).finite)
      _ = ∑ x, g x := Fintype.sum_equiv e (fun i => Nat.card (blocks Q T i).tree) g (by
        intro x
        cases x <;> rfl)
      _ = _ := Fintype.sum_sum_type g
  have hmark : (∑ p : MarkerSlot T, Nat.card (markerBlock p.2).tree) =
      ∑ i : (S T).tree, if (S T).label i = 2 then 6 else 0 := by
    calc
      _ = ∑ _ : OriginalC T, ∑ j : Fin 4, Nat.card (markerBlock j).tree :=
        Fintype.sum_prod_type _
      _ = ∑ _ : OriginalC T, 6 := by
        congr 1
        funext i
        simp [card_markerBlock, Fin.sum_univ_succ]
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype (s := Finset.univ.filter (fun i : (S T).tree => (S T).label i = 2))
          (by simp) (fun _ => 6) |>.symm
  rw [hsplit, hmark, ← Finset.sum_add_distrib, ← htotal, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => card_old_with_markers Q T i hq)

/-- Reflection is the remaining hypothesis for the long-tail construction. -/
theorem long_of_code {P Q : LTree} {xs : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs))
    (hq : Nat.card Q.tree ≤ 4)
    (hreflect : ∀ T U, FourthAvoid P Q T → FourthAvoid P Q U →
      Embeds (code Q T) (code Q U) → Embeds T U) : LongConclusion (P :: Q :: xs) := by
  refine long_of_fourth_code hbad (code Q) (fun T _ => code_safe Q T) ?_ hreflect
  intro T _
  exact (code_card Q T hq).trans (Nat.le_add_right _ _)

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section

/-- Four separated c branches, one starting with three successive c vertices. -/
def OriginalMarker (T : LTree) (v : T.tree) : Prop :=
  ∃ a : Fin 4 → T.tree,
    (∀ i, v < a i ∧ T.label (a i) = 2) ∧
    (∀ i j, i ≠ j → a i ⊓ a j = v) ∧ Worker.StartsCChain T (a 0)

theorem originalMarker_map {T U : LTree} :
    Worker.ForwardPreserved (OriginalMarker T) (OriginalMarker U) := by
  rintro f hl hi v ⟨a, ha, hm, hc⟩
  refine ⟨fun i => f (a i), ?_, ?_, Worker.startsCChain_map f hl hi hc⟩
  · intro i
    exact ⟨(Worker.map_lt_iff f hi).2 (ha i).1, (hl (a i)).trans (ha i).2⟩
  · intro i j hij
    rw [← hi, hm i j hij]

theorem markerBlock_color (i : Fin 4) : ∀ x, (markerBlock i).label x = 2 := by
  unfold markerBlock
  by_cases hi : i = 0
  · rw [if_pos hi]
    intro x
    change UNode (unaryC (singleton 2)) at x
    cases x with
    | root => rfl
    | body x =>
      change UNode (singleton 2) at x
      cases x <;> rfl
  · rw [if_neg hi]
    exact fun _ => rfl

private theorem markerBlock_zero_chain :
    Worker.StartsCChain (markerBlock 0) (⊥ : (markerBlock 0).tree) := by
  unfold markerBlock
  rw [if_pos rfl]
  let M := unaryC (unaryC (singleton 2))
  let x : M.tree := (UNode.body UNode.root : UNode (unaryC (singleton 2)))
  let y : M.tree := (UNode.body (UNode.body (⊥ : (singleton 2).tree)) :
    UNode (unaryC (singleton 2)))
  have hx : (⊥ : M.tree) < x := lt_of_le_not_ge bot_le (fun h => h)
  have hy : x < y := lt_of_le_not_ge True.intro (fun h => h)
  exact ⟨rfl, x, y, hx, hy, rfl, rfl⟩

abbrev markerIndex (T : LTree) (i : OriginalC T) (p : Fin 4) : (scaffold T).tree :=
  Leaves.Node.leaf (i, p)

abbrev baseVertex (Q T : LTree) (i : (scaffold T).tree) : (code Q T).tree :=
  vertex Q T i ⊥

private theorem baseVertex_inf (Q T : LTree) (i j : (scaffold T).tree) :
    baseVertex Q T (i ⊓ j) = baseVertex Q T i ⊓ baseVertex Q T j :=
  Replacement.sectionOf_inf (hF := leafFibres Q T) (hS := (scaffold T).finite)
    (h := fun i => (blocks Q T i).finite) (fun _ => ⊥) i j

private theorem markerIndex_inf (T : LTree) (i : OriginalC T) {p q : Fin 4} (h : p ≠ q) :
    markerIndex T i p ⊓ markerIndex T i q = Leaves.Node.old i.val := by
  classical
  change Leaves.meet (T := S T) (atNode := markerAnchor T)
    (.leaf (i, p)) (.leaf (i, q)) = Leaves.Node.old i.val
  have hne : (i, p) ≠ (i, q) := fun he => h (congrArg Prod.snd he)
  simp [Leaves.meet, hne]

/-- Original c vertices are marked by a pattern preserved by every embedding. -/
theorem original_c_marker (Q T : LTree) (i : OriginalC T) :
    OriginalMarker (code Q T) (baseVertex Q T (.old i.val)) := by
  refine ⟨fun p => baseVertex Q T (markerIndex T i p), ?_, ?_, ?_⟩
  · intro p
    have h : (show (scaffold T).tree from Leaves.Node.old i.val) < markerIndex T i p :=
      (Leaves.old_lt_leaf_iff (atNode := markerAnchor T) i.val (i, p)).2 le_rfl
    exact ⟨Replacement.pointOf_lt_of_lt (hF := leafFibres Q T) (hS := (scaffold T).finite)
      (hf := fun j => (blocks Q T j).finite) h, markerBlock_color p _⟩
  · intro p q hpq
    rw [← baseVertex_inf, markerIndex_inf T i hpq]
  · let j := markerIndex T i 0
    have hc : Worker.StartsCChain (blocks Q T j) (⊥ : (blocks Q T j).tree) :=
      markerBlock_zero_chain
    obtain ⟨hc0, x, y, hx, hy, hcx, hcy⟩ := hc
    exact ⟨hc0, vertex Q T j x, vertex Q T j y, Replacement.pointOf_lt_iff.mpr hx,
      Replacement.pointOf_lt_iff.mpr hy, hcx, hcy⟩

/-- Every output b vertex lies over a source b vertex. -/
theorem project_label_b (Q T : LTree) (x : (code Q T).tree) (hx : (code Q T).label x = 1) :
    (S T).label (project Q T x) = 1 := by
  obtain ⟨i, a⟩ := x
  change Leaves.Node (S T) (markerAnchor T) at i
  cases i with
  | old z =>
    by_contra h
    change (blocks Q T (.old z)).label a = 1 at hx
    have hn : ∀ x : (blocks Q T (.old z)).tree, (blocks Q T (.old z)).label x = 2 := by
      change ∀ x : (if (S T).label z = 1 then bBlock Q (weight T z) else singleton 2).tree,
        (if (S T).label z = 1 then bBlock Q (weight T z) else singleton 2).label x = 2
      have hz : (S T).label z ≠ 1 := h
      rw [if_neg hz]
      exact fun _ => rfl
    exact ((by decide : (2 : Fin 3) ≠ 1) ((hn a).symm.trans hx)).elim
  | leaf p =>
    exact ((by decide : (2 : Fin 3) ≠ 1) ((markerBlock_color p.2 a).symm.trans hx)).elim

/-- A template vertex inside a big fibre, before any attached b children. -/
abbrev fanPrefix (Q : LTree) (w : ℕ) (q : Q.tree) : (fanBlock Q w).tree :=
  shortRouteOld (fanBase Q w) (fanHeight Q w) (Leaves.Node.old q)

abbrev fanChild (Q : LTree) (w : ℕ) (q : {x : Q.tree // IsMax x}) (j : Fin w) :
    (fanBlock Q w).tree :=
  shortRouteOld (fanBase Q w) (fanHeight Q w) (Leaves.Node.leaf (q, j))

theorem fanChild_gt (Q : LTree) (w : ℕ) {q : Q.tree} {l : {x : Q.tree // IsMax x}}
    (h : q ≤ l.val) (j : Fin w) : fanPrefix Q w q < fanChild Q w l j := by
  exact lt_iff_le_not_ge.mpr ⟨h, fun h' => h'⟩

theorem fanPrefix_inf (Q : LTree) (w : ℕ) (x y : Q.tree) :
    fanPrefix Q w (x ⊓ y) = fanPrefix Q w x ⊓ fanPrefix Q w y := rfl

theorem fanChild_label (Q : LTree) (w : ℕ) (l : {x : Q.tree // IsMax x}) (j : Fin w) :
    (fanBlock Q w).label (fanChild Q w l j) = 1 := rfl

theorem fan_has_b_child (Q : LTree) (w : ℕ) (hw : 0 < w) (q : Q.tree) :
    Worker.HasBDescendant (fanBlock Q w) (fanPrefix Q w q) := by
  let : Finite Q.tree := Q.finite
  obtain ⟨l, hql, hmax⟩ := Finite.exists_le_maximal (p := fun _ : Q.tree => True) (a := q) True.intro
  have hl : IsMax l := fun _ h => hmax.2 True.intro h
  exact ⟨fanChild Q w ⟨l, hl⟩ ⟨0, hw⟩, fanChild_gt Q w hql _, rfl⟩

/-- A fan centre has exactly its own w possibilities for a strict b descendant. -/
theorem fan_b_above_leaf (Q : LTree) (w : ℕ) (l : {x : Q.tree // IsMax x})
    {x : (fanBlock Q w).tree} (hlt : fanPrefix Q w l.val < x)
    (hb : (fanBlock Q w).label x = 1) : ∃ j : Fin w, x = fanChild Q w l j := by
  rcases short_route_cases (fanBase Q w) (fanHeight Q w) x with ⟨x, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · change Leaves.Node (bleached Q) (fun p : FanSlot Q w => p.1.val) at x
    cases x with
    | old q => exact ((by decide : (2 : Fin 3) ≠ 1) hb).elim
    | leaf p =>
      have h : l.val ≤ p.1.val := hlt.le
      have he : l = p.1 := Subtype.ext (le_antisymm h (l.property h))
      subst l
      exact ⟨p.2, rfl⟩
  · exact ((by decide : (2 : Fin 3) ≠ 1) hb).elim
  · exact ((by decide : (2 : Fin 3) ≠ 1) hb).elim

theorem fan_leaf_capacity (Q : LTree) (w k : ℕ) (l : {x : Q.tree // IsMax x})
    (f : Fin k ↪ (fanBlock Q w).tree)
    (h : ∀ i, fanPrefix Q w l.val < f i ∧ (fanBlock Q w).label (f i) = 1) : k ≤ w := by
  have he (i : Fin k) := fan_b_above_leaf Q w l (h i).1 (h i).2
  have hi : Function.Injective (fun i => (he i).choose) := by
    intro i j hij
    apply f.injective
    exact (he i).choose_spec.trans ((congrArg (fanChild Q w l) hij).trans (he j).choose_spec.symm)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hi

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section

private abbrev slotAnchor (Q : LTree) (w : ℕ) (p : FanSlot (S Q) w) : (bleached (S Q)).tree :=
  p.1.val

private abbrev BaseNode (Q : LTree) (w : ℕ) :=
  Leaves.Node (bleached (S Q)) (slotAnchor Q w)

private def zeroSlot (Q : LTree) {w : ℕ} (hw : 0 < w) (q : (S Q).tree)
    (hq : (S Q).label q = 1) : FanSlot (S Q) w :=
  (⟨q, skeleton_b_maximal (T := Q) hq⟩, ⟨0, hw⟩)

private def select (Q : LTree) {w : ℕ} (hw : 0 < w) (q : (S Q).tree) : BaseNode Q w :=
  if hq : (S Q).label q = 1 then .leaf (zeroSlot Q hw q hq) else .old q

private theorem anchor_select (Q : LTree) {w : ℕ} (hw : 0 < w) (q : (S Q).tree) :
    Leaves.anchor (select Q hw q) = q := by
  unfold select
  split <;> rfl

private theorem meet_distinct_anchor (Q : LTree) {w : ℕ} (x y : BaseNode Q w)
    (h : Leaves.anchor x ≠ Leaves.anchor y) :
    x ⊓ y = .old (Leaves.anchor x ⊓ Leaves.anchor y) := by
  classical
  cases x with
  | old x => rfl
  | leaf i =>
    cases y with
    | old y => rfl
    | leaf j =>
      have hne : i ≠ j := fun h' => h (congrArg (slotAnchor Q w) h')
      change Leaves.meet (.leaf i) (.leaf j) = _
      simp only [Leaves.meet, if_neg hne]
      rfl

private theorem select_inf (Q : LTree) {w : ℕ} (hw : 0 < w) (q r : (S Q).tree) :
    select Q hw (q ⊓ r) = select Q hw q ⊓ select Q hw r := by
  by_cases h : q = r
  · subst r
    simp
  · have hne : Leaves.anchor (select Q hw q) ≠ Leaves.anchor (select Q hw r) := by
      intro he
      exact h ((anchor_select Q hw q).symm.trans (he.trans (anchor_select Q hw r)))
    rw [meet_distinct_anchor Q _ _ hne, anchor_select, anchor_select]
    have hb : (S Q).label (q ⊓ r) ≠ 1 := by
      intro hc
      have hm := skeleton_b_maximal (T := Q) hc
      exact h (le_antisymm ((hm inf_le_left).trans inf_le_right)
        ((hm inf_le_right).trans inf_le_left))
    exact dif_neg hb

/-- Recover the coloured skeleton in one big block by moving each b template leaf to its marked child. -/
def fanSection (Q : LTree) {w : ℕ} (hw : 0 < w) :
    (S Q).tree ↪ (fanBlock (S Q) w).tree :=
  ⟨fun q => shortRouteOld (fanBase (S Q) w) (fanHeight (S Q) w) (select Q hw q),
    fun x y h => (anchor_select Q hw x).symm.trans
      ((congrArg Leaves.anchor ((shortRouteOld _ _).injective h)).trans (anchor_select Q hw y))⟩

theorem fanSection_inf (Q : LTree) {w : ℕ} (hw : 0 < w) (q r : (S Q).tree) :
    fanSection Q hw (q ⊓ r) = fanSection Q hw q ⊓ fanSection Q hw r :=
  (congrArg (shortRouteOld (fanBase (S Q) w) (fanHeight (S Q) w)) (select_inf Q hw q r)).trans
    (short_route_old_inf _ _ _ _)

theorem fanSection_label (Q : LTree) {w : ℕ} (hw : 0 < w) (hQ : MixedTail Q)
    (q : (S Q).tree) : (fanBlock (S Q) w).label (fanSection Q hw q) = (S Q).label q := by
  change (fanBase (S Q) w).label (select Q hw q) = (S Q).label q
  unfold select
  split
  · rename_i hb
    exact hb.symm
  · rename_i hb
    have hn : (S Q).label q ≠ 0 := hQ.1 (show Subtype (Keep Q) from q).val
    have h : (S Q).label q = 0 ∨ (S Q).label q = 1 ∨ (S Q).label q = 2 := by
      generalize (S Q).label q = c
      fin_cases c <;> decide
    rcases h with h | h | h
    · exact (hn h).elim
    · exact (hb h).elim
    · exact h.symm

theorem fanSection_b_chain (Q : LTree) {w : ℕ} (hw : 0 < w)
    {q : (S Q).tree} (hq : (S Q).label q = 1) :
    ∃ u v : (fanBlock (S Q) w).tree,
      fanSection Q hw q < u ∧ u < v ∧ (fanBlock (S Q) w).label u = 2 ∧
        (fanBlock (S Q) w).label v = 2 := by
  let B := fanBase (S Q) w
  let H := fanHeight (S Q) w
  let a : B.tree := (Leaves.Node.leaf (zeroSlot Q hw q hq) : BaseNode Q w)
  have hh : H a = 2 := by
    change (if (0 : ℕ) = 0 then 2 else 0) = 2
    rfl
  have h1 : 1 ≤ H a := by rw [hh]; decide
  have h2 : 2 ≤ H a := by rw [hh]
  let i : ShortRouteFirstIndex B H := ⟨a, h1⟩
  let j : ShortRouteSecondIndex B H := ⟨i, h2⟩
  have he : fanSection Q hw q = shortRouteOld B H a :=
    congrArg (shortRouteOld B H) (dif_pos hq)
  exact ⟨shortRouteFirstLeaf B H i, shortRouteSecondLeaf B H j,
    he ▸ (short_route_old_lt_first B H a i).mpr le_rfl,
    (short_route_first_lt_second B H i j).mpr rfl, rfl, rfl⟩

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

theorem fanSection_c_prefix (Q : LTree) {w : ℕ} (hw : 0 < w)
    {q : (S Q).tree} (hq : (S Q).label q ≠ 1) :
    fanSection Q hw q = fanPrefix (S Q) w q :=
  congrArg (shortRouteOld (fanBase (S Q) w) (fanHeight (S Q) w)) (dif_neg hq)

end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section

def Separated {T : LTree} {k : ℕ} (x : T.tree) (a : Fin k → T.tree) : Prop :=
  (∀ i, x < a i) ∧ ∀ i j, i ≠ j → a i ⊓ a j = x

theorem separated_injective {T : LTree} {k : ℕ} {x : T.tree}
    {a : Fin k → T.tree} (ha : Separated x a) : Function.Injective a := by
  intro i j h
  by_contra hn
  have hm := ha.2 i j hn
  rw [← h, inf_idem] at hm
  exact (ne_of_gt (ha.1 i)) hm

abbrev fanBaseProj (Q : LTree) (w : ℕ) (x : (fanBlock Q w).tree) : (fanBase Q w).tree :=
  Leaves.anchor (Leaves.anchor x)

abbrev fanProj (Q : LTree) (w : ℕ) (x : (fanBlock Q w).tree) : Q.tree :=
  Leaves.anchor (T := bleached Q) (atNode := fun p : FanSlot Q w => p.1.val) (fanBaseProj Q w x)

theorem fanPrefix_le_iff (Q : LTree) (w : ℕ) (q : Q.tree) (x : (fanBlock Q w).tree) :
    fanPrefix Q w q ≤ x ↔ q ≤ fanProj Q w x := by
  rcases short_route_cases (fanBase Q w) (fanHeight Q w) x with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rfl
  · rfl
  · rfl

private theorem fan_slot_of_tail (Q : LTree) (w : ℕ) (x : (fanBase Q w).tree)
    (h : 1 ≤ fanHeight Q w x) : ∃ p : FanSlot Q w, x = Leaves.Node.leaf p := by
  change Leaves.Node (bleached Q) (fun p : FanSlot Q w => p.1.val) at x
  cases x with
  | old q => simp [fanHeight] at h
  | leaf p => exact ⟨p, rfl⟩

private theorem fanProj_strict (Q : LTree) (w : ℕ) {q : Q.tree} (hq : ¬ IsMax q)
    {x : (fanBlock Q w).tree} (hx : fanPrefix Q w q < x) : q < fanProj Q w x := by
  have hle := (fanPrefix_le_iff Q w q x).1 hx.le
  refine lt_of_le_of_ne hle ?_
  intro he
  rcases short_route_cases (fanBase Q w) (fanHeight Q w) x with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · change Leaves.Node (bleached Q) (fun p : FanSlot Q w => p.1.val) at a
    cases a with
    | old r =>
      change q = r at he
      subst r
      exact (lt_irrefl _ hx)
    | leaf p =>
      change q = p.1.val at he
      exact hq (he.symm ▸ p.1.property)
  · obtain ⟨p, hp⟩ := fan_slot_of_tail Q w i.val i.property
    change q = Leaves.anchor (T := bleached Q) (atNode := fun p : FanSlot Q w => p.1.val) i.val at he
    rw [hp] at he
    exact hq (he.symm ▸ p.1.property)
  · obtain ⟨p, hp⟩ := fan_slot_of_tail Q w j.val.val j.val.property
    change q = Leaves.anchor (T := bleached Q) (atNode := fun p : FanSlot Q w => p.1.val) j.val.val at he
    rw [hp] at he
    exact hq (he.symm ▸ p.1.property)

theorem fan_internal_branches (Q : LTree) (w : ℕ) {q : Q.tree} (hq : ¬ IsMax q)
    {k : ℕ} {a : Fin k → (fanBlock Q w).tree} (ha : Separated (fanPrefix Q w q) a) :
    k + 1 ≤ Nat.card Q.tree := by
  let g : Option (Fin k) → Q.tree
    | none => q
    | some i => fanProj Q w (a i)
  have hlt (i : Fin k) := fanProj_strict Q w hq (ha.1 i)
  have hi : Function.Injective g := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (ne_of_lt (hlt j) h).elim
    | some i =>
      cases j with
      | none => exact (ne_of_gt (hlt i) h).elim
      | some j =>
        congr 1
        by_contra hn
        have hl := (fanPrefix_le_iff Q w (fanProj Q w (a i)) (a i)).2 le_rfl
        have hr := (fanPrefix_le_iff Q w (fanProj Q w (a i)) (a j)).2 (le_of_eq h)
        have hm := le_inf hl hr
        rw [ha.2 i j hn] at hm
        exact (not_le_of_gt (hlt i)) ((fanPrefix_le_iff Q w _ _).1 hm)
  let : Finite Q.tree := Q.finite
  let : Fintype Q.tree := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_option, Fintype.card_fin] using Fintype.card_le_of_injective g hi

theorem fan_c_with_b_below (Q : LTree) (w : ℕ) {x : (fanBlock Q w).tree}
    (hc : (fanBlock Q w).label x = 2) (hb : Worker.HasBDescendant (fanBlock Q w) x) :
    ∃ q, x = fanPrefix Q w q := by
  obtain ⟨y, hxy, hy⟩ := hb
  rcases short_route_cases (fanBase Q w) (fanHeight Q w) x with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · change Leaves.Node (bleached Q) (fun p : FanSlot Q w => p.1.val) at a
    cases a with
    | old q => exact ⟨q, rfl⟩
    | leaf p => exact ((by decide : (1 : Fin 3) ≠ 2) hc).elim
  · obtain ⟨j, _, rfl⟩ := short_route_above_first _ _ i hxy
    exact ((by decide : (2 : Fin 3) ≠ 1) hy).elim
  · exact (short_route_second_not_lt _ _ j hxy).elim

private theorem fan_chain_prefix (Q : LTree) (w : ℕ) {x : (fanBlock Q w).tree}
    (h : Worker.StartsCChain (fanBlock Q w) x) : ∃ q, x = fanPrefix Q w q := by
  obtain ⟨hc, y, z, hxy, hyz, _, _⟩ := h
  rcases short_route_cases (fanBase Q w) (fanHeight Q w) x with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · change Leaves.Node (bleached Q) (fun p : FanSlot Q w => p.1.val) at a
    cases a with
    | old q => exact ⟨q, rfl⟩
    | leaf p => exact ((by decide : (1 : Fin 3) ≠ 2) hc).elim
  · obtain ⟨j, _, rfl⟩ := short_route_above_first _ _ i hxy
    exact (short_route_second_not_lt _ _ j hyz).elim
  · exact (short_route_second_not_lt _ _ j hxy).elim

private theorem below_prefix (Q : LTree) (w : ℕ) {x : (fanBlock Q w).tree} {r : Q.tree}
    (h : x < fanPrefix Q w r) : ∃ q, x = fanPrefix Q w q ∧ q < r := by
  rcases short_route_cases (fanBase Q w) (fanHeight Q w) x with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  · change Leaves.Node (bleached Q) (fun p : FanSlot Q w => p.1.val) at a
    cases a with
    | old q =>
      refine ⟨q, rfl, lt_of_le_not_ge ((fanPrefix_le_iff Q w q _).1 h.le) ?_⟩
      exact fun hr => h.not_ge ((fanPrefix_le_iff Q w r _).2 hr)
    | leaf p => exact (show False from h.le).elim
  · exact (not_short_route_first_le_old _ _ i _ h.le).elim
  · exact (not_short_route_second_le_old _ _ j _ h.le).elim

theorem fan_no_originalMarker (Q : LTree) (w : ℕ) (hq : Nat.card Q.tree ≤ 4)
    (x : (fanBlock Q w).tree) : ¬ OriginalMarker (fanBlock Q w) x := by
  rintro ⟨a, ha, hm, hc⟩
  obtain ⟨r, hr⟩ := fan_chain_prefix Q w hc
  obtain ⟨q, rfl, hqr⟩ := below_prefix Q w ((ha 0).1.trans_eq hr)
  have hmax : ¬ IsMax q := fun hm => (not_le_of_gt hqr) (hm hqr.le)
  have hbound := fan_internal_branches Q w hmax (a := a) ⟨fun i => (ha i).1, hm⟩
  omega

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section

theorem fibre_exists (Q T : LTree) {i : (scaffold T).tree} {x : (code Q T).tree}
    (h : index Q T x = i) : ∃ a, x = vertex Q T i a := by
  obtain ⟨j, a⟩ := x
  change j = i at h
  subst j
  exact ⟨a, rfl⟩

theorem fibre_le (Q T : LTree) {i : (scaffold T).tree} {a b : (blocks Q T i).tree} :
    vertex Q T i a ≤ vertex Q T i b ↔ a ≤ b :=
  Replacement.pointOf_le_iff

theorem fibre_lt (Q T : LTree) {i : (scaffold T).tree} {a b : (blocks Q T i).tree} :
    vertex Q T i a < vertex Q T i b ↔ a < b :=
  Replacement.pointOf_lt_iff

theorem fibre_inf (Q T : LTree) (i : (scaffold T).tree) (a b : (blocks Q T i).tree) :
    vertex Q T i (a ⊓ b) = vertex Q T i a ⊓ vertex Q T i b :=
  Replacement.pointOf_inf (hF := leafFibres Q T) (hS := (scaffold T).finite)
    (hf := fun j => (blocks Q T j).finite) a b

theorem fibre_inj (Q T : LTree) (i : (scaffold T).tree) :
    Function.Injective (vertex Q T i) := by
  intro a b h
  exact le_antisymm ((fibre_le Q T).1 h.le) ((fibre_le Q T).1 h.symm.le)

theorem fibre_above (Q T : LTree) {i : (scaffold T).tree} (hi : IsMax i)
    {a : (blocks Q T i).tree} {x : (code Q T).tree} (h : vertex Q T i a < x) :
    ∃ b : (blocks Q T i).tree, x = vertex Q T i b ∧ a < b := by
  have hle : i ≤ index Q T x := Replacement.project_mono (hF := leafFibres Q T)
    (hS := (scaffold T).finite) (hf := fun j => (blocks Q T j).finite) h.le
  obtain ⟨b, rfl⟩ := fibre_exists Q T (le_antisymm (hi hle) hle)
  exact ⟨b, rfl, (fibre_lt Q T).1 h⟩

abbrev fibreCast (Q T : LTree) (i : (scaffold T).tree) {B : LTree}
    (e : blocks Q T i = B) : B.tree ↪ (code Q T).tree := by
  subst B
  exact ⟨vertex Q T i, fibre_inj Q T i⟩

theorem fibreCast_label (Q T : LTree) (i : (scaffold T).tree) {B : LTree}
    (e : blocks Q T i = B) (a : B.tree) :
    (code Q T).label (fibreCast Q T i e a) = B.label a := by
  subst B
  rfl

theorem fibreCast_index (Q T : LTree) (i : (scaffold T).tree) {B : LTree}
    (e : blocks Q T i = B) (a : B.tree) :
    index Q T (fibreCast Q T i e a) = i := by
  subst B
  rfl

theorem fibreCast_inf (Q T : LTree) (i : (scaffold T).tree) {B : LTree}
    (e : blocks Q T i = B) (a b : B.tree) :
    fibreCast Q T i e (a ⊓ b) = fibreCast Q T i e a ⊓ fibreCast Q T i e b := by
  subst B
  exact fibre_inf Q T i a b

theorem fibreCast_above (Q T : LTree) {i : (scaffold T).tree} {B : LTree}
    (e : blocks Q T i = B) (hi : IsMax i)
    {a : B.tree} {x : (code Q T).tree} (h : fibreCast Q T i e a < x) :
    ∃ b : B.tree, x = fibreCast Q T i e b ∧ a < b := by
  subst B
  exact fibre_above Q T hi h

theorem fibreCast_exists (Q T : LTree) {i : (scaffold T).tree} {B : LTree}
    (e : blocks Q T i = B) {x : (code Q T).tree} (h : index Q T x = i) :
    ∃ a : B.tree, x = fibreCast Q T i e a := by
  subst B
  exact fibre_exists Q T h

theorem old_block_b (Q T : LTree) {i : (S T).tree} (hb : (S T).label i = 1) :
    blocks Q T (.old i) = bBlock Q (weight T i) := if_pos hb

theorem old_block_c (Q T : LTree) {i : (S T).tree} (hb : (S T).label i ≠ 1) :
    blocks Q T (.old i) = singleton 2 := if_neg hb

theorem fan_eq (Q T : LTree) {i : (S T).tree} (hb : (S T).label i = 1)
    (hw : 2 ≤ weight T i) :
    blocks Q T (.old i) = fanBlock (S Q) (weight T i + 1) := by
  rw [old_block_b Q T hb, bBlock, if_neg (by omega), if_neg (by omega)]

theorem small_zero_eq (Q T : LTree) {i : (S T).tree} (hb : (S T).label i = 1)
    (hw : weight T i = 0) :
    blocks Q T (.old i) = singleton 1 := by
  simp [old_block_b Q T hb, hw, bBlock]

theorem small_one_eq (Q T : LTree) {i : (S T).tree} (hb : (S T).label i = 1)
    (hw : weight T i = 1) :
    blocks Q T (.old i) = secondTree 2 := by
  simp [old_block_b Q T hb, hw, bBlock]

theorem project_baseVertex (Q T : LTree) (i : (S T).tree) :
    project Q T (baseVertex Q T (.old i)) = i := rfl

theorem original_c_label (Q T : LTree) {i : (S T).tree} (hi : (S T).label i ≠ 1) :
    (code Q T).label (baseVertex Q T (.old i)) = 2 := by
  have h : ∀ b : (blocks Q T (.old i)).tree, (blocks Q T (.old i)).label b = 2 := by
    rw [old_block_c Q T hi]
    exact fun _ => rfl
  exact h ⊥

theorem mixed_label_c (T : LTree) (hT : MixedTail T) {i : (S T).tree}
    (hi : (S T).label i ≠ 1) : (S T).label i = 2 := by
  have h0 := hT.1 (show Subtype (Keep T) from i).val
  change (S T).label i ≠ 0 at h0
  revert h0 hi
  generalize (S T).label i = c
  fin_cases c <;> decide

theorem separated_card {B : LTree} {k : ℕ} {x : B.tree} {a : Fin k → B.tree}
    (h : Separated x a) : k + 1 ≤ Nat.card B.tree := by
  let g : Option (Fin k) → B.tree
    | none => x
    | some i => a i
  have hi : Function.Injective g := by
    intro i j e
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (ne_of_lt (h.1 j) e).elim
    | some i =>
      cases j with
      | none => exact (ne_of_gt (h.1 i) e).elim
      | some j =>
        exact congrArg some (separated_injective h e)
  let : Finite B.tree := B.finite
  let : Fintype B.tree := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_option, Fintype.card_fin] using Fintype.card_le_of_injective g hi

private theorem marker_card {B : LTree} {x : B.tree} (h : OriginalMarker B x) :
    5 ≤ Nat.card B.tree := by
  obtain ⟨a, ha, hm, _⟩ := h
  exact separated_card (a := a) ⟨fun i => (ha i).1, hm⟩

theorem marker_fibre (Q T : LTree) {i : (scaffold T).tree} (hi : IsMax i)
    {x : (blocks Q T i).tree} (h : OriginalMarker (code Q T) (vertex Q T i x)) :
    OriginalMarker (blocks Q T i) x := by
  obtain ⟨a, ha, hm, hc⟩ := h
  have hw (j : Fin 4) := fibre_above Q T hi (ha j).1
  let b (j : Fin 4) := (hw j).choose
  have hb (j : Fin 4) := (hw j).choose_spec
  have hc' : Worker.StartsCChain (code Q T) (vertex Q T i (b 0)) := (hb 0).1 ▸ hc
  obtain ⟨hc0, y, z, hy, hz, hcy, hcz⟩ := hc'
  obtain ⟨u, rfl, hu⟩ := fibre_above Q T hi hy
  obtain ⟨v, rfl, hv⟩ := fibre_above Q T hi hz
  refine ⟨b, fun j => ⟨(hb j).2, ?_⟩, ?_, ⟨hc0, u, v, hu, hv, hcy, hcz⟩⟩
  · rw [← label_vertex Q T, ← (hb j).1]
    exact (ha j).2
  · intro j k hjk
    apply fibre_inj Q T i
    rw [fibre_inf Q T, ← (hb j).1, ← (hb k).1, hm j k hjk]

/-- Recognition of the marked original vertices uses the fixed four-point bound on Q. -/
theorem original_of_marker (Q T : LTree) (hq : Nat.card Q.tree ≤ 4) (hT : MixedTail T)
    (x : (code Q T).tree) (h : OriginalMarker (code Q T) x) :
    ∃ i : OriginalC T, x = baseVertex Q T (.old i.val) := by
  obtain ⟨j, a⟩ := x
  change Leaves.Node (S T) (markerAnchor T) at j
  change OriginalMarker (code Q T) (vertex Q T j a) at h
  cases j with
  | old i =>
    by_cases hb : (S T).label i = 1
    · have hm := marker_fibre Q T (old_b_max T hb) h
      have hh : ∀ z : (blocks Q T (.old i)).tree, ¬ OriginalMarker (blocks Q T (.old i)) z := by
        by_cases hz : weight T i = 0
        · rw [small_zero_eq Q T hb hz]
          intro z hm
          have hc := marker_card hm
          change 5 ≤ Nat.card (Fin 1) at hc
          rw [Nat.card_fin] at hc
          omega
        · by_cases ho : weight T i = 1
          · rw [small_one_eq Q T hb ho]
            intro z hm
            have hc := marker_card hm
            change 5 ≤ Nat.card (Fin 2) at hc
            rw [Nat.card_fin] at hc
            omega
          · rw [fan_eq Q T hb (by omega)]
            exact fan_no_originalMarker (S Q) _ ((skeleton_card_le Q).trans hq)
      exact (hh a hm).elim
    · refine ⟨⟨i, mixed_label_c T hT hb⟩, ?_⟩
      apply congrArg (vertex Q T (.old i))
      have hh : ∀ z : (blocks Q T (.old i)).tree, z = ⊥ := by
        rw [old_block_c Q T hb]
        exact fun z => Subsingleton.elim (show Fin 1 from z) 0
      exact hh a
  | leaf p =>
    have hm := marker_fibre Q T (leaf_max T p) h
    have hc := marker_card hm
    change 5 ≤ Nat.card (markerBlock p.2).tree at hc
    unfold markerBlock at hc
    split at hc
    · rw [card_unaryC, card_unaryC] at hc
      change 5 ≤ Nat.card (Fin 1) + 1 + 1 at hc
      rw [Nat.card_fin] at hc
      omega
    · change 5 ≤ Nat.card (Fin 1) at hc
      rw [Nat.card_fin] at hc
      omega

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section

theorem index_of_b (Q T : LTree) (x : (code Q T).tree) (hx : (code Q T).label x = 1) :
    index Q T x = Leaves.Node.old (project Q T x) := by
  have hb := project_label_b Q T x hx
  unfold project at hb ⊢
  generalize index Q T x = i at hb ⊢
  change Leaves.Node (S T) (markerAnchor T) at i
  cases i with
  | old a => rfl
  | leaf p =>
    change (S T).label p.1.val = 1 at hb
    exact ((by decide : (2 : Fin 3) ≠ 1) (p.1.property.symm.trans hb)).elim

theorem project_fibreCast (Q T : LTree) (i : (S T).tree) {B : LTree}
    (e : blocks Q T (.old i) = B) (a : B.tree) :
    project Q T (fibreCast Q T (.old i) e a) = i := by
  exact congrArg (fun x : (scaffold T).tree =>
    Leaves.anchor (show Leaves.Node (S T) (markerAnchor T) from x)) (fibreCast_index Q T (.old i) e a)

theorem positive_weight_of_bdesc (Q T : LTree) {x : (code Q T).tree}
    (hb : (code Q T).label x = 1) {y : (code Q T).tree} (hy : x < y) :
    1 ≤ weight T (project Q T x) := by
  let i := project Q T x
  have hi := project_label_b Q T x hb
  by_contra h
  have e := small_zero_eq Q T hi (by omega)
  obtain ⟨a, ha⟩ := fibreCast_exists Q T e (index_of_b Q T x hb)
  obtain ⟨b, _, hab⟩ := fibreCast_above Q T e (old_b_max T hi) (ha ▸ hy)
  exact (ne_of_lt hab) (Subsingleton.elim (show Fin 1 from a) (show Fin 1 from b))

theorem big_weight_of_two_below (Q T : LTree) {x y z : (code Q T).tree}
    (hb : (code Q T).label x = 1) (hxy : x < y) (hyz : y < z) :
    2 ≤ weight T (project Q T x) := by
  let i := project Q T x
  have hi := project_label_b Q T x hb
  have hp := positive_weight_of_bdesc Q T hb hxy
  by_contra h
  have e := small_one_eq Q T hi (by omega)
  obtain ⟨a, ha⟩ := fibreCast_exists Q T e (index_of_b Q T x hb)
  obtain ⟨b, rfl, hab⟩ := fibreCast_above Q T e (old_b_max T hi) (ha ▸ hxy)
  obtain ⟨c, _, hbc⟩ := fibreCast_above Q T e (old_b_max T hi) hyz
  change (show Fin 2 from a).val < (show Fin 2 from b).val at hab
  change (show Fin 2 from b).val < (c : Fin 2).val at hbc
  have hc := (show Fin 2 from c).isLt
  omega

theorem locate_c_above_b (Q T : LTree) (hT : MixedTail T) {x : (code Q T).tree}
    (hc : (code Q T).label x = 2) (hx : Worker.HasBDescendant (code Q T) x) :
    (∃ i : OriginalC T, x = baseVertex Q T (.old i.val)) ∨
    ∃ (i : (S T).tree) (hi : (S T).label i = 1) (hw : 2 ≤ weight T i) (q : (S Q).tree),
      x = fibreCast Q T (.old i) (fan_eq Q T hi hw) (fanPrefix (S Q) (weight T i + 1) q) := by
  obtain ⟨y, hxy, hy⟩ := hx
  obtain ⟨j, a⟩ := x
  change Leaves.Node (S T) (markerAnchor T) at j
  change vertex Q T j a < y at hxy
  change (code Q T).label (vertex Q T j a) = 2 at hc
  cases j with
  | old i =>
    by_cases hb : (S T).label i = 1
    · have hi := old_b_max T hb
      have hw : 2 ≤ weight T i := by
        by_contra h
        have hh : ∀ a b : (blocks Q T (.old i)).tree,
            (blocks Q T (.old i)).label a = 2 → a < b → False := by
          by_cases hz : weight T i = 0
          · rw [small_zero_eq Q T hb hz]
            exact fun _ _ h _ => (by decide : (1 : Fin 3) ≠ 2) h
          · have ho : weight T i = 1 := by omega
            rw [small_one_eq Q T hb ho]
            intro a b h hc
            change (if (show Fin 2 from a) = (0 : Fin 2) then (1 : Fin 3) else 2) = 2 at h
            split at h
            · exact (by decide : (1 : Fin 3) ≠ 2) h
            · rename_i ha
              have hap : 0 < (show Fin 2 from a).val := by
                refine Nat.pos_of_ne_zero ?_
                intro he
                exact ha (Fin.ext he)
              change (show Fin 2 from a).val < (show Fin 2 from b).val at hc
              have hbl := (show Fin 2 from b).isLt
              omega
        obtain ⟨b, _, hab⟩ := fibre_above Q T hi hxy
        exact hh a b hc hab
      let e := fan_eq Q T hb hw
      obtain ⟨u, he⟩ := fibreCast_exists Q T e (x := vertex Q T (.old i) a) rfl
      rw [he] at hxy hc
      obtain ⟨v, rfl, huv⟩ := fibreCast_above Q T e hi hxy
      have hc' := (fibreCast_label Q T (.old i) e u).symm.trans hc
      have hy' := (fibreCast_label Q T (.old i) e v).symm.trans hy
      obtain ⟨q, rfl⟩ := fan_c_with_b_below (S Q) (weight T i + 1) hc' ⟨v, huv, hy'⟩
      exact Or.inr ⟨i, hb, hw, q, he⟩
    · have he : ∀ u : (blocks Q T (.old i)).tree, u = ⊥ := by
        rw [old_block_c Q T hb]
        exact fun u => Subsingleton.elim (show Fin 1 from u) 0
      exact Or.inl ⟨⟨i, mixed_label_c T hT hb⟩, congrArg (vertex Q T (.old i)) (he a)⟩
  | leaf p =>
    obtain ⟨b, rfl, _⟩ := fibre_above Q T (leaf_max T p) hxy
    exact ((by decide : (2 : Fin 3) ≠ 1) ((markerBlock_color p.2 b).symm.trans hy)).elim

theorem fanChild_inf (Q : LTree) (w : ℕ) (l : {q : Q.tree // IsMax q}) {i j : Fin w}
    (hij : i ≠ j) : fanChild Q w l i ⊓ fanChild Q w l j = fanPrefix Q w l.val := by
  classical
  have h : (l, i) ≠ (l, j) := fun e => hij (congrArg Prod.snd e)
  change shortRouteOld (fanBase Q w) (fanHeight Q w) (.leaf (l, i)) ⊓
      shortRouteOld (fanBase Q w) (fanHeight Q w) (.leaf (l, j)) = _
  have he : (show (fanBase Q w).tree from Leaves.Node.leaf (l, i)) ⊓
      Leaves.Node.leaf (l, j) = Leaves.Node.old (show (bleached Q).tree from l.val) := by
    change Leaves.meet (.leaf (l, i)) (.leaf (l, j)) = _
    simp [Leaves.meet, h]
    exact congrArg (fun r : Q.tree =>
      (Leaves.Node.old (show (bleached Q).tree from r) : (fanBase Q w).tree)) (inf_idem l.val)
  exact (short_route_old_inf (fanBase Q w) (fanHeight Q w)
    (Leaves.Node.leaf (l, i)) (Leaves.Node.leaf (l, j))).symm.trans
    (congrArg (shortRouteOld (fanBase Q w) (fanHeight Q w)) he)

theorem fan_capacity (Q : LTree) {w k : ℕ} (hq : Nat.card Q.tree ≤ 4) (hw : 3 ≤ w)
    (x : (fanBlock Q w).tree) (hc : (fanBlock Q w).label x = 2)
    (a : Fin k ↪ (fanBlock Q w).tree) (ha : Separated x a)
    (hb : ∀ i, (fanBlock Q w).label (a i) = 1) : k ≤ w := by
  by_contra hn
  have hk : 0 < k := by omega
  obtain ⟨q, rfl⟩ := fan_c_with_b_below Q w hc ⟨a ⟨0, hk⟩, ha.1 _, hb _⟩
  by_cases hl : IsMax q
  · exact hn (fan_leaf_capacity Q w k ⟨q, hl⟩ a (fun i => ⟨ha.1 i, hb i⟩))
  · have hbound := fan_internal_branches Q w hl (a := a) ha
    omega

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section

theorem mixed_b_weight (Q : LTree) (hQ : MixedTail Q) (hq : Nat.card Q.tree ≤ 4)
    (hc : ∃ c : Q.tree, Q.label c = 2) {r : Q.tree} (hr : Q.label r = 1) :
    coneWeight Q r ≤ 2 := by
  obtain ⟨c, hc⟩ := hc
  have hne (x : Q.tree) (hx : Q.label x = 1) : c ≠ x := fun e =>
    (by decide : (2 : Fin 3) ≠ 1) (hc.symm.trans ((congrArg Q.label e).trans hx))
  let g : Option (Option {x : Q.tree // r < x}) → Q.tree
    | none => c
    | some none => r
    | some (some x) => x.val
  have hinj : Function.Injective g := by
    intro a b e
    rcases a with _ | (_ | a) <;> rcases b with _ | (_ | b)
    · rfl
    · exact (hne r hr e).elim
    · exact (hne b.val (hQ.2 r b.val hr b.property) e).elim
    · exact (hne r hr e.symm).elim
    · rfl
    · exact (ne_of_lt b.property e).elim
    · exact (hne a.val (hQ.2 r a.val hr a.property) e.symm).elim
    · exact (ne_of_gt a.property e).elim
    · exact congrArg (some ∘ some) (Subtype.ext e)
  let : Finite Q.tree := Q.finite
  let : Fintype Q.tree := Fintype.ofFinite _
  let : Fintype {x : Q.tree // r < x} := Fintype.ofFinite _
  have hbound := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_option, Fintype.card_option, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card] at hbound
  change coneWeight Q r + 1 + 1 ≤ Nat.card Q.tree at hbound
  omega

/-- If the whole fan prefix is sent into original c vertices, the embedding recovers Q. -/
theorem recover_fourth {P Q T U : LTree} {chain : Bool}
    (hP : Trio P chain) (hQ : MixedTail Q) (hU : MixedTail U)
    (hq : Nat.card Q.tree ≤ 4) (hc : ∃ c : Q.tree, Q.label c = 2)
    (hPQ : ¬ Embeds P Q) (hPU : ¬ Embeds P U)
    (f : (code Q T).tree ↪ (code Q U).tree)
    (hl : ∀ v, (code Q U).label (f v) = (code Q T).label v)
    (hm : ∀ v w, f (v ⊓ w) = f v ⊓ f w)
    {i : (S T).tree} (hi : (S T).label i = 1) (hw : 2 ≤ weight T i)
    (hp : ∀ q : (S Q).tree, ∃ j : OriginalC U,
      f (fibreCast Q T (.old i) (fan_eq Q T hi hw) (fanPrefix (S Q) (weight T i + 1) q)) =
        baseVertex Q U (.old j.val)) : Embeds Q U := by
  let e := fan_eq Q T hi hw
  let hpos : 0 < weight T i + 1 := Nat.succ_pos _
  let A := fibreCast Q T (.old i) e
  let g (q : (S Q).tree) := project Q U (f (A (fanSection Q hpos q)))
  have hcol (q : (S Q).tree) :
      (code Q U).label (f (A (fanSection Q hpos q))) = (S Q).label q :=
    (hl _).trans ((fibreCast_label Q T _ e _).trans (fanSection_label Q hpos hQ q))
  have hcimg (q : (S Q).tree) (hn : (S Q).label q ≠ 1) :
      f (A (fanSection Q hpos q)) = baseVertex Q U (.old (g q)) := by
    obtain ⟨j, hj⟩ := hp q
    have he : f (A (fanSection Q hpos q)) = baseVertex Q U (.old j.val) := by
      rw [fanSection_c_prefix Q hpos hn]
      exact hj
    have hg : g q = j.val := (congrArg (project Q U) he).trans (project_baseVertex Q U j.val)
    rw [he, hg]
  apply embeds_of_projected_core hP hQ hU hPQ hPU g
  · intro q
    by_cases hb : (S Q).label q = 1
    · exact (project_label_b Q U _ ((hcol q).trans hb)).trans hb.symm
    · obtain ⟨j, hj⟩ := hp q
      have he : f (A (fanSection Q hpos q)) = baseVertex Q U (.old j.val) := by
        rw [fanSection_c_prefix Q hpos hb]
        exact hj
      have hg : g q = j.val := (congrArg (project Q U) he).trans (project_baseVertex Q U j.val)
      exact ((congrArg (S U).label hg).trans j.property).trans (mixed_label_c Q hQ hb).symm
  · intro q r
    change project Q U (f (A (fanSection Q hpos (q ⊓ r)))) =
      project Q U (f (A (fanSection Q hpos q))) ⊓ project Q U (f (A (fanSection Q hpos r)))
    rw [fanSection_inf]
    have hA := fibreCast_inf Q T (.old i) e (fanSection Q hpos q) (fanSection Q hpos r)
    change A (fanSection Q hpos q ⊓ fanSection Q hpos r) =
      A (fanSection Q hpos q) ⊓ A (fanSection Q hpos r) at hA
    rw [hA, hm, project_inf]
  · intro q r hq hr he
    apply (fanSection Q hpos).injective
    apply A.injective
    apply f.injective
    rw [hcimg q hq, hcimg r hr, he]
  · intro q hq
    obtain ⟨u, v, hu, hv, _, _⟩ := fanSection_b_chain Q hpos hq
    have hmap : StrictMono A := fun _ _ => (Worker.map_lt_iff A (fibreCast_inf Q T _ e)).2
    have hf : StrictMono f := fun _ _ => (Worker.map_lt_iff f hm).2
    have hweight := big_weight_of_two_below Q U ((hcol q).trans hq)
      (hf (hmap hu)) (hf (hmap hv))
    exact (mixed_b_weight Q hQ ‹Nat.card Q.tree ≤ 4› hc hq).trans hweight

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill.FourthFan

noncomputable section

private theorem fibreCast_above_le (Q T : LTree) {i : (scaffold T).tree} {B : LTree}
    (e : blocks Q T i = B) (hi : IsMax i) {a : B.tree} {x : (code Q T).tree}
    (h : fibreCast Q T i e a ≤ x) : ∃ b : B.tree, x = fibreCast Q T i e b := by
  rcases eq_or_lt_of_le h with he | hlt
  · exact ⟨a, he.symm⟩
  · obtain ⟨b, hb, _⟩ := fibreCast_above Q T e hi hlt
    exact ⟨b, hb⟩

private theorem weighted_b_representative {P Q T U : LTree} {chain : Bool}
    (hP : Trio P chain) (hQ : MixedTail Q) (hq : Nat.card Q.tree ≤ 4)
    (hc : ∃ c : Q.tree, Q.label c = 2) (hPQ : ¬ Embeds P Q) (hU : FourthAvoid P Q U)
    (f : (code Q T).tree ↪ (code Q U).tree)
    (hl : ∀ v, (code Q U).label (f v) = (code Q T).label v)
    (hm : ∀ v w, f (v ⊓ w) = f v ⊓ f w)
    (i : (S T).tree) (hi : (S T).label i = 1) :
    ∃ a : (blocks Q T (.old i)).tree, (blocks Q T (.old i)).label a = 1 ∧
      weight T i ≤ weight U (project Q U (f (vertex Q T (.old i) a))) := by
  classical
  have hf : StrictMono f := fun _ _ => (Worker.map_lt_iff f hm).2
  have hfLe : Monotone f := fun _ _ => (Worker.map_le_iff f hm).2
  by_cases hz : weight T i = 0
  · let e := small_zero_eq Q T hi hz
    obtain ⟨a, ha⟩ := fibre_exists Q T
      (fibreCast_index Q T (.old i) e (show (singleton 1).tree from (0 : Fin 1)))
    refine ⟨a, ?_, by omega⟩
    change (code Q T).label (vertex Q T (.old i) a) = 1
    rw [← ha]
    exact fibreCast_label Q T _ e _
  by_cases ho : weight T i = 1
  · let e := small_one_eq Q T hi ho
    let a0 : (secondTree 2).tree := (0 : Fin 2)
    let a1 : (secondTree 2).tree := (1 : Fin 2)
    let A := fibreCast Q T (.old i) e
    obtain ⟨a, ha⟩ := fibre_exists Q T (fibreCast_index Q T (.old i) e a0)
    have hcol : (code Q T).label (A a0) = 1 := fibreCast_label Q T _ e a0
    have hlt : A a0 < A a1 :=
      (Worker.map_lt_iff A (fibreCast_inf Q T _ e)).2 (show (0 : ℕ) < 1 from Nat.zero_lt_one)
    refine ⟨a, ?_, ?_⟩
    · change (code Q T).label (vertex Q T (.old i) a) = 1
      rw [← ha]
      exact hcol
    · rw [← ha, ho]
      exact positive_weight_of_bdesc Q U ((hl _).trans hcol) (hf hlt)
  have hw : 2 ≤ weight T i := by omega
  let w := weight T i + 1
  let e := fan_eq Q T hi hw
  let A := fibreCast Q T (.old i) e
  have hA := fibreCast_inf Q T (.old i) e
  have hAl : StrictMono A := fun _ _ => (Worker.map_lt_iff A hA).2
  have hAle : Monotone A := fun _ _ => (Worker.map_le_iff A hA).2
  have hsome :
      ∃ (q : (S Q).tree) (j : (S U).tree) (hj : (S U).label j = 1)
        (hv : 2 ≤ weight U j) (r : (S Q).tree),
        f (A (fanPrefix (S Q) w q)) =
          fibreCast Q U (.old j) (fan_eq Q U hj hv) (fanPrefix (S Q) (weight U j + 1) r) := by
    by_contra hn
    apply hU.2.2
    apply recover_fourth hP hQ hU.1 hq hc hPQ hU.2.1 f hl hm hi hw
    intro q
    have hcol : (code Q U).label (f (A (fanPrefix (S Q) w q))) = 2 :=
      (hl _).trans (fibreCast_label Q T _ e _)
    obtain ⟨b, hqb, hbl⟩ := fan_has_b_child (S Q) w (Nat.succ_pos _) q
    have hb : Worker.HasBDescendant (code Q U) (f (A (fanPrefix (S Q) w q))) :=
      ⟨f (A b), hf (hAl hqb), (hl _).trans ((fibreCast_label Q T _ e _).trans hbl)⟩
    rcases locate_c_above_b Q U hU.1 hcol hb with hs | ⟨j, hj, hv, r, hr⟩
    · exact hs
    · exact (hn ⟨q, j, hj, hv, r, hr⟩).elim
  obtain ⟨q, j, hj, hv, r, hr⟩ := hsome
  let v := weight U j + 1
  let B := fibreCast Q U (.old j) (fan_eq Q U hj hv)
  have hmax := old_b_max U hj
  let : Finite (S Q).tree := (S Q).finite
  obtain ⟨l, hql, hmaxl⟩ :=
    Finite.exists_le_maximal (p := fun _ : (S Q).tree => True) (a := q) True.intro
  let L : {x : (S Q).tree // IsMax x} := ⟨l, fun _ h => hmaxl.2 True.intro h⟩
  have hqroot : B (fanPrefix (S Q) v r) ≤ f (A (fanPrefix (S Q) w l)) := by
    rw [← hr]
    exact hfLe (hAle ((fanPrefix_le_iff (S Q) w q _).2 hql))
  obtain ⟨c0, hc0⟩ := fibreCast_above_le Q U (fan_eq Q U hj hv) hmax hqroot
  have hchild (k : Fin w) :
      B c0 < f (A (fanChild (S Q) w L k)) := by
    rw [← hc0]
    exact hf (hAl (fanChild_gt (S Q) w (show l ≤ L.val from le_rfl) k))
  have hex (k : Fin w) := fibreCast_above Q U (fan_eq Q U hj hv) hmax (hchild k)
  let g (k : Fin w) := (hex k).choose
  have hg (k : Fin w) := (hex k).choose_spec
  have hgi : Function.Injective g := by
    intro b c he
    have he' := (hg b).1.trans ((congrArg B he).trans (hg c).1.symm)
    exact congrArg Prod.snd (Leaves.Node.leaf.inj
      ((shortRouteOld (fanBase (S Q) w) (fanHeight (S Q) w)).injective
        (A.injective (f.injective he'))))
  have hsep : Separated c0 g := by
    refine ⟨fun k => (hg k).2, ?_⟩
    intro b c hbc
    apply B.injective
    have hB : B (g b ⊓ g c) = B (g b) ⊓ B (g c) :=
      fibreCast_inf Q U (.old j) (fan_eq Q U hj hv) (g b) (g c)
    have hAbc : A (fanChild (S Q) w L b ⊓ fanChild (S Q) w L c) =
        A (fanChild (S Q) w L b) ⊓ A (fanChild (S Q) w L c) := hA _ _
    rw [hB, ← (hg b).1, ← (hg c).1, ← hm, ← hAbc, fanChild_inf _ _ _ hbc, hc0]
  have hcolc : (fanBlock (S Q) v).label c0 = 2 :=
    (fibreCast_label Q U _ _ _).symm.trans ((congrArg (code Q U).label hc0.symm).trans
      ((hl _).trans (fibreCast_label Q T _ e _)))
  have hcolg (k : Fin w) : (fanBlock (S Q) v).label (g k) = 1 :=
    (fibreCast_label Q U _ _ _).symm.trans ((congrArg (code Q U).label (hg k).1.symm).trans
      ((hl _).trans (fibreCast_label Q T _ e _)))
  have hcap := fan_capacity (S Q) ((skeleton_card_le Q).trans hq)
    (show 3 ≤ v from by omega) c0 hcolc ⟨g, hgi⟩ hsep hcolg
  let k0 : Fin w := ⟨0, Nat.succ_pos _⟩
  obtain ⟨a, ha⟩ := fibre_exists Q T
    (fibreCast_index Q T (.old i) e (fanChild (S Q) w L k0))
  refine ⟨a, ?_, ?_⟩
  · change (code Q T).label (vertex Q T (.old i) a) = 1
    rw [← ha]
    exact fibreCast_label Q T _ e _
  · rw [← ha, (hg k0).1, project_fibreCast]
    change w ≤ v at hcap
    omega

/-- The mixed-fourth fan code reflects embeddings on trees avoiding both fixed obstructions. -/
theorem code_reflect {P Q T U : LTree} {chain : Bool}
    (hP : Trio P chain) (hQ : MixedTail Q) (hq : Nat.card Q.tree ≤ 4)
    (hc : ∃ c : Q.tree, Q.label c = 2) (hPQ : ¬ Embeds P Q)
    (hT : FourthAvoid P Q T) (hU : FourthAvoid P Q U)
    (h : Embeds (code Q T) (code Q U)) : Embeds T U := by
  classical
  obtain ⟨f, hl, hm⟩ := h
  have hbRep (i : (S T).tree) (hi : (S T).label i = 1) :=
    weighted_b_representative hP hQ hq hc hPQ hU f hl hm i hi
  let a (i : (S T).tree) : (blocks Q T (.old i)).tree :=
    if hi : (S T).label i = 1 then (hbRep i hi).choose else ⊥
  let g (i : (S T).tree) := project Q U (f (vertex Q T (.old i) (a i)))
  have hsource (i : (S T).tree) (hi : (S T).label i = 1) :
      (blocks Q T (.old i)).label (a i) = 1 := by
    simp only [a, dif_pos hi]
    exact (hbRep i hi).choose_spec.1
  have htarget (i : (S T).tree) (hi : (S T).label i ≠ 1) :
      ∃ j : OriginalC U, f (vertex Q T (.old i) (a i)) = baseVertex Q U (.old j.val) := by
    have hc := mixed_label_c T hT.1 hi
    simp only [a, dif_neg hi]
    apply original_of_marker Q U hq hU.1
    exact originalMarker_map f hl hm (original_c_marker Q T ⟨i, hc⟩)
  have htarget_eq (i : (S T).tree) (hi : (S T).label i ≠ 1) :
      f (vertex Q T (.old i) (a i)) = baseVertex Q U (.old (g i)) := by
    obtain ⟨j, hj⟩ := htarget i hi
    have hg : g i = j.val := (congrArg (project Q U) hj).trans (project_baseVertex Q U j.val)
    rw [hj, hg]
  apply embeds_of_projected_core hP hT.1 hU.1 hT.2.1 hU.2.1 g
  · intro i
    by_cases hi : (S T).label i = 1
    · exact (project_label_b Q U _ ((hl (vertex Q T (.old i) (a i))).trans (hsource i hi))).trans hi.symm
    · obtain ⟨j, hj⟩ := htarget i hi
      have hg : g i = j.val := (congrArg (project Q U) hj).trans (project_baseVertex Q U j.val)
      exact ((congrArg (S U).label hg).trans j.property).trans (mixed_label_c T hT.1 hi).symm
  · intro i j
    dsimp only [g]
    rw [representative_inf Q T a, hm, project_inf]
  · intro i j hi hj h
    have he := f.injective ((htarget_eq i hi).trans
      ((congrArg (fun k => baseVertex Q U (.old k)) h).trans (htarget_eq j hj).symm))
    exact Leaves.Node.old.inj (congrArg (index Q T) he)
  · intro i hi
    change weight T i ≤ weight U (g i)
    have ha : a i = (hbRep i hi).choose := dif_pos hi
    dsimp only [g]
    rw [ha]
    exact (hbRep i hi).choose_spec.2

theorem long_of_mixed_fourth {P Q : LTree} {xs : List LTree} {chain : Bool}
    (hbad : Bad (firstTree :: secondTree 2 :: P :: Q :: xs)) (hP : Trio P chain)
    (hq : Nat.card Q.tree ≤ 4) (hc : ∃ c : Q.tree, Q.label c = 2) :
    LongConclusion (P :: Q :: xs) := by
  have hQ := mixed_tail_of_bad hbad (T := Q) (by simp)
  have hPQ := (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp hbad.1).2).2).1 Q (by simp)
  apply long_of_code hbad hq
  intro T U hT hU h
  exact code_reflect hP hQ hq hc hPQ hT hU h

end
end OMA.S_mo_515469.Fill.FourthFan

namespace OMA.S_mo_515469.Fill

theorem tail_short_or_long {tail : List LTree}
    (hbad : Bad (firstTree :: secondTree 2 :: tail))
    (hlarge : (10 : ℕ) ^ 60 ≤ tail.length + 2) :
    ShortConclusion tail ∨ LongConclusion tail := by
  rcases remaining_fourth_prefix hbad hlarge with h | h | ⟨P, Q, xs, chain, rfl, hP, hQ, _, hq, _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (FourthFan.long_of_mixed_fourth hbad hP hq ⟨⊥, hQ⟩)

end OMA.S_mo_515469.Fill

open OMA.S_mo_515469.Fill in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515469.main) := by
  apply no_joint_after_spine
  intro tail hbad hlarge _ _ _ _ _ _ _
  exact tail_short_or_long hbad hlarge
