import FormalConjectures.Paper.Homogenous
import Mathlib

/-!
A homogeneous compact cover

A graph of clopen incompatibilities forces a prescribed point to occur somewhere.
We enlarge the graph so that evaluation at any original vertex splits as a product.
Countable powers then supply a copy of the original pointed space as a factor
at every point. Iterating this construction yields a homogeneous product.
-/

open Set Filter Topology Function

noncomputable section
namespace OMA

/-- A vertex records a colour, a mask of restrictions, spare bits and an exception list. -/
inductive Vertex (I : Type) where
  | mk (color : I) (mask : I → Prop) (bits : List Prop) (omitList : List (Vertex I))

namespace Vertex

variable {I : Type}

def col : Vertex I → I
  | mk i _ _ _ => i

def mask : Vertex I → I → Prop
  | mk _ d _ _ => d

def kids : Vertex I → List (Vertex I)
  | mk _ _ _ s => s

/-- Original vertices have no individual restrictions and except no other vertex. -/
def root (i : I) : Vertex I := mk i (fun _ => False) [] []

theorem induction' {P : Vertex I → Prop}
    (h : ∀ i d n s, (∀ a ∈ s, P a) → P (mk i d n s)) (a : Vertex I) : P a := by
  refine Vertex.rec (motive_1 := P) (motive_2 := fun s => ∀ a ∈ s, P a) h ?_ ?_ a
  · simp
  · intro u s hu hs
    simp only [List.mem_cons]
    rintro a (rfl | ha)
    · exact hu
    · exact hs _ ha

/-- The effective mask after a new restriction from v has been activated. -/
def Matches (v a b : Vertex I) : Prop :=
  b.col = a.col ∧ (∀ w, w ≠ v → (w ∈ b.kids ↔ w ∈ a.kids)) ∧
    ∀ j, a.mask j ↔ b.mask j ∨ (j = v.col ∧ v ∉ b.kids)

/-- One injection adds v as an exception. The other incorporates the new
restriction into the mask and saves the previous bit to preserve injectivity.
Schröder–Bernstein gives a bijection respecting all the same constraints. -/
theorem adjustment (v : Vertex I) :
    ∃ e : Vertex I ≃ Vertex I, ∀ a, Matches v a (e a) := by
  classical
  let f : Vertex I → Vertex I
    | mk i d n s => mk i d n (v :: s)
  let g : Vertex I → Vertex I
    | mk i d n s => mk i (fun j => d j ∨ (j = v.col ∧ v ∉ s)) (d v.col :: n) s
  have hf : Injective f := by
    rintro ⟨i,d,n,s⟩ ⟨i',d',n',s'⟩
    simp [f]
  have hg : Injective g := by
    rintro ⟨i,d,n,s⟩ ⟨i',d',n',s'⟩ h
    simp only [g, mk.injEq, List.cons.injEq] at h
    obtain ⟨rfl, hd, ⟨he, rfl⟩, rfl⟩ := h
    have : d = d' := by
      funext j
      by_cases hj : j = v.col
      · exact hj ▸ he
      · simpa [hj] using congrFun hd j
    rw [this]
  have h₁ : ∀ a, Matches v a (f a) := by
    rintro ⟨i,d,n,s⟩
    refine ⟨rfl, fun w hw => ?_, fun j => ?_⟩
    · simp [f, kids, hw]
    · simp [f, kids, mask]
  have h₂ : ∀ b, Matches v (g b) b := by
    rintro ⟨i,d,n,s⟩
    exact ⟨rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  obtain ⟨e, he, hm⟩ := Embedding.schroeder_bernstein_of_rel hf hg _ h₁ h₂
  exact ⟨Equiv.ofBijective e he, hm⟩

def adjust (v : Vertex I) : Vertex I ≃ Vertex I := (adjustment v).choose

open Classical in
def step (v : Vertex I) (A : I → Prop) (a : Vertex I) : Vertex I :=
  if A a.col then adjust v a else a

theorem step_spec (v : Vertex I) (A : I → Prop) (a : Vertex I) :
    (step v A a).col = a.col ∧
    (∀ w, w ≠ v → (w ∈ (step v A a).kids ↔ w ∈ a.kids)) ∧
    ∀ j, a.mask j ↔ (step v A a).mask j ∨
      (j = v.col ∧ A a.col ∧ v ∉ (step v A a).kids) := by
  have h : Matches v a (adjust v a) := (adjustment v).choose_spec a
  by_cases ha : A a.col
  · simpa [step, ha, Matches] using h
  · simp [step, ha]

theorem step_bijective (v : Vertex I) (A : I → Prop) : Bijective (step v A) := by
  have hc (a) : (adjust v a).col = a.col := ((adjustment v).choose_spec a).1
  constructor
  · intro a b h
    have he : a.col = b.col :=
      (step_spec v A a).1.symm.trans ((congrArg col h).trans (step_spec v A b).1)
    by_cases hb : A b.col
    · exact (adjust v).injective (by simpa [step, he, hb] using h)
    · simpa [step, he, hb] using h
  · intro b
    by_cases hb : A b.col
    · refine ⟨(adjust v).symm b, ?_⟩
      have he := hc ((adjust v).symm b)
      rw [Equiv.apply_symm_apply] at he
      simp [step, ← he, hb]
    · exact ⟨b, by simp [step, hb]⟩

/-- Relabel exceptions recursively before changing the local mask. -/
def move (v : Vertex I) (A : I → Prop) : Vertex I → Vertex I
  | mk i d n s => step v A (mk i d n (s.map (move v A)))

variable {v : Vertex I} {A : I → Prop}

theorem move_self (hv : v = root v.col) (ha : ¬ A v.col) : move v A v = v := by
  have fix : move v A (root v.col) = root v.col := by
    unfold root
    rw [move, List.map_nil, step]
    exact if_neg (show ¬ A (root v.col).col from ha)
  exact (congrArg (move v A) hv).trans (fix.trans hv.symm)

theorem move_inj (v : Vertex I) (A : I → Prop) : Injective (move v A) := by
  intro a
  induction a using induction' with
  | h i d n s ih =>
    rintro ⟨i',d',n',s'⟩ he
    rw [move, move] at he
    obtain ⟨rfl,rfl,rfl,hs⟩ := mk.inj ((step_bijective v A).1 he)
    suffices s = s' by rw [this]
    clear he
    induction s generalizing s' with
    | nil => simpa using hs
    | cons t s ht =>
      cases s' with
      | nil => simp at hs
      | cons t' s' =>
        simp only [List.map_cons, List.cons.injEq] at hs
        exact congrArg₂ List.cons (ih t (by simp) hs.1)
          (ht (fun a ha => ih a (by simp [ha])) s' hs.2)

theorem move_surj (hv : v = root v.col) (ha : ¬ A v.col) : Surjective (move v A) := by
  intro b
  induction b using induction' with
  | h i d n s ih =>
    obtain ⟨⟨j,e,m,t⟩, he⟩ := (step_bijective v A).2 (mk i d n s)
    have ht : ∀ w ∈ t, ∃ a, move v A a = w := by
      intro w hw
      by_cases hwv : w = v
      · exact ⟨v, (move_self hv ha).trans hwv.symm⟩
      · have h := ((step_spec v A (mk j e m t)).2.1 w hwv).mpr hw
        rw [he] at h
        exact ih w h
    obtain ⟨u, hu⟩ : ∃ u, List.map (move v A) u = t := by
      clear he
      induction t with
      | nil => exact ⟨[], rfl⟩
      | cons w t hw =>
        obtain ⟨a, rfl⟩ := ht w (by simp)
        obtain ⟨u, rfl⟩ := hw (fun a h => ht a (by simp [h]))
        exact ⟨a :: u, rfl⟩
    exact ⟨mk j e m u, by rw [move, hu, he]⟩

theorem move_col (v : Vertex I) (A : I → Prop) (a : Vertex I) :
    (move v A a).col = a.col := by
  cases a
  rw [move]
  exact (step_spec _ _ _).1

theorem move_mask (v : Vertex I) (A : I → Prop) (a : Vertex I) (j : I) :
    a.mask j ↔ (move v A a).mask j ∨
      (j = v.col ∧ A a.col ∧ v ∉ (move v A a).kids) := by
  obtain ⟨i,d,n,s⟩ := a
  rw [move]
  exact (step_spec v A (mk i d n (s.map (move v A)))).2.2 j

theorem move_kids (hv : v = root v.col) (ha : ¬ A v.col)
    (a b : Vertex I) (hb : b ≠ v) :
    move v A b ∈ (move v A a).kids ↔ b ∈ a.kids := by
  cases a with
  | mk i d n s =>
    rw [move]
    have hne : move v A b ≠ v :=
      fun h => hb (move_inj v A (h.trans (move_self hv ha).symm))
    rw [(step_spec _ _ _).2.1 _ hne]
    change move v A b ∈ s.map (move v A) ↔ b ∈ s
    exact List.mem_map_of_injective (move_inj v A)

/-- At each finite tree only finitely many clopen tests enter the relabeling. -/
theorem move_local {X : Type} [TopologicalSpace X] (v : Vertex I)
    {U : X → I → Prop} (h : ∀ i, IsClopen {x | U x i}) (a : Vertex I) (x : X) :
    ∀ᶠ y in 𝓝 x, move v (U y) a = move v (U x) a := by
  induction a using induction' with
  | h i d n s ih =>
    have hs : ∀ᶠ y in 𝓝 x, ∀ w ∈ s, move v (U y) w = move v (U x) w :=
      (eventually_all_finite (List.finite_toSet s)).mpr ih
    have hi : ∀ᶠ y in 𝓝 x, U y i ↔ U x i := by
      by_cases hi : U x i
      · simpa [hi] using (show ∀ᶠ y in 𝓝 x, U y i from (h i).isOpen.mem_nhds hi)
      · simpa [hi] using (show ∀ᶠ y in 𝓝 x, ¬ U y i from (h i).isClosed.isOpen_compl.mem_nhds hi)
    filter_upwards [hs, hi] with y hy he
    rw [move, move, List.map_congr_left hy]
    have hs (a : Vertex I) (h : U y a.col ↔ U x a.col) : step v (U y) a = step v (U x) a := by
      classical
      exact if_congr h rfl rfl
    exact hs _ he

end Vertex

open Vertex

/-- At a pair of vertices of colours i and j the two corresponding clopen
events may not occur simultaneously, unless one vertex excepts the other. -/
structure Rules (I K : Type) [TopologicalSpace K] (p : K) where
  test : I → I → Set K
  clop : ∀ i j, IsClopen (test i j)
  good : ∀ i j, p ∉ test i j
  diag : ∀ i x, x ∉ test i i

namespace Rules

variable {I K : Type} [TopologicalSpace K] {p : K} (G : Rules I K p)

/-- A mask at a forbids individual events. The second clause forbids joint events. -/
def Valid (f : Vertex I → K) : Prop :=
  (∀ a j, a.mask j → f a ∉ G.test a.col j) ∧
  (∀ a b, b ∉ a.kids → a ∉ b.kids →
    f a ∈ G.test a.col b.col → f b ∉ G.test b.col a.col)

theorem constant_valid : G.Valid (fun _ => p) :=
  ⟨fun a j _ => G.good a.col j, fun a b _ _ _ => G.good b.col a.col⟩

theorem closed_valid : IsClosed {f | G.Valid f} := by
  have ev (a : Vertex I) : Continuous fun f : Vertex I → K => f a := continuous_apply _
  unfold Valid
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun j => isClosed_iInter fun _ =>
      (G.clop a.col j).isOpen.isClosed_compl.preimage (ev a)
  · have eq : ∀ f : Vertex I → K,
        (∀ a b, b ∉ a.kids → a ∉ b.kids →
          f a ∈ G.test a.col b.col → f b ∉ G.test b.col a.col) ↔
        (∀ a b, b ∉ a.kids → a ∉ b.kids →
          ¬ (f a ∈ G.test a.col b.col ∧ f b ∈ G.test b.col a.col)) := by
      simp [not_and]
    simp only [eq, Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact ((G.clop a.col b.col).isOpen.preimage (ev a) |>.inter
      ((G.clop b.col a.col).isOpen.preimage (ev b))).isClosed_compl

abbrev Space := {f : Vertex I → K // G.Valid f}

theorem compact [CompactSpace K] : CompactSpace G.Space :=
  isCompact_iff_compactSpace.mp G.closed_valid.isCompact

variable (i : I)

def active (x : K) (j : I) : Prop := x ∈ G.test i j

def perm (x : K) : Vertex I ≃ Vertex I :=
  Equiv.ofBijective (move (root i) (G.active i x))
    ⟨move_inj _ _, move_surj rfl (G.diag i x)⟩

theorem perm_root (x : K) : G.perm i x (root i) = root i :=
  move_self rfl (G.diag i x)

theorem perm_col (x : K) (a : Vertex I) : (G.perm i x a).col = a.col := move_col _ _ _

theorem perm_mask (x : K) (a : Vertex I) (j : I) :
    a.mask j ↔ (G.perm i x a).mask j ∨
      (j = i ∧ x ∈ G.test i a.col ∧ root i ∉ (G.perm i x a).kids) :=
  move_mask (root i) (G.active i x) a j

theorem perm_kids (x : K) (a b : Vertex I) (hb : b ≠ root i) :
    G.perm i x b ∈ (G.perm i x a).kids ↔ b ∈ a.kids :=
  move_kids (v := root i) (A := G.active i x) rfl (G.diag i x) a b hb

/-- Changing the root from p to x imposes precisely the additional mask
restrictions provided by the relabeling. -/
theorem valid_iff {x : K} {f g : Vertex I → K}
    (hf : f (root i) = x) (hg : g (root i) = p)
    (h : ∀ a, a ≠ root i → f (G.perm i x a) = g a) :
    G.Valid f ↔ G.Valid g := by
  constructor
  · rintro ⟨hm, he⟩
    constructor
    · intro a j ha
      by_cases hai : a = root i
      · rw [hai, hg]
        exact G.good _ _
      rw [← h a hai]
      rcases (G.perm_mask i x a j).mp ha with hd | ⟨hj, hact, hno⟩
      · simpa only [G.perm_col] using hm _ j hd
      · subst j
        have e := he (root i) (G.perm i x a) (by simp [kids, root]) hno
        rw [hf, G.perm_col] at e
        exact e hact
    · intro a b hab hba ha hb
      by_cases hai : a = root i
      · rw [hai, hg] at ha
        exact G.good _ _ ha
      by_cases hbi : b = root i
      · rw [hbi, hg] at hb
        exact G.good _ _ hb
      have e := he (G.perm i x a) (G.perm i x b)
        (mt (G.perm_kids i x a b hbi).mp hab)
        (mt (G.perm_kids i x b a hai).mp hba)
      rw [h a hai, h b hbi, G.perm_col, G.perm_col] at e
      exact e ha hb
  · rintro ⟨hm, he⟩
    have edge (a : Vertex I) (ha : a ≠ root i)
        (hn : root i ∉ (G.perm i x a).kids) (hx : x ∈ G.test i a.col) :
        g a ∉ G.test a.col i :=
      hm a i ((G.perm_mask i x a i).mpr (Or.inr ⟨rfl, hx, hn⟩))
    constructor
    · intro b j hb
      obtain ⟨a, rfl⟩ := (G.perm i x).surjective b
      by_cases hai : a = root i
      · rw [hai, G.perm_root] at hb
        exact False.elim hb
      rw [h a hai, G.perm_col]
      exact hm _ _ ((G.perm_mask i x a j).mpr (Or.inl hb))
    · intro u w
      obtain ⟨a, rfl⟩ := (G.perm i x).surjective u
      obtain ⟨b, rfl⟩ := (G.perm i x).surjective w
      intro hab hba
      rw [G.perm_col, G.perm_col]
      by_cases hai : a = root i
      · rw [hai, G.perm_root] at hba ⊢
        rw [hf]
        by_cases hbi : b = root i
        · rw [hbi]
          exact fun hx => False.elim (G.diag i x hx)
        rw [h b hbi]
        exact edge b hbi hba
      rw [h a hai]
      by_cases hbi : b = root i
      · rw [hbi, G.perm_root] at hab ⊢
        rw [hf]
        exact fun hga hx => edge a hai hab hx hga
      rw [h b hbi]
      exact he a b (mt (G.perm_kids i x a b hbi).mpr hab)
        (mt (G.perm_kids i x b a hai).mpr hba)

abbrev Rest := {f : Vertex I → K // G.Valid f ∧ f (root i) = p}

open Classical in
def restFn (f : Vertex I → K) (a : Vertex I) : K :=
  if a = root i then p else f (G.perm i (f (root i)) a)

def split (f : G.Space) : K × G.Rest i :=
  (f.val (root i), ⟨G.restFn i f.val,
    (G.valid_iff i rfl (by simp [restFn]) (fun a ha => by simp [restFn, ha])).mp f.property,
    by simp [restFn]⟩)

theorem split_bijective : Bijective (G.split i) := by
  classical
  constructor
  · intro f g he
    have he₁ : f.val (root i) = g.val (root i) := congrArg Prod.fst he
    have he₂ : G.restFn i f.val = G.restFn i g.val :=
      congrArg (fun z : K × G.Rest i => z.2.val) he
    apply Subtype.ext
    funext u
    obtain ⟨a, rfl⟩ := (G.perm i (g.val (root i))).surjective u
    by_cases ha : a = root i
    · rwa [ha, G.perm_root]
    simpa only [restFn, if_neg ha, he₁] using congrFun he₂ a
  · rintro ⟨x, g⟩
    let f : Vertex I → K := fun u =>
      if u = root i then x else g.val ((G.perm i x).symm u)
    have hf : f (root i) = x := by simp [f]
    have hh (a : Vertex I) (ha : a ≠ root i) : f (G.perm i x a) = g.val a := by
      have hne : G.perm i x a ≠ root i :=
        fun e => ha ((G.perm i x).injective (e.trans (G.perm_root i x).symm))
      simp [f, hne]
    refine ⟨⟨f, (G.valid_iff i hf g.property.2 hh).mpr g.property.1⟩, ?_⟩
    apply Prod.ext hf
    apply Subtype.ext
    change G.restFn i f = g.val
    funext a
    by_cases ha : a = root i
    · simp [restFn, ha, g.property.2]
    · simp only [restFn, if_neg ha, hf, hh a ha]

theorem split_continuous : Continuous (G.split i) := by
  have ev (a : Vertex I) : Continuous fun f : G.Space => f.val a :=
    (continuous_apply a).comp continuous_subtype_val
  refine (ev (root i)).prodMk (Continuous.subtype_mk (continuous_pi fun a => ?_) _)
  change Continuous fun f : G.Space => G.restFn i f.val a
  by_cases ha : a = root i
  · simp only [restFn, if_pos ha]
    exact continuous_const
  simp only [restFn, if_neg ha]
  apply continuous_iff_continuousAt.mpr
  intro f
  refine (ev (G.perm i (f.val (root i)) a)).continuousAt.congr_of_eventuallyEq ?_
  have h := move_local (root i) (U := G.active i) (G.clop i) a (f.val (root i))
  filter_upwards [(ev (root i)).continuousAt.tendsto.eventually h] with g hg
  exact congrArg g.val hg

/-- Evaluation at the original vertex of colour i is the first projection
in this product decomposition. The second factor is the fibre over p. -/
def factor [CompactSpace K] [T2Space K] : G.Space ≃ₜ K × G.Rest i :=
  have : CompactSpace G.Space := G.compact
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (G.split_bijective i))
    (G.split_continuous i)

end Rules

section Bipartite
variable {K : Type} [TopologicalSpace K] (p : K)

/-- Clopen tests away from the desired point. -/
abbrev Test := {s : Set K // IsClopen s ∧ p ∉ s}

abbrev Side := Test p ⊕ (Test p → Test p)

def bip : Rules (Side p) K p where
  test
    | .inl i, .inr j => (j i).val
    | .inr _, .inl i => i.val
    | _, _ => ∅
  clop a b := by
    cases a with
    | inl i =>
      cases b with
      | inl => exact isClopen_empty
      | inr j => exact (j i).property.1
    | inr =>
      cases b with
      | inl i => exact i.property.1
      | inr => exact isClopen_empty
  good a b := by
    cases a with
    | inl i =>
      cases b with
      | inl => exact notMem_empty _
      | inr j => exact (j i).property.2
    | inr =>
      cases b with
      | inl i => exact i.property.2
      | inr => exact notMem_empty _
  diag a x := by cases a <;> exact notMem_empty _

theorem detects [TotallySeparatedSpace K] {x : K} (h : x ≠ p) :
    ∃ i : Test p, x ∈ i.val := by
  obtain ⟨s, hs, hx, hp⟩ := exists_isClopen_of_totally_separated h
  exact ⟨⟨s, hs, hp⟩, hx⟩

/-- If no left coordinate realizes p, the tests witnessing this determine
a right coordinate. Its value passes none of the tests, hence equals p. -/
theorem occurs [TotallySeparatedSpace K] (f : (bip p).Space) :
    ∃ a : Side p, f.val (root a) = p := by
  by_contra! h
  choose j hj using fun i : Test p => detects p (h (.inl i))
  obtain ⟨i, hi⟩ := detects p (h (.inr j))
  exact f.property.2 (root (.inl i)) (root (.inr j)) (by simp [root, kids])
    (by simp [root, kids]) (hj i) hi

end Bipartite

section Products

def unzip (X Y : ℕ → Type) [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] :
    ((i : ℕ) → X i × Y i) ≃ₜ ((i : ℕ) → X i) × ((i : ℕ) → Y i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun f i := (f.1 i, f.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun i => (continuous_apply i).fst).prodMk
      (continuous_pi fun i => (continuous_apply i).snd)
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)

def headTail (X : ℕ → Type) [∀ i, TopologicalSpace (X i)] :
    ((i : ℕ) → X i) ≃ₜ X 0 × ((i : ℕ) → X (i+1)) where
  toFun f := (f 0, fun i => f (i+1))
  invFun f i := Nat.casesOn (motive := X) i f.1 f.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply (i+1))
  continuous_invFun := by
    apply continuous_pi
    intro i
    cases i with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd

/-- Every point of Y can be sent to the pair consisting of a prescribed
point of X and the original point of Y. -/
def Absorbs (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∀ (x : X) (y : Y), ∃ e : Y ≃ₜ X × Y, e y = (x, y)

/-- Shift the countably many extracted copies of X by one position. -/
theorem absorb_power {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    (x : X) (b : ℕ → B) (R : ℕ → Type) [∀ i, TopologicalSpace (R i)]
    (e : ∀ i, B ≃ₜ X × R i) (he : ∀ i, (e i (b i)).1 = x) :
    ∃ t : (ℕ → B) ≃ₜ X × (ℕ → B), t b = (x, b) := by
  let F : (ℕ → B) ≃ₜ (ℕ → X) × ((i : ℕ) → R i) :=
    (Homeomorph.piCongrRight e).trans (unzip _ _)
  let H := (headTail (fun _ => X)).prodCongr (Homeomorph.refl ((i : ℕ) → R i))
  let T := (F.trans H).trans (Homeomorph.prodAssoc X (ℕ → X) ((i : ℕ) → R i))
  refine ⟨T.trans ((Homeomorph.refl X).prodCongr F.symm), ?_⟩
  have ht : T b = (x, F b) := by
    refine Prod.ext (he 0) (Prod.ext ?_ rfl)
    funext i
    exact (he (i+1)).trans (he i).symm
  change ((T b).1, F.symm (T b).2) = _
  rw [ht]
  exact Prod.ext rfl (F.symm_apply_apply b)

end Products

section Tower

abbrev Block (K : Type) [TopologicalSpace K] := (p : K) → (bip p).Space

def nextSpace (K : Profinite.{0}) : Profinite.{0} :=
  have : ∀ p : K, CompactSpace (bip p).Space := fun p => (bip p).compact
  Profinite.of (ℕ → Block K)

theorem next_nonempty (K : Profinite.{0}) : Nonempty (nextSpace K) :=
  ⟨fun _ p => ⟨fun _ => p, (bip p).constant_valid⟩⟩

/-- For the given point x choose a root with value x in each of the countably
many copies of the graph for x. Each of these choices gives a product splitting. -/
theorem next_absorbs (K : Profinite.{0}) : Absorbs K (nextSpace K) := by
  classical
  change Absorbs K (ℕ → Block K)
  intro x b
  choose a ha using fun n => occurs x (b n x)
  let Z := (p : {p : K // p ≠ x}) → (bip p.val).Space
  let R (n : ℕ) := (bip x).Rest (a n) × Z
  let P := Homeomorph.piSplitAt x (fun p => (bip p).Space)
  let e (n : ℕ) : Block K ≃ₜ K × R n :=
    (P.trans (((bip x).factor (a n)).prodCongr (Homeomorph.refl Z))).trans
      (Homeomorph.prodAssoc _ _ _)
  exact absorb_power x b R e ha

/-- The tail absorbs the whole product by applying the given homeomorphisms
coordinatewise. Keep the zeroth coordinate to recover the whole product. -/
theorem absorbs_product (X : ℕ → Type) [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, Absorbs (X i) (X (i+1))) :
    Absorbs ((i : ℕ) → X i) ((i : ℕ) → X i) := by
  intro x y
  choose e he using fun i => h i (x i) (y (i+1))
  let Y := (i : ℕ) → X i
  let Z := (i : ℕ) → X (i+1)
  let D : Z ≃ₜ Y × Z := (Homeomorph.piCongrRight e).trans (unzip _ _)
  have hd : D (fun i => y (i+1)) = (x, fun i => y (i+1)) := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (he i)
    · funext i
      exact congrArg Prod.snd (he i)
  let H := headTail X
  let A : Y ≃ₜ X 0 × Y × Z := H.trans ((Homeomorph.refl (X 0)).prodCongr D)
  let B : (X 0 × Y × Z) ≃ₜ Y × X 0 × Z :=
    (((Homeomorph.prodAssoc (X 0) Y Z).symm).trans
      ((Homeomorph.prodComm (X 0) Y).prodCongr (Homeomorph.refl Z))).trans
      (Homeomorph.prodAssoc Y (X 0) Z)
  refine ⟨(A.trans B).trans ((Homeomorph.refl Y).prodCongr H.symm), ?_⟩
  have ha : A y = (y 0, x, fun i => y (i+1)) := congrArg (Prod.mk (y 0)) hd
  change ((B (A y)).1, H.symm (B (A y)).2) = _
  rw [ha]
  exact Prod.ext rfl (H.symm_apply_apply y)

theorem homogeneous_of_absorbs {Y : Type} [TopologicalSpace Y] (h : Absorbs Y Y) :
    Homogeneous.HomogeneousSpace Y := by
  constructor
  intro x y
  obtain ⟨e, he⟩ := h y x
  obtain ⟨f, hf⟩ := h x y
  refine ⟨(e.trans (Homeomorph.prodComm Y Y)).trans f.symm, ?_⟩
  change f.symm (e x).swap = y
  rw [he, show (y, x).swap = f y from hf.symm]
  exact f.symm_apply_apply y

def tower (K : Profinite.{0}) : ℕ → Profinite.{0}
  | 0 => K
  | n+1 => nextSpace (tower K n)

theorem cover (K : Profinite.{0}) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), T2Space Y ∧ CompactSpace Y ∧
      Homogeneous.HomogeneousSpace Y ∧ ∃ f : Y → K, Continuous f ∧ Surjective f := by
  let X (i : ℕ) : Type := tower K i
  let Y := (i : ℕ) → X i
  have h (i : ℕ) : Absorbs (X i) (X (i+1)) := next_absorbs (tower K i)
  refine ⟨Y, inferInstance, inferInstance, inferInstance,
    homogeneous_of_absorbs (absorbs_product X h), fun f => f 0, continuous_apply 0, ?_⟩
  intro x
  let z (i : ℕ) : X (i+1) := (next_nonempty (tower K i)).some
  exact ⟨(headTail X).symm (x,z), congrArg Prod.fst ((headTail X).apply_symm_apply (x,z))⟩

end Tower
end OMA
end

theorem OMA.solution : type_of% @Homogeneous.homogeneousSpace_exists_surjective := by
  intro X t ht hc
  obtain ⟨Y, s, hy, cy, hh, f, hf, hs⟩ := OMA.cover (Profinite.of (Ultrafilter X))
  refine ⟨Y, s, hy, cy, hh, Ultrafilter.extend (id : X → X) ∘ f,
    (continuous_ultrafilter_extend id).comp hf, ?_⟩
  intro x
  obtain ⟨y, hy⟩ := hs (pure x)
  exact ⟨y, (congrArg (Ultrafilter.extend (id : X → X)) hy).trans (ultrafilter_extend_pure id x)⟩
