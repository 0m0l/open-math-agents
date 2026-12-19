import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3

/-! Erdős 151, the threshold-thirteen case for orders 61 through 64.
Lean formalization by @volcase of Exten298's written reduction and augmented
pivot argument (PR 20460, comment 7248593190). The final interface uses
the Mathlib lemmas in @shawnveltman's registered reduction (PR 67422).
The link certificates and outsider exchanges below are checked by the kernel. -/

section
/- Finite marker calculation for the order-61 high-cost case in Exten298's
 written proof (https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7248593190).
 Row masks use the low three bits for pure labels and the
next four bits for core labels that share a heavy row with a pure label. -/
namespace Erdos151MarkerCertificate

def size3 (x : Nat) := x % 2 + x / 2 % 2 + x / 4 % 2
def size4 (x : Nat) := size3 x + x / 8 % 2
def extras (row : Nat) := row % 8
def cores (row : Nat) := row / 8
def rowSize (row : Nat) := size3 (extras row) + size4 (cores row)
def contains (whole part : Nat) : Bool := (whole &&& part) == part

def allowedRows (cost : Nat) : List Nat := (List.range 128).filter fun r =>
  (r == 0 || extras r != 0) && 2 * rowSize r ≤ cost

/-- At most one of the active pure pairs can lack a heavy witness. -/
def pairsCovered (active r s : Nat) : Bool :=
  ([3,5,6].filter fun p => contains active p && !contains (extras r) p &&
    !contains (extras s) p).length ≤ 1

/-- Keep just enough misses at each active marker that it reaches at most
seven exact core labels. Restoring any further incidences only relaxes the
row constraints used in this calculation. -/
def misses (marker active lost deficit r s : Nat) : List Nat :=
  if !contains active marker then [0] else
  let u := if contains (extras r) marker then cores r else 0
  let v := if contains (extras s) marker then cores s else 0
  (List.range 16).filter fun m => size4 m == 2 - deficit &&
    contains (u ||| v) m && (m &&& lost) == 0

/-- An exchangeable heavy row with at most one exact core label needs a
bare edge from that label's representative to one of the pure representatives.
The active pure representatives are mutually nonadjacent. -/
def rowCanBlock (cost row active lost first second third : Nat) : Bool :=
  let pure := extras row
  let core := cores row
  if cost > 2 * rowSize row + 1 || !contains active pure || (core &&& lost) != 0 || size4 core > 1
  then true else
    (contains pure 1 && !contains first core) ||
    (contains pure 2 && !contains second core) ||
    (contains pure 4 && !contains third core)

def assignmentsFail (cost₁ r cost₂ s active deficit lost : Nat) : Bool :=
  (misses 1 active lost deficit r s).all fun a =>
  (misses 2 active lost deficit r s).all fun b =>
  (misses 4 active lost deficit r s).all fun c =>
    !(rowCanBlock cost₁ r active lost a b c && rowCanBlock cost₂ s active lost a b c)

def noAssignment (excess cost₁ r cost₂ s : Nat) : Bool :=
  -- Two or three pure labels are active. By permuting them the active mask is 3 or 7.
  [3,7].all fun active => !pairsCovered active r s ||
    (List.range 4).all fun deficit =>
      excess + deficit + 2 * (3 - size3 active) > 5 ||
      (List.range 16).all fun lost => size4 lost > deficit ||
        assignmentsFail cost₁ r cost₂ s active deficit lost

/-- The first row's pure labels can be moved into the low positions only
if the active set is permuted too. We instead keep all pure masks and use
only the independent symmetry among core labels: first row is an initial
block, and within/outside that block the second row is an initial block. -/
def firstCanonical (r : Nat) : Bool := cores r == 2^(size4 (cores r)) - 1

def secondCanonical (r s : Nat) : Bool :=
  let a := cores r
  let b := cores s
  let overlap := size4 (a &&& b)
  let fresh := size4 b - overlap
  b == (2^overlap - 1) + 2^(size4 a) * (2^fresh - 1)

def single (p : Nat) : Bool := (allowedRows (4+p)).all fun r =>
  !firstCanonical r || noAssignment p (4+p) r 6 0

def double (p : Nat) : Bool := (allowedRows 6).all fun r => !firstCanonical r ||
  (allowedRows (p+2)).all fun s => !secondCanonical r s || noAssignment p 6 r (p+2) s

theorem oneRow2 : single 2 = true := by decide +kernel
theorem oneRow3 : single 3 = true := by decide +kernel
theorem oneRow4 : single 4 = true := by decide +kernel
theorem oneRow5 : single 5 = true := by decide +kernel
theorem twoRows4 : double 4 = true := by decide +kernel
theorem twoRows5 : double 5 = true := by decide +kernel

/-- No proposed assignment can satisfy all the local rules. `lost` is the
mask of inexact labels among the four displayed core labels; `deficit` is
the total number of inexact core labels among all nine. All proof tables
are reduced by the kernel, with no evaluator or external solver axiom. -/
theorem noBlockingAssignment {p c₁ r c₂ s active deficit lost m₁ m₂ m₃ : Nat}
    (excess : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5)
    (shape : (c₁ = 4+p ∧ c₂ = 6 ∧ s = 0) ∨
      ((p = 4 ∨ p = 5) ∧ c₁ = 6 ∧ c₂ = p+2 ∧ s ∈ allowedRows c₂ ∧ secondCanonical r s = true))
    (first : r ∈ allowedRows c₁) (canonical : firstCanonical r = true)
    (activeMask : active = 3 ∨ active = 7) (pairs : pairsCovered active r s = true)
    (lossLimit : deficit < 4) (budget : p + deficit + 2 * (3 - size3 active) ≤ 5)
    (maskRange : lost < 16) (lossCount : size4 lost ≤ deficit)
    (a : m₁ ∈ misses 1 active lost deficit r s) (b : m₂ ∈ misses 2 active lost deficit r s)
    (c : m₃ ∈ misses 4 active lost deficit r s)
    (blocks₁ : rowCanBlock c₁ r active lost m₁ m₂ m₃ = true)
    (blocks₂ : rowCanBlock c₂ s active lost m₁ m₂ m₃ = true) : False := by
  have checked : noAssignment p c₁ r c₂ s = true := by
    rcases shape with ⟨rfl,rfl,rfl⟩ | ⟨hp,rfl,rfl,hs,cs⟩
    · have t : single p = true := by
        rcases excess with rfl | rfl | rfl | rfl
        · exact oneRow2
        · exact oneRow3
        · exact oneRow4
        · exact oneRow5
      have row := List.all_eq_true.mp t r first
      simpa [canonical] using row
    · have t : double p = true := by
        rcases hp with rfl | rfl
        · exact twoRows4
        · exact twoRows5
      have row := List.all_eq_true.mp t r first
      simp only [canonical, Bool.not_true, Bool.false_or] at row
      have next := List.all_eq_true.mp row s hs
      simpa [cs] using next
  have member : active ∈ [3,7] := by rcases activeMask with rfl | rfl <;> decide
  have ac := List.all_eq_true.mp checked active member
  simp only [pairs, Bool.not_true, Bool.false_or] at ac
  have df := List.all_eq_true.mp ac deficit (List.mem_range.mpr lossLimit)
  simp [Nat.not_lt.mpr budget] at df
  have ms := df lost maskRange
  simp [Nat.not_lt.mpr lossCount] at ms
  have h₁ := List.all_eq_true.mp ms m₁ a
  have h₂ := List.all_eq_true.mp h₁ m₂ b
  have h₃ := List.all_eq_true.mp h₂ m₃ c
  simp [blocks₁,blocks₂] at h₃

/-- After the graph incidence bound only five triples remain. Joint
exchanges give j ≥ 2. The pure-neighborhood argument gives excess ≥ 4
when none of the three extras is inactive. No listed triple survives. -/
theorem noSurvivingTriple {e j i : Nat}
    (listed : (e,j,i) ∈ [(2,1,1),(2,2,0),(2,3,0),(3,2,0),(4,1,0)])
    (two : 2 ≤ j) (allActive : i = 0 → 4 ≤ e) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
  omega

end Erdos151MarkerCertificate
end

section
/-
Local formalization of two steps in Exten298's written threshold-13 argument.
Source: https://github.com/lefttosolve2/open-math-agents/pull/20460#issuecomment-7248593190
`noAllExactHeavyRows` proves the all-exact, three-active-extra case without
enumeration from the helper and switching rules stated in the paper.
`centerContradiction` assembles its three local center exclusions, pivot
budgets, rank inequality and eight-regular obstruction. Neither theorem
assumes a conclusion about the clique transversal number.
-/
namespace Erdos151Threshold13

def Free {V : Type} (E : V → V → Prop) (l : List V) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, E a b → ∃ z, E a z ∧ E b z) ∧
  (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, E a b → E a c → ¬ E b c)

def Eligible {V : Type} (E : V → V → Prop) (l : List V) (x : V) : Prop :=
  (∀ a ∈ l, E x a → ∃ z, E x z ∧ E a z) ∧
  (∀ a ∈ l, ∀ b ∈ l, E x a → E x b → ¬ E a b)

theorem freeCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) {l : List V} {x : V}
    (base : Free E l) (eligible : Eligible E l x) : Free E (x :: l) := by
  constructor
  · intro a ha b hb edge
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact False.elim (irr _ edge)
    · exact eligible.1 _ inB edge
    · obtain ⟨z,hb,ha'⟩ := eligible.1 _ inA (symm edge)
      exact ⟨z,ha',hb⟩
    · exact base.1 a inA b inB edge
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB <;>
      rcases List.mem_cons.mp hc with rfl | inC
    · exact irr _ ab
    · exact irr _ ab
    · exact irr _ ac
    · exact eligible.2 b inB c inC ab ac bc
    · exact irr _ bc
    · exact eligible.2 a inA c inC (symm ab) bc ac
    · exact eligible.2 a inA b inB (symm ac) (symm bc) ab
    · exact base.2 a inA b inB c inC ab ac bc

theorem eligibleCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) {l : List V} {x y : V}
    (ok : Eligible E l x) (pair : E x y → ∃ z, E x z ∧ E y z)
    (tri : ∀ a ∈ l, E x y → E x a → ¬ E y a) : Eligible E (y :: l) x := by
  constructor
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
    · exact pair
    · exact ok.1 a ha
  · intro a ha b hb xa xb ab
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact irr _ ab
    · exact tri b inB xa xb ab
    · exact tri a inA xb xa (symm ab)
    · exact ok.2 a inA b inB xa xb ab

/-- A regular helper `w` and two pivot representatives would add three
vertices after deleting two. An exact representative `u` has no neighbors
among the retained labels. Only a bare representative edge can block this. -/
theorem regularForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (u v w : V)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length + 2)
    (distinct : (v :: u :: w :: r).Nodup) (base : Free E r)
    (uOK : Eligible E r u) (vOK : Eligible E r v) (wOK : Eligible E r w)
    (uw : ¬ E u w) (vw : ¬ E v w) (exactU : ∀ a ∈ r, ¬ E u a) :
    E v u ∧ ¬ ∃ z, E v z ∧ E u z := by
  classical
  apply Classical.byContradiction
  intro nonbare
  have witnessed : E v u → ∃ z, E v z ∧ E u z := by
    intro h; apply Classical.byContradiction; exact fun hn => nonbare ⟨h,hn⟩
  have addW := freeCons (E := E) symm irr base wOK
  have u1 := eligibleCons (E := E) symm irr uOK (fun e => False.elim (uw e))
      (fun _ _ e => False.elim (uw e))
  have v1 := eligibleCons (E := E) symm irr vOK (fun e => False.elim (vw e))
      (fun _ _ e => False.elim (vw e))
  have v2 := eligibleCons (E := E) symm irr v1 witnessed (by
    intro a ha _ _; rcases List.mem_cons.mp ha with rfl | ha
    · exact uw
    · exact exactU _ ha)
  have h := cap _ distinct (freeCons (E := E) symm irr (freeCons (E := E) symm irr addW u1) v2)
  simp at h

/-- Simultaneously adjoin pairwise nonadjacent outsiders, each of which is
eligible on the retained anchors. The helper can be one of the outsiders. -/
theorem appendIndependent {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r w : List V)
    (base : Free E r) (ok : ∀ x ∈ w, Eligible E r x)
    (indep : ∀ x ∈ w, ∀ y ∈ w, ¬ E x y) : Free E (w ++ r) := by
  induction w with
  | nil => exact base
  | cons x w ih =>
    have tail := ih (fun a ha => ok a (by simp [ha]))
      (fun a ha b hb => indep a (by simp [ha]) b (by simp [hb]))
    have xOK := ok x (by simp)
    have ne : ∀ a ∈ w, ¬ E x a := fun a ha => indep x (by simp) a (by simp [ha])
    apply freeCons (E := E) symm irr tail
    constructor
    · intro a ha edge; rcases List.mem_append.mp ha with inW | inR
      · exact False.elim (ne a inW edge)
      · exact xOK.1 a inR edge
    · intro a ha b hb xa xb ab
      rcases List.mem_append.mp ha with inW | inR
      · exact ne a inW xa
      rcases List.mem_append.mp hb with inW | inR'
      · exact ne b inW xb
      · exact xOK.2 a inR b inR' xa xb ab

private theorem independentFree {V : Type} {E : V → V → Prop} {r : List V}
    (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b) : Free E r := by
  constructor
  · intro a ha b hb ab; exact False.elim (indep a ha b hb ab)
  · intro a ha b hb _ _ ab; exact False.elim (indep a ha b hb ab)

/-- An outsider to an independent set attaining the safe-set cap has a
bare neighbor there. Applied to a pure extra's neighborhood, this gives
the helper required for every core--extra pair. -/
theorem independentForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (x : V)
    (nd : r.Nodup) (out : x ∉ r) (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length) :
    ∃ a ∈ r, E x a ∧ ¬ ∃ z, E x z ∧ E a z := by
  classical
  apply Classical.byContradiction
  intro none
  have eligible : Eligible E r x := by
    constructor
    · intro a ha edge; apply Classical.byContradiction
      exact fun h => none ⟨a,ha,edge,h⟩
    · intro a ha b hb _ _; exact indep a ha b hb
  have h := cap (x :: r) (List.nodup_cons.mpr ⟨out,nd⟩)
    (freeCons (E := E) symm irr (independentFree indep) eligible)
  simp only [List.length_cons] at h; omega

/-- If two outsiders have only a common deleted anchor as their possible
bare neighbor, their bare spokes make them nonadjacent, and both enter.
In a pure neighborhood this forbids two missing helper pairs at one extra. -/
theorem uniqueBareCollision {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (v x y : V)
    (distinct : (x :: y :: r).Nodup) (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b)
    (noCommon : ∀ z, E v z → ¬ E x z) (vy : E v y)
    (xEdges : ∀ a ∈ r, E x a → ∃ z, E x z ∧ E a z)
    (yEdges : ∀ a ∈ r, E y a → ∃ z, E y z ∧ E a z)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length + 1) : False := by
  have xy : ¬ E x y := noCommon y vy
  have xOK : Eligible E r x := ⟨xEdges,fun a ha b hb _ _ => indep a ha b hb⟩
  have yOK : Eligible E r y := ⟨yEdges,fun a ha b hb _ _ => indep a ha b hb⟩
  have newX := eligibleCons (E := E) symm irr xOK (fun e => False.elim (xy e))
    (fun _ _ e => False.elim (xy e))
  have f := freeCons (E := E) symm irr (freeCons (E := E) symm irr (independentFree indep) yOK) newX
  have h := cap _ distinct f
  simp only [List.length_cons] at h; omega

/-- A sole exact core representative `t` has no neighbor among retained
anchors. A blocking edge from it to the independent representatives and
helper must be bare. This is the exchange rule used in the marker certificate. -/
theorem soleCoreBlocks {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r w : List V) (t : V)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ (w ++ r).length)
    (distinct : (t :: (w ++ r)).Nodup) (base : Free E r)
    (ok : ∀ x ∈ w, Eligible E r x) (indep : ∀ x ∈ w, ∀ y ∈ w, ¬ E x y)
    (miss : ∀ a ∈ r, ¬ E t a) : ∃ x ∈ w, E t x ∧ ¬ ∃ z, E t z ∧ E x z := by
  classical
  apply Classical.byContradiction
  intro none
  have tOK : Eligible E (w ++ r) t := by
    constructor
    · intro a ha ta; rcases List.mem_append.mp ha with inW | inR
      · apply Classical.byContradiction
        exact fun h => none ⟨a,inW,ta,h⟩
      · exact False.elim (miss a inR ta)
    · intro a ha b hb ta tb ab
      rcases List.mem_append.mp ha with aw | ar <;> rcases List.mem_append.mp hb with bw | br
      · exact indep a aw b bw ab
      · exact miss b br tb
      · exact miss a ar ta
      · exact miss b br tb
  have result := freeCons (E := E) symm irr (appendIndependent (E := E) symm irr r w base ok indep) tOK
  have bad := cap _ distinct result
  simp only [List.length_cons] at bad
  omega

private theorem nodupImage {V : Type} {l : List V} (f : V → V) (nd : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih ht (fun b hb c hc => inj b (by simp [hb]) c (by simp [hc]))⟩
    intro h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
    exact ha (inj b (by simp [hb]) a (by simp) eq ▸ hb)

/-- Each chosen pivot has a distinct exterior representative isolated from
the other anchors. Its spoke has no common neighbor, and the representatives
are mutually nonadjacent. -/
structure ExactSwitches {V : Type} (E : V → V → Prop) (anchors : List V)
    (chosen : V → Prop) (rep : V → V) : Prop where
  outside : ∀ a, chosen a → rep a ∉ anchors
  injective : ∀ a b, chosen a → chosen b → rep a = rep b → a = b
  noCommon : ∀ a, chosen a → ∀ z, E a z → ¬ E (rep a) z
  privateTo : ∀ a, chosen a → ∀ b ∈ anchors, b ≠ a → ¬ E (rep a) b
  independent : ∀ a b, chosen a → chosen b → ¬ E (rep a) (rep b)

private noncomputable def endpoint {V : Type} (useRep : V → Prop) (rep : V → V) (a : V) : V := by
  classical exact if useRep a then rep a else a

noncomputable def replaceAnchors {V : Type} (anchors : List V) (useRep : V → Prop)
    (rep : V → V) : List V := anchors.map (endpoint useRep rep)

/-- Any subfamily, including the whole family, can be switched at once
without changing the size or safety of the original neighborhood. -/
theorem ExactSwitches.switch {V : Type} {E : V → V → Prop} {anchors : List V}
    {chosen : V → Prop} {rep : V → V} (pairs : ExactSwitches E anchors chosen rep)
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (nd : anchors.Nodup) (base : Free E anchors) (useRep : V → Prop)
    (sub : ∀ a, useRep a → chosen a) :
    let L := replaceAnchors anchors useRep rep
    L.Nodup ∧ L.length = anchors.length ∧ Free E L := by
  classical
  let f := endpoint useRep rep
  have injectiveOn : ∀ a ∈ anchors, ∀ b ∈ anchors, f a = f b → a = b := by
    intro a ha b hb eq
    by_cases ra : useRep a <;> by_cases rb : useRep b <;> simp [f,endpoint,ra,rb] at eq
    · exact pairs.injective a b (sub a ra) (sub b rb) eq
    · exact False.elim (pairs.outside a (sub a ra) (eq ▸ hb))
    · exact False.elim (pairs.outside b (sub b rb) (eq ▸ ha))
    · exact eq
  have oldEndpoints : ∀ a ∈ anchors, ∀ b ∈ anchors, E (f a) (f b) →
      f a ∈ anchors ∧ f b ∈ anchors := by
    intro a ha b hb edge
    have ne : a ≠ b := fun eq => irr _ (eq ▸ edge)
    by_cases ra : useRep a <;> by_cases rb : useRep b <;> simp [f,endpoint,ra,rb] at edge ⊢
    · exact False.elim (pairs.independent a b (sub a ra) (sub b rb) edge)
    · exact False.elim (pairs.privateTo a (sub a ra) b hb ne.symm edge)
    · exact False.elim (pairs.privateTo b (sub b rb) a ha ne (symm edge))
    · exact ⟨ha,hb⟩
  have oldEdge : ∀ a ∈ anchors.map f, ∀ b ∈ anchors.map f, E a b → a ∈ anchors ∧ b ∈ anchors := by
    intro a ha b hb edge
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
    exact oldEndpoints s hs t ht edge
  refine ⟨nodupImage f nd injectiveOn,by simp [replaceAnchors],?_,?_⟩
  · intro a ha b hb ab
    obtain ⟨aOld,bOld⟩ := oldEdge a ha b hb ab
    exact base.1 a aOld b bOld ab
  · intro a ha b hb c hc ab ac
    obtain ⟨aOld,bOld⟩ := oldEdge a ha b hb ab
    exact base.2 a aOld b bOld c (oldEdge a ha c hc ac).2 ab ac

/-- Keep a switchable pivot unless x sees it. Otherwise use its representative. -/
noncomputable def switchedAnchors {V : Type} (E : V → V → Prop) (anchors : List V)
    (chosen : V → Prop) (rep : V → V) (x : V) : List V :=
  replaceAnchors anchors (fun a => chosen a ∧ E x a) rep

/-- If the fixed anchors permit x to enter, these endpoint choices provide
a concrete safe list of length one more than the original neighborhood. -/
theorem ExactSwitches.gain {V : Type} {E : V → V → Prop} {anchors : List V}
    {chosen : V → Prop} {rep : V → V} (pairs : ExactSwitches E anchors chosen rep)
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (nd : anchors.Nodup) (base : Free E anchors) (x : V)
    (xOut : x ∉ anchors) (xNew : ∀ a, chosen a → x ≠ rep a)
    (allowed : (∀ a ∈ anchors, ¬ chosen a → E x a → ∃ z, E x z ∧ E a z) ∧
      (∀ a ∈ anchors, ¬ chosen a → ∀ b ∈ anchors, ¬ chosen b → E x a → E x b → ¬ E a b)) :
    let L := x :: switchedAnchors E anchors chosen rep x
    L.Nodup ∧ L.length = anchors.length + 1 ∧ Free E L := by
  classical
  let replace := fun a => chosen a ∧ E x a
  let f := endpoint replace rep
  obtain ⟨unique,len,safe⟩ := pairs.switch symm irr nd base replace (fun _ h => h.1)
  have fixed : ∀ b, E x (f b) → f b = b ∧ ¬ chosen b := by
    intro b h
    by_cases r : replace b
    · rw [show f b = rep b by simp [f,endpoint,r]] at h
      exact False.elim (pairs.noCommon b r.1 x (symm r.2) (symm h))
    · have unchanged : f b = b := by simp [f,endpoint,r]
      exact ⟨unchanged,fun ch => r ⟨ch,unchanged ▸ h⟩⟩
  have outside : x ∉ anchors.map f := by
    intro mem
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp mem
    by_cases r : replace a
    · simp [f,endpoint,r] at eq; exact xNew a r.1 eq.symm
    · simp [f,endpoint,r] at eq; exact xOut (eq ▸ ha)
  have retained {a : V} (ha : a ∈ anchors.map f) (ea : E x a) : a ∈ anchors ∧ ¬ chosen a := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨eq,nc⟩ := fixed t ea
    rw [eq]; exact ⟨ht,nc⟩
  have eligible : Eligible E (anchors.map f) x := by
    constructor
    · intro a ha ea
      exact allowed.1 a (retained ha ea).1 (retained ha ea).2 ea
    · intro a ha b hb ea eb
      exact allowed.2 a (retained ha ea).1 (retained ha ea).2 b
        (retained hb eb).1 (retained hb eb).2 ea eb
  exact ⟨List.nodup_cons.mpr ⟨outside,unique⟩,congrArg (· + 1) len,freeCons (E := E) symm irr safe eligible⟩

/-- Under a safe-set cap, at least one of the fixed-anchor conditions
must therefore fail. -/
theorem switchingObstructs {V : Type} (E : V → V → Prop)
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (anchors : List V) (chosen : V → Prop) (rep : V → V) (x : V)
    (nd : anchors.Nodup) (base : Free E anchors)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ anchors.length)
    (xOut : x ∉ anchors) (xNew : ∀ a, chosen a → x ≠ rep a)
    (repOut : ∀ a, chosen a → rep a ∉ anchors)
    (distinct : ∀ a b, chosen a → chosen b → rep a = rep b → a = b)
    (noCommon : ∀ a, chosen a → ∀ z, E a z → ¬ E (rep a) z)
    (privateTo : ∀ a, chosen a → ∀ b ∈ anchors, b ≠ a → ¬ E (rep a) b)
    (indepReps : ∀ a b, chosen a → chosen b → ¬ E (rep a) (rep b)) :
    ¬ ((∀ a ∈ anchors, ¬ chosen a → E x a → ∃ z, E x z ∧ E a z) ∧
      (∀ a ∈ anchors, ¬ chosen a → ∀ b ∈ anchors, ¬ chosen b → E x a → E x b → ¬ E a b)) := by
  intro allowed
  have pairs : ExactSwitches E anchors chosen rep := ⟨repOut,distinct,noCommon,privateTo,indepReps⟩
  obtain ⟨fresh,len,safe⟩ := pairs.gain symm irr nd base x xOut xNew allowed
  have h := cap _ fresh safe
  rw [len] at h; omega

/-- In particular, every exterior vertex distinct from the switched
representatives has a neighbor among the fixed anchors. -/
theorem switchingDominates {V : Type} (E : V → V → Prop)
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (anchors : List V) (chosen : V → Prop) (rep : V → V) (x : V)
    (nd : anchors.Nodup) (base : Free E anchors)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ anchors.length)
    (xOut : x ∉ anchors) (xNew : ∀ a, chosen a → x ≠ rep a)
    (repOut : ∀ a, chosen a → rep a ∉ anchors)
    (distinct : ∀ a b, chosen a → chosen b → rep a = rep b → a = b)
    (noCommon : ∀ a, chosen a → ∀ z, E a z → ¬ E (rep a) z)
    (privateTo : ∀ a, chosen a → ∀ b ∈ anchors, b ≠ a → ¬ E (rep a) b)
    (indepReps : ∀ a b, chosen a → chosen b → ¬ E (rep a) (rep b)) :
    ∃ a ∈ anchors, ¬ chosen a ∧ E x a := by
  classical
  apply Classical.byContradiction
  intro no
  apply switchingObstructs E symm irr anchors chosen rep x nd base cap xOut xNew repOut
    distinct noCommon privateTo indepReps
  exact ⟨fun a ha nc ea => False.elim (no ⟨a,ha,nc,ea⟩),
    fun a ha nc _ _ _ ea => False.elim (no ⟨a,ha,nc,ea⟩)⟩

inductive Extra | first | second | third deriving DecidableEq

structure HeavyRow (V : Type) where
  extra : Extra → Bool
  core : List V

def HeavyRow.extraCount {V : Type} (r : HeavyRow V) : Nat :=
  (if r.extra .first then 1 else 0) + (if r.extra .second then 1 else 0) +
    (if r.extra .third then 1 else 0)

/-- Count with multiplicity. Repeated core labels only weaken the upper bound. -/
def mentions {V : Type} (e : Extra) : List (HeavyRow V) → List V
  | [] => []
  | r :: rs => (if r.extra e then r.core else []) ++ mentions e rs

private theorem mentionsTotal {V : Type} (rs : List (HeavyRow V)) :
    (mentions .first rs).length + (mentions .second rs).length + (mentions .third rs).length =
    (rs.map fun r => r.extraCount * r.core.length).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h₁ : r.extra .first <;> cases h₂ : r.extra .second <;> cases h₃ : r.extra .third <;>
      simp [mentions, HeavyRow.extraCount, h₁, h₂, h₃] at * <;> omega

private theorem rowBound {V : Type} (r : HeavyRow V) (cap : Nat)
    (size : r.extraCount + r.core.length ≤ cap) :
    (cap ≤ 4 → r.extraCount * r.core.length ≤ 4) ∧
    (cap ≤ 3 → r.extraCount * r.core.length ≤ 2) := by
  cases h₁ : r.extra .first <;> cases h₂ : r.extra .second <;> cases h₃ : r.extra .third <;>
    simp [HeavyRow.extraCount, h₁, h₂, h₃] at * <;> omega

private theorem mergeMeeting {W : Type} [DecidableEq W] (a b : List W)
    (meet : ∃ x, x ∈ a ∧ x ∈ b) :
    ∃ u : List W, a ⊆ u ∧ b ⊆ u ∧ u.length + 1 ≤ a.length + b.length := by
  obtain ⟨x, ha, hb⟩ := meet
  refine ⟨a ++ b.erase x, fun _ h => List.mem_append.mpr (.inl h), ?_, ?_⟩
  · intro y hy
    by_cases heq : y = x
    · exact List.mem_append.mpr (.inl (heq ▸ ha))
    · exact List.mem_append.mpr (.inr ((List.mem_erase_of_ne heq).2 hy))
  · have hpos := List.length_pos_of_mem hb
    rw [List.length_append, List.length_erase_of_mem hb]
    omega

private theorem partitionLength {V : Type} (p : V → Bool) (l : List V) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [List.filter, h] <;> omega

/-- Three extra-neighbor lists, reordered so `a` meets both of the others.
Switching eight eligible labels leaves only these three lists, one core
list and the eight representatives to cover all 48 outsiders. -/
structure SwitchData (V W : Type) where
  core : List V
  distinctCore : core.Nodup
  nine : core.length = 9
  outsiders : List W
  distinctOutsiders : outsiders.Nodup
  fortyEight : outsiders.length = 48
  a : List W
  b : List W
  c : List W
  aBound : a.length ≤ 11
  bBound : b.length ≤ 11
  cBound : c.length ≤ 11
  ab : ∃ x, x ∈ a ∧ x ∈ b
  ac : ∃ x, x ∈ a ∧ x ∈ c

def SwitchData.canSwitch {V W : Type} (s : SwitchData V W) (rows : List (HeavyRow V)) : Prop :=
  ∀ (e : Extra) (j : List V), j.Nodup → j.length = 8 → j ⊆ s.core →
    (∀ x ∈ j, x ∉ mentions e rows) → ∃ (p k : List W),
    p.length ≤ 8 ∧ k.length ≤ 9 ∧ (∃ x, x ∈ k ∧ (x ∈ s.a ∨ x ∈ s.b ∨ x ∈ s.c)) ∧
    (∀ x ∈ s.outsiders, x ∈ p ∨ x ∈ k ∨ x ∈ s.a ∨ x ∈ s.b ∨ x ∈ s.c)

theorem twoIncidences {V W : Type} [DecidableEq V] [DecidableEq W]
    (s : SwitchData V W) (rows : List (HeavyRow V)) (sw : s.canSwitch rows) (e : Extra) :
    2 ≤ (mentions e rows).length := by
  apply Classical.byContradiction
  intro tooFew
  let hit := fun x => decide (x ∈ mentions e rows)
  let missed := s.core.filter (fun x => !(hit x))
  have smallHit : (s.core.filter hit).length ≤ (mentions e rows).length := by
    apply (s.distinctCore.sublist List.filter_sublist).length_le_of_subset
    intro x hx
    simpa [hit] using (List.mem_filter.mp hx).2
  have split := partitionLength hit s.core
  have enough : 8 ≤ missed.length := by dsimp [missed]; have := s.nine; omega
  let j := missed.take 8
  have distinct : missed.Nodup := s.distinctCore.sublist List.filter_sublist
  have hj : j.Nodup := distinct.sublist (List.take_sublist _ _)
  have hj8 : j.length = 8 := List.length_take_of_le enough
  have fromCore : j ⊆ s.core := List.Subset.trans (List.take_subset 8 missed) List.filter_sublist.subset
  have avoids : ∀ x ∈ j, x ∉ mentions e rows := by
    intro x hx
    have kept := (List.mem_filter.mp (List.take_subset 8 missed hx)).2
    simpa [hit] using kept
  obtain ⟨p,k,hp,hk,⟨x,hx,hxyz⟩,covers⟩ := sw e j hj hj8 fromCore avoids
  obtain ⟨ab,ha,hb,sizeAB⟩ := mergeMeeting s.a s.b s.ab
  obtain ⟨y,hya,hyc⟩ := s.ac
  obtain ⟨abc,hab,hc,sizeABC⟩ := mergeMeeting ab s.c ⟨y,ha hya,hyc⟩
  have extraMem : ∀ z, z ∈ s.a ∨ z ∈ s.b ∨ z ∈ s.c → z ∈ abc := by
    intro z hz
    rcases hz with h | h | h
    · exact hab (ha h)
    · exact hab (hb h)
    · exact hc h
  obtain ⟨u,hExtra,hCore,lastSize⟩ := mergeMeeting abc k ⟨x,extraMem x hxyz,hx⟩
  have covered : s.outsiders ⊆ p ++ u := by
    intro z hz
    rcases covers z hz with h | h | h
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (hCore h))
    · exact List.mem_append.mpr (.inr (hExtra (extraMem z h)))
  have bound := s.distinctOutsiders.length_le_of_subset covered
  rw [List.length_append] at bound
  have := s.aBound; have := s.bBound; have := s.cBound; have := s.fortyEight
  omega

def RowSizes {V : Type} (rows : List (HeavyRow V)) : Prop :=
  (∃ r, rows = [r] ∧ r.extraCount + r.core.length ≤ 4) ∨
  (∃ r t, rows = [r,t] ∧ r.extraCount + r.core.length ≤ 3 ∧ t.extraCount + t.core.length ≤ 3)

theorem noAllExactHeavyRows {V W : Type} [DecidableEq V] [DecidableEq W]
    (s : SwitchData V W) (rows : List (HeavyRow V)) (sizes : RowSizes rows)
    (sw : s.canSwitch rows) : False := by
  have h₁ := twoIncidences s rows sw .first
  have h₂ := twoIncidences s rows sw .second
  have h₃ := twoIncidences s rows sw .third
  have count := mentionsTotal rows
  rcases sizes with ⟨r,rfl,hr⟩ | ⟨r,t,rfl,hr,ht⟩
  · have := (rowBound r 4 hr).1 (by decide)
    simp at count
    omega
  · have := (rowBound r 3 hr).2 (by decide)
    have := (rowBound t 3 ht).2 (by decide)
    simp at count
    omega

structure Center where
  coreDegree : Nat
  ambientDegree : Nat
  linkEdges : Nat

def allowance (d : Nat) : Nat :=
  if d = 9 then 8*d+17 else if d = 10 then 6*d+8 else if d = 11 then 4*d+2 else 2*d

/-- The three exceptional positive-surplus cases identified by Exten298. -/
def Exceptional (n : Nat) (p : Center) : Prop :=
  p.coreDegree = 9 ∧ 14 ≤ p.linkEdges ∧
    ((n = 62 ∧ p.ambientDegree = 12 ∧ p.linkEdges = 14) ∨
     (n = 61 ∧ (p.ambientDegree = 11 ∨ p.ambientDegree = 12)))

theorem centerBound {n : Nat} (p : Center) (order : 61 ≤ n)
    (coreMin : 8 ≤ p.coreDegree) (sub : p.coreDegree ≤ p.ambientDegree)
    (maxDeg : p.ambientDegree ≤ 12) (eight : p.coreDegree = 8 → p.linkEdges ≤ 12)
    (pivot : 9 ≤ p.ambientDegree → 2*p.linkEdges + 7*p.coreDegree + 4*(n-1-p.ambientDegree)
      ≤ 22*p.ambientDegree + allowance p.ambientDegree)
    (excluded : ¬ Exceptional n p) :
    2*p.linkEdges ≤ 3*p.coreDegree ∧ (2*p.linkEdges = 3*p.coreDegree → p.coreDegree = 8) := by
  rcases p with ⟨c,d,e⟩
  simp only [Exceptional] at *
  by_cases hc : c = 8
  · have := eight hc; omega
  · have hd : d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
    have budget := pivot (by omega)
    rcases hd with rfl | rfl | rfl | rfl <;> simp [allowance] at budget <;> omega

/-- The rank inequality and one center of degree different from eight now
contradict the three local exclusions. The inequalities are stated as
summed incidences so this lemma also handles arbitrary labeling of centers. -/
theorem centerContradiction (centers : List Center)
    (rank : (centers.map (fun p => 3*p.coreDegree)).sum ≤ (centers.map (fun p => 2*p.linkEdges)).sum)
    (someOther : ∃ p ∈ centers, p.coreDegree ≠ 8)
    (localBound : ∀ p ∈ centers, 2*p.linkEdges ≤ 3*p.coreDegree ∧
      (2*p.linkEdges = 3*p.coreDegree → p.coreDegree = 8)) : False := by
  have sumBound : ∀ l : List Center, (∀ p ∈ l, 2*p.linkEdges ≤ 3*p.coreDegree) →
      (l.map (fun p => 2*p.linkEdges)).sum ≤ (l.map (fun p => 3*p.coreDegree)).sum := by
    intro l h
    induction l with
    | nil => simp
    | cons x xs ih =>
      have head := h x (by simp)
      have tail := ih (fun p hp => h p (by simp [hp]))
      simp only [List.map_cons, List.sum_cons]; omega
  induction centers with
  | nil => simp at someOther
  | cons x xs ih =>
    obtain ⟨p,hp,hne⟩ := someOther
    have head := localBound x (by simp)
    have tail := fun p (hp : p ∈ xs) => localBound p (by simp [hp])
    simp only [List.map_cons, List.sum_cons] at rank
    rcases List.mem_cons.mp hp with rfl | hp
    · have hsum := sumBound xs (fun v hv => (tail v hv).1)
      have strict : 2*p.linkEdges < 3*p.coreDegree := by
        have := head.2; omega
      omega
    · apply ih (by omega) ⟨p,hp,hne⟩ tail

end Erdos151Threshold13
end

section
/- Convert the core vertices touched by two heavy rows into the four slots
used by the order-61 marker certificate. Low three bits already encode the
extra vertices, which can be named independently of the core vertices.
See Exten298's order-61 argument in upstream PR 20460. -/
namespace Erdos151GraphRows
open Erdos151MarkerCertificate

private def leftBits (common left : Nat) := 2^(common+left) - 1
private def rightBits (common left right : Nat) :=
  2^common - 1 + 2^(common+left) * (2^right - 1)

private theorem blockArithmetic : ∀ (c a b : Fin 5), c.val+a.val+b.val ≤ 4 →
    let l := leftBits c.val a.val
    let r := rightBits c.val a.val b.val
    l < 16 ∧ r < 16 ∧ size4 l = c.val+a.val ∧ size4 r = c.val+b.val ∧
    size4 (l &&& r) = c.val ∧
    ∀ i : Fin 5, (l.testBit i.val = true ↔ i.val < c.val+a.val) ∧
      (r.testBit i.val = true ↔ i.val < c.val ∨ (c.val+a.val ≤ i.val ∧ i.val < c.val+a.val+b.val)) := by
  decide +kernel

private theorem splitSize {V : Type} (p : V → Bool) (l : List V) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [List.filter, h] <;> omega

structure Encoding {V : Type} [DecidableEq V] (left right : List V) (e₁ e₂ : Fin 8) where
  labels : List V
  distinct : labels.Nodup
  four : labels.length ≤ 4
  covers : ∀ x, x ∈ labels ↔ x ∈ left ∨ x ∈ right
  row₁ : Nat
  row₂ : Nat
  limit₁ : row₁ < 128
  limit₂ : row₂ < 128
  extras₁ : extras row₁ = e₁.val
  extras₂ : extras row₂ = e₂.val
  size₁ : size4 (cores row₁) = left.length
  size₂ : size4 (cores row₂) = right.length
  bits : ∀ x, ((cores row₁).testBit (labels.idxOf x) = true ↔ x ∈ left) ∧
    ((cores row₂).testBit (labels.idxOf x) = true ↔ x ∈ right)
  first : firstCanonical row₁ = true
  second : secondCanonical row₁ row₂ = true

/-- Each row lists the distinct core vertices reached by its bare edges.
The union bound allows shared vertices to be counted once. Order the labels
as common, first row only, second row only. This handles empty and identical rows. -/
def encodeRows {V : Type} [DecidableEq V] (left right : List V) (e₁ e₂ : Fin 8)
    (dl : left.Nodup) (dr : right.Nodup)
    (bound : left.length + (right.filter (fun x => decide (x ∉ left))).length ≤ 4) :
    Encoding left right e₁ e₂ := by
  let common := left.filter (fun x => decide (x ∈ right))
  let a := left.filter (fun x => decide (x ∉ right))
  let b := right.filter (fun x => decide (x ∉ left))
  let labels := (common ++ a) ++ b
  have hc (x : V) : x ∈ common ↔ x ∈ left ∧ x ∈ right := by simp [common]
  have ha (x : V) : x ∈ a ↔ x ∈ left ∧ x ∉ right := by simp [a]
  have hb (x : V) : x ∈ b ↔ x ∈ right ∧ x ∉ left := by simp [b]
  have hl (x : V) : x ∈ common ++ a ↔ x ∈ left := by
    rw [List.mem_append, hc, ha]; by_cases h : x ∈ right <;> simp [h]
  have hu (x : V) : x ∈ labels ↔ x ∈ left ∨ x ∈ right := by
    change x ∈ (common ++ a) ++ b ↔ _
    rw [List.mem_append, hl, hb]; by_cases h : x ∈ left <;> simp [h]
  have dc : common.Nodup := dl.sublist List.filter_sublist
  have da : a.Nodup := dl.sublist List.filter_sublist
  have db : b.Nodup := dr.sublist List.filter_sublist
  have dca : (common ++ a).Nodup := List.nodup_append.mpr ⟨dc,da,by
    intro x hx y hy eq; subst y; exact ((ha x).mp hy).2 ((hc x).mp hx).2⟩
  have du : labels.Nodup := List.nodup_append.mpr ⟨dca,db,by
    intro x hx y hy eq; subst y; exact ((hb x).mp hy).2 ((hl x).mp hx)⟩
  have lenL : common.length + a.length = left.length := by
    simpa [common,a] using splitSize (fun x => decide (x ∈ right)) left
  let commonR := right.filter (fun x => decide (x ∈ left))
  have other (x : V) : x ∈ commonR ↔ x ∈ right ∧ x ∈ left := by simp [commonR]
  have dcr : commonR.Nodup := dr.sublist List.filter_sublist
  have same : common.length = commonR.length := Nat.le_antisymm
    (dc.length_le_of_subset (fun x hx => (other x).mpr ((hc x).mp hx).symm))
    (dcr.length_le_of_subset (fun x hx => (hc x).mpr ((other x).mp hx).symm))
  have lenR : common.length + b.length = right.length := by
    rw [same]; simpa [commonR,b] using splitSize (fun x => decide (x ∈ left)) right
  change left.length + b.length ≤ 4 at bound
  have total : common.length + a.length + b.length ≤ 4 := by omega
  have lenU : labels.length = common.length + a.length + b.length := by
    simp only [labels,List.length_append]
  obtain ⟨lim₁,lim₂,sz₁,sz₂,overlap,test⟩ := blockArithmetic
    ⟨common.length,by omega⟩ ⟨a.length,by omega⟩ ⟨b.length,by omega⟩ total
  let lmask := leftBits common.length a.length
  let rmask := rightBits common.length a.length b.length
  let row₁ := e₁.val + 8*lmask
  let row₂ := e₂.val + 8*rmask
  have pack (e : Fin 8) (m : Nat) : cores (e.val+8*m) = m ∧ extras (e.val+8*m) = e.val := by
    simp only [cores,extras]; have := e.isLt; omega
  obtain ⟨cl,el⟩ := pack e₁ lmask
  obtain ⟨cr,er⟩ := pack e₂ rmask
  change cores row₁ = lmask at cl
  change cores row₂ = rmask at cr
  change lmask < 16 at lim₁; change rmask < 16 at lim₂
  change size4 lmask = common.length + a.length at sz₁
  change size4 rmask = common.length + b.length at sz₂
  change size4 (lmask &&& rmask) = common.length at overlap
  refine ⟨labels,du,by omega,hu,row₁,row₂,?_,?_,el,er,cl ▸ sz₁.trans lenL,
    cr ▸ sz₂.trans lenR,?_,?_,?_⟩
  · dsimp only [row₁]; have := e₁.isLt; omega
  · dsimp only [row₂]; have := e₂.isLt; omega
  · intro x
    have indx := List.idxOf_le_length (a := x) (l := labels)
    have ht := test ⟨labels.idxOf x, by omega⟩
    change (lmask.testBit (labels.idxOf x) = true ↔ labels.idxOf x < common.length+a.length) ∧
      (rmask.testBit (labels.idxOf x) = true ↔ labels.idxOf x < common.length ∨
        (common.length+a.length ≤ labels.idxOf x ∧ labels.idxOf x < common.length+a.length+b.length)) at ht
    rw [cl,cr,ht.1,ht.2]
    by_cases lx : x ∈ left <;> by_cases rx : x ∈ right
    · have hcm := (hc x).mpr ⟨lx,rx⟩
      have lt := List.idxOf_lt_length_of_mem hcm
      have loc : labels.idxOf x = common.idxOf x := by
        dsimp only [labels]; rw [List.idxOf_append,if_pos ((hl x).mpr lx),List.idxOf_append,if_pos hcm]
      simp [loc,lx,rx] <;> omega
    · have ham := (ha x).mpr ⟨lx,rx⟩
      have hcm : x ∉ common := fun hx => rx ((hc x).mp hx).2
      have lt := List.idxOf_lt_length_of_mem ham
      have loc : labels.idxOf x = a.idxOf x + common.length := by
        dsimp only [labels]; rw [List.idxOf_append,if_pos ((hl x).mpr lx),List.idxOf_append,if_neg hcm]
      simp [loc,lx,rx] <;> omega
    · have hbm := (hb x).mpr ⟨rx,lx⟩
      have lt := List.idxOf_lt_length_of_mem hbm
      have hca : x ∉ common ++ a := fun h => lx ((hl x).mp h)
      have loc : labels.idxOf x = b.idxOf x + (common.length + a.length) := by
        dsimp only [labels]; rw [List.idxOf_append,if_neg hca,List.length_append]
      simp [loc,lx,rx] <;> omega
    · have miss : x ∉ labels := fun hx => ((hu x).mp hx).elim lx rx
      simp [List.idxOf_eq_length miss,lenU,lx,rx] <;> omega
  · simp only [firstCanonical,cl,sz₁] <;> exact beq_self_eq_true _
  · simp only [secondCanonical,cl,cr,overlap,sz₁,sz₂,Nat.add_sub_cancel_left] <;> exact beq_self_eq_true _

def Bare {V : Type} (E : V → V → Prop) (w x : V) : Prop :=
  E w x ∧ ¬ ∃ z, E w z ∧ E x z

/-- A row with no extra label is ignored by the marker model. For every
other row, read its core labels straight from the ambient graph relation. -/
noncomputable def coreHits {V : Type} (E : V → V → Prop) (w : V) (vertices : List V)
    (e : Fin 8) : List V := by
  classical
  exact if e.val = 0 then [] else vertices.filter (fun x => decide (Bare E w x))

private theorem memHits {V : Type} (E : V → V → Prop) (w x : V) (vertices : List V)
    (e : Fin 8) : x ∈ coreHits E w vertices e ↔ e.val ≠ 0 ∧ x ∈ vertices ∧ Bare E w x := by
  classical
  by_cases h : e.val = 0 <;> simp [coreHits,h]

private theorem threeZero : ∀ i : Fin 8, size3 i.val = 0 ↔ i.val = 0 := by decide +kernel
private theorem fourZero : ∀ i : Fin 16, size4 i.val = 0 → i.val = 0 := by decide +kernel

private theorem admissible (row cost : Nat) (lim : row < 128)
    (weight : 2 * rowSize row ≤ cost) (empty : extras row = 0 → size4 (cores row) = 0) :
    row ∈ allowedRows cost := by
  have guard : (row == 0 || extras row != 0) = true := by
    by_cases h : extras row = 0
    · have bound : cores row < 16 := by unfold cores; omega
      have hc := fourZero ⟨cores row,bound⟩ (empty h)
      change cores row = 0 at hc
      simp only [cores] at hc
      simp only [extras] at h
      have zero : row = 0 := by omega
      simp [zero]
    · simp [h]
  simp [allowedRows,List.mem_range,lim,guard,weight]

/-- Given the bare-edge cost bounds and the extra-label masks, produce
admissible canonical rows for actual graph vertices. For a single heavy
row the second extra mask is empty. Two heavy rows may each cost up to
seven. Loss counts, helper existence and blocking are separate hypotheses
of the upstream order-61 argument. -/
theorem graphRows {V : Type} [DecidableEq V] (E : V → V → Prop) (w₁ w₂ : V)
    (vertices : List V) (distinct : vertices.Nodup) (e₁ e₂ : Fin 8) (c₁ c₂ : Nat)
    (weight₁ : 2 * (size3 e₁.val + (coreHits E w₁ vertices e₁).length) ≤ c₁)
    (weight₂ : 2 * (size3 e₂.val + (coreHits E w₂ vertices e₂).length) ≤ c₂)
    (shape : (c₁ ≤ 9 ∧ e₂.val = 0) ∨ (c₁ ≤ 7 ∧ c₂ ≤ 7)) :
    ∃ data : Encoding (coreHits E w₁ vertices e₁) (coreHits E w₂ vertices e₂) e₁ e₂,
      data.row₁ ∈ allowedRows c₁ ∧ data.row₂ ∈ allowedRows c₂ ∧
      ∀ x, ((cores data.row₁).testBit (data.labels.idxOf x) = true ↔
            e₁.val ≠ 0 ∧ x ∈ vertices ∧ Bare E w₁ x) ∧
           ((cores data.row₂).testBit (data.labels.idxOf x) = true ↔
            e₂.val ≠ 0 ∧ x ∈ vertices ∧ Bare E w₂ x) := by
  let l := coreHits E w₁ vertices e₁
  let r := coreHits E w₂ vertices e₂
  have dup (w : V) (e : Fin 8) : (coreHits E w vertices e).Nodup := by
    classical
    unfold coreHits; split
    · simp
    · exact distinct.sublist List.filter_sublist
  have zeroL (h : e₁.val = 0) : l.length = 0 := by simp [l,coreHits,h]
  have zeroR (h : e₂.val = 0) : r.length = 0 := by simp [r,coreHits,h]
  change 2*(size3 e₁.val+l.length) ≤ c₁ at weight₁
  change 2*(size3 e₂.val+r.length) ≤ c₂ at weight₂
  have bound : l.length + r.length ≤ 4 := by
    rcases shape with ⟨small,zero⟩ | ⟨small₁,small₂⟩
    · have := zeroR zero; omega
    · have part {e : Fin 8} {n c : Nat} (small : c ≤ 7) (weight : 2*(size3 e.val+n) ≤ c)
          (empty : e.val = 0 → n = 0) : n ≤ 2 := by
        by_cases h : size3 e.val = 0
        · have := empty ((threeZero e).mp h); omega
        · omega
      have := part small₁ weight₁ zeroL
      have := part small₂ weight₂ zeroR
      omega
  have sub := List.length_filter_le (fun x => decide (x ∉ l)) r
  let data := encodeRows l r e₁ e₂ (dup _ _) (dup _ _) (by omega)
  refine ⟨data,admissible _ _ data.limit₁ ?_ ?_,admissible _ _ data.limit₂ ?_ ?_,?_⟩
  · simpa only [rowSize,data.extras₁,data.size₁] using weight₁
  · intro h; rw [data.size₁]; exact zeroL (data.extras₁ ▸ h)
  · simpa only [rowSize,data.extras₂,data.size₂] using weight₂
  · intro h; rw [data.size₂]; exact zeroR (data.extras₂ ▸ h)
  · intro x
    exact ⟨(data.bits x).1.trans (memHits E w₁ x vertices e₁),
      (data.bits x).2.trans (memHits E w₂ x vertices e₂)⟩

end Erdos151GraphRows
end

section
/- Pivot exchanges and loss counting in the order-61 three-pure case of
Exten298's argument (upstream PR 20460). All neighborhoods, flags and
weights below are defined from the adjacency relation. We count in half
units so that each weight is a natural number. -/
namespace Erdos151PivotLoss
noncomputable section
open Erdos151Threshold13
open Erdos151GraphRows (Bare)

variable {V : Type} {E : V → V → Prop}

def total (xs : List V) (f : V → Nat) : Nat := (xs.map f).sum

@[simp] theorem total_nil (f : V → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : V) (xs : List V) (f : V → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_le {xs : List V} {f g : V → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem total_add (xs : List V) (f g : V → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih]; omega

theorem total_const (xs : List V) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem total_swap {W : Type} (xs : List V) (ys : List W) (f : V → W → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons,ih,total_add]

noncomputable def select (xs : List V) (p : V → Prop) : List V := by
  classical exact xs.filter (fun x => decide (p x))

@[simp] theorem mem_select {xs : List V} {p : V → Prop} {x : V} :
    x ∈ select xs p ↔ x ∈ xs ∧ p x := by classical simp [select]

theorem total_select (xs : List V) (p : V → Prop) (f : V → Nat)
    (zero : ∀ x ∈ xs, ¬ p x → f x = 0) : total xs f = total (select xs p) f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have ht := ih (fun a ha => zero a (by simp [ha]))
    by_cases h : p x
    · simpa [select,h] using congrArg (f x + ·) ht
    · simpa [select,h,zero x (by simp) h] using ht

def nbrs (E : V → V → Prop) (S : List V) (x : V) := select S (E x)

def cost (E : V → V → Prop) (S : List V) (x : V) : Nat :=
  let ns := nbrs E S x
  ns.length + (select ns (Bare E x)).length

def Clear (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  (∀ a ∈ ns, a ≠ s → ¬ Bare E x a) ∧
  (∀ a ∈ ns, a ≠ s → ∀ b ∈ ns, b ≠ s → ¬ E a b)

def Exact (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s ∧ ∀ a ∈ ns, a = s

def Strong (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s ∨ ∀ a ∈ ns, a ≠ s → E s a

noncomputable def weight (E : V → V → Prop) (ns : List V) (x s : V) : Nat := by
  classical
  exact if s ∈ ns ∧ Clear E ns x s then
    if Exact E ns x s then 4 else if Strong E ns x s then 2 else 1 else 0

def charge (E : V → V → Prop) (S : List V) (x s : V) :=
  weight E (nbrs E S x) x s

theorem positive_iff (ns : List V) (x s : V) :
    0 < weight E ns x s ↔ s ∈ ns ∧ Clear E ns x s := by
  classical
  unfold weight
  split <;> rename_i h
  · simp only [h]; split <;> first | decide | split <;> decide
  · simp [h]

theorem eligible_of_clear {S : List V} {x s : V} (cl : Clear E (nbrs E S x) x s) :
    Eligible E (select S (· ≠ s)) x := by
  classical
  constructor
  · intro a ha edge
    obtain ⟨inside,ne⟩ := mem_select.mp ha
    exact Classical.byContradiction (fun no =>
      cl.1 a (mem_select.mpr ⟨inside,edge⟩) ne ⟨edge,no⟩)
  · intro a ha b hb ea eb
    obtain ⟨ma,na⟩ := mem_select.mp ha
    obtain ⟨mb,nb⟩ := mem_select.mp hb
    exact cl.2 a (mem_select.mpr ⟨ma,ea⟩) na b (mem_select.mpr ⟨mb,eb⟩) nb

theorem obstruction_of_ineligible {S : List V} {x : V} (bad : ¬ Eligible E S x) :
    (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b) := by
  classical
  apply Classical.byContradiction
  intro none
  apply bad
  constructor
  · intro a ha edge
    exact Classical.byContradiction (fun no =>
      none (.inl ⟨a, mem_select.mpr ⟨ha,edge⟩, edge,no⟩))
  · intro a ha b hb ea eb ab
    exact none (.inr ⟨a,mem_select.mpr ⟨ha,ea⟩,b,mem_select.mpr ⟨hb,eb⟩,ab⟩)

/-- The safe-set cap forces an actual obstruction in every exterior row. -/
theorem row_obstruction (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x ∉ S)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ S.length) :
    (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b) := by
  apply obstruction_of_ineligible
  intro ok
  have h := cap _ (List.nodup_cons.mpr ⟨out,nd⟩) (freeCons (E := E) symm irr safe ok)
  simp at h

private theorem small_row (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (ns : List V) (x : V) (nd : ns.Nodup)
    (tri : ∀ a ∈ ns, ∀ b ∈ ns, ∀ c ∈ ns, E a b → E a c → ¬ E b c)
    (bad : (∃ a ∈ ns, Bare E x a) ∨ (∃ a ∈ ns, ∃ b ∈ ns, E a b)) :
    2 * (4 - (ns.length + (select ns (Bare E x)).length)) ≤ total ns (weight E ns x) := by
  classical
  by_cases high : 4 ≤ ns.length + (select ns (Bare E x)).length
  · have : 4 - (ns.length + (select ns (Bare E x)).length) = 0 := by omega
    simp [this]
  obtain _ | ⟨a,tail⟩ := ns
  · simp at bad
  obtain _ | ⟨b,tail⟩ := tail
  · have bare : Bare E x a := by simpa [irr] using bad
    simp [select,weight,Clear,Exact,bare]
  obtain _ | ⟨c,tail⟩ := tail
  · have ne : a ≠ b := by simpa using nd
    have rev : E b a ↔ E a b := ⟨symm,symm⟩
    by_cases ba : Bare E x a <;> by_cases bb : Bare E x b <;> by_cases ab : E a b <;>
      simp_all [select,weight,Clear,Exact,Strong,Ne.symm ne]
  obtain _ | ⟨d,tail⟩ := tail
  · have nab : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have nac : a ≠ c := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have nbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [h])
    have rab : E b a ↔ E a b := ⟨symm,symm⟩
    have rac : E c a ↔ E a c := ⟨symm,symm⟩
    have rbc : E c b ↔ E b c := ⟨symm,symm⟩
    have noTri := tri a (by simp) b (by simp) c (by simp)
    have none : ¬ Bare E x a ∧ ¬ Bare E x b ∧ ¬ Bare E x c := by
      by_cases ha : Bare E x a <;> by_cases hb : Bare E x b <;> by_cases hc : Bare E x c <;>
        simp_all [select]
    obtain ⟨ba,bb,bc⟩ := none
    by_cases ab : E a b <;> by_cases ac : E a c <;> by_cases ed : E b c <;>
      simp_all [select,weight,Clear,Strong,Exact,Ne.symm nab,Ne.symm nac,Ne.symm nbc]
  · simp at high <;> omega

/-- Each outsider pays its entire positive deficit from actual possible
one-pivot exchanges. A two- or three-neighbor row is handled explicitly. -/
theorem deficit_of_obstruction (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup)
    (bad : (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b)) :
    2 * (4 - cost E S x) ≤ total S (charge E S x) := by
  classical
  have hn : (nbrs E S x).Nodup := nd.sublist List.filter_sublist
  have ht := small_row (E := E) symm irr (nbrs E S x) x hn
    (fun a ha b hb c hc => safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1)
    bad
  rw [total_select S (E x) _ (by
    intro a _ na
    have : a ∉ nbrs E S x := fun h => na (mem_select.mp h).2
    simp [charge,weight,this])]
  exact ht

theorem row_deficit (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x ∉ S)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ S.length) :
    2 * (4 - cost E S x) ≤ total S (charge E S x) :=
  deficit_of_obstruction (E := E) symm irr safe nd (row_obstruction (E := E) symm irr safe nd out cap)

structure Neighborhood (E : V → V → Prop) (S X : List V) (capacity : Nat := S.length) : Prop where
  symm : ∀ {a b}, E a b → E b a
  irr : ∀ a, ¬ E a a
  four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b
  distinct : S.Nodup
  distinctOutside : X.Nodup
  exterior : ∀ x ∈ X, x ∉ S
  safe : Free E S
  cap : ∀ l, l.Nodup → Free E l → l.length ≤ capacity

theorem free_of_common_center {v : V} {S : List V}
    (symm : ∀ {a b}, E a b → E b a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (spokes : ∀ a ∈ S, E a v) : Free E S := by
  exact ⟨fun a ha b hb _ => ⟨v,spokes a ha,spokes b hb⟩,
    fun a ha b hb c hc => four (symm (spokes a ha)) (symm (spokes b hb)) (symm (spokes c hc))⟩

/-- Every open neighborhood is safe, so its size is bounded by the safe-set cap. -/
theorem Neighborhood.degree_le_cap {S X world : List V} {k : Nat}
    (G : Neighborhood E S X k) (distinct : world.Nodup) (s : V) :
    (nbrs E world s).length ≤ k :=
  G.cap _ (distinct.sublist List.filter_sublist) (free_of_common_center (E := E) G.symm G.four
    (fun _ hx => G.symm (mem_select.mp hx).2))

/-- Any safe list of size at least thirteen supplies its first thirteen
vertices. The neighborhood used as a starting set may be smaller. -/
theorem neighborhood_under_no_thirteen {v : V} {S X : List V}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (world : (v :: (S ++ X)).Nodup) (spokes : ∀ a ∈ S, E a v)
    (no : ¬ ∃ L : List V, L.Nodup ∧ L.length = 13 ∧ Free E L) : Neighborhood E S X 12 := by
  have partition := List.nodup_append.mp (List.nodup_cons.mp world).2
  have safe := free_of_common_center (E := E) symm four spokes
  refine ⟨symm,irr,four,partition.1,partition.2.1,
    fun x hx hs => partition.2.2 x hs x hx rfl,safe,?_⟩
  intro L nd free
  apply Nat.le_of_not_gt; intro large
  let T := L.take 13
  have sub {x : V} (h : x ∈ T) : x ∈ L := List.mem_of_mem_take h
  have len : T.length = 13 := by simp [T,List.length_take,Nat.min_eq_left (show 13 ≤ L.length by omega)]
  exact no ⟨T,nd.sublist (List.take_sublist ..),len,
    fun a ha b hb => free.1 a (sub ha) b (sub hb),
    fun a ha b hb c hc => free.2 a (sub ha) b (sub hb) c (sub hc)⟩

theorem neighborhood_of_no_thirteen {v : V} {S X : List V}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (world : (v :: (S ++ X)).Nodup) (twelve : S.length = 12) (spokes : ∀ a ∈ S, E a v)
    (no : ¬ ∃ L : List V, L.Nodup ∧ L.length = 13 ∧ Free E L) : Neighborhood E S X := by
  change Neighborhood E S X S.length
  rw [twelve]
  exact neighborhood_under_no_thirteen (E := E) symm irr four world spokes no

def Full (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, Exact E (nbrs E S x) x s

def Active (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, 0 < charge E S x s

def Pure (E : V → V → Prop) (s : V) := ∀ x, E x s → Bare E x s

theorem select_omit_length {S : List V} (nd : S.Nodup) {s : V} (hs : s ∈ S) :
    (select S (· ≠ s)).length + 1 = S.length := by
  classical
  have same : select S (· ≠ s) = S.erase s := by
    rw [nd.erase_eq_filter]; unfold select
    apply List.filter_congr; intro x _; by_cases h : x = s <;> simp [h]
  have nonempty := List.length_pos_of_mem hs
  rw [same,List.length_erase_of_mem hs]; omega

/-- Two distinct outsiders that both fit after dropping one pivot must
be adjacent. Neither can have a bare spoke or have all remaining
neighbors adjacent to the pivot. In each such case both would fit. -/
theorem participant_pair {S X : List V} (G : Neighborhood E S X) {s x y : V}
    (hs : s ∈ S) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (px : 0 < charge E S x s) (py : 0 < charge E S y s) :
    E x y ∧ ¬ Strong E (nbrs E S x) x s := by
  classical
  obtain ⟨xs,cx⟩ := (positive_iff (E := E) _ _ _).mp px
  obtain ⟨ys,cy⟩ := (positive_iff (E := E) _ _ _).mp py
  have ex := (mem_select.mp xs).2
  have ey := (mem_select.mp ys).2
  let kept := select S (· ≠ s)
  have has {a : V} (h : a ∈ kept) : a ∈ S ∧ a ≠ s := mem_select.mp h
  have safe : Free E kept := ⟨fun a ha b hb => G.safe.1 a (has ha).1 b (has hb).1,
    fun a ha b hb c hc => G.safe.2 a (has ha).1 b (has hb).1 c (has hc).1⟩
  have nd : kept.Nodup := G.distinct.sublist List.filter_sublist
  have fresh {w : V} (hw : w ∈ X) : w ∉ kept := fun h => G.exterior w hw (has h).1
  have nd2 : (x :: y :: kept).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,fresh hx],List.nodup_cons.mpr ⟨fresh hy,nd⟩⟩
  have impossible (noTri : ∀ a ∈ kept, E x y → E x a → ¬ E y a) : False := by
    have yok := freeCons (E := E) G.symm G.irr safe (eligible_of_clear cy)
    have xok := eligibleCons (E := E) G.symm G.irr (eligible_of_clear cx)
      (fun _ => ⟨s,ex,ey⟩) noTri
    have bound := G.cap _ nd2 (freeCons (E := E) G.symm G.irr yok xok)
    have len := select_omit_length G.distinct hs
    change kept.length + 1 = S.length at len
    simp only [List.length_cons] at bound; omega
  constructor
  · exact Classical.byContradiction (fun no => impossible (fun _ _ e => False.elim (no e)))
  · intro strong
    apply impossible
    intro a ha xy xa ya
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm ey⟩
    · have sa := joined a (mem_select.mpr ⟨(has ha).1,xa⟩) (has ha).2
      exact G.four (G.symm ex) (G.symm ey) sa xy xa ya

theorem weight_le (ns : List V) (x s : V) :
    weight E ns x s ≤ 4 ∧ (¬ Exact E ns x s → weight E ns x s ≤ 2) ∧
    (¬ Strong E ns x s → weight E ns x s ≤ 1) := by
  classical
  have h : Exact E ns x s → Strong E ns x s := fun ex => .inl ex.1
  unfold weight
  split <;> (first | split <;> (first | split | skip) | skip) <;> simp_all

/-- Every pivot has load at most two units. A pivot with no singleton
bare representative loses at least one unit; an inactive pivot loses two. -/
theorem pivot_caps {S X : List V} (G : Neighborhood E S X) {s : V} (hs : s ∈ S) :
    let load := total X (fun x => charge E S x s)
    load ≤ 4 ∧ (¬ Full E S X s → load ≤ 2) ∧ (¬ Active E S X s → load = 0) := by
  classical
  let part := select X (fun x => 0 < charge E S x s)
  have elem {x : V} (h : x ∈ part) : x ∈ X ∧ 0 < charge E S x s := mem_select.mp h
  have distinct : part.Nodup := G.distinctOutside.sublist List.filter_sublist
  have adjacent {x y : V} (hx : x ∈ part) (hy : y ∈ part) (ne : x ≠ y) :=
    participant_pair G hs (elem hx).1 (elem hy).1 ne (elem hx).2 (elem hy).2
  have spoke {x : V} (hx : x ∈ part) : E s x := G.symm
    (mem_select.mp ((positive_iff (E := E) _ _ _).mp (elem hx).2).1).2
  have eq := total_select X (fun x => 0 < charge E S x s) (fun x => charge E S x s)
    (fun _ _ hn => by omega)
  change _ = total part _ at eq
  dsimp only; rw [eq]
  cases h : part with
  | nil => simp
  | cons x tail =>
    have hx : x ∈ part := by simp [h]
    have active : Active E S X s := ⟨x,(elem hx).1,(elem hx).2⟩
    cases ht : tail with
    | nil =>
      have lim := weight_le (E := E) (nbrs E S x) x s
      simpa [active,charge] using And.intro lim.1
        (fun (no : ¬ Full E S X s) => lim.2.1 (fun ex => no ⟨x,(elem hx).1,ex⟩))
    | cons y rest =>
      have hy : y ∈ part := by simp [h,ht]
      have nd : (x :: y :: rest).Nodup := by simpa [h,ht] using distinct
      have xy : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      cases hr : rest with
      | nil =>
        have wx := (weight_le (E := E) (nbrs E S x) x s).2.2 (adjacent hx hy xy).2
        have wy := (weight_le (E := E) (nbrs E S y) y s).2.2 (adjacent hy hx xy.symm).2
        simp [charge,active]; omega
      | cons z more =>
        have hz : z ∈ part := by simp [h,ht,hr]
        have xz : x ≠ z := fun e => (List.nodup_cons.mp nd).1 (by simp [hr,e])
        have yz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [hr,e])
        exact False.elim (G.four (spoke hx) (spoke hy) (spoke hz)
          (adjacent hx hy xy).1 (adjacent hx hz xz).1 (adjacent hy hz yz).1)

/-- An active pure pivot has a unique participant, with a bare spoke and
an eligible exchange. An exact representative has no other anchor neighbor. -/
theorem pure_representative {S X : List V} (G : Neighborhood E S X) {s : V}
    (hs : s ∈ S) (pure : Pure E s) (active : Active E S X s) :
    ∃ x ∈ X, Bare E x s ∧ Eligible E (select S (· ≠ s)) x ∧
      ∀ y ∈ X, 0 < charge E S y s → y = x := by
  classical
  obtain ⟨x,hx,px⟩ := active
  obtain ⟨xs,clear⟩ := (positive_iff (E := E) _ _ _).mp px
  have bare := pure x (mem_select.mp xs).2
  refine ⟨x,hx,bare,eligible_of_clear clear,?_⟩
  intro y hy py
  exact Classical.byContradiction (fun ne =>
    (participant_pair G hs hx hy (Ne.symm ne) px py).2 (.inl bare))

def flag (p : Prop) : Nat := by classical exact if p then 1 else 0

@[simp] theorem total_append (xs ys : List V) (f : V → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total,List.sum_append]

theorem total_scale (xs : List V) (k : Nat) (f : V → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

theorem total_flag (xs : List V) (p : V → Prop) :
    total xs (fun x => flag (p x)) = (select xs p).length := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,flag,h,Nat.add_comm] at ih ⊢ <;> exact ih

theorem select_mono {xs : List V} {p q : V → Prop} (incl : ∀ x, p x → q x) :
    (select xs p).length ≤ (select xs q).length := by
  rw [← total_flag,← total_flag]
  apply total_le
  intro x _; classical
  by_cases h : p x
  · simp [flag,h,incl x h]
  · simp [flag,h]

theorem cost_counts (S : List V) (x : V) :
    cost E S x = total S (fun s => flag (E x s)) + total S (fun s => flag (Bare E x s)) := by
  classical
  rw [total_flag,total_flag]
  change (select S (E x)).length + (select (select S (E x)) (Bare E x)).length =
    (select S (E x)).length + (select S (Bare E x)).length
  apply congrArg ((select S (E x)).length + ·)
  unfold select; rw [List.filter_filter]; apply congrArg List.length; apply List.filter_congr
  intro s _; by_cases h : Bare E x s <;> first | simp [h,h.1] | simp [h]

private theorem transpose_counts {R : V → V → Prop} (symm : ∀ {x y}, R x y → R y x)
    (S X : List V) :
    total X (fun x => total S (fun s => flag (R x s))) =
      total S (fun s => (select X (R s)).length) := by
  rw [total_swap]
  apply Nat.le_antisymm
  all_goals
    apply total_le; intro s _
    rw [← total_flag]
    apply total_le; intro x _
    have h : R x s ↔ R s x := ⟨symm,symm⟩
    rw [h]

theorem total_cost_by_anchor (symm : ∀ {x y}, E x y → E y x) (S X : List V) :
    total X (cost E S) = total S (fun s => (nbrs E X s).length) +
      total S (fun s => (select X (Bare E s)).length) := by
  have per : cost E S = fun x => total S (fun s => flag (E x s)) + total S (fun s => flag (Bare E x s)) :=
    funext (cost_counts S)
  rw [per,total_add,transpose_counts (R := E) symm,
    transpose_counts (R := Bare E) (fun h => ⟨symm h.1, fun ⟨z,ey,ex⟩ => h.2 ⟨z,ex,ey⟩⟩)]
  rfl

theorem exterior_degree {v s : V} (S X : List V) (spoke : E s v)
    (degree : (nbrs E (v :: (S ++ X)) s).length ≤ 12) :
    (nbrs E X s).length + (nbrs E S s).length ≤ 11 := by
  classical
  simp [nbrs,select,spoke] at degree
  dsimp [nbrs,select]; omega

/-- Number of incident edges that belong to at least one triangle. -/
def nonbareDegree (E : V → V → Prop) (world : List V) (s : V) : Nat :=
  (select world (fun y => E s y ∧ ¬ Bare E s y)).length

theorem bare_exterior_add_nonbare {v s : V} (S X : List V) :
    (select X (Bare E s)).length + nonbareDegree E (v :: (S ++ X)) s ≤
      (nbrs E (v :: (S ++ X)) s).length := by
  classical
  let world := v :: (S ++ X)
  have splitEdge : total world (fun y => flag (Bare E s y) + flag (E s y ∧ ¬ Bare E s y)) ≤
      total world (fun y => flag (E s y)) := by
    apply total_le; intro y _
    by_cases b : Bare E s y
    · simp [flag,b,b.1]
    · simp [flag,b]
  rw [total_add,total_flag,total_flag,total_flag] at splitEdge
  have small : (select X (Bare E s)).length ≤ (select world (Bare E s)).length := by
    dsimp [world,select]; by_cases h : Bare E s v <;> simp [h] <;> omega
  change (select X (Bare E s)).length + (select world _).length ≤ (select world (E s)).length
  omega

theorem core_bare {v s : V} (S X : List V)
    (degree : (nbrs E (v :: (S ++ X)) s).length ≤ 12)
    (nonbare : 8 ≤ (select (v :: (S ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length) :
    (select X (Bare E s)).length ≤ 4 := by
  have bound := bare_exterior_add_nonbare (E := E) (v := v) (s := s) S X
  change 8 ≤ nonbareDegree E (v :: (S ++ X)) s at nonbare
  omega

/-- Each unit missing from an extra neighbor's degree lowers both its
ordinary and its bare exterior-incidence allowances. -/
def degreeGap (E : V → V → Prop) (world : List V) (p : V) : Nat :=
  12 - (nbrs E world p).length

/-- At each extra, all but the first nonbare incidence also reduce the
exterior bare-edge allowance. The center spoke can account for the first. -/
theorem total_cost_with_nonbare_degrees_61 {A P X : List V} {v : V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3)
    (spoke : ∀ s ∈ A ++ P, E s v)
    (degree : ∀ s ∈ A ++ P, (nbrs E (v :: ((A ++ P) ++ X)) s).length ≤ 12)
    (coreNonbare : ∀ s ∈ A, 8 ≤
      (select (v :: ((A ++ P) ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length)
    (link : 28 ≤ total (A ++ P) (fun s => (nbrs E (A ++ P) s).length)) :
    let S := A ++ P
    let world := v :: (S ++ X)
    total X (cost E S) + 2 * total P (degreeGap E world) +
      total P (fun p => nonbareDegree E world p - 1) ≤ 173 := by
  classical
  let S := A ++ P
  let gap := degreeGap E (v :: (S ++ X))
  let paid := fun s => nonbareDegree E (v :: (S ++ X)) s - 1
  have ord (s : V) (hs : s ∈ S) :
      (nbrs E X s).length + (nbrs E S s).length + gap s ≤ 11 := by
    have d := degree s hs
    change (nbrs E (v :: (S ++ X)) s).length ≤ 12 at d
    simp [gap,degreeGap,nbrs,select,spoke s hs] at d ⊢
    omega
  have bare4 (s : V) (hs : s ∈ A) : (select X (Bare E s)).length ≤ 4 :=
    core_bare S X (degree s (List.mem_append_left _ hs)) (coreNonbare s hs)
  have bare11 (s : V) (hs : s ∈ P) : (select X (Bare E s)).length + gap s + paid s ≤ 11 := by
    have o := ord s (List.mem_append_right _ hs)
    have b := select_mono (xs := X) (p := Bare E s) (q := E s) (fun _ h => h.1)
    change (select X (Bare E s)).length ≤ (nbrs E X s).length at b
    have d := degree s (List.mem_append_right _ hs)
    change (nbrs E (v :: (S ++ X)) s).length ≤ 12 at d
    have counts := bare_exterior_add_nonbare (E := E) (v := v) (s := s) S X
    dsimp only [paid,gap,degreeGap] at o ⊢
    omega
  have o := total_le (xs := S) (g := fun _ => 11) ord
  rw [total_add,total_add,total_const] at o
  have b₁ := total_le (xs := A) (g := fun _ => 4) bare4
  have b₂ := total_le (xs := P) (g := fun _ => 11) bare11
  rw [total_const,nine] at b₁
  rw [total_add,total_add,total_const,three] at b₂
  have sl : S.length = 12 := by simp [S,nine,three]
  rw [sl] at o
  have splitGap : total S gap = total A gap + total P gap := total_append A P gap
  have calcCost := total_cost_by_anchor (E := E) G.symm S X
  change _ = total S (fun s => (nbrs E X s).length) +
    total (A ++ P) (fun s => (select X (Bare E s)).length) at calcCost
  rw [total_append A P (fun s => (select X (Bare E s)).length)] at calcCost
  change 28 ≤ total S (fun s => (nbrs E S s).length) at link
  change total X (cost E S) + 2 * total P gap + total P paid ≤ 173
  omega

theorem total_cost_with_degree_gaps_61 {A P X : List V} {v : V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3)
    (spoke : ∀ s ∈ A ++ P, E s v)
    (degree : ∀ s ∈ A ++ P, (nbrs E (v :: ((A ++ P) ++ X)) s).length ≤ 12)
    (coreNonbare : ∀ s ∈ A, 8 ≤
      (select (v :: ((A ++ P) ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length)
    (link : 28 ≤ total (A ++ P) (fun s => (nbrs E (A ++ P) s).length)) :
    total X (cost E (A ++ P)) + 2 * total P (degreeGap E (v :: ((A ++ P) ++ X))) ≤ 173 := by
  have bound := total_cost_with_nonbare_degrees_61 G nine three spoke degree coreNonbare link
  dsimp only at bound
  omega

/-- The uniform bound follows by forgetting any missing degrees. -/
theorem total_cost_61 {A P X : List V} {v : V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3)
    (spoke : ∀ s ∈ A ++ P, E s v)
    (degree : ∀ s ∈ A ++ P, (nbrs E (v :: ((A ++ P) ++ X)) s).length ≤ 12)
    (coreNonbare : ∀ s ∈ A, 8 ≤
      (select (v :: ((A ++ P) ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length)
    (link : 28 ≤ total (A ++ P) (fun s => (nbrs E (A ++ P) s).length)) :
    total X (cost E (A ++ P)) ≤ 173 := by
  have bound := total_cost_with_degree_gaps_61 G nine three spoke degree coreNonbare link
  omega

def excess (E : V → V → Prop) (S X : List V) := total X (fun x => cost E S x - 4)
def nonexact (E : V → V → Prop) (S X A : List V) :=
  (select A (fun a => ¬ Full E S X a)).length
def inactive (E : V → V → Prop) (S X P : List V) :=
  (select P (fun p => ¬ Active E S X p)).length

/-- An inactive extra costs two units. An active extra without an exact
representative still costs one, just like a nonexact core. -/
theorem loss_from_total_cost {A P X : List V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3) :
    let S := A ++ P
    4 * X.length + excess E S X + nonexact E S X A + 2 * inactive E S X P +
      (select P (fun p => Active E S X p ∧ ¬ Full E S X p)).length ≤ total X (cost E S) + 24 := by
  classical
  let S := A ++ P
  let load := fun s => total X (fun x => charge E S x s)
  have core (a : V) (ha : a ∈ A) :
      load a + 2 * flag (¬ Full E S X a) ≤ 4 := by
    obtain ⟨small,smaller,_⟩ := pivot_caps G (List.mem_append_left _ ha)
    by_cases h : Full E S X a
    · simpa [flag,h,load,S] using small
    · have t := smaller h; simp [flag,h,load,S] at *; omega
  have extra (p : V) (hp : p ∈ P) :
      load p + 4 * flag (¬ Active E S X p) +
        2 * flag (Active E S X p ∧ ¬ Full E S X p) ≤ 4 := by
    obtain ⟨small,smaller,zero⟩ := pivot_caps G (List.mem_append_right _ hp)
    by_cases h : Active E S X p
    · by_cases f : Full E S X p
      · simpa [flag,h,f,load,S] using small
      · have t : load p ≤ 2 := smaller f
        simp [flag,h,f]; omega
    · have t : load p = 0 := zero h
      simp [flag,h,t]
  have ca := total_le (xs := A) (g := fun _ => 4) core
  have cp := total_le (xs := P) (g := fun _ => 4) extra
  rw [total_add,total_scale,total_flag,total_const,nine] at ca
  rw [total_add,total_add,total_scale,total_scale,total_flag,total_flag,total_const,three] at cp
  have row (x : V) (hx : x ∈ X) :
      8 + 2 * (cost E S x - 4) ≤ 2 * cost E S x + total S (charge E S x) := by
    have h := row_deficit (E := E) G.symm G.irr G.safe G.distinct (G.exterior _ hx) G.cap
    change 2 * (4 - cost E S x) ≤ total S (charge E S x) at h
    omega
  have allRows := total_le (xs := X) row
  rw [total_add,total_add,total_const,total_scale,total_scale,total_swap] at allRows
  change _ ≤ _ + total (A ++ P) load at allRows
  rw [total_append] at allRows
  change 4 * X.length + total X (fun x => cost E S x - 4) + (select A (fun a => ¬ Full E S X a)).length +
    2 * (select P (fun p => ¬ Active E S X p)).length +
    (select P (fun p => Active E S X p ∧ ¬ Full E S X p)).length ≤ total X (cost E S) + 24
  omega

theorem loss_from_total_cost_61 {A P X : List V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3) (outside : X.length = 48) :
    let S := A ++ P
    168 + excess E S X + nonexact E S X A + 2 * inactive E S X P +
      (select P (fun p => Active E S X p ∧ ¬ Full E S X p)).length ≤ total X (cost E S) := by
  have lower := loss_from_total_cost G nine three
  dsimp only at lower ⊢
  rw [outside] at lower
  omega

theorem refined_loss_budget_61 {A P X : List V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3) (outside : X.length = 48)
    (costBound : total X (cost E (A ++ P)) ≤ 173) :
    let S := A ++ P
    excess E S X + nonexact E S X A + 2 * inactive E S X P +
      (select P (fun p => Active E S X p ∧ ¬ Full E S X p)).length ≤ 5 := by
  have lower := loss_from_total_cost_61 G nine three outside
  dsimp only at lower ⊢
  omega

/-- Dropping the charge for active nonexact extras gives the budget
used in the heavy-outsider certificate. -/
theorem loss_budget_61 {A P X : List V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3) (outside : X.length = 48)
    (costBound : total X (cost E (A ++ P)) ≤ 173) :
    let S := A ++ P
    excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 := by
  have h := refined_loss_budget_61 G nine three outside costBound
  dsimp only at h ⊢
  omega

/-- In the presence of a heavy row, the graph-derived budget leaves at
most three failed core pivots and at most one inactive extra. The combined
inequality is the one consumed by the marker certificate. -/
theorem heavy_losses_61 {A P X : List V} {v : V} (G : Neighborhood E (A ++ P) X)
    (nine : A.length = 9) (three : P.length = 3) (outside : X.length = 48)
    (spoke : ∀ s ∈ A ++ P, E s v)
    (degree : ∀ s ∈ A ++ P, (nbrs E (v :: ((A ++ P) ++ X)) s).length ≤ 12)
    (coreNonbare : ∀ s ∈ A, 8 ≤
      (select (v :: ((A ++ P) ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length)
    (link : 28 ≤ total (A ++ P) (fun s => (nbrs E (A ++ P) s).length))
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) :
    let S := A ++ P
    2 ≤ excess E S X ∧ excess E S X ≤ 5 ∧ nonexact E S X A ≤ 3 ∧ inactive E S X P ≤ 1 ∧
      excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 := by
  let S := A ++ P
  have bd := loss_budget_61 G nine three outside (total_cost_61 G nine three spoke degree coreNonbare link)
  change excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 at bd
  obtain ⟨w,hw,hk⟩ := heavy
  have single {xs : List V} (f : V → Nat) (mem : w ∈ xs) : f w ≤ total xs f := by
    induction xs with
    | nil => simp at mem
    | cons a xs ih =>
      rcases List.mem_cons.mp mem with rfl | h
      · simp
      · have := ih h; simp only [total_cons]; omega
  have paid := single (fun x => cost E S x - 4) hw
  change _ ≤ excess E S X at paid
  change 6 ≤ cost E S w at hk
  change 2 ≤ excess E S X ∧ excess E S X ≤ 5 ∧ nonexact E S X A ≤ 3 ∧ inactive E S X P ≤ 1 ∧ _
  exact ⟨by omega,by omega,by omega,by omega,bd⟩

end
end Erdos151PivotLoss
end

section
/- Simultaneous changes of exact pivots in Exten298's order-61 case.
All reach and miss sets are computed from the same representatives. -/
namespace Erdos151MarkerExchange
open Erdos151Threshold13
open Erdos151GraphRows (Bare)
open Erdos151PivotLoss
noncomputable section
variable {V : Type} {E : V → V → Prop}

def rep (E : V → V → Prop) (S X : List V) (s : V) : V := by
  classical
  exact if f : Full E S X s then Classical.choose f else
    if a : Active E S X s then Classical.choose a else s

theorem exact_rep {S X : List V} {s : V} (f : Full E S X s) :
    rep E S X s ∈ X ∧ Exact E (nbrs E S (rep E S X s)) (rep E S X s) s := by
  classical
  simpa [rep,f] using Classical.choose_spec f

private theorem exact_clear {S : List V} {s x : V} (hs : s ∈ S)
    (ex : Exact E (nbrs E S x) x s) : 0 < charge E S x s := by
  apply (positive_iff _ _ _).mpr
  exact ⟨mem_select.mpr ⟨hs,ex.1.1⟩, fun a ha ne => False.elim (ne (ex.2 _ ha)),
    fun a ha ne => False.elim (ne (ex.2 _ ha))⟩

theorem full_active {S X : List V} {s : V} (hs : s ∈ S) (full : Full E S X s) :
    Active E S X s := by
  obtain ⟨x,hx,ex⟩ := full
  exact ⟨x,hx,exact_clear hs ex⟩

theorem active_rep {S X : List V} {s : V} (hs : s ∈ S) (a : Active E S X s) :
    rep E S X s ∈ X ∧ 0 < charge E S (rep E S X s) s := by
  classical
  by_cases h : Full E S X s
  · obtain ⟨out,ex⟩ := exact_rep h
    exact ⟨out,exact_clear hs ex⟩
  · simpa [rep,h,a] using Classical.choose_spec a

def Reaches (E : V → V → Prop) (S X : List V) (marker s : V) : Prop :=
  Full E S X s ∧ Bare E marker (rep E S X s)

/-- A common bare marker makes the representatives pairwise nonadjacent.
Their exact spokes supply all the other simultaneous-switch conditions. -/
theorem reached_pairs {S X : List V} (G : Neighborhood E S X) (F : List V) (sub : F ⊆ S)
    {marker : V} (reach : ∀ a ∈ F, Reaches E S X marker a) :
    ExactSwitches E S (· ∈ F) (rep E S X) := by
  let z := rep E S X
  have facts {a : V} (ha : a ∈ F) : z a ∈ X ∧ Exact E (nbrs E S (z a)) (z a) a :=
    exact_rep (reach a ha).1
  refine ⟨fun _ h => G.exterior _ (facts h).1,?_,?_,?_,?_⟩
  · intro a b ha hb eq
    change z a = z b at eq
    have near : E (z a) b := eq ▸ (facts hb).2.1.1
    exact ((facts ha).2.2 b (mem_select.mpr ⟨sub hb,near⟩)).symm
  · exact fun _ h w sw zw => (facts h).2.1.2 ⟨w,zw,sw⟩
  · exact fun _ h b hb ne e => ne ((facts h).2.2 b (mem_select.mpr ⟨hb,e⟩))
  · exact fun a b ha hb e => (reach a ha).2.2 ⟨z b,(reach b hb).2.1,e⟩

theorem total_split (xs : List V) (p : V → Prop) (f : V → Nat) :
    total (select xs p) f + total (select xs (fun x => ¬ p x)) f = total xs f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,h] at * <;> omega

theorem length_split (xs : List V) (p : V → Prop) :
    (select xs p).length + (select xs (fun x => ¬ p x)).length = xs.length := by
  simpa [total_const] using total_split xs p (fun _ => 1)

theorem one_card {xs : List V} (nd : xs.Nodup) (y : V) :
    (select xs (fun x => x = y)).length ≤ 1 := by
  classical
  have same : select xs (fun x => x = y) = xs.filter (· == y) := by
    unfold select; apply List.filter_congr; intro x _; by_cases h : x = y <;> simp [h]
  rw [same,← List.count_eq_length_filter]
  exact (List.nodup_iff_count.mp nd) y

theorem total_mem {xs : List V} {x : V} (mem : x ∈ xs) (f : V → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · simp
    · have := ih h; simp only [total_cons]; omega

private theorem flag_mem {xs : List V} {x : V} {p : V → Prop} (hx : x ∈ xs) (yes : p x) :
    1 ≤ total xs (fun y => flag (p y)) := by
  simpa [flag,yes] using total_mem hx (fun y => flag (p y))

theorem of_short {xs : List V} (len : xs.length ≤ 1) {a b : V} (ha : a ∈ xs) (hb : b ∈ xs) :
    a = b := by
  cases xs with
  | nil => simp at ha
  | cons c tail =>
    cases tail with
    | nil => simp_all
    | cons d more => simp at len <;> omega

theorem bare_symm (symm : ∀ {a b}, E a b → E b a) {a b : V}
    (h : Bare E a b) : Bare E b a := ⟨symm h.1,fun ⟨z,bz,az⟩ => h.2 ⟨z,az,bz⟩⟩

/-- Eight switchable core pairs leave at most one fixed core vertex.
If each extra can block at most eleven outsiders and a fixed core has
at most four exterior bare neighbors, they can cover at most 45 outsiders.
The relation `block` must include bare edges and triangle obstructions
at each extra. -/
theorem at_most_seven_with_large_exterior {A P X : List V} (G : Neighborhood E (A ++ P) X) (marker : V)
    (nine : A.length = 9) (three : P.length = 3) (outside : 46 ≤ X.length)
    (block : V → V → Prop)
    (bareBlock : ∀ p ∈ P, ∀ x ∈ X, Bare E p x → block p x)
    (triangleBlock : ∀ p ∈ P, ∀ b ∈ A ++ P, ∀ x ∈ X, E x p → E p b → block p x)
    (extraBound : ∀ p ∈ P, (select X (block p)).length ≤ 11)
    (coreBare : ∀ a ∈ A, (select X (Bare E a)).length ≤ 4) :
    (select A (Reaches E (A ++ P) X marker)).length ≤ 7 := by
  classical
  let S := A ++ P
  let F := select A (Reaches E S X marker)
  let R := select A (fun s => ¬ Reaches E S X marker s)
  let z := rep E S X
  change F.length ≤ 7
  apply Nat.le_of_not_gt
  intro eight
  have sum := length_split A (Reaches E S X marker)
  change F.length + R.length = A.length at sum
  have rlen : R.length ≤ 1 := by omega
  have member {s : V} (h : s ∈ F) : s ∈ A ∧ Full E S X s ∧ Bare E marker (z s) := mem_select.mp h
  have kept {s : V} (inside : s ∈ S) (off : s ∉ F) : s ∈ P ∨ s ∈ R := by
    rcases List.mem_append.mp inside with a | p
    · exact .inr (mem_select.mpr ⟨a,fun h => off (mem_select.mpr ⟨a,h⟩)⟩)
    · exact .inl p
  have coverage (x : V) (hx : x ∈ X) : (∃ s ∈ F, x = z s) ∨
      (∃ p ∈ P, block p x) ∨ (∃ a ∈ R, Bare E a x) := by
    apply Classical.byContradiction
    intro none
    have fresh : ∀ s, s ∈ F → x ≠ z s := fun s hs eq => none (.inl ⟨s,hs,eq⟩)
    suffices allowed : (∀ a ∈ S, a ∉ F → E x a → ∃ z, E x z ∧ E a z) ∧
        (∀ a ∈ S, a ∉ F → ∀ b ∈ S, b ∉ F → E x a → E x b → ¬ E a b) by
      have pairs := reached_pairs G F (fun _ h => List.mem_append_left _ (member h).1)
        (marker := marker) (fun _ h => (member h).2)
      obtain ⟨nd,len,safe⟩ := pairs.gain G.symm G.irr G.distinct G.safe x (G.exterior x hx) fresh allowed
      have cap := G.cap _ nd safe
      rw [len] at cap; omega
    constructor
    · intro a ha oa xa
      apply Classical.byContradiction
      intro no
      have bare := bare_symm (E := E) G.symm ⟨xa,no⟩
      rcases kept ha oa with p | r
      · exact none (.inr (.inl ⟨a,p,bareBlock a p x hx bare⟩))
      · exact none (.inr (.inr ⟨a,r,bare⟩))
    · intro a ha oa b hb ob xa xb ab
      rcases kept ha oa with pa | ra
      · exact none (.inr (.inl ⟨a,pa,triangleBlock a pa b hb x hx xa ab⟩))
      rcases kept hb ob with pb | rb
      · exact none (.inr (.inl ⟨b,pb,triangleBlock b pb a ha x hx xb (G.symm ab)⟩))
      · exact (show ¬ E a b from of_short rlen ra rb ▸ G.irr a) ab
  have coverCount (x : V) (hx : x ∈ X) : 1 ≤ total F (fun s => flag (x = z s)) +
      total P (fun s => flag (block s x)) + total R (fun s => flag (Bare E s x)) := by
    rcases coverage x hx with ⟨s,hs,eq⟩ | ⟨p,hp,b⟩ | ⟨a,ha,b⟩
    · have := flag_mem (p := fun s => x = z s) hs eq; omega
    · have := flag_mem (p := fun s => block s x) hp b; omega
    · have := flag_mem (p := fun s => Bare E s x) ha b; omega
  have card := total_le (xs := X) coverCount
  rw [total_const,total_add,total_add,total_swap X F,total_swap X P,total_swap X R] at card
  have fcap := total_le (xs := F) (f := fun s => total X (fun x => flag (x = z s)))
    (g := fun _ => 1) (fun s _ => by
    simpa only [total_flag] using one_card G.distinctOutside (z s))
  have pcap := total_le (xs := P) (f := fun s => total X (fun x => flag (block s x)))
    (g := fun _ => 11) (fun s hs => by simpa only [total_flag] using extraBound s hs)
  have rcap := total_le (xs := R) (f := fun s => total X (fun x => flag (Bare E s x)))
    (g := fun _ => 4) (fun s hs => by simpa only [total_flag] using coreBare s (mem_select.mp hs).1)
  rw [total_const] at fcap
  rw [total_const,three] at pcap
  rw [total_const] at rcap
  omega

theorem at_most_seven_of_obstructions {A P X : List V} (G : Neighborhood E (A ++ P) X) (marker : V)
    (nine : A.length = 9) (three : P.length = 3) (outside : X.length = 48)
    (block : V → V → Prop)
    (bareBlock : ∀ p ∈ P, ∀ x ∈ X, Bare E p x → block p x)
    (triangleBlock : ∀ p ∈ P, ∀ b ∈ A ++ P, ∀ x ∈ X, E x p → E p b → block p x)
    (extraBound : ∀ p ∈ P, (select X (block p)).length ≤ 11)
    (coreBare : ∀ a ∈ A, (select X (Bare E a)).length ≤ 4) :
    (select A (Reaches E (A ++ P) X marker)).length ≤ 7 :=
  at_most_seven_with_large_exterior G marker nine three (by omega) block bareBlock triangleBlock
    extraBound coreBare

/-- At isolated extras only bare edges can obstruct the extension. -/
theorem at_most_seven {A P X : List V} (G : Neighborhood E (A ++ P) X) (marker : V)
    (nine : A.length = 9) (three : P.length = 3) (outside : X.length = 48)
    (pureIsolated : ∀ p ∈ P, ∀ b ∈ A ++ P, ¬ E p b)
    (extraBare : ∀ p ∈ P, (select X (Bare E p)).length ≤ 11)
    (coreBare : ∀ a ∈ A, (select X (Bare E a)).length ≤ 4) :
    (select A (Reaches E (A ++ P) X marker)).length ≤ 7 :=
  at_most_seven_of_obstructions G marker nine three outside (Bare E) (fun _ _ _ _ b => b)
    (fun p hp b hb _ _ _ pb => False.elim (pureIsolated p hp b hb pb)) extraBare coreBare

/-- Avoiding every exterior neighbor of an extra also avoids every
triangle through that extra. This version permits nonpure extras. -/
theorem at_most_seven_of_extra_degrees {A P X : List V} (G : Neighborhood E (A ++ P) X) (marker : V)
    (nine : A.length = 9) (three : P.length = 3) (outside : X.length = 48)
    (extraDegree : ∀ p ∈ P, (nbrs E X p).length ≤ 11)
    (coreBare : ∀ a ∈ A, (select X (Bare E a)).length ≤ 4) :
    (select A (Reaches E (A ++ P) X marker)).length ≤ 7 :=
  at_most_seven_of_obstructions G marker nine three outside E (fun _ _ _ _ b => b.1)
    (fun _ _ _ _ _ _ xp _ => G.symm xp) extraDegree coreBare

theorem low_cost_eligible {S : List V} {w : V} (irr : ∀ a, ¬ E a a)
    (low : cost E S w ≤ 1) : Eligible E S w := by
  classical
  let ns := nbrs E S w
  change ns.length + (select ns (Bare E w)).length ≤ 1 at low
  constructor
  · intro a ha wa
    apply Classical.byContradiction
    intro no
    have h₁ : a ∈ ns := mem_select.mpr ⟨ha,wa⟩
    have h₂ : a ∈ select ns (Bare E w) := mem_select.mpr ⟨h₁,wa,no⟩
    have := List.length_pos_of_mem h₁; have := List.length_pos_of_mem h₂; omega
  · intro a ha b hb wa wb
    have eq := of_short (xs := ns) (by omega) (mem_select.mpr ⟨ha,wa⟩) (mem_select.mpr ⟨hb,wb⟩)
    rw [eq]; exact irr b

theorem regular_after_drops {S D : List V} {w : V} (irr : ∀ a, ¬ E a a)
    (dS : S.Nodup) (dD : D.Nodup) (sub : ∀ a ∈ D, a ∈ S) (bare : ∀ a ∈ D, Bare E w a)
    (small : cost E S w ≤ 2 * D.length + 1) :
    let R := select S (fun a => a ∉ D)
    R.length + D.length = S.length ∧ Eligible E R w := by
  classical
  let K := select S (fun a => a ∈ D)
  let R := select S (fun a => a ∉ D)
  have ndK : K.Nodup := dS.sublist List.filter_sublist
  have perm : K.Perm D := (List.perm_ext_iff_of_nodup ndK dD).mpr (fun a => by
    constructor
    · exact fun h => (mem_select.mp h).2
    · exact fun h => mem_select.mpr ⟨sub a h,h⟩)
  have lens := length_split S (fun a => a ∈ D)
  change K.length + R.length = S.length at lens
  have klen := perm.length_eq
  refine ⟨by change R.length + D.length = S.length; omega,low_cost_eligible irr ?_⟩
  let edge := fun a => flag (E w a)
  let heavy := fun a => flag (Bare E w a)
  have same (f : V → Nat) (h : ∀ a ∈ K, 1 ≤ f a) : D.length ≤ total K f := by
    have t := total_le h; simpa [total_const,klen] using t
  have edges := same edge (fun a ha => by simp [edge,flag,(bare a (mem_select.mp ha).2).1])
  have bares := same heavy (fun a ha => by simp [heavy,flag,bare a (mem_select.mp ha).2])
  have e := total_split S (fun a => a ∈ D) edge
  have b := total_split S (fun a => a ∈ D) heavy
  change total K edge + total R edge = total S edge at e
  change total K heavy + total R heavy = total S heavy at b
  rw [cost_counts] at small ⊢
  change total S edge + total S heavy ≤ _ at small
  change total R edge + total R heavy ≤ 1
  omega

private theorem eligible_subset {S R : List V} {x : V} (ok : Eligible E S x)
    (sub : ∀ b ∈ R, b ∈ S) : Eligible E R x :=
  ⟨fun a ha => ok.1 a (sub a ha),fun a ha b hb => ok.2 a (sub a ha) b (sub b hb)⟩

private theorem free_subset {S R : List V} (safe : Free E S) (sub : ∀ b ∈ R, b ∈ S) :
    Free E R := ⟨fun a ha b hb => safe.1 a (sub a ha) b (sub b hb),
      fun a ha b hb c hc => safe.2 a (sub a ha) b (sub b hb) c (sub c hc)⟩

/-- For a missing marker--core edge, *every* exterior vertex bare to
both anchors must be heavy. The predicate uses the actual graph edges. -/
theorem miss_requires_heavy {S X : List V} (G : Neighborhood E S X) {p a w : V}
    (hp : p ∈ S) (ha : a ∈ S) (ne : p ≠ a) (pure : Pure E p)
    (act : Active E S X p) (full : Full E S X a) (hw : w ∈ X)
    (wp : Bare E w p) (wa : Bare E w a)
    (miss : ¬ Reaches E S X (rep E S X p) a) : 6 ≤ cost E S w := by
  classical
  apply Nat.le_of_not_gt
  intro light
  let D := [p,a]
  let R := select S (fun s => s ∉ D)
  let u := rep E S X a
  let t := rep E S X p
  have dD : D.Nodup := by simp [D,ne]
  have sub : ∀ s ∈ D, s ∈ S := by simp [D,hp,ha]
  have bs : ∀ s ∈ D, Bare E w s := by simp [D,wp,wa]
  obtain ⟨len,wOK⟩ := regular_after_drops G.irr G.distinct dD sub bs (by simp [D]; omega)
  change R.length + 2 = S.length at len
  change Eligible E R w at wOK
  have inside {s : V} (h : s ∈ R) : s ∈ S ∧ s ≠ p ∧ s ≠ a := by
    simpa [R,D] using h
  have Rnd : R.Nodup := G.distinct.sublist List.filter_sublist
  obtain ⟨hu,ex⟩ := exact_rep full
  obtain ⟨ht,positive⟩ := active_rep hp act
  obtain ⟨tp,clear⟩ := (positive_iff (E := E) _ _ _).mp positive
  change u ∈ X at hu
  change t ∈ X at ht
  change Clear E (nbrs E S t) t p at clear
  have bt : Bare E t p := pure t (mem_select.mp tp).2
  have uOnly {b : V} (hb : b ∈ S) (ub : E u b) : b = a := ex.2 b (mem_select.mpr ⟨hb,ub⟩)
  have tu : t ≠ u := fun eq => ne (uOnly hp (eq ▸ bt.1))
  have uw : u ≠ w := fun eq => ne (uOnly hp (eq ▸ wp.1))
  have tw : t ≠ w := by
    intro eq
    have ta : E t a := eq ▸ wa.1
    exact clear.1 a (mem_select.mpr ⟨ha,ta⟩) ne.symm (eq ▸ wa)
  have fresh {x : V} (hx : x ∈ X) : x ∉ R := fun h => G.exterior x hx (inside h).1
  have nd : (t :: u :: w :: R).Nodup := by
    simp [Rnd,tu,uw,tw,fresh ht,fresh hu,fresh hw]
  have uIso : ∀ s ∈ R, ¬ E u s := fun s h e => (inside h).2.2 (uOnly (inside h).1 e)
  have uOK : Eligible E R u := ⟨fun s h e => False.elim (uIso s h e),
    fun s h _ _ e => False.elim (uIso s h e)⟩
  have tOK : Eligible E R t := eligible_subset (eligible_of_clear clear)
    (fun s h => mem_select.mpr ⟨(inside h).1,(inside h).2.1⟩)
  have forced := regularForcesBare (E := E) G.symm G.irr R u t w (fun l nd fr => len ▸ G.cap l nd fr)
    nd (free_subset G.safe (fun _ h => (inside h).1)) uOK tOK wOK
    (fun e => wa.2 ⟨u,G.symm e,G.symm ex.1.1⟩)
    (fun e => wp.2 ⟨t,G.symm e,G.symm bt.1⟩) uIso
  exact miss ⟨full,forced⟩

/-- In a pure degree-twelve neighborhood, the independent-set cap supplies
an exterior common bare helper for each nonbare core spoke. -/
theorem pure_core_helper {S X : List V} (G : Neighborhood E S X) {v p s : V}
    (nd : (v :: (S ++ X)).Nodup) (hp : p ∈ S) (hs : s ∈ S)
    (spokes : ∀ a ∈ S, E a v) (pure : Pure E p) (coreSpoke : ¬ Bare E s v)
    (deg : (nbrs E (v :: (S ++ X)) p).length = S.length) :
    ∃ w ∈ X, Bare E w p ∧ Bare E w s := by
  classical
  let N := nbrs E (v :: (S ++ X)) p
  have ndN : N.Nodup := nd.sublist List.filter_sublist
  have noS {a : V} (ha : a ∈ S) : ¬ E p a := fun pa =>
    (pure v (G.symm (spokes p hp))).2 ⟨a,G.symm (spokes a ha),pa⟩
  have notIn : s ∉ N := fun h => noS hs (mem_select.mp h).2
  have ind : ∀ a ∈ N, ∀ b ∈ N, ¬ E a b := fun a ha b hb ab =>
    (pure a (G.symm (mem_select.mp ha).2)).2 ⟨b,ab,(mem_select.mp hb).2⟩
  obtain ⟨w,hw,bare⟩ := independentForcesBare (E := E) G.symm G.irr N s ndN notIn ind
    (fun l ld fr => deg.symm ▸ G.cap l ld fr)
  obtain ⟨mem,pw⟩ := mem_select.mp hw
  have outside : w ∈ X := by
    rcases List.mem_cons.mp mem with rfl | other
    · exact False.elim (coreSpoke bare)
    rcases List.mem_append.mp other with kept | out
    · exact False.elim (noS kept pw)
    · exact out
  exact ⟨w,outside,pure w (G.symm pw),bare_symm (E := E) G.symm bare⟩

/-- Structural data of a twelve-neighbor center. The defaults are the
order-61 case with all three extras certified pure and of degree twelve. -/
structure Center61 (E : V → V → Prop) (v : V) (A P X : List V)
    (degreeTwelve : List V := P) (pureExtras : List V := P) (outsideCount : Nat := 48) : Prop where
  graph : Neighborhood E (A ++ P) X
  world : (v :: ((A ++ P) ++ X)).Nodup
  nine : A.length = 9
  three : P.length = 3
  outside : X.length = outsideCount
  spokes : ∀ a ∈ A ++ P, E a v
  degree : ∀ a ∈ A ++ P, (nbrs E (v :: ((A ++ P) ++ X)) a).length ≤ 12
  coreNonbare : ∀ a ∈ A, 8 ≤
    (select (v :: ((A ++ P) ++ X)) (fun y => E a y ∧ ¬ Bare E a y)).length
  link : 28 ≤ total (A ++ P) (fun a => (nbrs E (A ++ P) a).length)
  pure : ∀ p ∈ pureExtras, Pure E p
  pureDegree : ∀ p ∈ degreeTwelve, (nbrs E (v :: ((A ++ P) ++ X)) p).length = 12
  coreSpoke : ∀ a ∈ A, ¬ Bare E a v

/-- A twelve-neighbor center with any prescribed number of outsiders. -/
abbrev DegreeTwelveCenter (E : V → V → Prop) (v : V) (A P X : List V)
    (outsideCount : Nat) (degreeTwelve pureExtras : List V) :=
  Center61 E v A P X degreeTwelve pureExtras outsideCount

theorem Center61.pure_isolated {v : V} {A P X T : List V} (C : Center61 E v A P X T)
    {p : V} (hp : p ∈ P) {b : V} (hb : b ∈ A ++ P) : ¬ E p b := by
  have edge := C.spokes p (List.mem_append_right _ hp)
  exact fun e => (C.pure p hp v (C.graph.symm edge)).2 ⟨b,C.graph.symm (C.spokes b hb),e⟩

theorem Center61.seven {v : V} {A P X T : List V} (C : Center61 E v A P X T) (marker : V) :
    (select A (Reaches E (A ++ P) X marker)).length ≤ 7 := by
  apply at_most_seven C.graph marker C.nine C.three C.outside (fun _ hp _ hb => C.pure_isolated hp hb)
  · intro p hp
    have hs : p ∈ A ++ P := List.mem_append_right _ hp
    have ord := exterior_degree (A ++ P) X (C.spokes p hs) (C.degree p hs)
    have sub := select_mono (xs := X) (p := Bare E p) (q := E p) (fun _ h => h.1)
    change (select X (Bare E p)).length ≤ (nbrs E X p).length at sub
    omega
  · exact fun a ha => core_bare (A ++ P) X (C.degree a (List.mem_append_left _ ha)) (C.coreNonbare a ha)

theorem Center61.helper {v : V} {A P X : List V} (C : Center61 E v A P X)
    {p a : V} (hp : p ∈ P) (ha : a ∈ A) : ∃ w ∈ X, Bare E w p ∧ Bare E w a := by
  apply pure_core_helper C.graph C.world (List.mem_append_right _ hp) (List.mem_append_left _ ha)
    C.spokes (C.pure p hp) (C.coreSpoke a ha)
  rw [C.pureDegree p hp,List.length_append,C.nine,C.three]

theorem total_eq {xs : List V} {f g : V → Nat} (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_le (fun x hx => Nat.le_of_eq (eq x hx)))
    (total_le (fun x hx => Nat.le_of_eq (eq x hx).symm))

/-- The checker keeps exactly max(0, 2-j) misses per active marker. Here
those misses are selected from real full core vertices. For each one,
there is a heavy common bare helper and every such helper is heavy. -/
theorem Center61.missed_cores {v : V} {A P X : List V} (C : Center61 E v A P X)
    {p : V} (hp : p ∈ P) (active : Active E (A ++ P) X p) :
    let S := A ++ P
    ∃ missed : List V, missed.Nodup ∧ missed.length = 2 - nonexact E S X A ∧
      ∀ a ∈ missed, a ∈ A ∧ Full E S X a ∧ ¬ Reaches E S X (rep E S X p) a ∧
        (∃ w ∈ X, Bare E w p ∧ Bare E w a) ∧
        ∀ w ∈ X, Bare E w p → Bare E w a → 6 ≤ cost E S w := by
  classical
  let S := A ++ P
  let m := rep E S X p
  let miss := fun a => Full E S X a ∧ ¬ Bare E m (rep E S X a)
  let absent := select A miss
  let j := nonexact E S X A
  have few := C.seven m
  change (select A (Reaches E S X m)).length ≤ 7 at few
  have part := total_eq (xs := A) (g := fun _ => 1)
    (f := fun a => flag (¬ Full E S X a) + flag (Reaches E S X m a) + flag (miss a))
    (fun a _ => by by_cases f : Full E S X a <;> by_cases b : Bare E m (rep E S X a) <;>
      simp [flag,miss,Reaches,f,b])
  rw [total_add,total_add,total_flag,total_flag,total_flag,total_const,C.nine] at part
  change j + (select A (Reaches E S X m)).length + absent.length = 9 * 1 at part
  have enough : 2 - j ≤ absent.length := by omega
  let missed := absent.take (2-j)
  have dA := (List.nodup_append.mp C.graph.distinct).1
  have da : absent.Nodup := dA.sublist List.filter_sublist
  refine ⟨missed,da.sublist (List.take_sublist ..),?_,?_⟩
  · change missed.length = 2 - j
    simp [missed,List.length_take,Nat.min_eq_left enough]
  intro a hin
  have hm : a ∈ absent := List.mem_of_mem_take hin
  obtain ⟨ha,full,edge⟩ := (mem_select.mp hm)
  have no : ¬ Reaches E S X m a := fun h => edge h.2
  have ne : p ≠ a := ((List.nodup_append.mp C.graph.distinct).2.2 a ha p hp).symm
  exact ⟨ha,full,no,C.helper hp ha, fun _ hw wp wa =>
    miss_requires_heavy C.graph (List.mem_append_right _ hp) (List.mem_append_left _ ha) ne
      (C.pure _ hp) active full hw wp wa no⟩

end
end Erdos151MarkerExchange
end

section
/- Count missed pure--core pairs in the actual graph. Only heavy outsiders
can witness a miss. With cost at most nine, a row's capacity in pairs is
bounded by twice the integer part of half its excess. -/
namespace Erdos151HeavyIncidences
open Erdos151GraphRows (Bare)
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {E : V → V → Prop}

def hits (E : V → V → Prop) (w : V) (L : List V) :=
  total L (fun a => flag (Bare E w a))

theorem weighted_hits {A P : List V} (w : V) :
    2 * (hits E w A + hits E w P) ≤ cost E (A ++ P) w := by
  classical
  have sub := total_le (xs := A ++ P) (f := fun a => flag (Bare E w a))
    (g := fun a => flag (E w a)) (fun a _ => by
      by_cases b : Bare E w a
      · simp [flag,b,b.1]
      · simp [flag,b])
  rw [cost_counts]
  change 2 * (total A _ + total P _) ≤ _
  rw [← total_append]
  omega

private theorem product_table : ∀ a b k : Fin 10,
    6 ≤ k.val → 2 * (a.val + b.val) ≤ k.val → a.val * b.val ≤ 2 * ((k.val-4)/2) := by
  decide +kernel

def missed (E : V → V → Prop) (S X : List V) (p a : V) :=
  Active E S X p ∧ Full E S X a ∧ ¬ Reaches E S X (rep E S X p) a

def incidence (E : V → V → Prop) (S : List V) (w p a : V) : Nat := by
  classical
  exact if 6 ≤ cost E S w then flag (Bare E w p) * flag (Bare E w a) else 0

theorem bounded_cost {S X : List V} {w : V} (out : w ∈ X) (bound : excess E S X ≤ 5) :
    cost E S w ≤ 9 := by
  have one := total_mem out (fun x => cost E S x - 4)
  change _ ≤ excess E S X at one; omega

theorem row_pairs {S X A P : List V} (split : S = A ++ P) {w : V} (out : w ∈ X)
    (bd : excess E S X ≤ 5) :
    total P (fun p => total A (fun a => incidence E S w p a)) ≤ 2 * ((cost E S w - 4)/2) := by
  classical
  have cap := bounded_cost out bd
  have weight := weighted_hits (E := E) (A := A) (P := P) w
  rw [← split] at weight
  by_cases heavy : 6 ≤ cost E S w
  · have rowsum (p : V) : total A (fun a => incidence E S w p a) =
        hits E w A * flag (Bare E w p) := by
      simp only [incidence,if_pos heavy,total_scale,hits]
      exact Nat.mul_comm _ _
    have eq := total_eq (xs := P) (fun p _ => rowsum p)
    rw [eq,total_scale]
    exact product_table ⟨hits E w A,by omega⟩ ⟨hits E w P,by omega⟩
      ⟨cost E S w,by omega⟩ heavy weight
  · simp [incidence,heavy,total_const]

/-- Every missed pair has an actual heavy witness. Summing over outsiders
counts even repeated witnesses with their true pure--core capacity. -/
theorem incidence_counts {A P X : List V} {v : V} (C : Center61 E v A P X)
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) :
    let S := A ++ P
    let count := total P (fun p => total A (fun a => flag (missed E S X p a)))
    (3 - inactive E S X P) * (2 - nonexact E S X A) ≤ count ∧
      count ≤ 2 * (excess E S X / 2) := by
  classical
  let S := A ++ P
  let j := nonexact E S X A
  let i := inactive E S X P
  let h := excess E S X
  have losses := heavy_losses_61 C.graph C.nine C.three C.outside C.spokes C.degree C.coreNonbare C.link heavy
  have bound : excess E S X ≤ 5 := losses.2.1
  let demands := fun p => total A (fun a => flag (missed E S X p a))
  have need (p : V) (hp : p ∈ P) : (2-j) * flag (Active E S X p) ≤ demands p := by
    by_cases ap : Active E S X p
    · obtain ⟨L,nd,len,spec⟩ := C.missed_cores hp ap
      have sub : L ⊆ select A (missed E S X p) := fun a ha => by
        obtain ⟨aA,full,miss,_⟩ := spec a ha
        exact mem_select.mpr ⟨aA,ap,full,miss⟩
      have size := nd.length_le_of_subset sub
      change L.length = 2-j at len
      change (2-j) * flag (Active E S X p) ≤ total A (fun a => flag (missed E S X p a))
      rw [total_flag]; simpa [flag,ap,len] using size
    · simp [flag,ap]
  have demand := total_le (xs := P) need
  rw [total_scale,total_flag] at demand
  have pl := length_split P (Active E S X)
  change (select P (Active E S X)).length + i = P.length at pl
  have live : (select P (Active E S X)).length = 3-i := by rw [C.three] at pl; omega
  rw [live,Nat.mul_comm] at demand
  have covered (p : V) (hp : p ∈ P) (a : V) (ha : a ∈ A) :
      flag (missed E S X p a) ≤ total X (fun w => incidence E S w p a) := by
    by_cases miss : missed E S X p a
    · obtain ⟨w,hw,wp,wa⟩ := C.helper hp ha
      have ne := ((List.nodup_append.mp C.graph.distinct).2.2 a ha p hp).symm
      have hk : 6 ≤ cost E S w := miss_requires_heavy C.graph (List.mem_append_right _ hp)
        (List.mem_append_left _ ha) ne (C.pure p hp) miss.1 miss.2.1 hw wp wa miss.2.2
      have wit := total_mem hw (fun w => incidence E S w p a)
      have one : incidence E S w p a = 1 := by simp [incidence,hk,flag,wp,wa]
      simpa only [flag,if_pos miss,one] using wit
    · simp [flag,miss]
  have allocated := total_le (xs := P) (fun p hp => total_le (xs := A) (covered p hp))
  have reorder := total_eq (xs := P) (fun p _ =>
    total_swap A X (fun a w => incidence E S w p a))
  rw [reorder,total_swap P X] at allocated
  have capRows := total_le (xs := X) (fun w hw => row_pairs (E := E) (A := A) (P := P)
    (show S = A ++ P from rfl) hw bound)
  rw [total_scale] at capRows
  have half := total_le (xs := X) (f := fun w => 2 * ((cost E S w - 4)/2))
    (g := fun w => cost E S w - 4) (fun _ _ => by omega)
  rw [total_scale] at half
  change _ ≤ h at half
  change total P demands ≤ _ at allocated
  exact ⟨demand,by change total P demands ≤ 2*(h/2); omega⟩

theorem incidence_bound {A P X : List V} {v : V} (C : Center61 E v A P X)
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) :
    let S := A ++ P
    (3 - inactive E S X P) * (2 - nonexact E S X A) ≤ 2 * (excess E S X / 2) := by
  have counts := incidence_counts C heavy
  exact Nat.le_trans counts.1 counts.2

/-- At least six cores are full, while the entire graph supplies at most
four missed pairs. Thus some full core is reached by every active marker. -/
theorem common_reached {A P X : List V} {v : V} (C : Center61 E v A P X)
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) :
    let S := A ++ P
    ∃ a ∈ A, Full E S X a ∧ ∀ p ∈ P, Active E S X p → Reaches E S X (rep E S X p) a := by
  classical
  let S := A ++ P
  have counts := (incidence_counts C heavy).2
  have losses := heavy_losses_61 C.graph C.nine C.three C.outside C.spokes C.degree C.coreNonbare C.link heavy
  have bound : excess E S X ≤ 5 := losses.2.1
  have lost : nonexact E S X A ≤ 3 := losses.2.2.1
  have split := length_split A (Full E S X)
  change (select A (Full E S X)).length + nonexact E S X A = A.length at split
  rw [C.nine] at split
  apply Classical.byContradiction; intro no
  have charge (a : V) (ha : a ∈ A) : flag (Full E S X a) ≤ total P (fun p => flag (missed E S X p a)) := by
    by_cases f : Full E S X a
    · have someMiss : ∃ p ∈ P, Active E S X p ∧ ¬ Reaches E S X (rep E S X p) a := by
        apply Classical.byContradiction; intro none
        exact no ⟨a,ha,f,fun p hp ap => Classical.byContradiction (fun fail => none ⟨p,hp,ap,fail⟩)⟩
      obtain ⟨p,hp,ap,fail⟩ := someMiss
      have yes : missed E S X p a := ⟨ap,f,fail⟩
      simpa only [flag,if_pos f,if_pos yes] using total_mem hp (fun p => flag (missed E S X p a))
    · simp [flag,f]
  have many := total_le (xs := A) charge
  rw [total_flag,total_swap] at many
  change total P (fun p => total A (fun a => flag (missed E S X p a))) ≤ 2*(excess E S X/2) at counts
  omega

theorem pure_reps_independent {A P X : List V} {v : V} (C : Center61 E v A P X)
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) {p q : V}
    (hp : p ∈ P) (hq : q ∈ P) (ap : Active E (A ++ P) X p) (aq : Active E (A ++ P) X q) :
    ¬ E (rep E (A ++ P) X p) (rep E (A ++ P) X q) := by
  obtain ⟨a,_,_,reach⟩ := common_reached C heavy
  have left := (reach p hp ap).2
  have right := (reach q hq aq).2
  exact fun edge => left.2 ⟨_,edge,C.graph.symm right.1⟩

/-- Only five triples (excess, nonexact cores, inactive extras) survive
the graph exchange and incidence counts. In particular every actual
counterexample has a nonexact core, and its excess is at most four. -/
theorem remaining_triples {A P X : List V} {v : V} (C : Center61 E v A P X)
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) :
    let S := A ++ P
    let h := excess E S X
    let j := nonexact E S X A
    let i := inactive E S X P
    (h,j,i) ∈ [(2,1,1),(2,2,0),(2,3,0),(3,2,0),(4,1,0)] := by
  let S := A ++ P
  have loss := heavy_losses_61 C.graph C.nine C.three C.outside C.spokes C.degree C.coreNonbare C.link heavy
  have inc := incidence_bound C heavy
  let h := excess E S X
  let j := nonexact E S X A
  let i := inactive E S X P
  change 2 ≤ h ∧ h ≤ 5 ∧ j ≤ 3 ∧ i ≤ 1 ∧ h + j + 2*i ≤ 5 at loss
  change (3-i)*(2-j) ≤ 2*(h/2) at inc
  have table : ∀ a : Fin 6, ∀ b : Fin 4, ∀ c : Fin 2, 2 ≤ a.val →
      a.val+b.val+2*c.val ≤ 5 → (3-c.val)*(2-b.val) ≤ 2*(a.val/2) →
      (a.val,b.val,c.val) ∈ [(2,1,1),(2,2,0),(2,3,0),(3,2,0),(4,1,0)] := by decide +kernel
  exact table ⟨h,by omega⟩ ⟨j,by omega⟩ ⟨i,by omega⟩ loss.1 loss.2.2.2.2 inc

end
end Erdos151HeavyIncidences
end

section
/- Finish the heavy-outsider branch of Exten298's three-pure argument.
The finite certificate at the end needs only the excess, the number of
nonexact cores, and the number of inactive extras. -/
namespace Erdos151HeavyExclusion
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange Erdos151HeavyIncidences
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P X : List V}


private theorem other_mem {D : List V} (nd : D.Nodup) (large : 2 ≤ D.length) (p : V) :
    ∃ a ∈ D, a ≠ p := by
  classical
  apply Classical.byContradiction; intro none
  have sub : D ⊆ [p] := fun a ha => by
    have : a = p := Classical.byContradiction (fun ne => none ⟨a,ha,ne⟩)
    simp [this]
  have h := nd.length_le_of_subset sub; simp at h; omega

theorem bare_weight {S D : List V} {w : V} (nd : D.Nodup)
    (sub : D ⊆ S) (bs : ∀ a ∈ D, Bare E w a) : 2*D.length ≤ cost E S w := by
  have n : D ⊆ nbrs E S w := fun a ha => mem_select.mpr ⟨sub ha,(bs a ha).1⟩
  have b : D ⊆ select (nbrs E S w) (Bare E w) := fun a ha => mem_select.mpr ⟨n ha,bs a ha⟩
  have h₁ := nd.length_le_of_subset n
  have h₂ := nd.length_le_of_subset b
  change 2 * D.length ≤ (nbrs E S w).length + (select (nbrs E S w) (Bare E w)).length
  omega

private def family (E : V → V → Prop) (S X B : List V) (w : V) :=
  w :: B.map (rep E S X)

/-- Drop D and adjoin the helper and the representatives of the listed
active pure pivots B inside D. This prepares both the pure-only exchange
and the exchange with one additional exact core representative. -/
private theorem prepare {T : List V} (C : Center61 E v A P X T)
    {w : V} (hw : w ∈ X) {B D : List V} (db : B.Nodup) (dd : D.Nodup) (two : 2 ≤ D.length)
    (bs : B ⊆ P) (drop : B ⊆ D) (inside : D ⊆ A ++ P) (act : ∀ p ∈ B, Active E (A ++ P) X p)
    (bare : ∀ s ∈ D, Bare E w s) (low : cost E (A ++ P) w ≤ 2*D.length+1)
    (independent : ∀ p ∈ B, ∀ q ∈ B, ¬ E (rep E (A ++ P) X p) (rep E (A ++ P) X q)) :
    let S := A ++ P
    let R := select S (fun s => s ∉ D)
    let W := family E S X B w
    R.length + D.length = S.length ∧ (W ++ R).Nodup ∧ Free E R ∧
      (∀ x ∈ W, Eligible E R x) ∧ (∀ x ∈ W, ∀ y ∈ W, ¬ E x y) := by
  classical
  let S := A ++ P
  let R := select S (fun s => s ∉ D)
  let z := rep E S X
  let W := w :: B.map z
  obtain ⟨len,wOK⟩ := regular_after_drops C.graph.irr C.graph.distinct dd (fun _ h => inside h) bare low
  change Eligible E R w at wOK
  have info {p : V} (hp : p ∈ B) : z p ∈ X ∧ Bare E (z p) p ∧ Clear E (nbrs E S (z p)) (z p) p := by
    obtain ⟨out,pos⟩ := active_rep (inside (drop hp)) (act p hp)
    obtain ⟨edge,cl⟩ := (positive_iff (E := E) _ _ _).mp pos
    exact ⟨out,C.pure p (bs hp) _ (mem_select.mp edge).2,cl⟩
  have inj {p q : V} (hp : p ∈ B) (hq : q ∈ B) (eq : z p = z q) : p = q := by
    apply Classical.byContradiction; intro ne
    have b : Bare E (z p) q := eq ▸ (info hq).2.1
    exact (info hp).2.2.1 q (mem_select.mpr ⟨inside (drop hq),b.1⟩) (Ne.symm ne) b
  have distinct : (B.map z).Nodup := List.pairwise_map.mpr
    (db.imp_of_mem (fun hp hq ne eq => ne (inj hp hq eq)))
  have wFresh : w ∉ B.map z := by
    intro h; obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    obtain ⟨a,hd,ne⟩ := other_mem dd two p
    have b : Bare E (z p) a := eq ▸ bare a hd
    exact (info hp).2.2.1 a (mem_select.mpr ⟨inside hd,b.1⟩) ne b
  have out {x : V} (h : x ∈ W) : x ∈ X := by
    rcases List.mem_cons.mp h with rfl | h
    · exact hw
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact (info hp).1
  have keep {s : V} (h : s ∈ R) : s ∈ S ∧ s ∉ D := mem_select.mp h
  have rND : R.Nodup := C.graph.distinct.sublist List.filter_sublist
  have nd : (W ++ R).Nodup := List.nodup_append.mpr
    ⟨List.nodup_cons.mpr ⟨wFresh,distinct⟩,rND, fun x hx y hy eq => C.graph.exterior x (out hx) (eq ▸ (keep hy).1)⟩
  have away {p : V} (hp : p ∈ B) : ¬ E w (z p) := fun edge =>
    (bare p (drop hp)).2 ⟨z p,edge,C.graph.symm (info hp).2.1.1⟩
  refine ⟨len,nd,⟨fun _ ha _ hb => C.graph.safe.1 _ (keep ha).1 _ (keep hb).1,
    fun _ ha _ hb _ hc => C.graph.safe.2 _ (keep ha).1 _ (keep hb).1 _ (keep hc).1⟩,?_,?_⟩
  · intro x hx; rcases List.mem_cons.mp hx with rfl | h
    · exact wOK
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      have ok := eligible_of_clear (info hp).2.2
      have sub {a : V} (ha : a ∈ R) : a ∈ select S (· ≠ p) := mem_select.mpr
        ⟨(keep ha).1,fun eq => (keep ha).2 (eq ▸ drop hp)⟩
      exact ⟨fun a ha => ok.1 a (sub ha),fun a ha b hb => ok.2 a (sub ha) b (sub hb)⟩
  · intro x hx y hy
    change x ∈ w :: B.map z at hx
    change y ∈ w :: B.map z at hy
    rcases List.mem_cons.mp hx with ex | mx <;> rcases List.mem_cons.mp hy with ey | my
    · subst x; subst y; exact C.graph.irr _
    · subst x; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp my; exact away hp
    · subst y; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mx; exact fun e => away hp (C.graph.symm e)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mx; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp my
      exact independent p hp q hq

/-- Independent pure representatives and their common helper all fit
after their pivots are removed when the helper costs at most one beyond
the bare spokes it loses. This exchange applies at any outsider cost. -/
theorem pure_gain_of_independent {T : List V} (C : Center61 E v A P X T)
    {w : V} (hw : w ∈ X) {B : List V} (nd : B.Nodup) (two : 2 ≤ B.length) (sub : B ⊆ P)
    (act : ∀ p ∈ B, Active E (A ++ P) X p) (bare : ∀ p ∈ B, Bare E w p)
    (cheap : cost E (A ++ P) w ≤ 2*B.length+1)
    (independent : ∀ p ∈ B, ∀ q ∈ B, ¬ E (rep E (A ++ P) X p) (rep E (A ++ P) X q)) : False := by
  obtain ⟨len,nd',free,ok,ind⟩ := prepare C hw nd nd two sub (fun _ h => h)
    (fun _ h => List.mem_append_right _ (sub h)) act bare cheap independent
  have joined := appendIndependent (E := E) C.graph.symm C.graph.irr _ _ free ok ind
  have lim := C.graph.cap _ nd' joined
  simp only [family,List.length_append,List.length_cons,List.length_map] at lim len
  omega

theorem pure_gain (C : Center61 E v A P X) (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w)
    {w : V} (hw : w ∈ X) {B : List V} (nd : B.Nodup) (two : 2 ≤ B.length) (sub : B ⊆ P)
    (act : ∀ p ∈ B, Active E (A ++ P) X p) (bare : ∀ p ∈ B, Bare E w p)
    (cheap : cost E (A ++ P) w ≤ 2*B.length+1) : False := by
  exact pure_gain_of_independent C hw nd two sub act bare cheap (fun p hp q hq =>
    pure_reps_independent C heavy (sub hp) (sub hq) (act p hp) (act q hq))

theorem core_gain_of_independent {T : List V} (C : Center61 E v A P X T)
    {w a : V} (hw : w ∈ X) (ha : a ∈ A) (full : Full E (A ++ P) X a)
    {B : List V} (nd : B.Nodup) (somePure : 1 ≤ B.length) (sub : B ⊆ P)
    (act : ∀ p ∈ B, Active E (A ++ P) X p) (bare : ∀ s ∈ a :: B, Bare E w s)
    (cheap : cost E (A ++ P) w ≤ 2*(a :: B).length+1)
    (independent : ∀ p ∈ B, ∀ q ∈ B, ¬ E (rep E (A ++ P) X p) (rep E (A ++ P) X q))
    (miss : ∀ p ∈ B, ¬ Reaches E (A ++ P) X (rep E (A ++ P) X p) a) : False := by
  let S := A ++ P
  let z := rep E S X
  let R := select S (fun s => s ∉ a :: B)
  let W := family E S X B w
  have ne {p : V} (hp : p ∈ B) : a ≠ p := (List.nodup_append.mp C.graph.distinct).2.2 a ha p (sub hp)
  have aOut : a ∉ B := fun h => ne h rfl
  have inside : a :: B ⊆ S := by
    intro s hs; rcases List.mem_cons.mp hs with rfl | hb
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (sub hb)
  obtain ⟨len,dist,free,ok,ind⟩ := prepare C hw nd (List.nodup_cons.mpr ⟨aOut,nd⟩)
    (by simp; omega) sub (fun _ h => List.mem_cons_of_mem _ h) inside act bare cheap independent
  change (W ++ R).Nodup at dist
  obtain ⟨za,ex⟩ := exact_rep full
  have only {s : V} (hs : s ∈ S) (e : E (z a) s) : s = a := ex.2 s (mem_select.mpr ⟨hs,e⟩)
  have outW : z a ∉ W := by
    intro h; rcases List.mem_cons.mp h with eq | h
    · obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil (l := B) (by intro e; simp [e] at somePure)
      have edge : E (z a) p := eq ▸ (bare p (List.mem_cons_of_mem _ hp)).1
      exact (ne hp).symm (only (List.mem_append_right _ (sub hp)) edge)
    · obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
      obtain ⟨_,pos⟩ := active_rep (List.mem_append_right _ (sub hp)) (act p hp)
      have ep : E (z p) p := (mem_select.mp ((positive_iff (E := E) _ _ _).mp pos).1).2
      have ea : E (z a) p := (show z p = z a from eq) ▸ ep
      exact (ne hp).symm (only (List.mem_append_right _ (sub hp)) ea)
  have outR : z a ∉ R := fun h => C.graph.exterior _ za (mem_select.mp h).1
  have ndAll := List.nodup_cons.mpr (And.intro (by
    intro h; exact (List.mem_append.mp h).elim outW outR) dist)
  have same : (W ++ R).length = S.length := by
    change R.length + (a :: B).length = S.length at len
    simp only [W,family,List.length_append,List.length_cons,List.length_map]
    simp only [List.length_cons] at len; omega
  obtain ⟨y,hy,edge⟩ := soleCoreBlocks (E := E) C.graph.symm C.graph.irr R W (z a)
    (fun l n f => same.symm ▸ C.graph.cap l n f) ndAll free ok ind (fun s hs e =>
      (mem_select.mp hs).2 (List.mem_cons.mpr (.inl (only (mem_select.mp hs).1 e))))
  rcases List.mem_cons.mp hy with rfl | hy
  · exact (bare _ (List.mem_cons_self ..)).2 ⟨z a,C.graph.symm edge.1,C.graph.symm ex.1.1⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact miss p hp ⟨full,bare_symm (E := E) C.graph.symm edge⟩

theorem core_gain (C : Center61 E v A P X) (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w)
    {w a : V} (hw : w ∈ X) (ha : a ∈ A) (full : Full E (A ++ P) X a)
    {B : List V} (nd : B.Nodup) (somePure : 1 ≤ B.length) (sub : B ⊆ P)
    (act : ∀ p ∈ B, Active E (A ++ P) X p) (bare : ∀ s ∈ a :: B, Bare E w s)
    (cheap : cost E (A ++ P) w ≤ 2*(a :: B).length+1)
    (miss : ∀ p ∈ B, ¬ Reaches E (A ++ P) X (rep E (A ++ P) X p) a) : False :=
  core_gain_of_independent C hw ha full nd somePure sub act bare cheap
    (fun p hp q hq => pure_reps_independent C heavy (sub hp) (sub hq) (act p hp) (act q hq)) miss

def spoils (E : V → V → Prop) (S X A : List V) (w p : V) : Prop :=
  6 ≤ cost E S w ∧ Active E S X p ∧ Bare E w p ∧
    ∃ a ∈ A, Bare E w a ∧ Full E S X a ∧ ¬ Reaches E S X (rep E S X p) a

/-- A row costing six or seven can spoil at most one marker, and a row
costing eight or nine can spoil at most two. With one more marker, its
bare core witnesses must all be the same. Joint exchange then wins. -/
theorem spoiled_markers_per_row (C : Center61 E v A P X)
    (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) {w : V} (hw : w ∈ X) :
    (select P (spoils E (A ++ P) X A w)).length ≤ (cost E (A ++ P) w - 4)/2 := by
  classical
  let S := A ++ P
  let k := cost E S w
  let U := select P (spoils E S X A w)
  change U.length ≤ (k-4)/2
  apply Nat.le_of_not_gt; intro fails
  obtain ⟨p₀,h₀⟩ := List.exists_mem_of_ne_nil (l := U) (by intro e; simp [e] at fails)
  obtain ⟨_,row,_,_,a,ha,wa,full,_⟩ := mem_select.mp h₀
  let n := (k-4)/2+1
  let B := U.take n
  have ndU : U.Nodup := (List.nodup_append.mp C.graph.distinct).2.1.sublist List.filter_sublist
  have nd : B.Nodup := ndU.sublist (List.take_sublist ..)
  have len : B.length = n := by
    have small : n ≤ U.length := by dsimp [n]; omega
    simp [B,List.length_take,Nat.min_eq_left small]
  have info {p : V} (h : p ∈ B) : p ∈ P ∧ spoils E S X A w p := mem_select.mp (List.mem_of_mem_take h)
  have sep {c : V} (hc : c ∈ A) : c ∉ B := fun h =>
    (List.nodup_append.mp C.graph.distinct).2.2 c hc c (info h).1 rfl
  have low : 6 ≤ k := row
  have high : k ≤ 9 := bounded_cost hw
    (heavy_losses_61 C.graph C.nine C.three C.outside C.spokes C.degree C.coreNonbare C.link heavy).2.1
  have one : 1 ≤ B.length := by dsimp [n] at len; omega
  have cheap : k ≤ 2*(a :: B).length+1 := by simp; dsimp [n] at len; omega
  apply core_gain C heavy hw ha full nd one (fun _ h => (info h).1)
    (fun _ h => (info h).2.2.1) (by
      intro s hs; rcases List.mem_cons.mp hs with rfl | h
      · exact wa
      · exact (info h).2.2.2.1) cheap
  intro p hp
  obtain ⟨b,hb,wb,_,miss⟩ := (info hp).2.2.2.2
  have same : b = a := by
    apply Classical.byContradiction; intro ne
    have distinct : (a :: b :: B).Nodup := by simp [nd,sep ha,sep hb,Ne.symm ne]
    have sub : a :: b :: B ⊆ S := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_append_left _ ha
      rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_append_left _ hb
      · exact List.mem_append_right _ (info hs).1
    have allBare : ∀ s ∈ a :: b :: B, Bare E w s := by
      intro s hs; rcases List.mem_cons.mp hs with rfl | hs
      · exact wa
      rcases List.mem_cons.mp hs with rfl | hs
      · exact wb
      · exact (info hs).2.2.2.1
    have t := bare_weight distinct sub allBare
    change 2 * (B.length+1+1) ≤ k at t
    dsimp [n] at len; omega
  exact same ▸ miss

/-- If each active marker needs even one miss, the entire heavy-row
budget cannot supply them all. This strengthens the first incidence
count by counting distinct spoiled markers within each row. -/
theorem two_nonexact (C : Center61 E v A P X) (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) :
    2 ≤ nonexact E (A ++ P) X A := by
  classical
  let S := A ++ P
  let j := nonexact E S X A
  let i := inactive E S X P
  let e := excess E S X
  change 2 ≤ j
  apply Nat.le_of_not_gt; intro small
  have cover (p : V) (hp : p ∈ P) :
      flag (Active E S X p) ≤ total X (fun w => flag (spoils E S X A w p)) := by
    by_cases active : Active E S X p
    · obtain ⟨L,_,len,each⟩ := C.missed_cores hp active
      change L.length = 2-j at len
      obtain ⟨a,h⟩ := List.exists_mem_of_ne_nil (l := L) (by intro eq; simp [eq] at len; omega)
      obtain ⟨ha,full,no,⟨w,hw,wp,wa⟩,every⟩ := each a h
      have sp : spoils E S X A w p := ⟨every w hw wp wa,active,wp,a,ha,wa,full,no⟩
      simpa only [flag,if_pos active,if_pos sp] using total_mem hw (fun w => flag (spoils E S X A w p))
    · simp [flag,active]
  have demand := total_le (xs := P) cover
  rw [total_flag,total_swap] at demand
  have cap := total_le (xs := X) (f := fun w => total P (fun p => flag (spoils E S X A w p)))
    (g := fun w => (cost E S w-4)/2)
    (fun w hw => by rw [total_flag]; exact spoiled_markers_per_row C heavy hw)
  have paid := total_le (xs := X) (f := fun w => 2*((cost E S w-4)/2))
    (g := fun w => cost E S w-4) (fun _ _ => by omega)
  rw [total_scale] at paid
  change _ ≤ e at paid
  have sum := length_split P (Active E S X)
  change (select P (Active E S X)).length + i = P.length at sum
  rw [C.three] at sum
  have bound := (heavy_losses_61 C.graph C.nine C.three C.outside C.spokes C.degree C.coreNonbare C.link heavy).2.2.2.2
  change e+j+2*i ≤ 5 at bound
  omega

def shared (E : V → V → Prop) (X : List V) (p q : V) :=
  ∃ w ∈ X, Bare E w p ∧ Bare E w q

/-- At a pure pivot p, two other pure pivots cannot both lack a common
exterior neighbor with p. Otherwise the two of them replace the center
in the independent twelve-neighborhood of p. -/
theorem shared_pair_of_degree_twelve {T : List V} (C : Center61 E v A P X T) {p q r : V}
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (qr : q ≠ r)
    (degree : (nbrs E (v :: ((A ++ P) ++ X)) p).length = 12) :
    shared E X p q ∨ shared E X p r := by
  classical
  let S := A ++ P
  let N := nbrs E (v :: (S ++ X)) p
  let R := select N (· ≠ v)
  have distinct : N.Nodup := C.world.sublist List.filter_sublist
  have vmem : v ∈ N := mem_select.mpr ⟨List.mem_cons_self ..,C.spokes p (List.mem_append_right _ hp)⟩
  have len := select_omit_length distinct vmem
  change R.length + 1 = N.length at len
  have nlen : N.length = 12 := degree
  have slen : S.length = 12 := by simp [S,C.nine,C.three]
  apply Classical.byContradiction; intro none
  have info {x : V} (hx : x ∈ R) : x ∈ X ∧ Bare E x p := by
    obtain ⟨mn,nv⟩ := mem_select.mp hx
    obtain ⟨univ,px⟩ := mem_select.mp (show x ∈ N from mn)
    have out : x ∈ X := by
      rcases List.mem_cons.mp univ with eq | h
      · exact False.elim (nv eq)
      rcases List.mem_append.mp h with hs | hxo
      · exact False.elim (C.pure_isolated hp hs px)
      · exact hxo
    exact ⟨out,C.pure p hp x (C.graph.symm px)⟩
  have keptPure {s : V} (hs : s ∈ P) : s ∉ R := fun h =>
    C.graph.exterior s (info h).1 (List.mem_append_right _ hs)
  have rND : R.Nodup := distinct.sublist List.filter_sublist
  have nd : (q :: r :: R).Nodup := by simp [qr,keptPure hq,keptPure hr,rND]
  have ind : ∀ a ∈ R, ∀ b ∈ R, ¬ E a b := fun a ha b hb ab =>
    (info ha).2.2 ⟨b,ab,C.graph.symm (info hb).2.1⟩
  have vq := C.pure q hq v (C.graph.symm (C.spokes q (List.mem_append_right _ hq)))
  apply uniqueBareCollision (E := E) C.graph.symm C.graph.irr R v q r nd ind
    (fun x vx qx => vq.2 ⟨x,vx,qx⟩) (C.graph.symm (C.spokes r (List.mem_append_right _ hr)))
  · intro a ha qa
    exact False.elim (none (.inl ⟨a,(info ha).1,(info ha).2,C.pure q hq a (C.graph.symm qa)⟩))
  · intro a ha ra
    exact False.elim (none (.inr ⟨a,(info ha).1,(info ha).2,C.pure r hr a (C.graph.symm ra)⟩))
  · intro l ndl free
    have cap := C.graph.cap l ndl free
    change l.length ≤ S.length at cap; omega

theorem shared_pair (C : Center61 E v A P X) {p q r : V}
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (qr : q ≠ r) :
    shared E X p q ∨ shared E X p r :=
  shared_pair_of_degree_twelve C hp hq hr qr (C.pureDegree p hp)

/-- With all three pure pivots active, total excess at most three would
leave a unique heavy outsider of cost at most seven. It must touch every
pure pivot, so it can join all three representatives after they switch. -/
theorem all_active_excess (C : Center61 E v A P X) (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w)
    (allActive : inactive E (A ++ P) X P = 0) : 4 ≤ excess E (A ++ P) X := by
  classical
  let S := A ++ P
  let e := excess E S X
  change 4 ≤ e
  apply Nat.le_of_not_gt; intro small
  have active {p : V} (hp : p ∈ P) : Active E S X p := by
    apply Classical.byContradiction; intro off
    have h : p ∈ select P (fun p => ¬Active E S X p) := mem_select.mpr ⟨hp,off⟩
    have pos := List.length_pos_of_mem h
    change (select P (fun p => ¬Active E S X p)).length = 0 at allActive; omega
  let H := select X (fun w => 6 ≤ cost E S w)
  have count := total_le (xs := X) (f := fun w => 2*flag (6 ≤ cost E S w))
    (g := fun w => cost E S w-4) (fun w _ => by
      by_cases heavy : 6 ≤ cost E S w <;> simp [flag,heavy] <;> omega)
  rw [total_scale,total_flag] at count
  change 2*H.length ≤ e at count
  have one : H.length ≤ 1 := by omega
  obtain ⟨w,hw,hcost⟩ := heavy
  have wH : w ∈ H := mem_select.mpr ⟨hw,hcost⟩
  have charge := total_mem hw (fun w => cost E S w-4)
  change cost E S w - 4 ≤ e at charge
  have ndP := (List.nodup_append.mp C.graph.distinct).2.1
  have witness_heavy {p q y : V} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
      (hy : y ∈ X) (yp : Bare E y p) (yq : Bare E y q) : y = w := by
    apply of_short one _ wH
    apply mem_select.mpr ∘ And.intro hy
    apply Nat.le_of_not_gt; intro light
    apply pure_gain C ⟨w,hw,hcost⟩ hy (B := [p,q]) (by simp [ne]) (by simp)
      (by intro s hs
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
          rcases hs with rfl | rfl; exact hp; exact hq)
    · intro s hs; simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl | rfl; exact active hp; exact active hq
    · simp [yp,yq]
    · change cost E S y ≤ 5; omega
  have allBare (p : V) (hp : p ∈ P) : Bare E w p := by
    let rest := select P (· ≠ p)
    have rl := select_omit_length ndP hp
    change rest.length + 1 = P.length at rl
    have two : rest.length = 2 := by rw [C.three] at rl; omega
    obtain ⟨q,r,eq⟩ : ∃ q r, rest = [q,r] := ⟨_,_,List.eq_getElem_of_length_eq_two rest two⟩
    have hq : q ∈ rest := by simp [eq]
    have hr : r ∈ rest := by simp [eq]
    obtain ⟨qP,qp⟩ := mem_select.mp hq
    obtain ⟨rP,rp⟩ := mem_select.mp hr
    have drest : rest.Nodup := ndP.sublist List.filter_sublist
    have qr : q ≠ r := by simpa [eq] using drest
    rcases shared_pair C hp qP rP qr with ⟨y,hy,yp,yq⟩ | ⟨y,hy,yp,yr⟩
    · exact (witness_heavy hp qP qp.symm hy yp yq) ▸ yp
    · exact (witness_heavy hp rP rp.symm hy yp yr) ▸ yp
  apply pure_gain C ⟨w,hw,hcost⟩ hw ndP (by rw [C.three]; decide) (fun _ h => h)
    (fun _ h => active h) allBare
  rw [C.three]; change cost E S w ≤ 7; omega

/-- From the graph fields alone a putative counterexample produces a
triple which the certificate rejects. This theorem covers the order-61
three-pure, degree-twelve, positive-core center with a heavy outsider. -/
theorem no_heavy_center61 (C : Center61 E v A P X) (heavy : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w) :
    False := by
  exact Erdos151MarkerCertificate.noSurvivingTriple (remaining_triples C heavy)
    (two_nonexact C heavy) (all_active_excess C heavy)

/-- Positive graph statement on exactly 61 vertices. The partition is
given by its center v, nine core neighbors A, three pure neighbors P and
48 outsiders X. The graph's free-set cap is discharged by contradiction.
For a SimpleGraph the relation parameter is its adjacency relation. -/
theorem free_thirteen_of_heavy_center
    (adj : Fin 61 → Fin 61 → Prop) (symm : ∀ {a b}, adj a b → adj b a)
    (irr : ∀ a, ¬ adj a a)
    (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
    (v : Fin 61) (A P X : List (Fin 61))
    (world : (v :: ((A ++ P) ++ X)).Nodup) (nine : A.length = 9) (three : P.length = 3)
    (outside : X.length = 48) (spokes : ∀ a ∈ A ++ P, adj a v)
    (degree : ∀ a ∈ A ++ P, (nbrs adj (v :: ((A ++ P) ++ X)) a).length ≤ 12)
    (coreNonbare : ∀ a ∈ A, 8 ≤
      (select (v :: ((A ++ P) ++ X)) (fun y => adj a y ∧ ¬ Bare adj a y)).length)
    (link : 28 ≤ total (A ++ P) (fun a => (nbrs adj (A ++ P) a).length))
    (pure : ∀ p ∈ P, Pure adj p)
    (pureDegree : ∀ p ∈ P, (nbrs adj (v :: ((A ++ P) ++ X)) p).length = 12)
    (coreSpoke : ∀ a ∈ A, ¬ Bare adj a v)
    (heavy : ∃ w ∈ X, 6 ≤ cost adj (A ++ P) w) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  apply Classical.byContradiction; intro no
  have G := neighborhood_of_no_thirteen (E := adj) symm irr four world
    (by simp [nine,three]) spokes no
  exact no_heavy_center61 (E := adj) (v := v) (A := A) (P := P) (X := X)
    ⟨G,world,nine,three,outside,spokes,degree,coreNonbare,link,pure,pureDegree,coreSpoke⟩ heavy

/-- First consequence for the companion branch: with every outsider of
cost at most five, an active marker reaches every full core. There is at
least one active marker, and at least two of the nine cores are nonexact. -/
theorem low_cost_start (C : Center61 E v A P X) (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) :
    let S := A ++ P
    (∀ p ∈ P, Active E S X p → ∀ a ∈ A, Full E S X a → Reaches E S X (rep E S X p) a) ∧
      (∃ p ∈ P, Active E S X p) ∧ 2 ≤ nonexact E S X A := by
  classical
  let S := A ++ P
  have reach (p : V) (hp : p ∈ P) (active : Active E S X p) (a : V) (ha : a ∈ A) (full : Full E S X a) :
      Reaches E S X (rep E S X p) a := by
    apply Classical.byContradiction; intro miss
    obtain ⟨w,hw,wp,wa⟩ := C.helper hp ha
    have ne := ((List.nodup_append.mp C.graph.distinct).2.2 a ha p hp).symm
    have high := miss_requires_heavy C.graph (List.mem_append_right _ hp) (List.mem_append_left _ ha)
      ne (C.pure p hp) active full hw wp wa miss
    have := low w hw; omega
  have budget := loss_budget_61 C.graph C.nine C.three C.outside
    (total_cost_61 C.graph C.nine C.three C.spokes C.degree C.coreNonbare C.link)
  have someActive : ∃ p ∈ P, Active E S X p := by
    apply Classical.byContradiction; intro none
    have all : ∀ p ∈ P, ¬ Active E S X p := fun p hp a => none ⟨p,hp,a⟩
    have card := total_eq (xs := P) (g := fun _ => 1) (fun p hp => by
      exact show flag (¬Active E S X p) = 1 by simp [flag,all p hp])
    rw [total_flag,total_const,C.three] at card
    change inactive E S X P = 3*1 at card
    change excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 at budget
    omega
  obtain ⟨p,hp,ap⟩ := someActive
  refine ⟨reach,⟨p,hp,ap⟩,Nat.le_of_not_gt (fun small => ?_)⟩
  obtain ⟨L,_,len,each⟩ := C.missed_cores hp ap
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (l := L) (by intro nil; simp [nil] at len; omega)
  obtain ⟨core,full,miss,_⟩ := each a ha
  exact miss (reach p hp ap a core full)

end
end Erdos151HeavyExclusion
end

section
/- The singleton-replacement step in Exten298's order-61 low-cost
argument. The proof uses the same three-pure center hypotheses as the
heavy branch. It counts the one-unit loss at each active nonexact pure
pivot and rules out three active pure pivots by simultaneous exchange.
See upstream PR 20460, comment 7248593190, Jump61-ThreePure.md. -/
namespace Erdos151LowCostExchange
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange Erdos151HeavyExclusion
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P X : List V}

private theorem center_budget (C : Center61 E v A P X) :
    let S := A ++ P
    excess E S X + nonexact E S X A + 2 * inactive E S X P +
      (select P (fun p => Active E S X p ∧ ¬ Full E S X p)).length ≤ 5 :=
  refined_loss_budget_61 C.graph C.nine C.three C.outside
    (total_cost_61 C.graph C.nine C.three C.spokes C.degree C.coreNonbare C.link)

/-- Two active pure pivots cannot have a common exterior bare helper.
Their representatives both reach a single exact core representative
and hence are nonadjacent. The cost bound lets the helper enter along
with both representatives after dropping the two pivots. -/
theorem active_pair_has_no_helper (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) {p q : V}
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    (ap : Active E (A ++ P) X p) (aq : Active E (A ++ P) X q) :
    ¬ shared E X p q := by
  classical
  let S := A ++ P
  have budget := center_budget C
  change excess E S X + nonexact E S X A + 2 * inactive E S X P + _ ≤ 5 at budget
  have split := length_split A (Full E S X)
  change (select A (Full E S X)).length + nonexact E S X A = A.length at split
  rw [C.nine] at split
  have nonempty : select A (Full E S X) ≠ [] := by intro eq; rw [eq] at split; simp at split; omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (l := select A (Full E S X)) nonempty
  obtain ⟨aCore,full⟩ := mem_select.mp ha
  have reaches := (low_cost_start C low).1
  have sub : [p,q] ⊆ P := by
    intro s hs; simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl; exact hp; exact hq
  have active : ∀ s ∈ [p,q], Active E S X s := by simp [ap,aq,S]
  have spoke {s : V} (hs : s ∈ [p,q]) : Bare E (rep E S X s) (rep E S X a) :=
    (reaches s (sub hs) (active s hs) a aCore full).2
  rintro ⟨w,hw,wp,wq⟩
  exact pure_gain_of_independent C hw (B := [p,q]) (by simp [ne]) (by simp) sub active
    (by simp [wp,wq]) (by simpa using low w hw) (fun _ hs _ ht edge =>
      (spoke hs).2 ⟨_,edge,C.graph.symm (spoke ht).1⟩)

/-- Exactly one of the three pure pivots is inactive. The degree-twelve
pure neighborhoods force a shared helper for at least one pair, and the
loss budget prevents two inactive pivots. -/
theorem exactly_one_inactive (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) :
    inactive E (A ++ P) X P = 1 := by
  classical
  let S := A ++ P
  have budget := center_budget C
  change excess E S X + nonexact E S X A + 2 * inactive E S X P + _ ≤ 5 at budget
  have coreLoss : 2 ≤ nonexact E S X A := (low_cost_start C low).2.2
  change inactive E S X P = 1
  suffices positive : inactive E S X P ≠ 0 by omega
  intro zero
  have active {s : V} (hs : s ∈ P) : Active E S X s := by
    apply Classical.byContradiction; intro off
    have mem : s ∈ select P (fun p => ¬ Active E S X p) := mem_select.mpr ⟨hs,off⟩
    have count := List.length_pos_of_mem mem
    change 0 < inactive E S X P at count; omega
  obtain ⟨p,q,r,labels⟩ : ∃ p q r, P = [p,q,r] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three P C.three⟩
  have hp : p ∈ P := by simp [labels]
  have hq : q ∈ P := by simp [labels]
  have hr : r ∈ P := by simp [labels]
  have distinct := (List.nodup_append.mp C.graph.distinct).2.1
  have pairs : (p ≠ q ∧ p ≠ r) ∧ q ≠ r := by simpa [labels] using distinct
  rcases shared_pair C hp hq hr pairs.2 with sharedQ | sharedR
  · exact active_pair_has_no_helper C low hp hq pairs.1.1 (active hp) (active hq) sharedQ
  · exact active_pair_has_no_helper C low hp hr pairs.1.2 (active hp) (active hr) sharedR

/-- Some pure pivot is full. Otherwise the two active pure pivots each lose
one unit and the inactive pivot loses two. At least two nonexact cores
bring the total to six, exceeding the five available units. -/
theorem exists_full_pure (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) :
    ∃ p ∈ P, Full E (A ++ P) X p := by
  classical
  let S := A ++ P
  apply Classical.byContradiction; intro none
  have noFull (p : V) (hp : p ∈ P) : ¬ Full E S X p := fun f => none ⟨p,hp,f⟩
  have same := total_eq (xs := P) (f := fun p => flag (Active E S X p ∧ ¬ Full E S X p))
    (g := fun p => flag (Active E S X p)) (fun p hp => by simp [noFull p hp])
  rw [total_flag,total_flag] at same
  have split := length_split P (Active E S X)
  change (select P (Active E S X)).length + inactive E S X P = P.length at split
  have off : inactive E S X P = 1 := exactly_one_inactive C low
  rw [C.three,off] at split
  have coreLoss : 2 ≤ nonexact E S X A := (low_cost_start C low).2.2
  have budget := center_budget C
  change excess E S X + nonexact E S X A + 2 * inactive E S X P +
    (select P (fun p => Active E S X p ∧ ¬ Full E S X p)).length ≤ 5 at budget
  rw [same,off] at budget
  omega

/-- In a putative order-61 counterexample with a three-pure center and
every outsider costing at most five, some pure neighbor p has an exterior
replacement w whose entire neighborhood among the twelve is [p]. The
swapped list is a safe set of twelve distinct vertices. -/
theorem exists_pure_singleton_exchange (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) :
    let S := A ++ P
    ∃ p ∈ P, ∃ w ∈ X, Bare E w p ∧ nbrs E S w = [p] ∧
      let T := w :: select S (· ≠ p)
      T.Nodup ∧ T.length = 12 ∧ Free E T := by
  classical
  let S := A ++ P
  obtain ⟨p,hp,w,hw,ex⟩ := exists_full_pure C low
  have hS : p ∈ S := List.mem_append_right _ hp
  have pN : p ∈ nbrs E S w := mem_select.mpr ⟨hS,ex.1.1⟩
  have ndN : (nbrs E S w).Nodup := C.graph.distinct.sublist List.filter_sublist
  have singleton : nbrs E S w = [p] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ndN (by simp)).mpr
    intro s; rw [List.mem_singleton]
    exact ⟨ex.2 s,fun eq => eq ▸ pN⟩
  let R := select S (· ≠ p)
  have keep {a : V} (ha : a ∈ R) : a ∈ S ∧ a ≠ p := mem_select.mp ha
  have ndR : R.Nodup := C.graph.distinct.sublist List.filter_sublist
  have out : w ∉ R := fun h => C.graph.exterior w hw (keep h).1
  have len := select_omit_length C.graph.distinct hS
  have size : S.length = 12 := by simp [S,C.nine,C.three]
  have safe : Free E R := ⟨fun a ha b hb => C.graph.safe.1 a (keep ha).1 b (keep hb).1,
    fun a ha b hb c hc => C.graph.safe.2 a (keep ha).1 b (keep hb).1 c (keep hc).1⟩
  have misses {a : V} (ha : a ∈ R) : ¬ E w a := fun edge =>
    (keep ha).2 (ex.2 a (mem_select.mpr ⟨(keep ha).1,edge⟩))
  have ok : Eligible E R w := ⟨fun _ ha e => False.elim (misses ha e),
    fun _ ha _ _ e => False.elim (misses ha e)⟩
  exact ⟨p,hp,w,hw,ex.1,singleton,List.nodup_cons.mpr ⟨out,ndR⟩,len.trans size,
    freeCons (E := E) C.graph.symm C.graph.irr safe ok⟩

end
end Erdos151LowCostExchange
end

section
/- Simultaneous exchange in Exten298's order-61 three-pure, low-cost
case (upstream PR 20460, comment 7248593190, Jump61-ThreePure.md).
We count among the 48 exterior vertices. At least 17 miss all pure
neighbors. At most 16 of these can be representatives or can be blocked
by the remaining core vertices. -/
namespace Erdos151LowCostSwitch
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151HeavyIncidences Erdos151HeavyExclusion Erdos151LowCostExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P X : List V}

/-- Exterior vertices having no bare edge to a pure neighbor. All edges
at a pure vertex are bare, so they have no ordinary edge to one either. -/
def outsidePure (E : V → V → Prop) (P X : List V) :=
  select X (fun x => ¬ 0 < hits E x P)

private theorem one_hit {w s : V} {L : List V} (mem : s ∈ L) (b : Bare E w s) :
    1 ≤ hits E w L := by
  simpa only [hits,flag,if_pos b] using total_mem mem (fun a => flag (Bare E w a))

private theorem two_hits {w p q : V} {L : List V} (hp : p ∈ L) (hq : q ∈ L)
    (ne : p ≠ q) (bp : Bare E w p) (bq : Bare E w q) : 2 ≤ hits E w L := by
  have nd : [p,q].Nodup := by simp [ne]
  have sub : [p,q] ⊆ select L (Bare E w) := by
    intro s mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact mem_select.mpr ⟨hp,bp⟩
    · exact mem_select.mpr ⟨hq,bq⟩
  simpa [hits,total_flag] using nd.length_le_of_subset sub

private theorem pure_overlap_at (C : Center61 E v A P X) {p : V} (hp : p ∈ P) :
    ∃ w ∈ X, Bare E w p ∧ 2 ≤ hits E w P := by
  let others := select P (· ≠ p)
  have ndP := (List.nodup_append.mp C.graph.distinct).2.1
  have len := select_omit_length ndP hp
  change others.length + 1 = P.length at len
  rw [C.three] at len
  obtain ⟨q,r,eq⟩ : ∃ q r, others = [q,r] :=
    ⟨_,_,List.eq_getElem_of_length_eq_two others (by omega)⟩
  have hq : q ∈ others := by simp [eq]
  have hr : r ∈ others := by simp [eq]
  obtain ⟨qP,qp⟩ := mem_select.mp hq
  obtain ⟨rP,rp⟩ := mem_select.mp hr
  have nd : others.Nodup := ndP.sublist List.filter_sublist
  have qr : q ≠ r := by simpa [eq] using nd
  rcases shared_pair C hp qP rP qr with ⟨w,hw,wp,wq⟩ | ⟨w,hw,wp,wr⟩
  · exact ⟨w,hw,wp,two_hits hp qP qp.symm wp wq⟩
  · exact ⟨w,hw,wp,two_hits hp rP rp.symm wp wr⟩

/-- The three pure neighborhoods have at most 33 exterior incidences.
Each pure pivot occurs in an overlap, and no outsider can meet all three
at cost at most five. At least two incidences are counted twice. -/
theorem seventeen_outside_pure (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) : 17 ≤ (outsidePure E P X).length := by
  classical
  let h := fun w => hits E w P
  let sharedRows := select X (fun w => 2 ≤ h w)
  have each {p : V} (hp : p ∈ P) : ∃ w ∈ sharedRows, Bare E w p := by
    obtain ⟨w,hw,b,many⟩ := pure_overlap_at C hp
    exact ⟨w,mem_select.mpr ⟨hw,many⟩,b⟩
  have overlap : 2 ≤ sharedRows.length := by
    apply Nat.le_of_not_gt; intro short
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil (l := P) (by intro eq; have := C.three; simp [eq] at this)
    obtain ⟨w,hw,_⟩ := each hp
    have all (q : V) (hq : q ∈ P) : Bare E w q := by
      obtain ⟨y,hy,yq⟩ := each hq
      exact of_short (by omega : sharedRows.length ≤ 1) hy hw ▸ yq
    have three := total_eq (xs := P) (f := fun p => flag (Bare E w p)) (g := fun _ => 1)
      (fun q hq => by simp [flag,all q hq])
    rw [total_const,C.three] at three
    change hits E w P = 3*1 at three
    have weight := weighted_hits (E := E) (A := A) (P := P) w
    have cheap := low w (mem_select.mp hw).1
    omega
  have perPure (p : V) (hp : p ∈ P) : total X (fun w => flag (Bare E w p)) ≤ 11 := by
    have ps : p ∈ A ++ P := List.mem_append_right _ hp
    have available := exterior_degree (A ++ P) X (C.spokes p ps) (C.degree p ps)
    have sub := select_mono (xs := X) (p := fun w => Bare E w p) (q := E p)
      (fun _ b => C.graph.symm b.1)
    rw [total_flag]
    change _ ≤ (nbrs E X p).length at sub
    omega
  have cap := total_le (xs := P) perPure
  rw [total_const,C.three,← total_swap X P (fun w p => flag (Bare E w p))] at cap
  change total X h ≤ 3*11 at cap
  have charge (w : V) : flag (0 < h w) + flag (2 ≤ h w) ≤ h w := by
    by_cases any : 0 < h w <;> by_cases two : 2 ≤ h w <;> simp [flag,any,two] <;> omega
  have used := total_le (xs := X) (fun w _ => charge w)
  rw [total_add,total_flag,total_flag] at used
  change (select X (fun w => 0 < h w)).length + sharedRows.length ≤ total X h at used
  have split := length_split X (fun w => 0 < h w)
  change (select X (fun w => 0 < h w)).length + (outsidePure E P X).length = X.length at split
  rw [C.outside] at split
  omega

/-- Each core vertex has three distinct exterior bare neighbors already
in the pure neighborhoods, one witness for each pure pivot. -/
private theorem three_helpers (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) {t : V} (ht : t ∈ A) :
    3 ≤ total (select X (fun w => 0 < hits E w P)) (fun w => flag (Bare E t w)) := by
  classical
  let pick := fun p => if hp : p ∈ P then Classical.choose (C.helper hp ht) else v
  have spec {p : V} (hp : p ∈ P) : pick p ∈ X ∧ Bare E (pick p) p ∧ Bare E (pick p) t := by
    simpa [pick,hp] using Classical.choose_spec (C.helper hp ht)
  have inj {p q : V} (hp : p ∈ P) (hq : q ∈ P) (eq : pick p = pick q) : p = q := by
    apply Classical.byContradiction; intro ne
    have shared : Bare E (pick p) q := eq ▸ (spec hq).2.1
    have pureHits := two_hits hp hq ne (spec hp).2.1 shared
    have coreHit := one_hit ht (spec hp).2.2
    have weight := weighted_hits (E := E) (A := A) (P := P) (pick p)
    have cheap := low _ (spec hp).1
    omega
  have ndP := (List.nodup_append.mp C.graph.distinct).2.1
  have distinct : (P.map pick).Nodup := List.pairwise_map.mpr
    (ndP.imp_of_mem (fun hp hq ne eq => ne (inj hp hq eq)))
  let touched := select X (fun w => 0 < hits E w P)
  have sub : P.map pick ⊆ select touched (Bare E t) := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    obtain ⟨out,bp,bt⟩ := spec hp
    exact mem_select.mpr ⟨mem_select.mpr ⟨out,one_hit hp bp⟩,bare_symm (E := E) C.graph.symm bt⟩
  have count := distinct.length_le_of_subset sub
  rw [List.length_map,C.three] at count
  rw [total_flag]; exact count

/-- Among outsiders missing all three pure vertices, each core has at
most one bare neighbor and at most eight neighbors altogether. -/
theorem core_bounds_away_from_pure (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) {t : V} (ht : t ∈ A) :
    let Z := outsidePure E P X
    total Z (fun w => flag (Bare E t w)) ≤ 1 ∧ total Z (fun w => flag (E t w)) ≤ 8 := by
  classical
  let touched := select X (fun w => 0 < hits E w P)
  let Z := outsidePure E P X
  have helpers : 3 ≤ total touched (fun w => flag (Bare E t w)) := three_helpers C low ht
  have sub := total_le (xs := touched) (f := fun w => flag (Bare E t w)) (g := fun w => flag (E t w))
    (fun w _ => by by_cases b : Bare E t w <;> first | simp [flag,b,b.1] | simp [flag,b])
  have ts : t ∈ A ++ P := List.mem_append_left _ ht
  have bare := core_bare (A ++ P) X (C.degree t ts) (C.coreNonbare t ht)
  have deg := exterior_degree (A ++ P) X (C.spokes t ts) (C.degree t ts)
  have bareSplit := total_split X (fun w => 0 < hits E w P) (fun w => flag (Bare E t w))
  have edgeSplit := total_split X (fun w => 0 < hits E w P) (fun w => flag (E t w))
  change total touched _ + total Z _ = _ at bareSplit edgeSplit
  rw [total_flag X] at bareSplit edgeSplit
  change total touched (fun w => flag (E t w)) + total Z (fun w => flag (E t w)) =
    (nbrs E X t).length at edgeSplit
  change total Z (fun w => flag (Bare E t w)) ≤ 1 ∧ total Z (fun w => flag (E t w)) ≤ 8
  omega

/-- On two or three vertices of a triangle-free graph, some vertex
meets every edge. This includes the edgeless case. -/
private theorem edge_cover {R : List V} (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (safe : Free E R) (lo : 2 ≤ R.length) (hi : R.length ≤ 3) :
    ∃ t ∈ R, ∀ a ∈ R, ∀ b ∈ R, E a b → a = t ∨ b = t := by
  classical
  have cover (t u v : V) (names : ∀ s ∈ R, s = t ∨ s = u ∨ s = v) (gap : ¬ E u v) :
      ∀ a ∈ R, ∀ b ∈ R, E a b → a = t ∨ b = t := by
    intro a ha b hb ab
    by_cases atT : a = t
    · exact .inl atT
    by_cases btT : b = t
    · exact .inr btT
    rcases (names a ha).resolve_left atT with au | av <;>
      rcases (names b hb).resolve_left btT with bu | bv <;> subst a <;> subst b
    · exact False.elim (irr _ ab)
    · exact False.elim (gap ab)
    · exact False.elim (gap (symm ab))
    · exact False.elim (irr _ ab)
  by_cases two : R.length = 2
  · obtain ⟨a,b,eq⟩ : ∃ a b, R = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two R two⟩
    exact ⟨a,by simp [eq],cover a b b (fun s hs => by simpa [eq] using hs) (irr b)⟩
  obtain ⟨a,b,c,eq⟩ : ∃ a b c, R = [a,b,c] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three R (by omega)⟩
  have ha : a ∈ R := by simp [eq]
  have hb : b ∈ R := by simp [eq]
  have hc : c ∈ R := by simp [eq]
  by_cases bc : E b c
  · by_cases ac : E a c
    · exact ⟨c,hc,cover c a b (fun s hs => by simpa [eq,or_assoc,or_left_comm,or_comm] using hs)
        (fun ab => safe.2 a ha b hb c hc ab ac bc)⟩
    · exact ⟨b,hb,cover b a c (fun s hs => by simpa [eq,or_assoc,or_left_comm,or_comm] using hs) ac⟩
  · exact ⟨a,ha,cover a b c (fun s hs => by simpa [eq] using hs) bc⟩

theorem switch_count (C : Center61 E v A P X) (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) :
    let S := A ++ P
    let F := select A (Full E S X)
    let R := select A (fun a => ¬ Full E S X a)
    (F.length = 6 ∨ F.length = 7) ∧ 2 ≤ R.length ∧ R.length ≤ 3 := by
  let S := A ++ P
  let F := select A (Full E S X)
  let R := select A (fun a => ¬ Full E S X a)
  have budget := loss_budget_61 C.graph C.nine C.three C.outside
    (total_cost_61 C.graph C.nine C.three C.spokes C.degree C.coreNonbare C.link)
  change excess E S X + R.length + 2 * inactive E S X P ≤ 5 at budget
  have off : inactive E S X P = 1 := exactly_one_inactive C low
  have lower : 2 ≤ R.length := (low_cost_start C low).2.2
  have split := length_split A (Full E S X)
  change F.length + R.length = A.length at split
  rw [C.nine] at split
  change (F.length = 6 ∨ F.length = 7) ∧ 2 ≤ R.length ∧ R.length ≤ 3
  omega

/-- Among the 17 or more candidates there are at most |F| switched
representatives, eight neighbors of the vertex t, and one further bare
blocker per remaining core other than t. These counts sum to 16. -/
private theorem unblocked_outsider (C : Center61 E v A P X)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) (F R : List V) (totalSize : F.length+R.length = 9)
    (ndR : R.Nodup) (inCore : R ⊆ A) {t : V} (ht : t ∈ R) :
    ∃ x ∈ outsidePure E P X, (∀ a ∈ F, x ≠ rep E (A ++ P) X a) ∧ ¬ E t x ∧
      ∀ a ∈ R, a ≠ t → ¬ Bare E a x := by
  classical
  let Z := outsidePure E P X
  let K := select R (· ≠ t)
  let z := rep E (A ++ P) X
  have candidates : 17 ≤ Z.length := seventeen_outside_pure C low
  have ndZ : Z.Nodup := C.graph.distinctOutside.sublist List.filter_sublist
  have klen := select_omit_length ndR ht
  change K.length + 1 = R.length at klen
  apply Classical.byContradiction; intro none
  have covered (x : V) (hx : x ∈ Z) : 1 ≤
      total F (fun a => flag (x = z a)) + flag (E t x) + total K (fun a => flag (Bare E a x)) := by
    by_cases taken : ∃ a ∈ F, x = z a
    · obtain ⟨a,ha,eq⟩ := taken
      have h := total_mem ha (fun s => flag (x = z s))
      have one : flag (x = z a) = 1 := by simp [flag,eq]
      rw [one] at h; omega
    by_cases edge : E t x
    · simp [flag,edge]; omega
    have occupied : ∃ a ∈ K, Bare E a x := by
      apply Classical.byContradiction; intro noBare
      exact none ⟨x,hx,fun a ha eq => taken ⟨a,ha,eq⟩,edge,
        fun a ha ne b => noBare ⟨a,mem_select.mpr ⟨ha,ne⟩,b⟩⟩
    obtain ⟨a,ha,b⟩ := occupied
    have h := total_mem ha (fun s => flag (Bare E s x))
    have one : flag (Bare E a x) = 1 := by simp [flag,b]
    rw [one] at h; omega
  have number := total_le (xs := Z) covered
  rw [total_const,total_add,total_add,total_swap Z F,total_swap Z K] at number
  have repBound := total_le (xs := F) (f := fun a => total Z (fun x => flag (x = z a)))
    (g := fun _ => 1) (fun a _ => by rw [total_flag]; exact one_card ndZ (z a))
  have bareBound := total_le (xs := K) (f := fun a => total Z (fun x => flag (Bare E a x)))
    (g := fun _ => 1) (fun _ ha => (core_bounds_away_from_pure C low (inCore (mem_select.mp ha).1)).1)
  have tBound : total Z (fun x => flag (E t x)) ≤ 8 := (core_bounds_away_from_pure C low (inCore ht)).2
  rw [total_const] at repBound bareBound
  omega

/-- Under the counterexample assumptions, exhibit the common pure marker,
the six or seven exact core pairs, and the successful set. For the chosen
outsider x we switch exactly the pivots adjacent to x. -/
theorem low_cost_switch (C : Center61 E v A P X) (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) :
    let S := A ++ P
    let F := select A (Full E S X)
    let z := rep E S X
    (F.length = 6 ∨ F.length = 7) ∧
      ∃ p ∈ P, Full E S X p ∧ (∀ a ∈ F, Bare E (z p) (z a)) ∧
        (∀ useRep : V → Prop, (∀ a, useRep a → a ∈ F) →
          let B := replaceAnchors S useRep z
          B.Nodup ∧ B.length = 12 ∧ Free E B) ∧
        ∃ x ∈ outsidePure E P X, (∀ a ∈ F, x ≠ z a) ∧
          let L := x :: switchedAnchors E S (· ∈ F) z x
          L.Nodup ∧ L.length = 13 ∧ Free E L := by
  classical
  let S := A ++ P
  let F := select A (Full E S X)
  let R := select A (fun a => ¬ Full E S X a)
  let z := rep E S X
  have split := length_split A (Full E S X)
  change F.length + R.length = A.length at split
  rw [C.nine] at split
  obtain ⟨number,lower,upper⟩ := switch_count C low
  have ndR : R.Nodup := (List.nodup_append.mp C.graph.distinct).1.sublist List.filter_sublist
  have subR {a : V} (ha : a ∈ R) : a ∈ A := (mem_select.mp ha).1
  have rS {a : V} (ha : a ∈ R) : a ∈ S := List.mem_append_left _ (subR ha)
  have safeR : Free E R := ⟨fun a ha b hb => C.graph.safe.1 a (rS ha) b (rS hb),
    fun a ha b hb c hc => C.graph.safe.2 a (rS ha) b (rS hb) c (rS hc)⟩
  obtain ⟨t,ht,cover⟩ := edge_cover (E := E) C.graph.symm C.graph.irr safeR lower upper
  obtain ⟨x,hx,fresh,avoid,rest⟩ := unblocked_outsider C low F R split ndR (fun _ h => subR h) ht
  obtain ⟨p,hp,full⟩ := exists_full_pure C low
  have active := full_active (List.mem_append_right _ hp) full
  have reach (a : V) (ha : a ∈ F) : Reaches E S X (z p) a :=
    (low_cost_start C low).1 p hp active a (mem_select.mp ha).1 (mem_select.mp ha).2
  have keep {a : V} (ha : a ∈ S) (notF : a ∉ F) : a ∈ P ∨ a ∈ R := by
    rcases List.mem_append.mp ha with core | pure
    · exact .inr (mem_select.mpr ⟨core,fun h => notF (mem_select.mpr ⟨core,h⟩)⟩)
    · exact .inl pure
  have noPure {q : V} (hq : q ∈ P) : ¬ E x q := fun edge =>
    (mem_select.mp hx).2 (one_hit hq (C.pure q hq x edge))
  have fixedCore {a : V} (ha : a ∈ S) (off : a ∉ F) (xa : E x a) : a ∈ R :=
    (keep ha off).resolve_left (fun m => noPure m xa)
  have notHub {a : V} (edge : E x a) : a ≠ t := fun eq => avoid (eq ▸ C.graph.symm edge)
  have allowed : (∀ a ∈ S, a ∉ F → E x a → ∃ w, E x w ∧ E a w) ∧
      (∀ a ∈ S, a ∉ F → ∀ b ∈ S, b ∉ F → E x a → E x b → ¬ E a b) := by
    constructor
    · intro a ha off xa
      apply Classical.byContradiction; intro no
      exact rest a (fixedCore ha off xa) (notHub xa) (bare_symm (E := E) C.graph.symm ⟨xa,no⟩)
    · intro a ha offA b hb offB xa xb ab
      exact (cover a (fixedCore ha offA xa) b (fixedCore hb offB xb) ab).elim (notHub xa) (notHub xb)
  have pairs := reached_pairs C.graph F (fun _ h => List.mem_append_left _ (mem_select.mp h).1) reach
  obtain ⟨distinct,len,safe⟩ := pairs.gain C.graph.symm C.graph.irr C.graph.distinct C.graph.safe
    x (C.graph.exterior x (mem_select.mp hx).1) fresh allowed
  have twelve : S.length = 12 := by simp [S,C.nine,C.three]
  change (x :: switchedAnchors E S (· ∈ F) z x).length = S.length+1 at len
  refine ⟨number,p,hp,full,fun a ha => (reach a ha).2,?_,x,hx,fresh,distinct,by rw [len,twelve],safe⟩
  intro useRep sub
  obtain ⟨nd,size,free⟩ := pairs.switch C.graph.symm C.graph.irr C.graph.distinct C.graph.safe useRep sub
  exact ⟨nd,size.trans twelve,free⟩

theorem no_low_cost_center61 (C : Center61 E v A P X) (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) : False := by
  obtain ⟨_,_,_,_,_,_,x,_,_,nd,len,safe⟩ := low_cost_switch C low
  have cap := C.graph.cap _ nd safe
  rw [len,List.length_append,C.nine,C.three] at cap
  omega

section OnFin61

variable (adj : Fin 61 → Fin 61 → Prop) (symm : ∀ {a b}, adj a b → adj b a)
  (irr : ∀ a, ¬ adj a a)
  (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
  (center : Fin 61) (core purePivots exterior : List (Fin 61))
  (world : (center :: ((core ++ purePivots) ++ exterior)).Nodup)
  (nine : core.length = 9) (three : purePivots.length = 3) (outside : exterior.length = 48)
  (spokes : ∀ a ∈ core ++ purePivots, adj a center)
  (degree : ∀ a ∈ core ++ purePivots,
    (nbrs adj (center :: ((core ++ purePivots) ++ exterior)) a).length ≤ 12)
  (coreNonbare : ∀ a ∈ core, 8 ≤ (select (center :: ((core ++ purePivots) ++ exterior))
    (fun y => adj a y ∧ ¬ Bare adj a y)).length)
  (link : 28 ≤ total (core ++ purePivots) (fun a => (nbrs adj (core ++ purePivots) a).length))
  (pure : ∀ p ∈ purePivots, Pure adj p)
  (pureDegree : ∀ p ∈ purePivots, (nbrs adj (center :: ((core ++ purePivots) ++ exterior)) p).length = 12)
  (coreSpoke : ∀ a ∈ core, ¬ Bare adj a center)
include symm irr four world nine three outside spokes degree coreNonbare link pure pureDegree coreSpoke

/-- Positive conclusion on exactly 61 vertices, from the local center
hypotheses and the cost bound alone. No safe-set cap is assumed. -/
theorem free_thirteen_of_low_cost_center (low : ∀ w ∈ exterior, cost adj (core ++ purePivots) w ≤ 5) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  apply Classical.byContradiction; intro no
  have G := neighborhood_of_no_thirteen (E := adj) symm irr four world (by simp [nine,three]) spokes no
  exact no_low_cost_center61 (v := center) (A := core) (P := purePivots) (X := exterior)
    ⟨G,world,nine,three,outside,spokes,degree,coreNonbare,link,pure,pureDegree,coreSpoke⟩ low

/-- The previously verified heavy branch and the low-cost switch exhaust
the possibilities for the 48 exterior rows of this center. -/
theorem free_thirteen_of_three_pure_center :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  by_cases heavy : ∃ w ∈ exterior, 6 ≤ cost adj (core ++ purePivots) w
  · exact free_thirteen_of_heavy_center adj symm irr four center core purePivots exterior world nine three
      outside spokes degree coreNonbare link pure pureDegree coreSpoke heavy
  · apply free_thirteen_of_low_cost_center adj symm irr four center core purePivots exterior world nine three
      outside spokes degree coreNonbare link pure pureDegree coreSpoke
    intro w hw; apply Nat.le_of_not_gt; intro costly
    exact heavy ⟨w,hw,costly⟩

end OnFin61

end
end Erdos151LowCostSwitch
end

section
/- The remaining order-61 degree profiles when all three extra neighbors
are pure. Based on Exten298's Jump61-12-lowpure.md (PR 20460,
comment 7248593190). Degree shortfalls are charged directly to the
incidence count. The simultaneous switch bound handles the profiles with
two missing degrees without a Ramsey-number calculation. -/
namespace Erdos151PureDegrees
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151HeavyIncidences Erdos151HeavyExclusion
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P X T : List V}

/-- Each missing degree at a pure neighbor consumes two of the five
available units, before any heavy outsider or failed pivot is counted. -/
theorem degree_budget (C : Center61 E v A P X T) :
    let S := A ++ P
    2 * total P (degreeGap E (v :: (S ++ X))) + excess E S X +
      nonexact E S X A + 2 * inactive E S X P ≤ 5 := by
  have upper := total_cost_with_degree_gaps_61 C.graph C.nine C.three C.spokes C.degree C.coreNonbare C.link
  have lower := loss_from_total_cost_61 C.graph C.nine C.three C.outside
  dsimp only at lower ⊢
  omega

theorem exact_count {U : List V} {n : Nat} (C : DegreeTwelveCenter E v A P X n T U) :
    (select A (Full E (A ++ P) X)).length + nonexact E (A ++ P) X A = 9 :=
  (length_split A (Full E (A ++ P) X)).trans C.nine

theorem select_mono_on {l : List V} {p q : V → Prop} (h : ∀ a ∈ l, p a → q a) :
    (select l p).length ≤ (select l q).length := by
  rw [← total_flag,← total_flag]
  apply total_le
  intro a ha
  by_cases yes : p a
  · simp [flag,yes,h a ha yes]
  · simp [flag,yes]

theorem active_of_zero {S : List V} (zero : inactive E S X P = 0) {p : V} (hp : p ∈ P) :
    Active E S X p := by
  apply Classical.byContradiction; intro off
  have pos := List.length_pos_of_mem (mem_select.mpr ⟨hp,off⟩ : p ∈ select P (fun b => ¬ Active E S X b))
  change 0 < inactive E S X P at pos
  omega

private theorem helper_at_twelve {U : List V} {n : Nat} (C : DegreeTwelveCenter E v A P X n T U)
    {p a : V} (hp : p ∈ P) (ha : a ∈ A) (pure : Pure E p)
    (degree : (nbrs E (v :: ((A ++ P) ++ X)) p).length = 12) : shared E X p a := by
  apply pure_core_helper C.graph C.world (List.mem_append_right _ hp) (List.mem_append_left _ ha)
    C.spokes pure (C.coreSpoke a ha)
  simpa only [List.length_append,C.nine,C.three] using degree

private theorem reach_with_helper {U : List V} {n : Nat} (C : DegreeTwelveCenter E v A P X n T U) {p a w : V}
    (hp : p ∈ P) (ha : a ∈ A) (pure : Pure E p) (act : Active E (A ++ P) X p) (full : Full E (A ++ P) X a)
    (hw : w ∈ X) (wp : Bare E w p) (wa : Bare E w a) (cheap : cost E (A ++ P) w ≤ 5) :
    Reaches E (A ++ P) X (rep E (A ++ P) X p) a := by
  apply Classical.byContradiction; intro miss
  have ne := (List.nodup_append.mp C.graph.distinct).2.2 a ha p hp
  have heavy := miss_requires_heavy C.graph (List.mem_append_right _ hp) (List.mem_append_left _ ha)
    ne.symm pure act full hw wp wa miss
  omega

/-- In the low-cost case an active pure degree-twelve vertex reaches
every exact core representative, regardless of the other extras. -/
theorem reach_at_pure_degree_twelve {U : List V} {n : Nat} (C : DegreeTwelveCenter E v A P X n T U)
    {p a : V} (hp : p ∈ P) (ha : a ∈ A) (pure : Pure E p)
    (degree : (nbrs E (v :: ((A ++ P) ++ X)) p).length = 12)
    (act : Active E (A ++ P) X p) (full : Full E (A ++ P) X a)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) :
    Reaches E (A ++ P) X (rep E (A ++ P) X p) a := by
  obtain ⟨w,hw,wp,wa⟩ := helper_at_twelve C hp ha pure degree
  exact reach_with_helper C hp ha pure act full hw wp wa (low w hw)

/-- Eight exact core pivots force every marker to miss at least one of
their representatives. -/
private theorem exists_miss (C : Center61 E v A P X T) (marker : V)
    (many : 8 ≤ (select A (Full E (A ++ P) X)).length) :
    ∃ a ∈ A, Full E (A ++ P) X a ∧ ¬ Reaches E (A ++ P) X marker a := by
  apply Classical.byContradiction; intro none
  have sub := select_mono_on (l := A) (p := Full E (A ++ P) X) (q := Reaches E (A ++ P) X marker)
    (fun a ha full => Classical.byContradiction (fun miss => none ⟨a,ha,full,miss⟩))
  have cap := C.seven marker
  omega

private theorem light_needs_two_nonexact (C : Center61 E v A P X T) {p : V} (hp : p ∈ P)
    (degree : (nbrs E (v :: ((A ++ P) ++ X)) p).length = 12) (act : Active E (A ++ P) X p)
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) : 2 ≤ nonexact E (A ++ P) X A := by
  apply Nat.le_of_not_gt; intro few
  have split := exact_count C
  obtain ⟨a,ha,full,miss⟩ := exists_miss C (rep E (A ++ P) X p) (by omega)
  exact miss (reach_at_pure_degree_twelve C hp ha (C.pure p hp) degree act full low)

/-- Among any three exact core vertices at least one shares a bare
exterior neighbor with a pure vertex of degree at least eleven. Otherwise
two nonadjacent cores join its independent neighborhood. -/
private theorem tagged_exact (C : Center61 E v A P X T) {p : V} (hp : p ∈ P)
    (degree : 11 ≤ (nbrs E (v :: ((A ++ P) ++ X)) p).length)
    (many : 3 ≤ (select A (Full E (A ++ P) X)).length) :
    ∃ a ∈ A, Full E (A ++ P) X a ∧ shared E X p a := by
  classical
  let S := A ++ P
  let N := nbrs E (v :: (S ++ X)) p
  let F := select A (Full E S X)
  have size : (F.take 3).length = 3 := by
    rw [List.length_take,Nat.min_eq_left (show 3 ≤ F.length from many)]
  obtain ⟨a,b,c,labels⟩ : ∃ a b c, F.take 3 = [a,b,c] :=
    ⟨_,_,_,List.eq_getElem_of_length_eq_three _ size⟩
  have nd : (F.take 3).Nodup :=
    ((List.nodup_append.mp C.graph.distinct).1.sublist List.filter_sublist).sublist (List.take_sublist ..)
  have distinct : (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by simpa [labels] using nd
  have info {t : V} (ht : t ∈ [a,b,c]) : t ∈ A ∧ Full E S X t :=
    mem_select.mp (List.mem_of_mem_take (labels ▸ ht : t ∈ F.take 3))
  have as := List.mem_append_left P (info (show a ∈ [a,b,c] by simp)).1
  have bs := List.mem_append_left P (info (show b ∈ [a,b,c] by simp)).1
  have cs := List.mem_append_left P (info (show c ∈ [a,b,c] by simp)).1
  obtain ⟨i,j,hi,hj,ij,apart⟩ : ∃ i j, i ∈ [a,b,c] ∧ j ∈ [a,b,c] ∧ i ≠ j ∧ ¬ E i j := by
    by_cases ab : E a b
    · by_cases ac : E a c
      · exact ⟨b,c,by simp,by simp,distinct.2,C.graph.safe.2 a as b bs c cs ab ac⟩
      · exact ⟨a,c,by simp,by simp,distinct.1.2,ac⟩
    · exact ⟨a,b,by simp,by simp,distinct.1.1,ab⟩
  apply Classical.byContradiction; intro noTag
  have independent (x : V) (hx : x ∈ N) (y : V) (hy : y ∈ N) : ¬ E x y := fun xy =>
    (C.pure p hp x (C.graph.symm (mem_select.mp hx).2)).2 ⟨y,xy,(mem_select.mp hy).2⟩
  have out {t : V} (ht : t ∈ [a,b,c]) : t ∉ N := fun h =>
    C.pure_isolated hp (List.mem_append_left _ (info ht).1) (mem_select.mp h).2
  have ok {t : V} (ht : t ∈ [a,b,c]) : Eligible E N t := by
    refine ⟨?_,fun x hx y hy _ _ => independent x hx y hy⟩
    intro y hy edge
    apply Classical.byContradiction; intro no
    have bare : Bare E t y := ⟨edge,no⟩
    obtain ⟨world,py⟩ := mem_select.mp (show y ∈ N from hy)
    have yX : y ∈ X := by
      rcases List.mem_cons.mp world with rfl | h
      · exact False.elim (C.coreSpoke t (info ht).1 bare)
      exact (List.mem_append.mp h).resolve_left (fun ys => C.pure_isolated hp ys py)
    exact noTag ⟨t,(info ht).1,(info ht).2,y,yX,C.pure p hp y (C.graph.symm py),bare_symm C.graph.symm bare⟩
  have safeN : Free E N := ⟨fun x hx y hy xy => False.elim (independent x hx y hy xy),
    fun x hx y hy _ _ xy => False.elim (independent x hx y hy xy)⟩
  have safeJ := freeCons (E := E) C.graph.symm C.graph.irr safeN (ok hj)
  have safeBoth := freeCons (E := E) C.graph.symm C.graph.irr safeJ (eligibleCons (E := E) C.graph.symm C.graph.irr
    (ok hi) (fun e => False.elim (apart e)) (fun _ _ e => False.elim (apart e)))
  have ndN : N.Nodup := C.world.sublist List.filter_sublist
  have nodup : (i :: j :: N).Nodup := by simp [ij,out hi,out hj,ndN]
  have cap := C.graph.cap _ nodup safeBoth
  change N.length + 1 + 1 ≤ (A ++ P).length at cap
  change 11 ≤ N.length at degree
  rw [List.length_append,C.nine,C.three] at cap
  omega

/-- There are only five units to spend. If all three pure neighbors had
either a missing degree or zero load, they would spend at least six. -/
private theorem active_at_twelve (C : Center61 E v A P X T) :
    ∃ p ∈ P, (nbrs E (v :: ((A ++ P) ++ X)) p).length = 12 ∧ Active E (A ++ P) X p := by
  classical
  let S := A ++ P
  let world := v :: (S ++ X)
  let gap := degreeGap E world
  have budget := degree_budget C
  change 2 * total P gap + excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 at budget
  apply Classical.byContradiction; intro none
  have per (p : V) (hp : p ∈ P) : 1 ≤ gap p + flag (¬ Active E S X p) := by
    by_cases act : Active E S X p
    · have ne : (nbrs E world p).length ≠ 12 := fun eq => none ⟨p,hp,eq,act⟩
      have bound : (nbrs E world p).length ≤ 12 := C.degree p (List.mem_append_right _ hp)
      simp [gap,degreeGap,flag,act]; omega
    · simp [flag,act]
  have covered := total_le (xs := P) per
  rw [total_const,C.three,total_add,total_flag] at covered
  change 3 * 1 ≤ total P gap + inactive E S X P at covered
  omega

private theorem positive_gap {world : List V} {p : V} (hp : p ∈ P)
    (short : (nbrs E world p).length < 12) : 1 ≤ total P (degreeGap E world) := by
  have single := total_mem hp (degreeGap E world)
  unfold degreeGap at single
  unfold degreeGap
  omega

/-- A shared light helper at two active pure pivots cannot coexist with
a common reached exact core. All three exterior vertices could enter. -/
private theorem no_light_pair (C : Center61 E v A P X T) {p q a : V}
    (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    (ap : Active E (A ++ P) X p) (aq : Active E (A ++ P) X q)
    (rp : Reaches E (A ++ P) X (rep E (A ++ P) X p) a)
    (rq : Reaches E (A ++ P) X (rep E (A ++ P) X q) a)
    (pair : shared E X p q) (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) : False := by
  let S := A ++ P
  let z := rep E S X
  obtain ⟨w,hw,wp,wq⟩ := pair
  have near : ∀ t ∈ [p,q], Bare E (z t) (z a) := by simp [z,S,rp.2,rq.2]
  apply pure_gain_of_independent C hw (B := [p,q]) (by simp [ne]) (by simp)
    (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by simp [ap,aq]) (by simp [wp,wq]) (by simpa using low w hw)
  exact fun s hs t ht edge => (near s hs).2 ⟨_,edge,C.graph.symm (near t ht).1⟩

/-- The light-outsider branch with at least one degree missing. -/
theorem no_light_deficient_center (C : Center61 E v A P X T)
    (missing : 1 ≤ total P (degreeGap E (v :: ((A ++ P) ++ X))))
    (low : ∀ w ∈ X, cost E (A ++ P) w ≤ 5) : False := by
  let S := A ++ P
  let world := v :: (S ++ X)
  let gap := degreeGap E world
  obtain ⟨p,hp,degP,actP⟩ := active_at_twelve C
  have failures := light_needs_two_nonexact C hp degP actP low
  have budget := degree_budget C
  change 2 * total P gap + excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 at budget
  change 2 ≤ nonexact E S X A at failures
  change 1 ≤ total P gap at missing
  have allOn : inactive E S X P = 0 := by omega
  have split := exact_count C
  change (select A (Full E S X)).length + nonexact E S X A = 9 at split
  have many : 3 ≤ (select A (Full E S X)).length := by omega
  have anyPeer {q : V} (hq : q ∈ P) (ne : q ≠ p) (sharedPQ : shared E X p q) : False := by
    have single := total_mem hq gap
    change 12 - (nbrs E world q).length ≤ total P gap at single
    obtain ⟨a,ha,full,w,hw,wq,wa⟩ := tagged_exact C hq (by change 11 ≤ (nbrs E world q).length; omega) many
    have actQ := active_of_zero allOn hq
    exact no_light_pair C hp hq ne.symm actP actQ (reach_at_pure_degree_twelve C hp ha (C.pure p hp) degP actP full low)
      (reach_with_helper C hq ha (C.pure q hq) actQ full hw wq wa (low w hw)) sharedPQ low
  let rest := select P (· ≠ p)
  have ndP := (List.nodup_append.mp C.graph.distinct).2.1
  have len := select_omit_length ndP hp
  change rest.length + 1 = P.length at len
  rw [C.three] at len
  obtain ⟨q,r,eq⟩ : ∃ q r, rest = [q,r] := ⟨_,_,List.eq_getElem_of_length_eq_two rest (by omega)⟩
  obtain ⟨hq,qp⟩ := mem_select.mp (show q ∈ rest by simp [eq])
  obtain ⟨hr,rp⟩ := mem_select.mp (show r ∈ rest by simp [eq])
  have nd : rest.Nodup := ndP.sublist List.filter_sublist
  have qr : q ≠ r := by simpa [eq] using nd
  exact (shared_pair_of_degree_twelve C hp hq hr qr degP).elim (anyPeer hq qp) (anyPeer hr rp)

private theorem two_large (C : Center61 E v A P X T)
    (small : total P (degreeGap E (v :: ((A ++ P) ++ X))) ≤ 1) :
    let degree := fun p => (nbrs E (v :: ((A ++ P) ++ X)) p).length
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ degree p = 12 ∧ degree q = 12 := by
  classical
  let world := v :: ((A ++ P) ++ X)
  let large := fun p => (nbrs E world p).length = 12
  let L := select P large
  have bound := total_le (xs := P) (f := fun p => flag (¬ large p)) (g := degreeGap E world) (by
    intro p hp
    have upper : (nbrs E world p).length ≤ 12 := C.degree p (List.mem_append_right _ hp)
    by_cases big : large p
    · simp [flag,big]
    · change (nbrs E world p).length ≠ 12 at big
      simp [large,degreeGap,flag,big]; omega)
  rw [total_flag] at bound
  have split := length_split P large
  change L.length + (select P (fun p => ¬ large p)).length = P.length at split
  rw [C.three] at split
  change total P (degreeGap E world) ≤ 1 at small
  have size : (L.take 2).length = 2 := by simp [List.length_take,Nat.min_eq_left (show 2 ≤ L.length by omega)]
  obtain ⟨p,q,eq⟩ : ∃ p q, L.take 2 = [p,q] := ⟨_,_,List.eq_getElem_of_length_eq_two _ size⟩
  obtain ⟨hp,dp⟩ := mem_select.mp (show p ∈ L from List.mem_of_mem_take (by simp [eq] : p ∈ L.take 2))
  obtain ⟨hq,dq⟩ := mem_select.mp (show q ∈ L from List.mem_of_mem_take (by simp [eq] : q ∈ L.take 2))
  have ndL : L.Nodup := (List.nodup_append.mp C.graph.distinct).2.1.sublist List.filter_sublist
  have nd : (L.take 2).Nodup := ndL.sublist (List.take_sublist ..)
  exact ⟨p,hp,q,hq,by simpa [eq] using nd,dp,dq⟩

private theorem unique_heavy {S X : List V} {w : V} (hw : w ∈ X)
    (heavy : 6 ≤ cost E S w) (budget : excess E S X ≤ 3) :
    cost E S w ≤ 7 ∧ ∀ y ∈ X, 6 ≤ cost E S y → y = w := by
  classical
  let H := select X (fun y => 6 ≤ cost E S y)
  have count := total_le (xs := X) (f := fun y => 2 * flag (6 ≤ cost E S y))
    (g := fun y => cost E S y - 4) (by
      intro y _; by_cases high : 6 ≤ cost E S y <;> simp [flag,high] <;> omega)
  rw [total_scale,total_flag] at count
  change 2 * H.length ≤ excess E S X at count
  have paid := total_mem hw (fun y => cost E S y - 4)
  change cost E S w - 4 ≤ excess E S X at paid
  exact ⟨by omega,fun y hy costly => of_short (xs := H) (by omega)
    (mem_select.mpr ⟨hy,costly⟩) (mem_select.mpr ⟨hw,heavy⟩)⟩

/-- Two degree-twelve pivots each miss an exact representative. With
only one heavy outsider, both misses must involve the same core. Dropping
that core and the two pivots permits four outsiders to enter. -/
theorem no_heavy_deficient_center (C : Center61 E v A P X T)
    (missing : 1 ≤ total P (degreeGap E (v :: ((A ++ P) ++ X))))
    {w : V} (hw : w ∈ X) (heavy : 6 ≤ cost E (A ++ P) w) : False := by
  classical
  let S := A ++ P
  let z := rep E S X
  let gap := degreeGap E (v :: (S ++ X))
  have budget := degree_budget C
  change 2 * total P gap + excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 at budget
  change 1 ≤ total P gap at missing
  have paid := total_mem hw (fun y => cost E S y - 4)
  change cost E S w - 4 ≤ excess E S X at paid
  change 6 ≤ cost E S w at heavy
  obtain ⟨maxCost,unique⟩ := unique_heavy hw heavy (by omega)
  have allOn : inactive E S X P = 0 := by omega
  have split := exact_count C
  change (select A (Full E S X)).length + nonexact E S X A = 9 at split
  have many : 8 ≤ (select A (Full E S X)).length := by omega
  obtain ⟨p,hp,q,hq,pq,degP,degQ⟩ := two_large C (by change total P gap ≤ 1; omega)
  have atMiss {t a : V} (ht : t ∈ P) (ha : a ∈ A)
      (degree : (nbrs E (v :: (S ++ X)) t).length = 12) (full : Full E S X a)
      (miss : ¬ Reaches E S X (z t) a) : Bare E w t ∧ Bare E w a := by
    obtain ⟨y,hy,yt,ya⟩ := helper_at_twelve C ht ha (C.pure t ht) degree
    have costly : 6 ≤ cost E S y := by
      apply Nat.le_of_not_gt; intro cheap
      exact miss (reach_with_helper C ht ha (C.pure t ht) (active_of_zero allOn ht) full hy yt ya
        (show cost E S y ≤ 5 by omega))
    exact unique y hy costly ▸ And.intro yt ya
  obtain ⟨a,ha,fullA,missP⟩ := exists_miss C (z p) many
  obtain ⟨c,hc,fullC,missQ⟩ := exists_miss C (z q) many
  obtain ⟨wp,wa⟩ := atMiss hp ha degP fullA missP
  obtain ⟨wq,wc⟩ := atMiss hq hc degQ fullC missQ
  have pureHits : 2 ≤ hits E w P := by
    have sub : [p,q] ⊆ select P (Bare E w) := by
      intro t ht; rcases List.mem_cons.mp ht with rfl | ht
      · exact mem_select.mpr ⟨hp,wp⟩
      · obtain rfl := List.mem_singleton.mp ht; exact mem_select.mpr ⟨hq,wq⟩
    simpa [hits,total_flag] using (show [p,q].Nodup by simp [pq]).length_le_of_subset sub
  have weight := weighted_hits (E := E) (A := A) (P := P) w
  change 2 * (hits E w A + hits E w P) ≤ cost E S w at weight
  have one : (select A (Bare E w)).length ≤ 1 := by
    have cap : hits E w A ≤ 1 := by omega
    simpa [hits,total_flag] using cap
  have same : c = a := of_short one (mem_select.mpr ⟨hc,wc⟩) (mem_select.mpr ⟨ha,wa⟩)
  subst c
  obtain ⟨b,hb,fullB,notBare⟩ : ∃ b ∈ A, Full E S X b ∧ ¬ Bare E w b := by
    apply Classical.byContradiction; intro none
    have sub := select_mono_on (l := A) (p := Full E S X) (q := Bare E w)
      (fun b hb full => Classical.byContradiction (fun no => none ⟨b,hb,full,no⟩))
    omega
  have reaches {t : V} (ht : t ∈ P) (degree : (nbrs E (v :: (S ++ X)) t).length = 12) :
      Reaches E S X (z t) b := Classical.byContradiction (fun miss => notBare (atMiss ht hb degree fullB miss).2)
  have common : ∀ t ∈ [p,q], Bare E (z t) (z b) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (reaches hp degP).2
    · obtain rfl := List.mem_singleton.mp ht; exact (reaches hq degQ).2
  have sub : [p,q] ⊆ P := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · exact hp
    · exact List.mem_singleton.mp ht ▸ hq
  apply core_gain_of_independent C hw ha fullA (B := [p,q]) (by simp [pq]) (by simp) sub
    (fun t ht => active_of_zero allOn (sub ht)) (by simp [wp,wq,wa]) (by simpa using maxCost)
    (fun s hs t ht edge => (common s hs).2 ⟨_,edge,C.graph.symm (common t ht).1⟩)
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact missP
  · obtain rfl := List.mem_singleton.mp ht; exact missQ

theorem no_deficient_pure_center61 (C : Center61 E v A P X T)
    (short : ∃ p ∈ P, (nbrs E (v :: ((A ++ P) ++ X)) p).length < 12) : False := by
  classical
  obtain ⟨p,hp,d⟩ := short
  have missing := positive_gap hp d
  by_cases high : ∃ w ∈ X, 6 ≤ cost E (A ++ P) w
  · obtain ⟨w,hw,h⟩ := high
    exact no_heavy_deficient_center C missing hw h
  · exact no_light_deficient_center C missing (fun w hw => Nat.le_of_not_gt (fun h => high ⟨w,hw,h⟩))

section OnFin61

variable (adj : Fin 61 → Fin 61 → Prop) (symm : ∀ {a b}, adj a b → adj b a)
  (irr : ∀ a, ¬ adj a a)
  (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
  (center : Fin 61) (core purePivots exterior : List (Fin 61))
  (world : (center :: ((core ++ purePivots) ++ exterior)).Nodup)
  (nine : core.length = 9) (three : purePivots.length = 3) (outside : exterior.length = 48)
  (spokes : ∀ a ∈ core ++ purePivots, adj a center)
  (degree : ∀ a ∈ core ++ purePivots,
    (nbrs adj (center :: ((core ++ purePivots) ++ exterior)) a).length ≤ 12)
  (coreNonbare : ∀ a ∈ core, 8 ≤ (select (center :: ((core ++ purePivots) ++ exterior))
    (fun y => adj a y ∧ ¬ Bare adj a y)).length)
  (link : 28 ≤ total (core ++ purePivots) (fun a => (nbrs adj (core ++ purePivots) a).length))
  (pure : ∀ p ∈ purePivots, Pure adj p)
  (coreSpoke : ∀ a ∈ core, ¬ Bare adj a center)
include symm irr four world nine three outside spokes degree coreNonbare link pure coreSpoke

/-- A safe thirteen-set for every deficient degree profile of the three
pure extras. The hypothesis concerns graph degrees and allows all
outsider costs. -/
theorem free_thirteen_of_deficient_pure_center
    (short : ∃ p ∈ purePivots, (nbrs adj (center :: ((core ++ purePivots) ++ exterior)) p).length < 12) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  apply Classical.byContradiction; intro no
  have G := neighborhood_of_no_thirteen (E := adj) symm irr four world (by simp [nine,three]) spokes no
  have C : Center61 adj center core purePivots exterior [] :=
    ⟨G,world,nine,three,outside,spokes,degree,coreNonbare,link,pure,by simp,coreSpoke⟩
  exact no_deficient_pure_center61 C short

/-- The deficient profiles together with the previously checked
12,12,12 profile exhaust all degrees of three pure extra neighbors. -/
theorem free_thirteen_of_pure_extras :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  by_cases short : ∃ p ∈ purePivots, (nbrs adj (center :: ((core ++ purePivots) ++ exterior)) p).length < 12
  · exact free_thirteen_of_deficient_pure_center adj symm irr four center core purePivots exterior world
      nine three outside spokes degree coreNonbare link pure coreSpoke short
  · apply Erdos151LowCostSwitch.free_thirteen_of_three_pure_center adj symm irr four center core purePivots
      exterior world nine three outside spokes degree coreNonbare link pure _ coreSpoke
    intro p hp
    have upper := degree p (List.mem_append_right _ hp)
    have lower := Nat.le_of_not_gt (fun less => short ⟨p,hp,less⟩)
    omega

end OnFin61
end
end Erdos151PureDegrees
end

section
/- Order 61, degree 12, nine core neighbors and three extra neighbors.
This formalizes the nonpure-extra case of Exten298's Jump61-12-lowpure.md
(PR 20460, comment 7248593190) using simultaneous core switches.
Even if the center spoke is nonbare, five nonbare edges at one extra
consume at least four units of the five-unit budget. -/
namespace Erdos151MixedCenter
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange Erdos151PureDegrees
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P X T U : List V}

/-- The budget uses the actual degree and nonbare degree of every extra.
No purity or degree-twelve certificates are used to obtain it. -/
theorem nonbare_budget (C : Center61 E v A P X T U) :
    let S := A ++ P
    let world := v :: (S ++ X)
    2 * total P (degreeGap E world) + total P (fun t => nonbareDegree E world t - 1) +
      excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 5 := by
  have upper := total_cost_with_nonbare_degrees_61 C.graph C.nine C.three C.spokes C.degree C.coreNonbare C.link
  have lower := loss_from_total_cost_61 C.graph C.nine C.three C.outside
  dsimp only at upper lower ⊢
  omega

/-- Five nonbare neighbors at one extra leave at most one unit for
degree gaps, outsider excess and failed exchanges together. -/
theorem five_nonbare_budget (C : Center61 E v A P X T U) {r : V} (hr : r ∈ P)
    (five : 5 ≤ nonbareDegree E (v :: ((A ++ P) ++ X)) r) :
    let S := A ++ P
    2 * total P (degreeGap E (v :: (S ++ X))) + excess E S X +
      nonexact E S X A + 2 * inactive E S X P ≤ 1 := by
  have budget := nonbare_budget C
  have single := total_mem hr (fun t => nonbareDegree E (v :: ((A ++ P) ++ X)) t - 1)
  dsimp only at budget single ⊢
  omega

/-- With at most one unit of slack, a pure extra reaches at least eight
core representatives. At most 45 outsiders can then be blocked. -/
theorem no_center_with_one_unit {n : Nat} (C : DegreeTwelveCenter E v A P X n T U)
    (outside : 46 ≤ X.length) {p : V} (hp : p ∈ P) (pure : Pure E p)
    (budget : 2 * total P (degreeGap E (v :: ((A ++ P) ++ X))) + excess E (A ++ P) X +
      nonexact E (A ++ P) X A + 2 * inactive E (A ++ P) X P ≤ 1) : False := by
  let S := A ++ P
  let world := v :: (S ++ X)
  let marker := rep E S X p
  change 2 * total P (degreeGap E world) + excess E S X + nonexact E S X A +
    2 * inactive E S X P ≤ 1 at budget
  have active : Active E S X p := active_of_zero (by change inactive E S X P = 0; omega) hp
  have gap := total_mem hp (degreeGap E world)
  change 12 - (nbrs E world p).length ≤ total P (degreeGap E world) at gap
  have upper : (nbrs E world p).length ≤ 12 := C.degree p (List.mem_append_right _ hp)
  have degree : (nbrs E world p).length = 12 := by omega
  have low (w : V) (hw : w ∈ X) : cost E S w ≤ 5 := by
    have paid := total_mem hw (fun t => cost E S t - 4)
    change cost E S w - 4 ≤ excess E S X at paid
    omega
  have reaches := select_mono_on (l := A) (p := Full E S X) (q := Reaches E S X marker)
    (fun a ha full => reach_at_pure_degree_twelve C hp ha pure degree active full low)
  have split := exact_count C
  change (select A (Full E S X)).length + nonexact E S X A = 9 at split
  have seven : (select A (Reaches E S X marker)).length ≤ 7 := by
    apply at_most_seven_with_large_exterior C.graph marker C.nine C.three outside E
      (fun _ _ _ _ b => b.1) (fun _ _ _ _ _ _ xp _ => C.graph.symm xp)
    · intro t ht
      have ts : t ∈ S := List.mem_append_right _ ht
      have bound := exterior_degree S X (C.spokes t ts) (C.degree t ts)
      change (nbrs E X t).length ≤ 11
      omega
    · exact fun a ha => core_bare S X (C.degree a (List.mem_append_left _ ha)) (C.coreNonbare a ha)
  omega

/-- Five nonbare edges at one extra reduce the order-61 case to the same
one-unit switching argument. -/
theorem no_mixed_center61 (C : Center61 E v A P X T U) {p r : V}
    (hp : p ∈ P) (pure : Pure E p) (hr : r ∈ P)
    (five : 5 ≤ nonbareDegree E (v :: ((A ++ P) ++ X)) r) : False :=
  no_center_with_one_unit C (by rw [C.outside]; decide) hp pure (five_nonbare_budget C hr five)

section OnFin61

variable (adj : Fin 61 → Fin 61 → Prop) (symm : ∀ {a b}, adj a b → adj b a)
  (irr : ∀ a, ¬ adj a a)
  (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
  (center : Fin 61) (core extras exterior : List (Fin 61))
  (world : (center :: ((core ++ extras) ++ exterior)).Nodup)
  (nine : core.length = 9) (three : extras.length = 3) (outside : exterior.length = 48)
  (spokes : ∀ a ∈ core ++ extras, adj a center)
  (degree : ∀ a ∈ core ++ extras,
    (nbrs adj (center :: ((core ++ extras) ++ exterior)) a).length ≤ 12)
  (coreNonbare : ∀ a ∈ core, 8 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) a)
  (link : 28 ≤ total (core ++ extras) (fun a => (nbrs adj (core ++ extras) a).length))
  (coreSpoke : ∀ a ∈ core, ¬ Bare adj a center)
include symm irr four world nine three outside spokes degree coreNonbare link coreSpoke

/-- One pure extra and one extra of nonbare degree at least five suffice.
The hypotheses impose no bound on the size of a safe set or outsider costs. -/
theorem free_thirteen_of_five_nonbare_extra
    (hasPure : ∃ p ∈ extras, Pure adj p)
    (hasFive : ∃ r ∈ extras, 5 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) r) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  apply Classical.byContradiction; intro no
  have G := neighborhood_of_no_thirteen (E := adj) symm irr four world (by simp [nine,three]) spokes no
  have C : Center61 adj center core extras exterior [] [] :=
    ⟨G,world,nine,three,outside,spokes,degree,coreNonbare,link,by simp,by simp,coreSpoke⟩
  obtain ⟨p,hp,pure⟩ := hasPure
  obtain ⟨r,hr,five⟩ := hasFive
  exact no_mixed_center61 C hp pure hr five

/-- The two-pure, five-nonbare case with the extras named explicitly. -/
theorem free_thirteen_of_two_pure_and_five_nonbare {p q r : Fin 61}
    (labels : extras = [p,q,r]) (pure : Pure adj p ∧ Pure adj q)
    (five : nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) r = 5) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L :=
  free_thirteen_of_five_nonbare_extra adj symm irr four center core extras exterior world nine three
    outside spokes degree coreNonbare link coreSpoke ⟨p,by simp [labels],pure.1⟩
    ⟨r,by simp [labels],Nat.le_of_eq five.symm⟩

/-- The full local degree-twelve conclusion when every nonpure extra
has at least five nonbare neighbors, the property used by the
triangle-minimal host reduction. -/
theorem free_thirteen_of_degree_twelve_center
    (kinds : ∀ p ∈ extras, Pure adj p ∨
      5 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) p) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  by_cases allPure : ∀ p ∈ extras, Pure adj p
  · exact free_thirteen_of_pure_extras adj symm irr four center core extras exterior world nine three
      outside spokes degree coreNonbare link allPure coreSpoke
  have hasFive : ∃ r ∈ extras, 5 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) r := by
    apply Classical.byContradiction; intro no
    exact allPure (fun p hp => (kinds p hp).resolve_right (fun five => no ⟨p,hp,five⟩))
  by_cases hasPure : ∃ p ∈ extras, Pure adj p
  · exact free_thirteen_of_five_nonbare_extra adj symm irr four center core extras exterior world nine
      three outside spokes degree coreNonbare link coreSpoke hasPure hasFive
  apply Classical.byContradiction; intro no
  have G := neighborhood_of_no_thirteen (E := adj) symm irr four world (by simp [nine,three]) spokes no
  have C : Center61 adj center core extras exterior [] [] :=
    ⟨G,world,nine,three,outside,spokes,degree,coreNonbare,link,by simp,by simp,coreSpoke⟩
  let j := nonbareDegree adj (center :: ((core ++ extras) ++ exterior))
  have charge (p : Fin 61) (hp : p ∈ extras) : 4 ≤ j p - 1 := by
    have large : 5 ≤ j p := (kinds p hp).resolve_left (fun pure => hasPure ⟨p,hp,pure⟩)
    omega
  have demand := total_le (xs := extras) charge
  rw [total_const,three] at demand
  have budget := nonbare_budget C
  dsimp only at budget
  change 3 * 4 ≤ total extras (fun p => nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) p - 1) at demand
  omega

end OnFin61
end
end Erdos151MixedCenter
end

section
/- Pivot charges for an eleven-vertex neighborhood in the order-61
case of Exten298's threshold-thirteen argument. Charges are counted in
half units. A compatible singleton gets the same charge as a bare
singleton, with at most one further unit allowed per compatible row. -/
namespace Erdos151ElevenPivots
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}

def Single (E : V → V → Prop) (S : List V) (x s : V) : Prop :=
  s ∈ nbrs E S x ∧ ∀ t ∈ nbrs E S x, t = s

def points (E : V → V → Prop) (S : List V) (x s : V) : Nat := by
  classical exact if Single E S x s then 4 else charge E S x s

def Double (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Single E S x s ∧ Single E S y s

theorem Single.strong {x s : V} (h : Single E S x s) : Strong E (nbrs E S x) x s :=
  Or.inr (fun a ha ne => False.elim (ne (h.2 a ha)))

theorem points_bounds {x s : V} :
    points E S x s ≤ 4 ∧ (¬ Single E S x s → points E S x s ≤ 2) ∧
      (¬ Strong E (nbrs E S x) x s → points E S x s ≤ 1) := by
  classical
  have old := weight_le (E := E) (nbrs E S x) x s
  by_cases h : Single E S x s
  · simp [points,h,h.strong]
  · by_cases mem : s ∈ nbrs E S x
    · have no : ¬ Exact E (nbrs E S x) x s := fun ex => h ⟨mem,ex.2⟩
      simp only [points,if_neg h,charge]
      exact ⟨old.1,fun _ => old.2.1 no,old.2.2⟩
    · simp [points,h,charge,weight,mem]

theorem positive_info {x s : V} (pos : 0 < points E S x s) :
    s ∈ nbrs E S x ∧ Clear E (nbrs E S x) x s := by
  classical
  by_cases h : Single E S x s
  · exact ⟨h.1,fun a ha ne => False.elim (ne (h.2 a ha)),
      fun a ha ne => False.elim (ne (h.2 a ha))⟩
  · exact (positive_iff (E := E) _ _ _).mp (by simpa [points,h,charge] using pos)

theorem charged_row (G : Neighborhood E S X 12) {x : V} (hit : ∃ s ∈ S, E x s) :
    2 * (4 - cost E S x) ≤ total S (points E S x) + 2 * flag (Eligible E S x) := by
  classical
  have upgraded := total_le (xs := S) (f := charge E S x) (g := points E S x) (by
    intro s _; by_cases h : Single E S x s
    · simpa only [points,if_pos h,charge] using (weight_le (E := E) (nbrs E S x) x s).1
    · simp [points,h])
  by_cases ok : Eligible E S x
  · let N := nbrs E S x
    obtain ⟨s,hs,edge⟩ := hit
    have mem : s ∈ N := mem_select.mpr ⟨hs,edge⟩
    have size : N.length ≤ cost E S x := Nat.le_add_right ..
    have count : N.length ≤ total S (points E S x) := by
      have per (t : V) (ht : t ∈ S) : flag (E x t) ≤ points E S x t := by
        by_cases xt : E x t
        · have tm : t ∈ N := mem_select.mpr ⟨ht,xt⟩
          have clear : Clear E N x t := ⟨fun a ha _ b => b.2 (ok.1 a (mem_select.mp ha).1 b.1),
            fun a ha _ b hb _ => ok.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1
              (mem_select.mp ha).2 (mem_select.mp hb).2⟩
          have pos := (positive_iff (E := E) N x t).mpr ⟨tm,clear⟩
          by_cases single : Single E S x t
          · simp [flag,xt,points,single]
          · simp only [flag,if_pos xt,points,if_neg single,charge]
            change 1 ≤ weight E N x t
            omega
        · simp [flag,xt]
      change (select S (E x)).length ≤ total S (points E S x)
      simpa only [total_flag] using total_le (xs := S) per
    by_cases one : N.length ≤ 1
    · have single : Single E S x s := ⟨mem,fun t ht => of_short one ht mem⟩
      have bound := total_mem hs (points E S x)
      have eq : points E S x s = 4 := by simp [points,single]
      have pos := List.length_pos_of_mem mem
      rw [eq] at bound
      simp only [flag,if_pos ok]; omega
    · simp only [flag,if_pos ok]; omega
  · have pay := deficit_of_obstruction (E := E) G.symm G.irr G.safe G.distinct (obstruction_of_ineligible ok)
    omega

private def PairOK (E : V → V → Prop) (S : List V) (s x y : V) : Prop :=
  Strong E (nbrs E S x) x s ∨ Strong E (nbrs E S y) y s ∨ ¬ E x y

/-- Three positive participants can join after deleting their shared
pivot if every adjacent pair includes a strong participant. -/
private theorem no_three (G : Neighborhood E S X 12) (eleven : S.length = 11)
    {s x y z : V} (hs : s ∈ S) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (px : 0 < points E S x s) (py : 0 < points E S y s) (pz : 0 < points E S z s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pairXY : PairOK E S s x y) (pairXZ : PairOK E S s x z) (pairYZ : PairOK E S s y z) : False := by
  classical
  let R := select S (· ≠ s)
  have spoke {a : V} (pa : 0 < points E S a s) : E a s := (mem_select.mp (positive_info pa).1).2
  have ok {a : V} (pa : 0 < points E S a s) : Eligible E R a := eligible_of_clear (positive_info pa).2
  have common {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) :
      E a b → ∃ t, E a t ∧ E b t := fun _ => ⟨s,spoke pa,spoke pb⟩
  have strongTriangle {a b t : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s)
      (strong : Strong E (nbrs E S a) a s) (ht : t ∈ R) (ab : E a b) (at' : E a t) (bt : E b t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨b,ab,G.symm (spoke pb)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke pa)) (G.symm (spoke pb)) (joined t (mem_select.mpr ⟨ts,at'⟩) ne) ab at' bt
  have mix {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) (h : PairOK E S s a b) :
      ∀ t ∈ R, E a b → E a t → ¬ E b t := by
    intro t ht ab ea eb; rcases h with sa | sb | no
    · exact strongTriangle pa pb sa ht ab ea eb
    · exact strongTriangle pb pa sb ht (G.symm ab) eb ea
    · exact no ab
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,
    fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safeZ := freeCons (E := E) G.symm G.irr safeR (ok pz)
  have yOK := eligibleCons (E := E) G.symm G.irr (ok py) (common py pz) (mix py pz pairYZ)
  have xOK := eligibleCons (E := E) G.symm G.irr (ok px) (common px pz) (mix px pz pairXZ)
  have xAll := eligibleCons (E := E) G.symm G.irr xOK (common px py) (by
    intro t ht ab at' bt
    rcases List.mem_cons.mp ht with rfl | h
    · exact G.four (G.symm (spoke px)) (G.symm (spoke py)) (G.symm (spoke pz)) ab at' bt
    · exact mix px py pairXY t h ab at' bt)
  have safe := freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr safeZ yOK) xAll
  have ndR : R.Nodup := G.distinct.sublist List.filter_sublist
  have out {a : V} (ha : a ∈ X) : a ∉ R := fun h => G.exterior a ha (mem_select.mp h).1
  have nd : (x :: y :: z :: R).Nodup := by simp [xy,xz,yz,out hx,out hy,out hz,ndR]
  have limit := G.cap _ nd safe
  have len := select_omit_length G.distinct hs
  change R.length + 1 = S.length at len
  simp only [List.length_cons] at limit; omega

/-- If no three distinct members can be picked, a nodup list has size
at most two. -/
theorem at_most_two {L : List V} (nd : L.Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → False) : L.length ≤ 2 := by
  match L with
  | a :: b :: c :: tail =>
    have ab : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have ac : a ≠ c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have bc : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
    exact False.elim (h a (by simp) b (by simp) c (by simp) ab ac bc)
  | [] | [_] | [_,_] => simp

private theorem ramsey_six {L : List V} (nd : L.Nodup)
    (tri : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, E a b → E a c → ¬ E b c)
    (ind : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → ¬ E a b → ¬ E a c → ¬ E b c → False) :
    L.length ≤ 5 := by
  classical
  cases L with
  | nil => simp
  | cons a tail =>
    have dt := (List.nodup_cons.mp nd).2
    have ha : a ∈ a :: tail := by simp
    have inside {b : V} (hb : b ∈ tail) : b ∈ a :: tail := List.mem_cons_of_mem _ hb
    have ne {b : V} (hb : b ∈ tail) : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hb)
    let N := select tail (E a)
    let M := select tail (fun b => ¬ E a b)
    have near {b : V} (hb : b ∈ N) := mem_select.mp hb
    have far {b : V} (hb : b ∈ M) := mem_select.mp hb
    have noEdge {b c : V} (hb : b ∈ N) (hc : c ∈ N) := tri a ha b (inside (near hb).1)
      c (inside (near hc).1) (near hb).2 (near hc).2
    have nle := at_most_two (L := N) (dt.sublist List.filter_sublist)
      (fun b hb c hc d hd bc bd cd => ind b (inside (near hb).1) c (inside (near hc).1)
        d (inside (near hd).1) bc bd cd (noEdge hb hc) (noEdge hb hd) (noEdge hc hd))
    have edge {b c : V} (hb : b ∈ M) (hc : c ∈ M) (bc : b ≠ c) : E b c := by
      apply Classical.byContradiction; intro no
      exact ind a ha b (inside (far hb).1) c (inside (far hc).1) (ne (far hb).1) (ne (far hc).1) bc
        (far hb).2 (far hc).2 no
    have mle := at_most_two (L := M) (dt.sublist List.filter_sublist)
      (fun b hb c hc d hd bc bd cd => tri b (inside (far hb).1) c (inside (far hc).1)
        d (inside (far hd).1) (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
    have sum := length_split tail (E a)
    change N.length + M.length = tail.length at sum
    simp only [List.length_cons]; omega

/-- Four units of load are possible only with two singleton outsiders.
Without that pair the load is at most three units. -/
theorem pivot_capacity (G : Neighborhood E S X 12) (eleven : S.length = 11) {s : V} (hs : s ∈ S) :
    let load := total X (fun x => points E S x s)
    load ≤ 8 ∧ (¬ Double E S X s → load ≤ 6) := by
  classical
  let f := fun x => points E S x s
  let D := select X (fun x => 0 < f x)
  have norm : total X f = total D f := total_select X _ f (fun _ _ h => by omega)
  have info {a : V} (ha : a ∈ D) : a ∈ X ∧ 0 < points E S a s := mem_select.mp ha
  have nd : D.Nodup := G.distinctOutside.sublist List.filter_sublist
  have forbid {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :=
    no_three G eleven hs (info ha).1 (info hb).1 (info hc).1 (info ha).2 (info hb).2 (info hc).2
  have spoke {a : V} (ha : a ∈ D) : E s a := G.symm (mem_select.mp (positive_info (info ha).2).1).2
  have tri {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :=
    G.four (spoke ha) (spoke hb) (spoke hc)
  change total X f ≤ 8 ∧ (¬ Double E S X s → total X f ≤ 6)
  rw [norm]
  have cap4 (a : V) : f a ≤ 4 := points_bounds.1
  by_cases small : D.length ≤ 2
  · have upper := total_le (xs := D) (fun a _ => cap4 a)
    rw [total_const] at upper
    refine ⟨by omega,?_⟩
    intro no
    cases hd : D with
    | nil => simp
    | cons a tail =>
      cases ht : tail with
      | nil => simpa using Nat.le_trans (cap4 a) (by decide : 4 ≤ 6)
      | cons b rest =>
        have eq : rest = [] := by
          have len : rest.length = 0 := by simp only [hd,ht,List.length_cons] at small; omega
          exact List.length_eq_zero_iff.mp len
        subst rest
        have ha : a ∈ D := by simp [hd]
        have hb : b ∈ D := by simp [hd,ht]
        have ab : a ≠ b := by simpa [hd,ht] using nd
        have low : f a ≤ 2 ∨ f b ≤ 2 := by
          by_cases sa : Single E S a s
          · exact .inr (points_bounds.2.1 (fun sb => no ⟨a,(info ha).1,b,(info hb).1,ab,sa,sb⟩))
          · exact .inl (points_bounds.2.1 sa)
        have := cap4 a; have := cap4 b
        simp only [total_cons,total_nil,Nat.add_zero]; omega
  have bound : total D f ≤ 6 := by
    by_cases someStrong : ∃ a ∈ D, Strong E (nbrs E S a) a s
    · obtain ⟨a,ha,strong⟩ := someStrong
      let R := select D (· ≠ a)
      have inR {b : V} (hb : b ∈ R) : b ∈ D ∧ b ≠ a := mem_select.mp hb
      have ndR : R.Nodup := nd.sublist List.filter_sublist
      have edge {b c : V} (hb : b ∈ R) (hc : c ∈ R) (bc : b ≠ c) : E b c := by
        apply Classical.byContradiction; intro no
        exact forbid ha (inR hb).1 (inR hc).1 (inR hb).2.symm (inR hc).2.symm bc
          (.inl strong) (.inl strong) (.inr (.inr no))
      have rsize := at_most_two ndR (fun b hb c hc d hd bc bd cd =>
        tri (inR hb).1 (inR hc).1 (inR hd).1 (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
      have rl := select_omit_length nd ha
      change R.length + 1 = D.length at rl
      have weak {b : V} (hb : b ∈ R) : ¬ Strong E (nbrs E S b) b s := by
        intro strongB
        have len := select_omit_length ndR hb
        obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil (l := select R (· ≠ b)) (by
          intro empty; rw [empty] at len; simp only [List.length_nil] at len; omega)
        obtain ⟨cR,cb⟩ := mem_select.mp hc
        exact forbid ha (inR hb).1 (inR cR).1 (inR hb).2.symm (inR cR).2.symm cb.symm
          (.inl strong) (.inl strong) (.inl strongB)
      have estimate (b : V) (hb : b ∈ D) : f b ≤ 1 + 3 * flag (b = a) := by
        by_cases eq : b = a
        · simpa [flag,eq] using cap4 a
        · simpa [flag,eq] using points_bounds.2.2 (weak (mem_select.mpr ⟨hb,eq⟩))
      have sum := total_le (xs := D) estimate
      rw [total_add,total_const,total_scale,total_flag] at sum
      have single := one_card nd a
      omega
    · have size := ramsey_six (E := E) nd (fun _ ha _ hb _ hc => tri ha hb hc)
        (fun _ ha _ hb _ hc ab ac bc nab nac nbc =>
          forbid ha hb hc ab ac bc (.inr (.inr nab)) (.inr (.inr nac)) (.inr (.inr nbc)))
      have sum := total_le (xs := D) (f := f) (g := fun _ => 1)
        (fun a ha => points_bounds.2.2 (fun h => someStrong ⟨a,ha,h⟩))
      rw [total_const] at sum
      omega
  exact ⟨by omega,fun _ => bound⟩

end
end Erdos151ElevenPivots
end

section
/- The order-61, ambient-degree-eleven exceptional center in
Exten298's threshold-thirteen argument (PR 20460, comment 7248593190).
The augmented pivot charges force many pairs of singleton outsiders.
Compatible outsiders must block every pair whose two spokes are bare. -/
namespace Erdos151ElevenCenter
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange Erdos151ElevenPivots
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {S A P X : List V}

def compatible (E : V → V → Prop) (S X : List V) := select X (Eligible E S)
def doubles (E : V → V → Prop) (S X : List V) := select S (Double E S X)

def BareDouble (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ (Single E S x s ∧ Bare E x s) ∧ (Single E S y s ∧ Bare E y s)

def bareDoubles (E : V → V → Prop) (S X : List V) := select S (BareDouble E S X)

structure Center11 (E : V → V → Prop) (v : V) (A P X : List V) : Prop where
  graph : Neighborhood E (A ++ P) X 12
  world : (v :: ((A ++ P) ++ X)).Nodup
  nine : A.length = 9
  two : P.length = 2
  outside : X.length = 49
  spokes : ∀ s ∈ A ++ P, E s v
  coreNonbare : ∀ a ∈ A, 8 ≤ nonbareDegree E (v :: ((A ++ P) ++ X)) a
  link : 28 ≤ total (A ++ P) (fun a => (nbrs E (A ++ P) a).length)
  radius : ∀ x ∈ X, ∃ s ∈ A ++ P, E x s
  kinds : ∀ x ∈ X, Pure E x ∨ 5 ≤ nonbareDegree E (v :: ((A ++ P) ++ X)) x

theorem Center11.eleven (C : Center11 E v A P X) : (A ++ P).length = 11 := by simp [C.nine,C.two]

theorem Center11.degree (C : Center11 E v A P X) (s : V) :
    (nbrs E (v :: ((A ++ P) ++ X)) s).length ≤ 12 := C.graph.degree_le_cap C.world s

/-- At most 93 ordinary exterior incidences, 36 additional bare
incidences at core vertices, and 22 at the two extras. -/
theorem Center11.cost_bound (C : Center11 E v A P X) : total X (cost E (A ++ P)) ≤ 151 := by
  let S := A ++ P
  have size : S.length = 11 := C.eleven
  have ordinary := total_le (xs := S) (fun s hs => exterior_degree S X (C.spokes s hs) (C.degree s))
  rw [total_add,total_const,size] at ordinary
  have core := total_le (xs := A) (fun a ha => core_bare S X (C.degree a) (C.coreNonbare a ha))
  rw [total_const,C.nine] at core
  have outer (p : V) (hp : p ∈ P) : (select X (Bare E p)).length ≤ 11 := by
    have deg := exterior_degree S X (C.spokes p (List.mem_append_right _ hp)) (C.degree p)
    have sub := select_mono (xs := X) (p := Bare E p) (q := E p) (fun _ b => b.1)
    change (select X (Bare E p)).length ≤ (nbrs E X p).length at sub
    omega
  have extra := total_le outer
  rw [total_const,C.two] at extra
  have eq := total_cost_by_anchor (E := E) C.graph.symm S X
  change _ = _ + total (A ++ P) (fun s => (select X (Bare E s)).length) at eq
  rw [total_append A P (fun s => (select X (Bare E s)).length)] at eq
  have link : 28 ≤ total S (fun a => (nbrs E S a).length) := C.link
  change total X (cost E S) ≤ 151
  omega

/-- The doubled pivots and the compatible outsiders must number at least
twelve in total. In particular an eleven-pivot center has a compatible outsider. -/
theorem pairs_plus_compatible (C : Center11 E v A P X) :
    12 ≤ (doubles E (A ++ P) X).length + (compatible E (A ++ P) X).length := by
  classical
  let S := A ++ P
  let load := fun s => total X (fun x => points E S x s)
  have row (x : V) (hx : x ∈ X) : 8 ≤ 2 * cost E S x + total S (points E S x) +
      2 * flag (Eligible E S x) := by
    have paid := charged_row C.graph (C.radius x hx)
    change 2 * (4 - cost E S x) ≤ total S (points E S x) + 2 * flag (Eligible E S x) at paid
    omega
  have demand := total_le row
  rw [total_const,C.outside,total_add,total_add,total_scale,total_scale,total_flag,
    total_swap X S (fun x s => points E S x s)] at demand
  change 49 * 8 ≤ 2 * total X (cost E S) + total S load + 2 * (compatible E S X).length at demand
  have cap (s : V) (hs : s ∈ S) : load s ≤ 6 + 2 * flag (Double E S X s) := by
    obtain ⟨high,low⟩ := pivot_capacity C.graph C.eleven hs
    by_cases h : Double E S X s
    · simpa [flag,h] using high
    · simpa [flag,h] using low h
  have supply := total_le cap
  rw [total_add,total_const,total_scale,total_flag] at supply
  change total S load ≤ S.length * 6 + 2 * (doubles E S X).length at supply
  have size : S.length = 11 := C.eleven
  have costMax : total X (cost E S) ≤ 151 := C.cost_bound
  change 12 ≤ (doubles E S X).length + (compatible E S X).length
  omega

/-- Distinct vertices count against distinct witnesses if each witness
can serve only one vertex. -/
private theorem length_by_witness {L M : List V} (nd : L.Nodup) (R : V → V → Prop)
    (cover : ∀ a ∈ L, ∃ w ∈ M, R a w)
    (unique : ∀ a ∈ L, ∀ b ∈ L, ∀ w ∈ M, R a w → R b w → a = b) : L.length ≤ M.length := by
  classical
  let pick := fun a => if h : a ∈ L then Classical.choose (cover a h) else a
  have spec {a : V} (ha : a ∈ L) : pick a ∈ M ∧ R a (pick a) := by
    simpa [pick,ha] using Classical.choose_spec (cover a ha)
  have ndMap : (L.map pick).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro a b ha hb ne eq
    exact ne (unique a ha b hb (pick b) (spec hb).1 (eq ▸ (spec ha).2) (spec hb).2)))
  have sub : L.map pick ⊆ M := by
    intro w hw; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw; exact (spec ha).1
  simpa using ndMap.length_le_of_subset sub

private theorem single_eligible (irr : ∀ a, ¬ E a a) {x s : V} (one : Single E S x s)
    (ordinary : ¬ Bare E x s) : Eligible E S x := by
  have only {a : V} (ha : a ∈ S) (xa : E x a) : a = s := one.2 a (mem_select.mpr ⟨ha,xa⟩)
  constructor
  · intro a ha xa
    obtain rfl := only ha xa
    exact Classical.byContradiction (fun no => ordinary ⟨xa,no⟩)
  · intro a ha b hb xa xb
    rw [only ha xa,only hb xb]; exact irr s

/-- Every doubled pivot without a pair of bare singletons uses a
compatible singleton unique to that pivot. -/
theorem pairs_le_bare_plus_compatible (G : Neighborhood E S X 12) :
    (doubles E S X).length ≤ (bareDoubles E S X).length + (compatible E S X).length := by
  classical
  let F := doubles E S X
  let B := bareDoubles E S X
  let W := compatible E S X
  let other := select F (fun s => ¬ BareDouble E S X s)
  have ndF : F.Nodup := G.distinct.sublist List.filter_sublist
  have nd : other.Nodup := ndF.sublist List.filter_sublist
  have cover (s : V) (hs : s ∈ other) : ∃ w ∈ W, Single E S w s := by
    obtain ⟨inF,no⟩ := mem_select.mp hs
    obtain ⟨x,hx,y,hy,ne,sx,sy⟩ := (mem_select.mp (show s ∈ F from inF)).2
    by_cases bx : Bare E x s
    · have by' : ¬ Bare E y s := fun by' => no ⟨x,hx,y,hy,ne,⟨sx,bx⟩,⟨sy,by'⟩⟩
      exact ⟨y,mem_select.mpr ⟨hy,single_eligible G.irr sy by'⟩,sy⟩
    · exact ⟨x,mem_select.mpr ⟨hx,single_eligible G.irr sx bx⟩,sx⟩
  have charged := length_by_witness nd (fun s w => Single E S w s) cover
    (fun a _ b _ _ _ sa sb => sb.2 a sa.1)
  have ndB : (select F (BareDouble E S X)).Nodup := ndF.sublist List.filter_sublist
  have sub : select F (BareDouble E S X) ⊆ B := by
    intro s hs; obtain ⟨f,b⟩ := mem_select.mp hs
    exact mem_select.mpr ⟨(mem_select.mp (show s ∈ F from f)).1,b⟩
  have bound := ndB.length_le_of_subset sub
  have split := length_split F (BareDouble E S X)
  change (select F (BareDouble E S X)).length + other.length = F.length at split
  change F.length ≤ B.length + W.length
  omega

theorem compatible_adjacent (G : Neighborhood E S X 12) (eleven : S.length = 11)
    {x y : V} (hx : x ∈ compatible E S X) (hy : y ∈ compatible E S X) (ne : x ≠ y) : E x y := by
  apply Classical.byContradiction; intro no
  obtain ⟨xX,okX⟩ := mem_select.mp hx
  obtain ⟨yX,okY⟩ := mem_select.mp hy
  have safeY := freeCons (E := E) G.symm G.irr G.safe okY
  have ok := eligibleCons (E := E) G.symm G.irr okX (fun e => False.elim (no e))
    (fun _ _ e => False.elim (no e))
  have nd : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
  have cap := G.cap _ nd (freeCons (E := E) G.symm G.irr safeY ok)
  simp [eleven] at cap

theorem compatible_at_most_three (G : Neighborhood E S X 12) (eleven : S.length = 11) :
    (compatible E S X).length ≤ 3 := by
  let W := compatible E S X
  have nd : W.Nodup := G.distinctOutside.sublist List.filter_sublist
  change W.length ≤ 3
  cases eq : W with
  | nil => simp
  | cons a tail =>
    have d : (a :: tail).Nodup := eq ▸ nd
    have ha : a ∈ W := by simp [eq]
    have mem {b : V} (h : b ∈ tail) : b ∈ W := by simp [eq,h]
    have edge {b : V} (h : b ∈ tail) : E a b :=
      compatible_adjacent G eleven ha (mem h) (fun same => (List.nodup_cons.mp d).1 (same ▸ h))
    have lim := at_most_two (List.nodup_cons.mp d).2 (fun b hb c hc e he bc be ce =>
      G.four (edge hb) (edge hc) (edge he)
        (compatible_adjacent G eleven (mem hb) (mem hc) bc)
        (compatible_adjacent G eleven (mem hb) (mem he) be)
        (compatible_adjacent G eleven (mem hc) (mem he) ce))
    simp only [List.length_cons]; omega

/-- To prevent a thirteenth vertex after a pivot is replaced by its two
bare singletons, a compatible outsider must have a bare edge to one of
them. Neither singleton meets any retained anchor. -/
theorem pair_blocks (G : Neighborhood E S X 12) (eleven : S.length = 11)
    {s x y w : V} (hs : s ∈ S) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (sx : Single E S x s) (bx : Bare E x s) (sy : Single E S y s) (by' : Bare E y s)
    (hw : w ∈ compatible E S X) : Bare E w x ∨ Bare E w y := by
  classical
  apply Classical.byContradiction; intro none
  obtain ⟨wX,okW⟩ := mem_select.mp hw
  let K := select S (· ≠ s)
  have keep {t : V} (ht : t ∈ K) : t ∈ S ∧ t ≠ s := mem_select.mp ht
  have safeK : Free E K := ⟨fun a ha b hb => G.safe.1 a (keep ha).1 b (keep hb).1,
    fun a ha b hb c hc => G.safe.2 a (keep ha).1 b (keep hb).1 c (keep hc).1⟩
  have wOK : Eligible E K w := ⟨fun t ht => okW.1 t (keep ht).1,
    fun a ha b hb => okW.2 a (keep ha).1 b (keep hb).1⟩
  have safeW := freeCons (E := E) G.symm G.irr safeK wOK
  have join {a : V} (one : Single E S a s) (ordinary : ¬ Bare E w a) : Eligible E (w :: K) a := by
    have miss (t : V) (ht : t ∈ K) : ¬ E a t := fun edge =>
      (keep ht).2 (one.2 t (mem_select.mpr ⟨(keep ht).1,edge⟩))
    have eligible : Eligible E K a := ⟨fun t ht e => False.elim (miss t ht e),
      fun t ht _ _ e => False.elim (miss t ht e)⟩
    apply eligibleCons (E := E) G.symm G.irr eligible
    · intro edge
      obtain ⟨t,wt,at'⟩ : ∃ t, E w t ∧ E a t := Classical.byContradiction (fun no => ordinary ⟨G.symm edge,no⟩)
      exact ⟨t,at',wt⟩
    · exact fun t ht _ edge => False.elim (miss t ht edge)
  have xy : ¬ E x y := fun edge => bx.2 ⟨y,edge,G.symm by'.1⟩
  have safeY := freeCons (E := E) G.symm G.irr safeW (join sy (fun b => none (.inr b)))
  have xOK := eligibleCons (E := E) G.symm G.irr (join sx (fun b => none (.inl b)))
    (fun e => False.elim (xy e)) (fun _ _ e => False.elim (xy e))
  have diff {a : V} (b : Bare E a s) : a ≠ w := fun eq => b.2 (eq ▸ okW.1 s hs (eq ▸ b.1))
  have out {a : V} (ha : a ∈ X) : a ∉ K := fun h => G.exterior _ ha (keep h).1
  have ndK : K.Nodup := G.distinct.sublist List.filter_sublist
  have nd : (x :: y :: w :: K).Nodup := by simp [ne,diff bx,diff by',out hx,out hy,out wX,ndK]
  have cap := G.cap _ nd (freeCons (E := E) G.symm G.irr safeY xOK)
  have len := select_omit_length G.distinct hs
  change K.length + 1 = S.length at len
  simp only [List.length_cons] at cap; omega

/-- A single bare pair can block at most two compatible outsiders,
since adjacent vertices cannot share a bare neighbor. -/
theorem compatible_at_most_two_of_bare_pair (G : Neighborhood E S X 12) (eleven : S.length = 11)
    {s : V} (hs : s ∈ S) (pair : BareDouble E S X s) : (compatible E S X).length ≤ 2 := by
  obtain ⟨x,hx,y,hy,ne,⟨sx,bx⟩,⟨sy,by'⟩⟩ := pair
  have nd : (compatible E S X).Nodup := G.distinctOutside.sublist List.filter_sublist
  have cover (w : V) (hw : w ∈ compatible E S X) : ∃ a ∈ [x,y], Bare E w a := by
    rcases pair_blocks G eleven hs hx hy ne sx bx sy by' hw with h | h
    · exact ⟨x,by simp,h⟩
    · exact ⟨y,by simp,h⟩
  have lim := length_by_witness nd (Bare E) cover (by
    intro a ha b hb t _ ba bb
    apply Classical.byContradiction; intro ab
    exact ba.2 ⟨b,compatible_adjacent G eleven ha hb ab,G.symm bb.1⟩)
  simpa using lim

/-- Each distinct bare pair costs a distinct bare neighbor of w.
A compatible w has a nonbare edge to the eleven by the radius-two
property, hence at least five nonbare neighbors in the minimal host. -/
theorem bare_pairs_at_most_seven (C : Center11 E v A P X) {w : V}
    (hw : w ∈ compatible E (A ++ P) X) : (bareDoubles E (A ++ P) X).length ≤ 7 := by
  let S := A ++ P
  let B := bareDoubles E S X
  let N := select X (Bare E w)
  obtain ⟨wX,ok⟩ := mem_select.mp hw
  obtain ⟨s,hs,ws⟩ := C.radius w wX
  have ordinary : ¬ Bare E w s := fun bare => bare.2 (ok.1 s hs ws)
  have five := (C.kinds w wX).resolve_left (fun pure =>
    ordinary (bare_symm (E := E) C.graph.symm (pure s (C.graph.symm ws))))
  have deg := C.degree w
  have split := bare_exterior_add_nonbare (E := E) (v := v) (s := w) S X
  have nd : B.Nodup := C.graph.distinct.sublist List.filter_sublist
  have cover (a : V) (ha : a ∈ B) : ∃ b ∈ N, Single E S b a := by
    obtain ⟨inside,x,hx,y,hy,xy,⟨sx,bx⟩,⟨sy,by'⟩⟩ := mem_select.mp ha
    rcases pair_blocks C.graph C.eleven inside hx hy xy sx bx sy by' hw with h | h
    · exact ⟨x,mem_select.mpr ⟨hx,h⟩,sx⟩
    · exact ⟨y,mem_select.mpr ⟨hy,h⟩,sy⟩
  have bound := length_by_witness nd (fun a b => Single E S b a) cover
    (fun a _ b _ _ _ sa sb => sb.2 a sa.1)
  change N.length + nonbareDegree E (v :: (S ++ X)) w ≤ (nbrs E (v :: (S ++ X)) w).length at split
  change 5 ≤ nonbareDegree E (v :: (S ++ X)) w at five
  change (nbrs E (v :: (S ++ X)) w).length ≤ 12 at deg
  change B.length ≤ 7; omega

theorem no_degree_eleven_center61 (C : Center11 E v A P X) : False := by
  let S := A ++ P
  let F := doubles E S X
  let B := bareDoubles E S X
  let W := compatible E S X
  have needed : 12 ≤ F.length + W.length := pairs_plus_compatible C
  have classified : F.length ≤ B.length + W.length := pairs_le_bare_plus_compatible C.graph
  have atMostThree : W.length ≤ 3 := compatible_at_most_three C.graph C.eleven
  have anyPair : B ≠ [] := by intro emp; simp [emp] at classified; omega
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil (l := B) anyPair
  obtain ⟨inside,pair⟩ := mem_select.mp hs
  have atMostTwo : W.length ≤ 2 := compatible_at_most_two_of_bare_pair C.graph C.eleven inside pair
  have atMostEleven : F.length ≤ 11 := by
    have sub : F.Sublist S := List.filter_sublist
    exact Nat.le_trans sub.length_le (Nat.le_of_eq C.eleven)
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil (l := W) (by intro emp; simp [emp] at needed; omega)
  have atMostSeven : B.length ≤ 7 := bare_pairs_at_most_seven C hw
  omega

/-- Positive graph theorem for the remaining exceptional order-61
center. Radius two and the nonbare-degree condition are the local
properties of the selected host. The safe-set cap, pair counts and
outsider configuration are all derived. -/
theorem free_thirteen_of_degree_eleven_center
    (adj : Fin 61 → Fin 61 → Prop) (symm : ∀ {a b}, adj a b → adj b a) (irr : ∀ a, ¬ adj a a)
    (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
    (center : Fin 61) (core extras exterior : List (Fin 61))
    (world : (center :: ((core ++ extras) ++ exterior)).Nodup)
    (nine : core.length = 9) (two : extras.length = 2) (outside : exterior.length = 49)
    (spokes : ∀ s ∈ core ++ extras, adj s center)
    (coreNonbare : ∀ s ∈ core, 8 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) s)
    (link : 28 ≤ total (core ++ extras) (fun s => (nbrs adj (core ++ extras) s).length))
    (radius : ∀ x ∈ exterior, ∃ s ∈ core ++ extras, adj x s)
    (kinds : ∀ x ∈ exterior, Pure adj x ∨
      5 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) x) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  apply Classical.byContradiction; intro no
  have G := neighborhood_under_no_thirteen (E := adj) symm irr four world spokes no
  exact no_degree_eleven_center61 (v := center) (A := core) (P := extras) (X := exterior)
    ⟨G,world,nine,two,outside,spokes,coreNonbare,link,radius,kinds⟩

/-- The numerical reduction's actual `Exceptional 61` predicate splits
into the two graph theorems. The supplied core-link edges contribute two
incidences each to the ambient link. -/
theorem free_thirteen_of_exceptional_center61
    (adj : Fin 61 → Fin 61 → Prop) (symm : ∀ {a b}, adj a b → adj b a) (irr : ∀ a, ¬ adj a a)
    (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
    (center : Fin 61) (core extras exterior : List (Fin 61))
    (world : (center :: ((core ++ extras) ++ exterior)).Nodup)
    (order : (center :: ((core ++ extras) ++ exterior)).length = 61)
    (linkEdges : Nat) (exceptional : Exceptional 61 ⟨core.length,(core ++ extras).length,linkEdges⟩)
    (linkIncidences : 2 * linkEdges ≤ total (core ++ extras) (fun s => (nbrs adj (core ++ extras) s).length))
    (spokes : ∀ s ∈ core ++ extras, adj s center)
    (coreNonbare : ∀ s ∈ core, 8 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) s)
    (coreSpoke : ∀ s ∈ core, ¬ Bare adj s center)
    (radius : ∀ x ∈ exterior, ∃ s ∈ core ++ extras, adj x s)
    (kinds : ∀ x ∈ extras ++ exterior, Pure adj x ∨
      5 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) x) :
    ∃ L : List (Fin 61), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  classical
  obtain ⟨nine,fourteen,casesD⟩ : core.length = 9 ∧ 14 ≤ linkEdges ∧
      ((core ++ extras).length = 11 ∨ (core ++ extras).length = 12) := by
    simpa [Exceptional] using exceptional
  have link : 28 ≤ total (core ++ extras) (fun s => (nbrs adj (core ++ extras) s).length) := by omega
  simp only [List.length_append,List.length_cons] at order casesD
  rcases casesD with eleven | twelve
  · exact free_thirteen_of_degree_eleven_center adj symm irr four center core extras exterior world
      nine (by omega) (by omega) spokes coreNonbare link radius (fun x hx => kinds x (List.mem_append_right _ hx))
  · apply Classical.byContradiction; intro no
    have G := neighborhood_under_no_thirteen (E := adj) symm irr four world spokes no
    exact no (Erdos151MixedCenter.free_thirteen_of_degree_twelve_center adj symm irr four center core
      extras exterior world nine (by omega) (by omega) spokes (fun s _ => G.degree_le_cap world s)
      coreNonbare link coreSpoke (fun x hx => kinds x (List.mem_append_left _ hx)))

end
end Erdos151ElevenCenter
end

section
/- The order-62 degree-twelve case in Exten298's Jump62-11-12.md
(PR 20460, comment 7248593190). The 49 outsiders leave one unit for
all exchange losses. A triangle at an extra spends at least one unit,
so two of the three extras must be pure. -/
namespace Erdos151Order62
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange Erdos151MixedCenter
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {v : V} {A P X T U : List V}

/-- The extra outsider raises the base cost from 168 to 172.
The ordinary-incidence and bare-incidence upper bound stays at 173. -/
theorem one_unit_budget (C : DegreeTwelveCenter E v A P X 49 T U) :
    let S := A ++ P
    let world := v :: (S ++ X)
    2 * total P (degreeGap E world) + total P (fun p => nonbareDegree E world p - 1) +
      excess E S X + nonexact E S X A + 2 * inactive E S X P ≤ 1 := by
  have upper := total_cost_with_nonbare_degrees_61 C.graph C.nine C.three C.spokes C.degree
    C.coreNonbare C.link
  have lower := loss_from_total_cost C.graph C.nine C.three
  dsimp only at lower upper ⊢
  rw [C.outside] at lower
  omega

/-- A triangle supplies two distinct nonbare neighbors at each of its vertices. -/
private theorem pure_of_nonbare_degree_le_one {world : List V}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (covers : ∀ x, x ∈ world) {p : V} (few : nonbareDegree E world p ≤ 1) :
    Pure E p := by
  intro y yp
  refine ⟨yp, ?_⟩
  rintro ⟨z,yz,pz⟩
  let ns := select world (fun x => E p x ∧ ¬ Bare E p x)
  have hy : y ∈ ns := mem_select.mpr ⟨covers y, symm yp, fun bare => bare.2 ⟨z,pz,yz⟩⟩
  have hz : z ∈ ns := mem_select.mpr ⟨covers z, pz, fun bare => bare.2 ⟨y,symm yp,symm yz⟩⟩
  have same : y = z := of_short (xs := ns) few hy hz
  exact irr z (same ▸ yz)

/-- Purity follows from the graph and the one-unit bound. -/
theorem two_pure_extras (C : DegreeTwelveCenter E v A P X 49 T U)
    (covers : ∀ x, x ∈ v :: ((A ++ P) ++ X)) : 2 ≤ (select P (Pure E)).length := by
  let world := v :: ((A ++ P) ++ X)
  have charge (p : V) : flag (¬ Pure E p) ≤ nonbareDegree E world p - 1 := by
    by_cases pure : Pure E p
    · simp [flag,pure]
    · have two : 2 ≤ nonbareDegree E world p := by
        apply Nat.le_of_not_gt
        intro few
        exact pure (pure_of_nonbare_degree_le_one (E := E) (world := world) (p := p)
          C.graph.symm C.graph.irr covers (by omega))
      simp only [flag,if_pos pure]
      omega
  have paid := total_le (xs := P) (fun p _ => charge p)
  rw [total_flag] at paid
  have budget := one_unit_budget C
  change 2 * total P (degreeGap E world) + total P (fun p => nonbareDegree E world p - 1) +
    excess E (A ++ P) X + nonexact E (A ++ P) X A + 2 * inactive E (A ++ P) X P ≤ 1 at budget
  have split := length_split P (Pure E)
  rw [C.three] at split
  omega

private theorem covers_fin {n : Nat} {world : List (Fin n)}
    (distinct : world.Nodup) (order : world.length = n) (x : Fin n) : x ∈ world := by
  apply Classical.byContradiction
  intro missing
  have nd := List.nodup_cons.mpr ⟨missing,distinct⟩
  have sub : x :: world ⊆ List.finRange n := fun y _ => List.mem_finRange y
  have bound := nd.length_le_of_subset sub
  simp only [List.length_cons,List.length_finRange,order] at bound
  omega

/-- Nine core spokes lie in triangles, the nine core neighbors each have
at least eight nonbare incident edges, and the twelve neighbors span at
least fourteen edges. These graph data force a safe set of thirteen. -/
theorem free_thirteen_of_degree_twelve_center62
    (adj : Fin 62 → Fin 62 → Prop) (symm : ∀ {a b}, adj a b → adj b a) (irr : ∀ a, ¬ adj a a)
    (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
    (center : Fin 62) (core extras exterior : List (Fin 62))
    (world : (center :: ((core ++ extras) ++ exterior)).Nodup)
    (nine : core.length = 9) (three : extras.length = 3) (outside : exterior.length = 49)
    (spokes : ∀ s ∈ core ++ extras, adj s center)
    (coreNonbare : ∀ s ∈ core, 8 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) s)
    (link : 28 ≤ total (core ++ extras) (fun s => (nbrs adj (core ++ extras) s).length))
    (coreSpoke : ∀ s ∈ core, ¬ Bare adj s center) :
    ∃ L : List (Fin 62), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  apply Classical.byContradiction
  intro no
  have twelve : (core ++ extras).length = 12 := by simp [nine,three]
  have G := neighborhood_of_no_thirteen (E := adj) symm irr four world twelve spokes no
  have C : DegreeTwelveCenter adj center core extras exterior 49 [] [] :=
    ⟨G,world,nine,three,outside,spokes,fun s _ => twelve ▸ G.degree_le_cap world s,
      coreNonbare,link,by simp,by simp,coreSpoke⟩
  have order : (center :: ((core ++ extras) ++ exterior)).length = 62 := by simp [nine,three,outside]
  have two := two_pure_extras C (covers_fin world order)
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (select extras (Pure adj)).length by omega)
  obtain ⟨inside,pure⟩ := mem_select.mp hp
  have budget := one_unit_budget C
  dsimp only at budget
  exact no_center_with_one_unit C (by omega) inside pure (by omega)

/-- Every case in the numerical reduction's Exceptional predicate now
has a graph-level safe-thirteen conclusion. Only the order-61 branch
uses the radius and nonbare-degree properties of the selected host. -/
theorem free_thirteen_of_exceptional_center {n : Nat}
    (adj : Fin n → Fin n → Prop) (symm : ∀ {a b}, adj a b → adj b a) (irr : ∀ a, ¬ adj a a)
    (four : ∀ {s x y b}, adj s x → adj s y → adj s b → adj x y → adj x b → ¬ adj y b)
    (center : Fin n) (core extras exterior : List (Fin n))
    (world : (center :: ((core ++ extras) ++ exterior)).Nodup)
    (order : (center :: ((core ++ extras) ++ exterior)).length = n)
    (linkEdges : Nat) (exceptional : Exceptional n ⟨core.length,(core ++ extras).length,linkEdges⟩)
    (linkIncidences : 2 * linkEdges ≤ total (core ++ extras) (fun s => (nbrs adj (core ++ extras) s).length))
    (spokes : ∀ s ∈ core ++ extras, adj s center)
    (coreNonbare : ∀ s ∈ core, 8 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) s)
    (coreSpoke : ∀ s ∈ core, ¬ Bare adj s center)
    (host61 : n = 61 →
      (∀ x ∈ exterior, ∃ s ∈ core ++ extras, adj x s) ∧
      (∀ x ∈ extras ++ exterior, Pure adj x ∨
        5 ≤ nonbareDegree adj (center :: ((core ++ extras) ++ exterior)) x)) :
    ∃ L : List (Fin n), L.Nodup ∧ L.length = 13 ∧ Free adj L := by
  have orders : n = 61 ∨ n = 62 := by
    rcases exceptional.2.2 with ⟨ord,_,_⟩ | ⟨ord,_⟩
    · exact .inr ord
    · exact .inl ord
  rcases orders with rfl | rfl
  · obtain ⟨radius,kinds⟩ := host61 rfl
    exact Erdos151ElevenCenter.free_thirteen_of_exceptional_center61 adj symm irr four center core extras
      exterior world order linkEdges exceptional linkIncidences spokes coreNonbare coreSpoke radius kinds
  · obtain ⟨nine,fourteen,twelve,_⟩ : core.length = 9 ∧ 14 ≤ linkEdges ∧
        (core ++ extras).length = 12 ∧ linkEdges = 14 := by simpa [Exceptional] using exceptional
    simp only [List.length_cons,List.length_append] at order twelve
    exact free_thirteen_of_degree_twelve_center62 adj symm irr four center core extras exterior world
      nine (by omega) (by omega) spokes coreNonbare (by omega) coreSpoke

end
end Erdos151Order62
end

section
/- The red-plus-bare construction and edge-minimal Ramsey core in the
global reduction of Exten298's Threshold13.md (PR 20460, comment 7248593190). -/
namespace Erdos151Global
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section

structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  irr : ∀ a, ¬ adj a a

namespace Graph
variable {V : Type}

def Sub (F G : Graph V) := ∀ ⦃a b⦄, F.adj a b → G.adj a b
def Triangle (G : Graph V) (a b c : V) := G.adj a b ∧ G.adj a c ∧ G.adj b c
def TriangleFree (G : Graph V) := ∀ ⦃a b c⦄, ¬ G.Triangle a b c
def FourFree (G : Graph V) :=
  ∀ ⦃s x y b⦄, G.adj s x → G.adj s y → G.adj s b → G.adj x y → G.adj x b → ¬ G.adj y b
def HasSafe (G : Graph V) (k : Nat) := ∃ l : List V, l.Nodup ∧ l.length = k ∧ Free G.adj l
def Independent (G : Graph V) (l : List V) := ∀ a ∈ l, ∀ b ∈ l, ¬ G.adj a b

/-- The independent-set consequence of H(n) ≥ k used by the core construction. -/
def RamseyThreshold (n k : Nat) := ∀ F : Graph (Fin n), F.TriangleFree →
  ∃ l : List (Fin n), l.Nodup ∧ l.length = k ∧ F.Independent l

def SameEdge (a b x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem SameEdge.flip {a b x y : V} (h : SameEdge a b x y) : SameEdge a b y x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [SameEdge]

def add (G : Graph V) (a b : V) (ne : a ≠ b) : Graph V where
  adj x y := G.adj x y ∨ SameEdge a b x y
  symm := fun h => h.elim (fun e => .inl (G.symm e)) (fun e => .inr e.flip)
  irr x h := by
    rcases h with old | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact G.irr x old
    · exact ne h
    · exact ne h.symm

def erase (G : Graph V) (a b : V) : Graph V where
  adj x y := G.adj x y ∧ ¬ SameEdge a b x y
  symm := fun h => ⟨G.symm h.1,fun eq => h.2 eq.flip⟩
  irr x h := G.irr x h.1

theorem triangle_of_add {G : Graph V} {a b : V} (ne : a ≠ b)
    (apart : ¬ ∃ z, G.adj a z ∧ G.adj b z) {x y z : V}
    (tri : (G.add a b ne).Triangle x y z) : G.Triangle x y z := by
  let F := G.add a b ne
  have old {s t w : V} (st : F.adj s t) (sw : F.adj s w) (tw : F.adj t w) : G.adj s t := by
    have disjoint (w : V) (aw : F.adj a w) (bw : F.adj b w) : False := by
      have wa : w ≠ a := fun eq => F.irr a (eq ▸ aw)
      have wb : w ≠ b := fun eq => F.irr b (eq ▸ bw)
      have recover {x : V} (xw : F.adj x w) : G.adj x w :=
        xw.resolve_right (fun h => h.elim (fun e => wb e.2) (fun e => wa e.2))
      exact apart ⟨w,recover aw,recover bw⟩
    rcases st with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact False.elim (disjoint w sw tw)
    · exact False.elim (disjoint w tw sw)
  exact ⟨old tri.1 tri.2.1 tri.2.2,old tri.2.1 tri.1 (F.symm tri.2.2),
    old tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩

structure Coloring (G : Graph V) where
  red : Graph V
  blue : Graph V
  edge : ∀ {x y}, G.adj x y ↔ red.adj x y ∨ blue.adj x y
  disjoint : ∀ {x y}, red.adj x y → ¬ blue.adj x y
  redFree : red.TriangleFree
  blueFree : blue.TriangleFree

def Coloring.swap {G : Graph V} (C : G.Coloring) : G.Coloring where
  red := C.blue
  blue := C.red
  edge := C.edge.trans Or.comm
  disjoint := fun hb hr => C.disjoint hr hb
  redFree := C.blueFree
  blueFree := C.redFree

def IsRamsey (G : Graph V) := ¬ Nonempty G.Coloring

/-- Including every bare edge in the red subgraph turns any independent
set returned by the triangle-free threshold into an ambient safe set. -/
theorem ramsey_of_counterexample {n k : Nat} (G : Graph (Fin n))
    (threshold : RamseyThreshold n k) (bad : ¬ G.HasSafe k) : G.IsRamsey := by
  rintro ⟨C⟩
  let F : Graph (Fin n) := {
    adj := fun x y => C.red.adj x y ∨ Bare G.adj x y
    symm := fun h => h.elim (fun r => .inl (C.red.symm r)) (fun b => .inr (bare_symm G.symm b))
    irr := fun x h => h.elim (C.red.irr x) (fun b => G.irr x b.1) }
  have sub : F.Sub G := fun ⦃_ _⦄ h => h.elim (fun r => C.edge.mpr (.inl r)) (fun b => b.1)
  have tf : F.TriangleFree := by
    intro x y z tri
    have red {a b w : Fin n} (ab : F.adj a b) (aw : F.adj a w) (bw : F.adj b w) : C.red.adj a b :=
      ab.resolve_right (fun bare => bare.2 ⟨w,sub aw,sub bw⟩)
    exact C.redFree ⟨red tri.1 tri.2.1 tri.2.2,red tri.2.1 tri.1 (F.symm tri.2.2),
      red tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩
  obtain ⟨l,nd,len,ind⟩ := threshold F tf
  apply bad
  refine ⟨l,nd,len,?_,?_⟩
  · intro a ha b hb ab
    apply Classical.byContradiction
    exact fun none => ind a ha b hb (.inr ⟨ab,none⟩)
  · have blue {a b : Fin n} (ha : a ∈ l) (hb : b ∈ l) (ab : G.adj a b) : C.blue.adj a b :=
      (C.edge.mp ab).resolve_left (fun red => ind a ha b hb (.inl red))
    intro a ha b hb c hc ab ac bc
    exact C.blueFree ⟨blue ha hb ab,blue ha hc ac,blue hb hc bc⟩

def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_pairs {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

def edgeCount {n : Nat} (G : Graph (Fin n)) : Nat :=
  (select (pairs (List.finRange n) (List.finRange n)) (fun e => G.adj e.1 e.2)).length

theorem strict_count {α : Type} {xs : List α} {P Q : α → Prop}
    (incl : ∀ x, P x → Q x) {w : α} (hw : w ∈ xs) (qw : Q w) (pw : ¬ P w) :
    (select xs P).length < (select xs Q).length := by
  have compare (x : α) : flag (P x) + flag (x = w) ≤ flag (Q x) := by
    by_cases eq : x = w
    · subst x; simp [flag,pw,qw]
    · by_cases p : P x
      · simp [flag,eq,p,incl x p]
      · simp [flag,eq,p]
  have allRows := total_le (xs := xs) (fun x _ => compare x)
  rw [total_add,total_flag,total_flag,total_flag] at allRows
  have pos := List.length_pos_of_mem (mem_select.mpr ⟨hw,rfl⟩ : w ∈ select xs (fun x => x = w))
  omega

theorem edgeCount_lt {n : Nat} {F G : Graph (Fin n)} (sub : F.Sub G)
    {a b : Fin n} (old : G.adj a b) (lost : ¬ F.adj a b) : F.edgeCount < G.edgeCount :=
  strict_count (fun _ h => sub h) (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) old lost

theorem minimize {α : Type} (P : α → Prop) (weight : α → Nat) {seed : α} (start : P seed) :
    ∃ a, P a ∧ ∀ b, P b → weight a ≤ weight b := by
  suffices find : ∀ (k : Nat) (a : α), P a → weight a = k →
      ∃ b, P b ∧ ∀ c, P c → weight b ≤ weight c by exact find _ seed start rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha hk
    by_cases next : ∃ b, P b ∧ weight b < k
    · obtain ⟨b,hb,lt⟩ := next
      exact ih _ lt b hb rfl
    · exact ⟨a,ha,fun b hb => Nat.le_of_not_gt (fun lt => next ⟨b,hb,hk ▸ lt⟩)⟩

def EdgeMinimal (C : Graph V) := C.IsRamsey ∧
  ∀ F : Graph V, F.Sub C → (∃ a b, C.adj a b ∧ ¬ F.adj a b) → Nonempty F.Coloring

theorem exists_minimal_core {n : Nat} (G : Graph (Fin n)) (ramsey : G.IsRamsey) :
    ∃ C : Graph (Fin n), C.Sub G ∧ C.EdgeMinimal := by
  let P := fun F : Graph (Fin n) => F.Sub G ∧ F.IsRamsey
  obtain ⟨C,hC,least⟩ := minimize P edgeCount (seed := G) ⟨fun ⦃_ _⦄ h => h,ramsey⟩
  refine ⟨C,hC.1,hC.2,?_⟩
  intro F sub missing
  obtain ⟨a,b,old,lost⟩ := missing
  apply Classical.byContradiction
  intro h
  exact (Nat.not_le_of_lt (edgeCount_lt sub old lost)) (least F ⟨fun ⦃_ _⦄ e => hC.1 (sub e),h⟩)

private def Coloring.extendRed {G : Graph V} {a b : V} (ab : G.adj a b)
    (C : (G.erase a b).Coloring) (apart : ¬ ∃ z, C.red.adj a z ∧ C.red.adj b z) : G.Coloring := by
  have ne : a ≠ b := fun eq => G.irr b (eq ▸ ab)
  have existing {x y : V} (e : SameEdge a b x y) : G.adj x y := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ab
    · exact G.symm ab
  refine ⟨C.red.add a b ne,C.blue,?_,?_,?_,C.blueFree⟩
  · intro x y
    constructor
    · intro xy
      by_cases eq : SameEdge a b x y
      · exact .inl (.inr eq)
      · exact (C.edge.mp ⟨xy,eq⟩).elim (fun r => .inl (.inl r)) Or.inr
    · rintro ((red | eq) | blue)
      · exact (C.edge.mpr (.inl red)).1
      · exact existing eq
      · exact (C.edge.mpr (.inr blue)).1
  · intro x y red blue
    exact red.elim (fun old => C.disjoint old blue) (C.edge.mpr (.inr blue)).2
  · exact fun ⦃_ _ _⦄ tri => C.redFree (triangle_of_add ne apart tri)

/-- A coloring after an edge deletion has both a red two-edge path and
a blue two-edge path connecting its endpoints. Their middle vertices differ. -/
theorem EdgeMinimal.two_triangles {C : Graph V} (minimal : C.EdgeMinimal) {a b : V} (ab : C.adj a b) :
    ∃ r s, r ≠ s ∧ (C.adj a r ∧ C.adj b r) ∧ (C.adj a s ∧ C.adj b s) := by
  have lost : ¬ (C.erase a b).adj a b := fun e => e.2 (.inl ⟨rfl,rfl⟩)
  obtain ⟨col⟩ := minimal.2 (C.erase a b) (fun ⦃_ _⦄ e => e.1) ⟨a,b,ab,lost⟩
  have path (colors : (C.erase a b).Coloring) : ∃ z, colors.red.adj a z ∧ colors.red.adj b z := by
    apply Classical.byContradiction
    exact fun none => minimal.1 ⟨colors.extendRed ab none⟩
  obtain ⟨r,ar,br⟩ := path col
  obtain ⟨s,as,bs⟩ := path col.swap
  exact ⟨r,s,fun eq => col.disjoint ar (eq ▸ as),
    ⟨(col.edge.mpr (.inl ar)).1,(col.edge.mpr (.inl br)).1⟩,
    ⟨(col.edge.mpr (.inr as)).1,(col.edge.mpr (.inr bs)).1⟩⟩

end Graph
end
end Erdos151Global
end

section
/- Choosing a counterexample with the two host properties used in the
order-61 exchange. This is the triangle-minimality argument in
Threshold13.md and Jump62-11-12.md, specialized to the local safe-set predicate. -/
namespace Erdos151Global.Graph
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {n : Nat}

def DiameterTwo (G : Graph V) :=
  ∀ a b, a ≠ b → ¬ G.adj a b → ∃ w, G.adj a w ∧ G.adj b w

def TriangleNeighbors (G : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => G.adj v x ∧ ¬ Bare G.adj v x)

def HostKinds (G : Graph (Fin n)) :=
  ∀ v, Pure G.adj v ∨ 5 ≤ (G.TriangleNeighbors v).length

def tripleList (n : Nat) :=
  pairs (List.finRange n) (pairs (List.finRange n) (List.finRange n))

def triangleCount (G : Graph (Fin n)) :=
  (select (tripleList n) (fun t => G.Triangle t.1 t.2.1 t.2.2)).length

private theorem four_of_triangles {F G : Graph V} (four : G.FourFree)
    (back : ∀ {a b c}, F.Triangle a b c → G.Triangle a b c) : F.FourFree := by
  intro a b c d ab ac ad bc bd cd
  have abc := back ⟨ab,ac,bc⟩
  have abd := back ⟨ab,ad,bd⟩
  have acd := back ⟨ac,ad,cd⟩
  exact four abc.1 abc.2.1 abd.2.1 abc.2.2 abd.2.2 acd.2.2

private theorem free_before_add {G : Graph V} {a b : V} (ne : a ≠ b)
    (apart : ¬ ∃ z, G.adj a z ∧ G.adj b z) {l : List V}
    (free : Free (G.add a b ne).adj l) : Free G.adj l := by
  constructor
  · intro x hx y hy xy
    obtain ⟨z,xz,yz⟩ := free.1 x hx y hy (.inl xy)
    exact ⟨z,(triangle_of_add ne apart ⟨.inl xy,xz,yz⟩).2⟩
  · intro x hx y hy z hz xy xz yz
    exact free.2 x hx y hy z hz (.inl xy) (.inl xz) (.inl yz)

def prune (G : Graph V) (v : V) (D : V → Prop) : Graph V where
  adj x y := G.adj x y ∧ ¬ (x = v ∧ D y) ∧ ¬ (y = v ∧ D x)
  symm := fun h => ⟨G.symm h.1,h.2.2,h.2.1⟩
  irr x h := G.irr x h.1

/-- Deleting the spokes to D leaves each affected triangle with a
surviving bare spoke. The last condition says that every link neighbor
of the other endpoint is on the deleted side. -/
private structure SpokeCut (G : Graph V) (v : V) (D : V → Prop) : Prop where
  nonbare : ∀ x, D x → G.adj v x ∧ ¬ Bare G.adj v x
  independent : ∀ {x y}, D x → D y → ¬ G.adj x y
  neighbors : ∀ {x y z}, D x → G.adj x y → G.adj v y → G.adj v z → G.adj y z → D z

private theorem free_before_prune {G : Graph V} {v : V} {D : V → Prop}
    (cut : SpokeCut G v D) {l : List V} (free : Free (G.prune v D).adj l) : Free G.adj l := by
  let F := G.prune v D
  have noBare {x y : V} (hx : x ∈ l) (hy : y ∈ l) (bare : Bare F.adj x y) : False :=
    bare.2 (free.1 x hx y hy bare.1)
  have blocked {x y : V} (dx : D x) (vy : G.adj v y) (xy : G.adj x y) : Bare F.adj v y := by
    have kept : ¬ D y := fun dy => cut.independent dx dy xy
    refine ⟨⟨vy,fun h => kept h.2,fun h => G.irr v (h.1 ▸ vy)⟩,?_⟩
    rintro ⟨z,vz,yz⟩
    exact vz.2.1 ⟨rfl,cut.neighbors dx xy vy vz.1 yz.1⟩
  have through {x y : V} (hv : v ∈ l) (hx : x ∈ l) (hy : y ∈ l)
      (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : False := by
    by_cases dx : D x
    · exact noBare hv hy (blocked dx vy xy)
    by_cases dy : D y
    · exact noBare hv hx (blocked dy vx (G.symm xy))
    have xv : x ≠ v := fun e => G.irr v (e ▸ vx)
    have yv : y ≠ v := fun e => G.irr v (e ▸ vy)
    exact free.2 v hv x hx y hy ⟨vx,fun h => dx h.2,fun h => xv h.1⟩
      ⟨vy,fun h => dy h.2,fun h => yv h.1⟩ ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
  constructor
  · intro a ha b hb ab
    apply Classical.byContradiction
    intro none
    have bare : Bare G.adj a b := ⟨ab,none⟩
    have kept : F.adj a b := by
      refine ⟨ab,?_,?_⟩
      · rintro ⟨rfl,db⟩
        exact (cut.nonbare _ db).2 bare
      · rintro ⟨rfl,da⟩
        exact (cut.nonbare _ da).2 (bare_symm G.symm bare)
    obtain ⟨z,az,bz⟩ := free.1 a ha b hb kept
    exact none ⟨z,az.1,bz.1⟩
  · intro a ha b hb c hc ab ac bc
    by_cases av : a = v
    · subst a; exact through ha hb hc ab ac bc
    by_cases bv : b = v
    · subst b; exact through hb ha hc (G.symm ab) bc ac
    by_cases cv : c = v
    · subst c; exact through hc ha hb (G.symm ac) (G.symm bc) ab
    have keep {x y : V} (xy : G.adj x y) (xv : x ≠ v) (yv : y ≠ v) : F.adj x y :=
      ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
    exact free.2 a ha b hb c hc (keep ab av bv) (keep ac av cv) (keep bc bv cv)

private theorem triangle_neighbor {G : Graph (Fin n)} {v x y : Fin n}
    (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : x ∈ G.TriangleNeighbors v :=
  mem_select.mpr ⟨List.mem_finRange x,vx,fun b => b.2 ⟨y,vy,xy⟩⟩

/-- A triangle-free link on at most four nonisolated vertices admits a
nonempty spoke cut. If it has a two-edge path, the neighbors of its middle
vertex form one side. Otherwise a single endpoint of any edge suffices. -/
private theorem small_spoke_cut {G : Graph (Fin n)} (four : G.FourFree) {v : Fin n}
    (impure : ¬ Pure G.adj v) (small : (G.TriangleNeighbors v).length ≤ 4) :
    ∃ (D : Fin n → Prop) (x y : Fin n), SpokeCut G v D ∧ D x ∧ G.Triangle v x y := by
  let T := G.TriangleNeighbors v
  have spoke {x : Fin n} (hx : x ∈ T) : G.adj v x ∧ ¬ Bare G.adj v x := (mem_select.mp hx).2
  have anyTri : ∃ x y, G.Triangle v x y := by
    apply Classical.byContradiction
    intro none
    apply impure
    intro x xv
    exact ⟨xv,fun ⟨y,xy,vy⟩ => none ⟨x,y,G.symm xv,vy,xy⟩⟩
  by_cases fork : ∃ t ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.adj t a ∧ G.adj t b
  · obtain ⟨t,ht,a,ha,b,hb,ab,ta,tb⟩ := fork
    let D := fun x => x ∈ T ∧ G.adj t x
    have independent {x y : Fin n} (dx : D x) (dy : D y) : ¬ G.adj x y :=
      four (spoke ht).1 (spoke dx.1).1 (spoke dy.1).1 dx.2 dy.2
    have rest {y z : Fin n} (hy : y ∈ T) (hz : z ∈ T)
        (ty : ¬ G.adj t y) (tz : ¬ G.adj t z) (yz : G.adj y z) : False := by
      have five : [t,a,b,y,z].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
        have irr := G.irr
        have zy := G.symm yz
        grind only [irr]
      have sub : [t,a,b,y,z] ⊆ T := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | no <;> first | assumption | contradiction
      have many := five.length_le_of_subset sub
      change 5 ≤ (G.TriangleNeighbors v).length at many
      omega
    refine ⟨D,a,t,⟨fun _ dx => spoke dx.1,fun dx dy => independent dx dy,?_⟩,
      ⟨ha,ta⟩,(spoke ha).1,(spoke ht).1,G.symm ta⟩
    intro x y z dx xy vy vz yz
    have hy : y ∈ T := triangle_neighbor vy vz yz
    have hz : z ∈ T := triangle_neighbor vz vy (G.symm yz)
    refine ⟨hz,Classical.byContradiction (fun tz => ?_)⟩
    exact rest hy hz (fun ty => independent dx ⟨hy,ty⟩ xy) tz yz
  · obtain ⟨x,y,vx,vy,xy⟩ := anyTri
    have hx := triangle_neighbor vx vy xy
    refine ⟨(· = x),x,y,⟨fun a eq => eq ▸ spoke hx,?_,?_⟩,rfl,vx,vy,xy⟩
    · rintro _ _ rfl rfl
      exact G.irr _
    · intro a b c eq ab vb vc bc
      subst a
      apply Classical.byContradiction
      intro ne
      exact fork ⟨b,triangle_neighbor vb vc bc,c,triangle_neighbor vc vb (G.symm bc),
        x,hx,ne,bc,G.symm ab⟩

private theorem kinds_of_minimal_triangles {k : Nat} {G : Graph (Fin n)} (four : G.FourFree)
    (bad : ¬ G.HasSafe k) (least : ∀ F : Graph (Fin n), F.FourFree → ¬ F.HasSafe k →
      G.triangleCount ≤ F.triangleCount) : G.HostKinds := by
  intro v
  by_cases pure : Pure G.adj v
  · exact .inl pure
  refine .inr (Nat.le_of_not_gt (fun lt => ?_))
  obtain ⟨D,x,y,cut,dx,tri⟩ := small_spoke_cut four pure (by omega)
  let F := G.prune v D
  have back {a b c : Fin n} (t : F.Triangle a b c) : G.Triangle a b c := ⟨t.1.1,t.2.1.1,t.2.2.1⟩
  have loss : ¬ F.Triangle v x y := fun t => t.1.2.1 ⟨rfl,dx⟩
  have fewer : F.triangleCount < G.triangleCount := strict_count (fun _ t => back t)
    (mem_pairs (List.mem_finRange v) (mem_pairs (List.mem_finRange x) (List.mem_finRange y))) tri loss
  exact (Nat.not_le_of_lt fewer) (least F (four_of_triangles four back)
    (fun ⟨l,nd,length,safe⟩ => bad ⟨l,nd,length,free_before_prune cut safe⟩))

/-- Any fixed-order counterexample supplies a host at the same order that
simultaneously has diameter at most two and zero or at least five nonbare
neighbors at every vertex. -/
theorem exists_selected_host {k : Nat} (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe k) :
    ∃ F : Graph (Fin n), F.FourFree ∧ ¬ F.HasSafe k ∧ F.DiameterTwo ∧ F.HostKinds := by
  let Bad := fun F : Graph (Fin n) => F.FourFree ∧ ¬ F.HasSafe k
  obtain ⟨M,hM,least⟩ := minimize Bad triangleCount (seed := G) ⟨four,bad⟩
  let optimal := fun F : Graph (Fin n) => Bad F ∧ F.triangleCount = M.triangleCount
  let cap := (pairs (List.finRange n) (List.finRange n)).length
  obtain ⟨F,hF,best⟩ := minimize optimal (fun H => cap - H.edgeCount) (seed := M) ⟨hM,rfl⟩
  have minF (H : Graph (Fin n)) (h4 : H.FourFree) (hb : ¬ H.HasSafe k) :
      F.triangleCount ≤ H.triangleCount := hF.2 ▸ least H ⟨h4,hb⟩
  refine ⟨F,hF.1.1,hF.1.2,?_,kinds_of_minimal_triangles hF.1.1 hF.1.2 minF⟩
  intro a b ne nonedge
  apply Classical.byContradiction
  intro apart
  let J := F.add a b ne
  have back {x y z : Fin n} (t : J.Triangle x y z) : F.Triangle x y z := triangle_of_add ne apart t
  have fwd {x y z : Fin n} (t : F.Triangle x y z) : J.Triangle x y z :=
    ⟨.inl t.1,.inl t.2.1,.inl t.2.2⟩
  have same : J.triangleCount = F.triangleCount :=
    Nat.le_antisymm (select_mono (fun _ t => back t)) (select_mono (fun _ t => fwd t))
  have hJ : optimal J := ⟨⟨four_of_triangles hF.1.1 back,
    fun ⟨l,nd,len,safe⟩ => hF.1.2 ⟨l,nd,len,free_before_add ne apart safe⟩⟩,same.trans hF.2⟩
  have compare := best J hJ
  have grew : F.edgeCount < J.edgeCount :=
    edgeCount_lt (fun ⦃_ _⦄ h => .inl h) (.inr (.inl ⟨rfl,rfl⟩) : J.adj a b) nonedge
  have limit : J.edgeCount ≤ cap := List.length_filter_le ..
  omega

end
end Erdos151Global.Graph
end

section
/- A triangle-free graph on seven vertices can be made bipartite by
deleting at most one edge. This supplies the local coloring extension
for the minimum-degree bound on a K4-free minimal Ramsey core. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}

def AlmostCut (G : Graph V) (L : List V) :=
  ∃ (side : V → Prop) (a b : V), ∀ x ∈ L, ∀ y ∈ L, G.adj x y →
    (side x ↔ side y) → SameEdge a b x y

private theorem exhaust {xs ys : List V} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (cap : ys.length ≤ xs.length) : ys ⊆ xs := by
  intro x hx
  apply Classical.byContradiction
  intro missing
  have longer := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
    (show x :: xs ⊆ ys by intro y hy; rcases List.mem_cons.mp hy with rfl | h; exact hx; exact sub h)
  simp only [List.length_cons] at longer
  omega

private def Fork (G : Graph V) (R : List V) :=
  ∃ m ∈ R, ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ G.adj m p ∧ G.adj m q

private theorem only_edge {G : Graph V} {R : List V} (cap : R.length ≤ 3)
    (noFork : ¬ Fork G R) (fallback : V) :
    ∃ a b, ∀ x ∈ R, ∀ y ∈ R, G.adj x y → SameEdge a b x y := by
  by_cases edge : ∃ a ∈ R, ∃ b ∈ R, G.adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := edge
    have unique {w x y : V} (hw : w ∈ R) (hx : x ∈ R) (hy : y ∈ R)
        (wx : G.adj w x) (wy : G.adj w y) : x = y :=
      Classical.byContradiction (fun ne => noFork ⟨w,hw,x,hx,y,hy,ne,wx,wy⟩)
    refine ⟨a,b,?_⟩
    intro x hx y hy xy
    by_cases xa : x = a
    · subst x; exact .inl ⟨rfl,unique ha hy hb xy ab⟩
    by_cases xb : x = b
    · subst x; exact .inr ⟨rfl,unique hb hy ha xy (G.symm ab)⟩
    have ne : a ≠ b := fun e => G.irr b (e ▸ ab)
    have nd : [x,a,b].Nodup := by simp [xa,xb,ne]
    have sub : [x,a,b] ⊆ R := by simp [List.cons_subset,hx,ha,hb]
    have member := exhaust nd sub (by simpa using cap) hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact False.elim (G.irr _ xy)
    · exact False.elim (xb (unique ha hx hb (G.symm xy) ab))
    · exact False.elim (xa (unique hb hx ha (G.symm xy) (G.symm ab)))
  · exact ⟨fallback,fallback,fun x hx y hy xy => False.elim (edge ⟨x,hx,y,hy,xy⟩)⟩

private theorem enough_degree {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length = 7)
    (diam : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ G.adj a b → ∃ w ∈ L, G.adj a w ∧ G.adj b w) :
    ∃ t ∈ L, 3 ≤ (nbrs G.adj L t).length := by
  apply Classical.byContradiction
  intro no
  have bound (t : V) (ht : t ∈ L) : (nbrs G.adj L t).length ≤ 2 :=
    Nat.le_of_not_gt (fun h => no ⟨t,ht,h⟩)
  obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < L.length by omega)
  let A := nbrs G.adj L t
  let rest := fun a => select (nbrs G.adj L a) (· ≠ t)
  have one (a : V) (ha : a ∈ A) : (rest a).length ≤ 1 := by
    obtain ⟨inside,ta⟩ := mem_select.mp ha
    have keep : t ∈ nbrs G.adj L a := mem_select.mpr ⟨ht,G.symm ta⟩
    have count := select_omit_length (nd.sublist List.filter_sublist) keep
    have two := bound a inside
    change (rest a).length + 1 = (nbrs G.adj L a).length at count
    omega
  have cover : L ⊆ t :: (A ++ A.flatMap rest) := by
    intro x hx
    by_cases eq : x = t
    · exact List.mem_cons.mpr (.inl eq)
    by_cases near : G.adj t x
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_select.mpr ⟨hx,near⟩))
    obtain ⟨w,hw,tw,xw⟩ := diam t ht x hx (Ne.symm eq) near
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨w,mem_select.mpr ⟨hw,tw⟩,mem_select.mpr ⟨mem_select.mpr ⟨hx,G.symm xw⟩,eq⟩⟩))
  have paths := total_le (xs := A) one
  rw [total_const] at paths
  have count := nd.length_le_of_subset cover
  simp only [List.length_cons,List.length_append,List.length_flatMap] at count
  change L.length ≤ A.length + total A (fun a => (rest a).length) + 1 at count
  have two : A.length ≤ 2 := bound t ht
  omega

/-- Vertices of L outside the closed neighborhood of t. -/
def linkRemainder (G : Graph V) (L : List V) (t : V) :=
  select (select L (fun x => ¬ G.adj t x)) (· ≠ t)

@[simp] theorem mem_linkRemainder {G : Graph V} {L : List V} {t x : V} :
    x ∈ G.linkRemainder L t ↔ x ∈ L ∧ ¬ G.adj t x ∧ x ≠ t := by
  simp [linkRemainder,and_assoc]

theorem neighbors_remainder_partition {G : Graph V} {L : List V} (nd : L.Nodup) {t : V} (ht : t ∈ L) :
    L.Perm (nbrs G.adj L t ++ (t :: G.linkRemainder L t)) := by
  have ndA : (nbrs G.adj L t).Nodup := nd.sublist List.filter_sublist
  have ndR : (G.linkRemainder L t).Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have ndT := List.nodup_cons.mpr ⟨fun h => (mem_linkRemainder.mp h).2.2 rfl,ndR⟩
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_append.mpr ⟨ndA,ndT,?_⟩)).mpr
  · intro x
    simp only [List.mem_append,List.mem_cons,mem_linkRemainder,nbrs,mem_select]
    by_cases eq : x = t
    · subst x; simp [ht]
    · by_cases near : G.adj t x <;> simp [eq,near]
  · rintro x hx _ hy rfl
    rcases List.mem_cons.mp hy with rfl | h
    · exact G.irr _ (mem_select.mp hx).2
    · exact (mem_linkRemainder.mp h).2.1 (mem_select.mp hx).2

/-- If the cut through the neighbors of t and the cut obtained by moving
the middle vertex of the path both fail, the middle vertex must have at
least two neighbors on the other side. -/
theorem path_of_no_almost_cut {G : Graph V} {L : List V} {t : V} (nd : L.Nodup)
    (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) (cap : (G.linkRemainder L t).length ≤ 3) :
    ∃ m p q, (G.linkRemainder L t).Perm [m,p,q] ∧ p ≠ q ∧ G.adj m p ∧ G.adj m q ∧
      2 ≤ (nbrs G.adj (nbrs G.adj L t) m).length := by
  let R := G.linkRemainder L t
  have memR {x} : x ∈ R ↔ x ∈ L ∧ ¬ G.adj t x ∧ x ≠ t := mem_linkRemainder
  have independent {x y : V} (tx : G.adj t x) (ty : G.adj t y) (xy : G.adj x y) : False :=
    tf ⟨tx,ty,xy⟩
  have fork : Fork G R := by
    apply Classical.byContradiction
    intro none
    obtain ⟨a,b,only⟩ := only_edge cap none t
    apply blocked
    refine ⟨G.adj t,a,b,?_⟩
    intro x hx y hy xy same
    by_cases tx : G.adj t x
    · exact False.elim (independent tx (same.mp tx) xy)
    have ty : ¬ G.adj t y := fun h => tx (same.mpr h)
    exact only x (memR.mpr ⟨hx,tx,fun e => ty (e ▸ xy)⟩)
      y (memR.mpr ⟨hy,ty,fun e => tx (e ▸ G.symm xy)⟩) xy
  obtain ⟨m,hm,p,hp,q,hq,pq,mp,mq⟩ := fork
  have ne₁ : m ≠ p := fun eq => G.irr p (eq ▸ mp)
  have ne₂ : m ≠ q := fun eq => G.irr q (eq ▸ mq)
  have triple : [m,p,q] ⊆ R := by simp [List.cons_subset,hm,hp,hq]
  have nd3 : [m,p,q].Nodup := by simp [ne₁,ne₂,pq]
  have cover := exhaust nd3 triple (by simpa using cap)
  have ndR : R.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  refine ⟨m,p,q,(List.perm_ext_iff_of_nodup ndR nd3).mpr (fun _ => ⟨fun h => cover h,fun h => triple h⟩),
    pq,mp,mq,?_⟩
  apply Nat.le_of_not_gt
  intro few
  let hits := nbrs G.adj (nbrs G.adj L t) m
  change hits.length < 2 at few
  have one : ∃ s, ∀ x ∈ L, G.adj t x → G.adj m x → x = s := by
    by_cases has : ∃ s, s ∈ hits
    · obtain ⟨s,hs⟩ := has
      exact ⟨s,fun _ hx tx mx => of_short (xs := hits) (by omega)
        (mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩) hs⟩
    · exact ⟨t,fun x hx tx mx => False.elim (has ⟨x,mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩⟩)⟩
  have left {x y : V} (hx : x ∈ L) (hy : y ∈ L) (xy : G.adj x y)
      (tx : ¬ G.adj t x) (ty : ¬ G.adj t y) (xm : x ≠ m) (ym : y ≠ m) : False := by
    have ix := cover (memR.mpr ⟨hx,tx,fun e => ty (e ▸ xy)⟩)
    have iy := cover (memR.mpr ⟨hy,ty,fun e => tx (e ▸ G.symm xy)⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ix iy
    rcases ix.resolve_left xm with rfl | rfl <;> rcases iy.resolve_left ym with rfl | rfl
    · exact G.irr _ xy
    · exact tf ⟨mp,mq,xy⟩
    · exact tf ⟨mq,mp,xy⟩
    · exact G.irr _ xy
  obtain ⟨s,only⟩ := one
  let side := fun x => G.adj t x ∨ x = m
  apply blocked
  refine ⟨side,m,s,?_⟩
  intro x hx y hy xy same
  by_cases sx : side x
  · have sy := same.mp sx
    rcases sx with tx | rfl <;> rcases sy with ty | rfl
    · exact False.elim (independent tx ty xy)
    · exact .inr ⟨only x hx tx (G.symm xy),rfl⟩
    · exact .inl ⟨rfl,only y hy ty xy⟩
    · exact False.elim (G.irr _ xy)
  · have sy : ¬ side y := fun h => sx (same.mpr h)
    exact False.elim (left hx hy xy (fun h => sx (.inl h)) (fun h => sy (.inl h))
      (fun h => sx (.inr h)) (fun h => sy (.inr h)))

private theorem almost_of_saturated {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length = 7)
    (tf : G.TriangleFree)
    (diam : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ G.adj a b → ∃ w ∈ L, G.adj a w ∧ G.adj b w) :
    G.AlmostCut L := by
  apply Classical.byContradiction
  intro blocked
  have pick : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length ∨
      (3 ≤ (nbrs G.adj L t).length ∧ ∀ z ∈ L, (nbrs G.adj L z).length ≤ 3) := by
    by_cases high : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length
    · obtain ⟨t,ht,deg⟩ := high
      exact ⟨t,ht,.inl deg⟩
    · obtain ⟨t,ht,deg⟩ := enough_degree nd size diam
      exact ⟨t,ht,.inr ⟨deg,fun z hz => Nat.le_of_not_gt (fun lt => high ⟨z,hz,lt⟩)⟩⟩
  obtain ⟨t,ht,deg⟩ := pick
  have partition := (neighbors_remainder_partition (G := G) nd ht).length_eq
  simp only [List.length_append,List.length_cons] at partition
  have small : (G.linkRemainder L t).length ≤ 3 := by rcases deg with h | ⟨h,_⟩ <;> omega
  obtain ⟨m,p,q,perm,pq,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked small
  have three : (G.linkRemainder L t).length = 3 := perm.length_eq
  rcases deg with high | ⟨_,low⟩
  · omega
  have members : [m,p,q] ⊆ G.linkRemainder L t := perm.symm.subset
  have hm := mem_linkRemainder.mp (members (by simp : m ∈ [m,p,q]))
  have hp := mem_linkRemainder.mp (members (by simp : p ∈ [m,p,q]))
  have hq := mem_linkRemainder.mp (members (by simp : q ∈ [m,p,q]))
  let H := nbrs G.adj (nbrs G.adj L t) m
  have ndH : H.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have off {x} (hx : ¬ G.adj t x) : x ∉ H := fun h => hx (mem_select.mp (mem_select.mp h).1).2
  have nd4 : (p :: q :: H).Nodup := by simp [pq,off hp.2.1,off hq.2.1,ndH]
  have sub : p :: q :: H ⊆ nbrs G.adj L m := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hp.1,mp⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hq.1,mq⟩
    exact mem_select.mpr ⟨(mem_select.mp (mem_select.mp hx).1).1,(mem_select.mp hx).2⟩
  have much := nd4.length_le_of_subset sub
  simp only [List.length_cons] at much
  have bound := low m hm.1
  change 2 ≤ H.length at hits
  omega

/-- Saturate the induced graph within these seven vertices. A saturated
triangle-free graph has a common neighbor for each missing edge. -/
theorem almost_cut_seven (G : Graph (Fin n)) {L : List (Fin n)} (nd : L.Nodup) (size : L.length = 7)
    (tf : G.TriangleFree) (inside : ∀ {x y}, G.adj x y → x ∈ L ∧ y ∈ L) : G.AlmostCut L := by
  let ok := fun F : Graph (Fin n) => G.Sub F ∧ F.TriangleFree ∧
    ∀ ⦃x y⦄, F.adj x y → x ∈ L ∧ y ∈ L
  let cap := (pairs (List.finRange n) (List.finRange n)).length
  obtain ⟨F,hF,best⟩ := minimize ok (fun F => cap - F.edgeCount) (seed := G)
    ⟨fun ⦃_ _⦄ e => e,tf,fun ⦃_ _⦄ e => inside e⟩
  have diam (a : Fin n) (ha : a ∈ L) (b : Fin n) (hb : b ∈ L) (ne : a ≠ b) (miss : ¬ F.adj a b) :
      ∃ w ∈ L, F.adj a w ∧ F.adj b w := by
    apply Classical.byContradiction
    intro none
    have apart : ¬ ∃ w, F.adj a w ∧ F.adj b w :=
      fun ⟨w,aw,bw⟩ => none ⟨w,(hF.2.2 aw).2,aw,bw⟩
    let J := F.add a b ne
    have keep : ok J := by
      refine ⟨fun ⦃_ _⦄ h => .inl (hF.1 h),fun ⦃_ _ _⦄ tri => hF.2.1 (triangle_of_add ne apart tri),?_⟩
      intro x y h
      rcases h with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hF.2.2 old
      · exact ⟨ha,hb⟩
      · exact ⟨hb,ha⟩
    have more := edgeCount_lt (F := F) (G := J) (fun ⦃_ _⦄ e => .inl e) (.inr (.inl ⟨rfl,rfl⟩)) miss
    have bound : J.edgeCount ≤ cap := List.length_filter_le ..
    have opt := best J keep
    omega
  obtain ⟨side,a,b,cut⟩ := almost_of_saturated nd size hF.2.1 diam
  exact ⟨side,a,b,fun x hx y hy e same => cut x hx y hy (hF.1 e) same⟩

end
end Erdos151Global.Graph
end

section
/- The eight-vertex link bound from Exten298's EightRegularCore.md.
An eight-vertex triangle-free graph with no bipartition having at most
one internal edge has degree sum at most 24. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type}

/-- Count ordered adjacent pairs with their endpoints in A and B respectively. -/
private def incidences (G : Graph V) (A B : List V) :=
  total A (fun a => total B (fun b => flag (G.adj a b)))

private theorem incidences_comm (G : Graph V) (A B : List V) :
    incidences G A B = incidences G B A := by
  unfold incidences
  rw [total_swap]
  apply total_eq
  intro b _
  apply total_eq
  intro a _
  rw [show (G.adj a b) = (G.adj b a) from propext ⟨G.symm,G.symm⟩]

/-- Each edge across the partition contributes twice to the degree sum. -/
private theorem degree_sum_partition (G : Graph V) {L A B : List V} (part : L.Perm (A ++ B)) :
    total L (fun x => (nbrs G.adj L x).length) =
      incidences G A A + 2 * incidences G A B + incidences G B B := by
  have split (X Y Z : List V) : incidences G X (Y ++ Z) = incidences G X Y + incidences G X Z := by
    rw [incidences_comm G X (Y ++ Z),incidences_comm G X Y,incidences_comm G X Z]
    exact total_append ..
  have permute (X : List V) : incidences G L X = incidences G (A ++ B) X :=
    (part.map (fun a => total X (fun b => flag (G.adj a b)))).sum_nat
  calc
    _ = incidences G L L := total_eq (fun x _ => (total_flag L (G.adj x)).symm)
    _ = incidences G (A ++ B) L := permute L
    _ = incidences G L (A ++ B) := incidences_comm G _ _
    _ = incidences G (A ++ B) (A ++ B) := permute _
    _ = incidences G A (A ++ B) + incidences G B (A ++ B) := total_append ..
    _ = _ := by rw [split,split,incidences_comm G B A]; omega

private theorem no_internal_incidences {G : Graph V} {A : List V}
    (indep : G.Independent A) : incidences G A A = 0 := by
  have row (a : V) (ha : a ∈ A) : total A (fun b => flag (G.adj a b)) = 0 := by
    have zero := total_eq (xs := A) (f := fun b => flag (G.adj a b)) (g := fun _ => 0)
      (fun b hb => by simp [flag,indep a ha b hb])
    simpa only [total_const,Nat.mul_zero] using zero
  exact (total_eq row).trans (by simp [total_const])

/-- A member of A joined to the middle of the path misses both ends.
Each remaining member can meet at most the two ends. -/
private theorem path_cross_count {G : Graph V} {A : List V} {t m p q : V}
    (tf : G.TriangleFree) (neighbors : ∀ a ∈ A, G.adj t a) (mp : G.adj m p) (mq : G.adj m q) :
    incidences G A [t,m,p,q] + (nbrs G.adj A m).length ≤ A.length * 3 := by
  have row (a : V) (ha : a ∈ A) :
      total [t,m,p,q] (fun x => flag (G.adj a x)) + flag (G.adj m a) ≤ 3 := by
    have at' := G.symm (neighbors a ha)
    by_cases ma : G.adj m a
    · have ap : ¬ G.adj a p := fun e => tf ⟨ma,mp,e⟩
      have aq : ¬ G.adj a q := fun e => tf ⟨ma,mq,e⟩
      simp [flag,at',G.symm ma,ap,aq,ma]
    · have am : ¬ G.adj a m := fun e => ma (G.symm e)
      by_cases ap : G.adj a p <;> by_cases aq : G.adj a q <;> simp [flag,at',am,ap,aq,ma]
  have count := total_le (xs := A) row
  rw [total_add,total_flag,total_const] at count
  exact count

/-- The degree sum of an eight-vertex triangle-free graph whose every
bipartition leaves at least two internal edges is at most twenty-four. -/
theorem degree_sum_le_twenty_four {G : Graph V} {L : List V} (nd : L.Nodup)
    (eight : L.length = 8) (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) :
    total L (fun x => (nbrs G.adj L x).length) ≤ 24 := by
  by_cases high : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length
  case neg =>
    have bound := total_le (xs := L) (f := fun x => (nbrs G.adj L x).length) (g := fun _ => 3)
      (fun x hx => Nat.le_of_not_gt (fun large => high ⟨x,hx,large⟩))
    simpa only [total_const,eight] using bound
  case pos =>
    obtain ⟨t,ht,high⟩ := high
    let A := nbrs G.adj L t
    have partition := neighbors_remainder_partition (G := G) nd ht
    have size := partition.length_eq
    simp only [List.length_append,List.length_cons] at size
    obtain ⟨m,p,q,path,_,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked
      (show (G.linkRemainder L t).length ≤ 3 by omega)
    have three : (G.linkRemainder L t).length = 3 := path.length_eq
    have four : A.length = 4 := by change (nbrs G.adj L t).length = 4; omega
    have part : L.Perm (A ++ [t,m,p,q]) := partition.trans (List.Perm.append_left A (path.cons t))
    have inR := path.symm.subset
    have tm := (mem_linkRemainder.mp (inR (by simp : m ∈ [m,p,q]))).2.1
    have tp := (mem_linkRemainder.mp (inR (by simp : p ∈ [m,p,q]))).2.1
    have tq := (mem_linkRemainder.mp (inR (by simp : q ∈ [m,p,q]))).2.1
    have pq : ¬ G.adj p q := fun e => tf ⟨mp,mq,e⟩
    have reverse {x y : V} (no : ¬ G.adj x y) : ¬ G.adj y x := fun e => no (G.symm e)
    have internal : incidences G [t,m,p,q] [t,m,p,q] = 4 := by
      simp [incidences,flag,G.irr,tm,tp,tq,reverse tm,reverse tp,reverse tq,
        mp,mq,G.symm mp,G.symm mq,pq,reverse pq]
    have indep : G.Independent A := fun x hx y hy xy =>
      tf ⟨(mem_select.mp hx).2,(mem_select.mp hy).2,xy⟩
    have cross := path_cross_count (A := A) tf (fun _ h => (mem_select.mp h).2) mp mq
    change 2 ≤ (nbrs G.adj A m).length at hits
    have sum := degree_sum_partition G part
    rw [no_internal_incidences indep,internal] at sum
    omega

end
end Erdos151Global.Graph
end

section
/- The minimum-degree-eight theorem for a K4-free edge-minimal triangle-Ramsey
core, in the range needed by H3. The proof extends a coloring over a
vertex using the almost-bipartite seven-vertex link. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}

private def fromCover (G R B : Graph V) (tfR : R.TriangleFree) (tfB : B.TriangleFree)
    (edge : ∀ {x y}, G.adj x y ↔ R.adj x y ∨ B.adj x y) : G.Coloring := by
  let B' : Graph V := { adj := fun x y => B.adj x y ∧ ¬ R.adj x y
                        symm := fun h => ⟨B.symm h.1,fun r => h.2 (R.symm r)⟩
                        irr := fun x h => B.irr x h.1 }
  refine ⟨R,B',?_,fun r b => b.2 r,tfR,fun ⦃_ _ _⦄ tri => tfB ⟨tri.1.1,tri.2.1.1,tri.2.2.1⟩⟩
  intro x y
  refine edge.trans ⟨?_,fun h => h.elim Or.inl (fun b => .inr b.1)⟩
  intro h
  by_cases r : R.adj x y
  · exact .inl r
  · exact .inr ⟨h.resolve_left r,r⟩

private def attach (H G : Graph V) (v : V) (red : V → Prop) : Graph V where
  adj x y := H.adj x y ∨ (x = v ∧ G.adj v y ∧ red y) ∨ (y = v ∧ G.adj v x ∧ red x)
  symm := fun h => h.elim (fun e => .inl (H.symm e)) (fun e => .inr e.symm)
  irr x h := by
    rcases h with old | ⟨rfl,vx,_⟩ | ⟨rfl,vx,_⟩
    · exact H.irr x old
    · exact G.irr _ vx
    · exact G.irr _ vx

private theorem tf_attach {G H : Graph V} {v : V} {red : V → Prop} (tf : H.TriangleFree)
    (isolated : ∀ x, ¬ H.adj v x)
    (ok : ∀ {x y}, G.adj v x → G.adj v y → red x → red y → ¬ H.adj x y) :
    (attach H G v red).TriangleFree := by
  let F := attach H G v red
  have spoke {x} (h : F.adj v x) : G.adj v x ∧ red x := by
    rcases h with old | ⟨_,ok⟩ | ⟨_,vv,_⟩
    · exact False.elim (isolated _ old)
    · exact ok
    · exact False.elim (G.irr v vv)
  have old {x y} (xy : F.adj x y) (xv : x ≠ v) (yv : y ≠ v) : H.adj x y :=
    xy.resolve_right (fun h => h.elim (fun e => xv e.1) (fun e => yv e.1))
  have atV {x y} (vx : F.adj v x) (vy : F.adj v y) (xy : F.adj x y) : False :=
    ok (spoke vx).1 (spoke vy).1 (spoke vx).2 (spoke vy).2
      (old xy (fun e => F.irr v (e ▸ vx)) (fun e => F.irr v (e ▸ vy)))
  intro a b c tri
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases av : a = v
  · subst a; exact atV ab ac bc
  by_cases bv : b = v
  · subst b; exact atV (F.symm ab) bc ac
  by_cases cv : c = v
  · subst c; exact atV (F.symm ac) (F.symm bc) ab
  exact tf ⟨old ab av bv,old ac av cv,old bc bv cv⟩

private theorem extend_over_cut {G : Graph V} {v : V}
    (col : (G.prune v (fun _ => True)).Coloring) (side : V → Prop) (a b : V)
    (cut : ∀ {x y}, G.adj v x → G.adj v y → G.adj x y →
      (side x ↔ side y) → SameEdge a b x y) : Nonempty G.Coloring := by
  classical
  let red := fun x => (side x ↔ side a) ↔ ¬ col.red.adj a b
  have parity {x y} (eq : red x ↔ red y) : side x ↔ side y := by
    change (((side x ↔ side a) ↔ ¬ col.red.adj a b) ↔ ((side y ↔ side a) ↔ ¬ col.red.adj a b)) at eq
    grind only
  have redOk {x y} (vx : G.adj v x) (vy : G.adj v y) (rx : red x) (ry : red y) (xy : col.red.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inl xy)).1 (parity ⟨fun _ => ry,fun _ => rx⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rx.mp Iff.rfl xy
    · exact ry.mp Iff.rfl (col.red.symm xy)
  have blueOk {x y} (vx : G.adj v x) (vy : G.adj v y) (bx : ¬ red x) (by' : ¬ red y) (xy : col.blue.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inr xy)).1
      (parity ⟨fun r => False.elim (bx r),fun r => False.elim (by' r)⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bx ⟨fun _ r => col.disjoint r xy,fun _ => Iff.rfl⟩
    · exact by' ⟨fun _ r => col.disjoint r (col.blue.symm xy),fun _ => Iff.rfl⟩
  have oldIso {x} (edge : (G.prune v (fun _ => True)).adj v x) : False := edge.2.1 ⟨rfl,trivial⟩
  let R := attach col.red G v red
  let B := attach col.blue G v (fun x => ¬ red x)
  refine ⟨fromCover G R B (tf_attach col.redFree (fun _ h => oldIso (col.edge.mpr (.inl h))) redOk)
    (tf_attach col.blueFree (fun _ h => oldIso (col.edge.mpr (.inr h))) blueOk) ?_⟩
  intro x y
  constructor
  · intro xy
    by_cases xv : x = v
    · subst x
      by_cases h : red y
      · exact .inl (.inr (.inl ⟨rfl,xy,h⟩))
      · exact .inr (.inr (.inl ⟨rfl,xy,h⟩))
    by_cases yv : y = v
    · subst y
      by_cases h : red x
      · exact .inl (.inr (.inr ⟨rfl,G.symm xy,h⟩))
      · exact .inr (.inr (.inr ⟨rfl,G.symm xy,h⟩))
    have kept : (G.prune v (fun _ => True)).adj x y := ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
    exact (col.edge.mp kept).elim (fun r => .inl (.inl r)) (fun b => .inr (.inl b))
  · rintro ((old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩) | (old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩))
    · exact (col.edge.mpr (.inl old)).1
    · exact e
    · exact G.symm e
    · exact (col.edge.mpr (.inr old)).1
    · exact e
    · exact G.symm e

/-- Edges of the graph induced by the neighbors of v, on the original vertex type. -/
def link (G : Graph V) (v : V) : Graph V where
  adj x y := G.adj v x ∧ G.adj v y ∧ G.adj x y
  symm := fun h => ⟨h.2.1,h.1,G.symm h.2.2⟩
  irr x h := G.irr x h.2.2

theorem triangleFree_link {G : Graph V} (four : G.FourFree) (v : V) : (G.link v).TriangleFree :=
  fun ⦃_ _ _⦄ tri => four tri.1.1 tri.1.2.1 tri.2.1.2.1 tri.1.2.2 tri.2.1.2.2 tri.2.2.2.2

/-- An almost-bipartite link would extend a coloring after deleting all spokes. -/
theorem EdgeMinimal.no_almost_cut_link {G : Graph V} (minimal : G.EdgeMinimal) {v : V}
    (active : ∃ w, G.adj v w) {L : List V} (inL : ∀ {x}, G.adj v x → x ∈ L) :
    ¬ (G.link v).AlmostCut L := by
  rintro ⟨side,a,b,cut⟩
  obtain ⟨w,vw⟩ := active
  obtain ⟨col⟩ := minimal.2 (G.prune v (fun _ => True)) (fun ⦃_ _⦄ e => e.1)
    ⟨v,w,vw,fun e => e.2.1 ⟨rfl,trivial⟩⟩
  exact minimal.1 (extend_over_cut col side a b
    (fun vx vy xy same => cut _ (inL vx) _ (inL vy) ⟨vx,vy,xy⟩ same))

theorem EdgeMinimal.degree_at_least_eight {G : Graph (Fin n)} (minimal : G.EdgeMinimal)
    (four : G.FourFree) (order : 7 ≤ n) {v : Fin n} (active : ∃ w, G.adj v w) :
    8 ≤ (nbrs G.adj (List.finRange n) v).length := by
  apply Nat.le_of_not_gt
  intro small
  let A := nbrs G.adj (List.finRange n) v
  change A.length < 8 at small
  let rest := select (List.finRange n) (fun x => ¬ G.adj v x)
  let L := A ++ rest.take (7 - A.length)
  have sizeA : A.length ≤ 7 := by omega
  have both := length_split (List.finRange n) (G.adj v)
  change A.length + rest.length = _ at both
  rw [List.length_finRange] at both
  have size : L.length = 7 := by
    simp only [L,List.length_append,List.length_take,Nat.min_eq_left (show 7-A.length ≤ rest.length by omega)]
    omega
  have ndA : A.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have ndRest : rest.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have nd : L.Nodup := List.nodup_append.mpr ⟨ndA,ndRest.sublist (List.take_sublist ..),by
    rintro x hx _ hy rfl
    exact (mem_select.mp (List.mem_of_mem_take hy)).2 (mem_select.mp hx).2⟩
  have inL {x} (vx : G.adj v x) : x ∈ L := List.mem_append_left _ (mem_select.mpr ⟨List.mem_finRange x,vx⟩)
  exact minimal.no_almost_cut_link active inL
    (almost_cut_seven (G.link v) nd size (triangleFree_link four v) (fun h => ⟨inL h.1,inL h.2.1⟩))

end
end Erdos151Global.Graph
end

section
/- The exceptional-center theorem applied to the actual center, links
and complement of an embedded Ramsey core. -/
namespace Erdos151Global.Graph
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange Erdos151Order62
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}

def neighbors (G : Graph (Fin n)) (v : Fin n) := nbrs G.adj (List.finRange n) v
def extras (F C : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => F.adj v x ∧ ¬ C.adj v x)
def exterior (F : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => x ≠ v ∧ ¬ F.adj v x)
def anchors (F C : Graph (Fin n)) (v : Fin n) := C.neighbors v ++ F.extras C v
def world (F C : Graph (Fin n)) (v : Fin n) := v :: (F.anchors C v ++ F.exterior v)

@[simp] theorem mem_neighbors {G : Graph (Fin n)} {v x : Fin n} :
    x ∈ G.neighbors v ↔ G.adj v x := by simp [neighbors,nbrs,List.mem_finRange]

@[simp] theorem mem_extras {v x : Fin n} :
    x ∈ F.extras C v ↔ F.adj v x ∧ ¬ C.adj v x := by simp [extras,List.mem_finRange]

@[simp] theorem mem_exterior {v x : Fin n} :
    x ∈ F.exterior v ↔ x ≠ v ∧ ¬ F.adj v x := by simp [exterior,List.mem_finRange]

theorem mem_anchors (sub : C.Sub F) {v x : Fin n} : x ∈ F.anchors C v ↔ F.adj v x := by
  simp only [anchors,List.mem_append,mem_neighbors,mem_extras]
  exact ⟨fun h => h.elim (fun e => sub e) And.left,fun e => by
    by_cases c : C.adj v x
    · exact .inl c
    · exact .inr ⟨e,c⟩⟩

theorem world_covers (sub : C.Sub F) (v x : Fin n) : x ∈ F.world C v := by
  by_cases eq : x = v
  · simp [world,eq]
  by_cases adj : F.adj v x
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((mem_anchors sub).mpr adj))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_exterior.mpr ⟨eq,adj⟩))

theorem world_nodup (sub : C.Sub F) (v : Fin n) : (F.world C v).Nodup := by
  have core : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have extra : (F.extras C v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have out : (F.exterior v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have split : (F.anchors C v).Nodup := List.nodup_append.mpr ⟨core,extra,by
    rintro x hx _ hy rfl
    exact (mem_extras.mp hy).2 (mem_neighbors.mp hx)⟩
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_append.mpr ⟨split,out,?_⟩⟩
  · intro hv
    rcases List.mem_append.mp hv with h | h
    · exact F.irr v ((mem_anchors sub).mp h)
    · exact (mem_exterior.mp h).1 rfl
  · rintro x hx _ hy rfl
    exact (mem_exterior.mp hy).2 ((mem_anchors sub).mp hx)

theorem world_order (sub : C.Sub F) (v : Fin n) : (F.world C v).length = n := by
  have upper := (world_nodup sub v).length_le_of_subset (fun x _ => List.mem_finRange x)
  have lower := (List.nodup_finRange n).length_le_of_subset (fun x _ => world_covers sub v x)
  simp only [List.length_finRange] at upper lower
  omega

/-- Each edge of the core link is counted once using the order on its endpoints. -/
def linkEdges (C : Graph (Fin n)) (v : Fin n) :=
  total (C.neighbors v) (fun a => (select (C.neighbors v) (fun b => a < b ∧ C.adj a b)).length)

theorem link_double_count (C : Graph (Fin n)) (v : Fin n) :
    2 * C.linkEdges v = total (C.neighbors v) (fun a => (nbrs C.adj (C.neighbors v) a).length) := by
  let ns := C.neighbors v
  let up := fun (a b : Fin n) => flag (a < b ∧ C.adj a b)
  have split (a b : Fin n) : flag (C.adj a b) = up a b + up b a := by
    by_cases e : C.adj a b
    · have ne : a ≠ b := fun eq => C.irr b (eq ▸ e)
      by_cases lt : a < b
      · simp [up,flag,e,lt,show ¬ b < a by omega]
      · simp [up,flag,e,C.symm e,lt,show b < a by omega]
    · have back : ¬ C.adj b a := fun h => e (C.symm h)
      simp [up,flag,e,back]
  have row (a : Fin n) : (nbrs C.adj ns a).length = total ns (up a) + total ns (fun b => up b a) := by
    rw [← total_add]
    exact (total_flag ns (C.adj a)).symm.trans (total_eq (fun b _ => split a b))
  have count := total_eq (xs := ns) (fun a _ => row a)
  rw [total_add,total_swap ns ns (fun a b => up b a)] at count
  have oriented : C.linkEdges v = total ns (fun a => total ns (up a)) :=
    total_eq (fun a _ => (total_flag ns (fun b => a < b ∧ C.adj a b)).symm)
  change 2 * C.linkEdges v = total ns (fun a => (nbrs C.adj ns a).length)
  rw [oriented,Nat.two_mul]
  exact count.symm

/-- At a degree-eight vertex of a K4-free edge-minimal Ramsey core, the
eight core neighbors span at most twelve unordered core edges. -/
theorem EdgeMinimal.link_edges_le_twelve (minimal : C.EdgeMinimal) (four : C.FourFree)
    {v : Fin n} (eight : (C.neighbors v).length = 8) : C.linkEdges v ≤ 12 := by
  let L := C.neighbors v
  have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (C.neighbors v).length by omega)
  have blocked : ¬ (C.link v).AlmostCut L :=
    minimal.no_almost_cut_link ⟨w,mem_neighbors.mp hw⟩ (fun e => mem_neighbors.mpr e)
  have bound := degree_sum_le_twenty_four nd eight (triangleFree_link four v) blocked
  have same (a : Fin n) (ha : a ∈ L) : nbrs (C.link v).adj L a = nbrs C.adj L a := by
    apply List.filter_congr
    intro b hb
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun e => e.2.2,fun e => ⟨mem_neighbors.mp ha,mem_neighbors.mp hb,e⟩⟩
  have degrees := total_eq (xs := L) (fun a ha => congrArg List.length (same a ha))
  have twice := link_double_count C v
  change 2 * C.linkEdges v = total L (fun a => (nbrs C.adj L a).length) at twice
  change total L (fun a => (nbrs (C.link v).adj L a).length) ≤ 24 at bound
  omega

def centerData (F C : Graph (Fin n)) (v : Fin n) : Center :=
  ⟨(C.neighbors v).length,(F.anchors C v).length,C.linkEdges v⟩

theorem link_le_host (sub : C.Sub F) (v : Fin n) :
    2 * C.linkEdges v ≤ total (F.anchors C v) (fun a => (nbrs F.adj (F.anchors C v) a).length) := by
  rw [link_double_count]
  have row (a : Fin n) : (nbrs C.adj (C.neighbors v) a).length ≤ (nbrs F.adj (F.anchors C v) a).length := by
    have nd : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro b hb
    obtain ⟨inCore,ab⟩ := mem_select.mp hb
    exact mem_select.mpr ⟨List.mem_append_left _ inCore,sub ab⟩
  have rows := total_le (xs := C.neighbors v) (fun a _ => row a)
  change _ ≤ total (C.neighbors v ++ F.extras C v) _
  rw [total_append]
  omega

theorem core_edges_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) {a b : Fin n} (ab : C.adj a b) :
    ¬ Bare F.adj a b := by
  obtain ⟨z,_,_,⟨az,bz⟩,_⟩ := minimal.two_triangles ab
  exact fun bare => bare.2 ⟨z,sub az,sub bz⟩

def CoreMinEight (C : Graph (Fin n)) :=
  ∀ v, (∃ w, C.adj v w) → 8 ≤ (C.neighbors v).length

private theorem sub_four (sub : C.Sub F) (four : F.FourFree) : C.FourFree := by
  intro a b c d ab ac ad bc bd cd
  exact four (sub ab) (sub ac) (sub ad) (sub bc) (sub bd) (sub cd)

theorem local_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) (v s : Fin n) :
    (C.neighbors s).length ≤ nonbareDegree F.adj (F.world C v) s := by
  have nd : (C.neighbors s).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  apply nd.length_le_of_subset
  intro x hx
  have e := mem_neighbors.mp hx
  exact mem_select.mpr ⟨world_covers sub v x,sub e,core_edges_nonbare sub minimal e⟩

private theorem local_kinds (sub : C.Sub F) (kinds : F.HostKinds) (v x : Fin n) :
    Pure F.adj x ∨ 5 ≤ nonbareDegree F.adj (F.world C v) x := by
  rcases kinds x with pure | five
  · exact .inl pure
  · apply Or.inr
    apply Nat.le_trans five
    have nd : (F.TriangleNeighbors x).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    exact nd.length_le_of_subset (fun z hz => mem_select.mpr ⟨world_covers sub v z,(mem_select.mp hz).2⟩)

/-- All partition, link-incidence, spoke, radius and purity hypotheses of
the local exchange theorem follow for this concrete core in the selected host. -/
theorem safe_of_exceptional_core_center (four : F.FourFree) (sub : C.Sub F)
    (minimal : C.EdgeMinimal) (radius : F.DiameterTwo) (kinds : F.HostKinds)
    (v : Fin n) (exceptional : Exceptional n (F.centerData C v)) : F.HasSafe 13 := by
  have order : 7 ≤ n := by
    rcases exceptional.2.2 with ⟨h,_,_⟩ | ⟨h,_⟩ <;> omega
  apply free_thirteen_of_exceptional_center F.adj F.symm F.irr (fun h => four h) v (C.neighbors v) (F.extras C v)
    (F.exterior v) (world_nodup sub v) (world_order sub v) (C.linkEdges v) exceptional (link_le_host sub v)
    (fun _ hs => F.symm ((mem_anchors sub).mp hs))
  · intro s hs
    exact Nat.le_trans (minimal.degree_at_least_eight (sub_four sub four) order ⟨v,C.symm (mem_neighbors.mp hs)⟩)
      (local_nonbare sub minimal v s)
  · exact fun _ hs => core_edges_nonbare sub minimal (C.symm (mem_neighbors.mp hs))
  · intro _
    refine ⟨?_,fun x _ => local_kinds sub kinds v x⟩
    intro x hx
    have ext := mem_exterior.mp hx
    obtain ⟨s,vs,xs⟩ := radius v x (Ne.symm ext.1) ext.2
    exact ⟨s,(mem_anchors sub).mpr vs,xs⟩

/-- All fields are obtained by selecting a host and minimizing a Ramsey
subgraph. The records of its centers are computed from its edges. -/
structure ReducedCore (F C : Graph (Fin n)) : Prop where
  four : F.FourFree
  bad : ¬ F.HasSafe 13
  radius : F.DiameterTwo
  kinds : F.HostKinds
  sub : C.Sub F
  minimal : C.EdgeMinimal

theorem exists_reduced_core (threshold : RamseyThreshold n 13)
    (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe 13) :
    ∃ F C : Graph (Fin n), ReducedCore F C := by
  obtain ⟨F,h4,hbad,radius,kinds⟩ := exists_selected_host G four bad
  obtain ⟨C,sub,minimal⟩ := exists_minimal_core F (ramsey_of_counterexample F threshold hbad)
  exact ⟨F,C,h4,hbad,radius,kinds,sub,minimal⟩

theorem ReducedCore.min_eight (h : ReducedCore F C) (order : 7 ≤ n) : C.CoreMinEight :=
  fun _ hv => h.minimal.degree_at_least_eight (sub_four h.sub h.four) order hv

theorem ReducedCore.eight_link (h : ReducedCore F C) {v : Fin n}
    (eight : (C.neighbors v).length = 8) : C.linkEdges v ≤ 12 :=
  h.minimal.link_edges_le_twelve (sub_four h.sub h.four) eight

theorem ReducedCore.nonexceptional (h : ReducedCore F C) (v : Fin n) :
    ¬ Exceptional n (F.centerData C v) :=
  fun e => h.bad (safe_of_exceptional_core_center h.four h.sub h.minimal h.radius h.kinds v e)

theorem ReducedCore.degree_bound (h : ReducedCore F C) (v : Fin n) :
    (F.anchors C v).length ≤ 12 := by
  have G := neighborhood_under_no_thirteen (E := F.adj) F.symm F.irr (fun e => h.four e)
    (world_nodup h.sub v) (fun _ hx => F.symm ((mem_anchors h.sub).mp hx)) h.bad
  exact G.cap _ G.distinct G.safe

/-- A graph at the threshold with no safe thirteen produces one reduced
core whose actual centers all avoid the three exceptional cases. -/
theorem counterexample_has_nonexceptional_core (threshold : RamseyThreshold n 13)
    (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe 13) (order : 7 ≤ n) :
    ∃ F C : Graph (Fin n), ReducedCore F C ∧ C.CoreMinEight ∧
      ∀ v, (F.anchors C v).length ≤ 12 ∧ ¬ Exceptional n (F.centerData C v) := by
  obtain ⟨F,C,h⟩ := exists_reduced_core threshold G four bad
  exact ⟨F,C,h,h.min_eight order,fun v => ⟨h.degree_bound v,h.nonexceptional v⟩⟩

def activeVertices (C : Graph (Fin n)) :=
  select (List.finRange n) (fun v => ∃ w, C.adj v w)

def centers (F C : Graph (Fin n)) := (C.activeVertices).map (F.centerData C)

/-- The remaining counting statements in the threshold-thirteen argument.
Every input is evaluated on the core and host selected from a counterexample. -/
structure CoreBounds (F C : Graph (Fin n)) : Prop where
  rank : total C.activeVertices (fun v => 3 * (C.neighbors v).length) ≤
    total C.activeVertices (fun v => 2 * C.linkEdges v)
  notRegular : ∃ v ∈ C.activeVertices, (C.neighbors v).length ≠ 8
  pivot : ∀ v ∈ C.activeVertices, 9 ≤ (F.anchors C v).length →
    2 * C.linkEdges v + 7 * (C.neighbors v).length + 4 * (n - 1 - (F.anchors C v).length) ≤
    22 * (F.anchors C v).length + allowance (F.anchors C v).length

/-- The global rank-to-center contradiction now invokes all three graph-level
exclusions and the degree-eight link bound. Its remaining inputs are the
rank inequality, nonregularity and the pivot inequalities. -/
theorem safe_thirteen_of_core_bounds (order : 61 ≤ n) (threshold : RamseyThreshold n 13)
    (counts : ∀ F C : Graph (Fin n), ReducedCore F C → CoreBounds F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 13 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨F,C,h⟩ := exists_reduced_core threshold G four bad
  have H := counts F C h
  apply centerContradiction (F.centers C)
  · simpa only [centers,List.map_map,Function.comp_def,centerData,total] using H.rank
  · obtain ⟨v,hv,other⟩ := H.notRegular
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,other⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    apply centerBound _ order (h.min_eight (by omega) v (mem_select.mp hv).2) _ (h.degree_bound v)
      (fun eight => h.eight_link eight) (H.pivot v hv) (h.nonexceptional v)
    simp [centerData,anchors]

end
end Erdos151Global.Graph
end

section
/- Integer elimination for the triangle-by-edge incidence equations.
A homogeneous system with fewer equations than unknowns has a nonzero
integer solution. The proof eliminates one variable without division. -/
namespace Erdos151Incidence

def dot {V : Type} (xs : List V) (a w : V → Int) : Int :=
  (xs.map (fun x => a x * w x)).sum

private theorem dot_elim {V : Type} (xs : List V) (a b w : V → Int) (p q : Int) :
    dot xs (fun x => p * b x - q * a x) w = p * dot xs b w - q * dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change (p * b x - q * a x) * w x + dot xs (fun z => p * b z - q * a z) w =
      p * (b x * w x + dot xs b w) - q * (a x * w x + dot xs a w)
    rw [ih]
    grind only

private theorem dot_scaled {V : Type} (xs : List V) (a b w : V → Int) (p : Int)
    (h : ∀ x ∈ xs, b x = p * w x) : dot xs a b = p * dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change a x * b x + dot xs a b = p * (a x * w x + dot xs a w)
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    grind only

private theorem sum_perm {l m : List Int} (p : l.Perm m) : l.sum = m.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b

theorem kernel_of_fewer {V : Type} (xs : List V) (nd : xs.Nodup) (rows : List (V → Int))
    (short : rows.length < xs.length) :
    ∃ w : V → Int, (∃ x ∈ xs, w x ≠ 0) ∧ ∀ a ∈ rows, dot xs a w = 0 := by
  classical
  generalize lenEq : rows.length = k
  induction k generalizing xs rows with
  | zero =>
    have empty := List.length_eq_zero_iff.mp lenEq
    subst rows
    obtain ⟨x,mem⟩ := List.length_pos_iff_exists_mem.mp short
    exact ⟨fun _ => 1,⟨x,mem,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨a,rows,rfl⟩ := List.exists_cons_of_ne_nil (show rows ≠ [] by rintro rfl; simp at lenEq)
    have sizeRows : rows.length = k := by simpa using lenEq
    by_cases pivot : ∃ x ∈ xs, a x ≠ 0
    · obtain ⟨x,mem,nonzero⟩ := pivot
      let rest := xs.erase x
      have perm : xs.Perm (x :: rest) := List.perm_cons_erase mem
      have clean := List.nodup_cons.mp (perm.nodup_iff.mp nd)
      let eliminate := fun (b : V → Int) y => a x * b y - b x * a y
      have size := perm.length_eq
      simp only [List.length_cons] at size short
      obtain ⟨w,⟨y,hy,wy⟩,zero⟩ := ih rest clean.2 (rows.map eliminate)
        (by simp; omega) (by simpa using sizeRows)
      let w' := fun z => if z = x then -(dot rest a w) else a x * w z
      have outside : ∀ z ∈ rest, w' z = a x * w z := fun z hz => by
        have ne : z ≠ x := fun eq => clean.1 (eq ▸ hz)
        simp [w',ne]
      refine ⟨w',⟨y,perm.symm.subset (by simp [hy]),?_⟩,?_⟩
      · rw [outside y hy]
        exact Int.mul_ne_zero nonzero wy
      · intro b hb
        have order := sum_perm (perm.map (fun z => b z * w' z))
        change dot xs b w' = b x * w' x + dot rest b w' at order
        rw [order,dot_scaled rest b w' w (a x) outside,show w' x = -(dot rest a w) by simp [w']]
        rcases List.mem_cons.mp hb with rfl | tail
        · grind only
        · have h := zero (eliminate b) (List.mem_map.mpr ⟨b,tail,rfl⟩)
          change dot rest (fun z => a x * b z - b x * a z) w = 0 at h
          rw [dot_elim] at h
          grind only
    · obtain ⟨w,pos,zero⟩ := ih xs nd rows (by simp at short; omega) sizeRows
      refine ⟨w,pos,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | tail
      · have allZero : ∀ x ∈ xs, b x * w x = 0 := fun x hx => by
          rw [show b x = 0 from Classical.byContradiction (fun n => pivot ⟨x,hx,n⟩), Int.zero_mul]
        unfold dot
        rw [List.map_congr_left (g := fun _ => (0 : Int)) allZero]
        simp [List.map_const',List.sum_replicate_int]
      · exact zero b tail

end Erdos151Incidence
end

section
/- The triangle incidence inequality for a finite edge-minimal Ramsey graph.
Edges and triangles appear once, in increasing vertex order. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange Erdos151Incidence
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}

abbrev EdgeKey (n : Nat) := Fin n × Fin n
abbrev TriKey (n : Nat) := Fin n × Fin n × Fin n

def key (a b : Fin n) : EdgeKey n := if a < b then (a,b) else (b,a)
theorem key_comm (a b : Fin n) : key a b = key b a := by
  by_cases eq : a = b
  · subst b; rfl
  · by_cases lt : a < b <;> simp [key,lt,show (b < a) = (¬ a < b) by apply propext; omega]
theorem key_lt {a b : Fin n} (h : a < b) : key a b = (a,b) := by
  simp [key,h]

def edgeKeys (C : Graph (Fin n)) :=
  select (pairs (List.finRange n) (List.finRange n)) (fun e => e.1 < e.2 ∧ C.adj e.1 e.2)
def triKeys (C : Graph (Fin n)) :=
  let vs := List.finRange n
  select (pairs vs (pairs vs vs)) (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ C.Triangle t.1 t.2.1 t.2.2)

@[simp] theorem edgeKeys_mem {a b : Fin n} : (a,b) ∈ C.edgeKeys ↔ a < b ∧ C.adj a b :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a) (List.mem_finRange b),h⟩⟩

@[simp] theorem triKeys_mem {a b c : Fin n} : (a,b,c) ∈ C.triKeys ↔ a < b ∧ b < c ∧ C.Triangle a b c :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a)
    (mem_pairs (List.mem_finRange b) (List.mem_finRange c)),h⟩⟩

theorem pairs_nodup {V W : Type} {xs : List V} {ys : List W} (a : xs.Nodup) (b : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have clean := List.nodup_cons.mp a
    apply List.nodup_append.mpr
    refine ⟨?_,ih clean.2,?_⟩
    · refine List.Nodup.map (f := fun y => (x, y)) ?_ b
      intro a c eq
      exact (Prod.mk.inj eq).2
    · rintro _ ha _ hb rfl
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,hz,other⟩ := List.mem_flatMap.mp hb
      obtain ⟨_,_,eq⟩ := List.mem_map.mp other
      exact clean.1 ((Prod.mk.inj eq).1 ▸ hz)

theorem edgeKeys_nodup (C : Graph (Fin n)) : C.edgeKeys.Nodup :=
  (pairs_nodup (List.nodup_finRange n) (List.nodup_finRange n)).sublist List.filter_sublist

theorem total_pairs {V W : Type} (xs : List V) (ys : List W) (f : V × W → Nat) :
    total (pairs xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (ys.map (fun y => (x,y)) ++ pairs xs ys) f =
      total ys (fun y => f (x,y)) + total xs (fun z => total ys (fun y => f (z,y)))
    rw [total_append,ih]
    simp [total,List.map_map,Function.comp_def]

private theorem select_weight {V : Type} (xs : List V) (P : V → Prop) (f : V → Nat) :
    total (select xs P) f = total xs (fun x => @ite Nat (P x) (Classical.propDecidable _) (f x) 0) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x <;> simp [select,hx] at * <;> omega

private def pairSum (f : Fin n → Fin n → Nat) := total (List.finRange n) fun a => total (List.finRange n) (f a)
private def tripleSum (f : Fin n → Fin n → Fin n → Nat) := total (List.finRange n) fun a => pairSum (f a)

private theorem pair_symm (f : Fin n → Fin n → Nat) : pairSum (fun a b => f b a) = pairSum f := total_swap ..
private theorem triple_12 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f b a c) = tripleSum f :=
  total_swap _ _ (fun a b => total (List.finRange n) (f b a))
private theorem triple_23 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f a c b) = tripleSum f :=
  total_eq (fun a _ => pair_symm (f a))
private theorem pair_add (f g : Fin n → Fin n → Nat) :
    pairSum (fun a b => f a b + g a b) = pairSum f + pairSum g := by
  unfold pairSum; simp only [total_add]
private theorem triple_add (f g : Fin n → Fin n → Fin n → Nat) :
    tripleSum (fun a b c => f a b c + g a b c) = tripleSum f + tripleSum g := by
  unfold tripleSum; simp only [pair_add,total_add]

theorem count_degrees (C : Graph (Fin n)) :
    total C.activeVertices (fun v => (C.neighbors v).length) = 2 * C.edgeKeys.length := by
  let vs := List.finRange n
  let f := fun (a b : Fin n) => flag (a < b ∧ C.adj a b)
  have count : C.edgeKeys.length = pairSum f := (total_flag ..).symm.trans (total_pairs vs vs _)
  have h (a b : Fin n) : flag (C.adj a b) = f a b + f b a := by
    by_cases ab : C.adj a b
    · have ne : a ≠ b := fun e => C.irr b (e ▸ ab)
      by_cases lt : a < b <;> simp [f,flag,ab,C.symm ab,lt,show (b < a) = (¬ a < b) by apply propext; omega]
    · have ba : ¬ C.adj b a := fun e => ab (C.symm e)
      simp [f,flag,ab,ba]
  have active := total_select vs (fun a => ∃ w, C.adj a w) (fun a => (C.neighbors a).length)
    (fun a _ no => List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩)))
  change total vs _ = total C.activeVertices _ at active
  rw [←active,count,Nat.two_mul]
  calc
    _ = pairSum (fun a b => f a b + f b a) := total_eq (fun a _ =>
      (total_flag vs (C.adj a)).symm.trans (total_eq (fun b _ => h a b)))
    _ = _ := by rw [pair_add,pair_symm]

theorem count_links (C : Graph (Fin n)) :
    total C.activeVertices C.linkEdges = 3 * C.triKeys.length := by
  classical
  let vs := List.finRange n
  let f := fun (a b c : Fin n) => flag (a < b ∧ b < c ∧ C.Triangle a b c)
  have cnt : C.triKeys.length = tripleSum f := by
    rw [triKeys,←total_flag,total_pairs]
    exact total_eq (fun a _ => total_pairs vs vs _)
  have row (v : Fin n) : C.linkEdges v = pairSum (fun a b => flag (a < b ∧ C.Triangle v a b)) := by
    unfold linkEdges neighbors nbrs pairSum
    rw [select_weight]
    apply total_eq
    intro a _
    rw [←total_flag,select_weight]
    by_cases va : C.adj v a
    · simp only [va,ite_true]
      apply total_eq; intro b _
      by_cases vb : C.adj v b <;> simp [flag,Triangle,va,vb,and_comm]
    · simp [va,flag,Triangle,total_const]
  have split (v a b : Fin n) : flag (a < b ∧ C.Triangle v a b) = f v a b + f a v b + f a b v := by
    by_cases tri : C.Triangle v a b
    · obtain ⟨va,vb,ab⟩ := tri
      have ne₁ : v ≠ a := fun e => C.irr a (e ▸ va)
      have ne₂ : v ≠ b := fun e => C.irr b (e ▸ vb)
      simp only [f,Triangle,va,vb,ab,C.symm va,C.symm vb,and_true,flag]
      split <;> split <;> split <;> split <;> omega
    · have t₁ : ¬ C.Triangle a v b := fun t => tri ⟨C.symm t.1,t.2.2,t.2.1⟩
      have t₂ : ¬ C.Triangle a b v := fun t => tri ⟨C.symm t.2.1,C.symm t.2.2,t.1⟩
      simp [f,flag,tri,t₁,t₂]
  have active := total_select vs (fun a => ∃ w, C.adj a w) C.linkEdges (fun a _ no => by
    have empty : C.neighbors a = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩)
    simp [linkEdges,empty])
  change total vs _ = total C.activeVertices _ at active
  rw [←active,cnt]
  calc
    _ = tripleSum (fun v a b => f v a b + f a v b + f a b v) :=
      total_eq (fun v _ => (row v).trans (total_eq (fun a _ => total_eq (fun b _ => split v a b))))
    _ = _ := by
      rw [triple_add,triple_add,triple_12 f,
        triple_12 (fun a b c => f a c b),triple_23 f]
      omega

/-- A symmetric Boolean color on edges gives a Ramsey coloring if every triangle is mixed. -/
theorem coloring_of_bits {V : Type} (G : Graph V) (color : V → V → Bool)
    (flip : ∀ a b, color a b = color b a)
    (mixed : ∀ {a b c}, G.Triangle a b c → color a b = color a c → color a b ≠ color b c) :
    Nonempty G.Coloring := by
  let part (q : Bool) : Graph V := {
    adj := fun a b => G.adj a b ∧ color a b = q
    symm := fun {a b} h => ⟨G.symm h.1,(flip b a).trans h.2⟩
    irr := fun a h => G.irr a h.1 }
  have tf (q : Bool) : (part q).TriangleFree := fun ⦃_ _ _⦄ ⟨h,k,l⟩ =>
    mixed ⟨h.1,k.1,l.1⟩ (h.2.trans k.2.symm) (h.2.trans l.2.symm)
  refine ⟨part true,part false,?_,fun r b => Bool.noConfusion (r.2.symm.trans b.2),tf _,tf _⟩
  intro x y
  exact ⟨fun e => by cases h : color x y <;> simp [part,e,h],fun h => h.elim And.left And.left⟩

private theorem EdgeMinimal.zero_weights (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ {a b c}, C.Triangle a b c → w (key a b) + w (key a c) + w (key b c) = 0)
    {a b : Fin n} (ab : C.adj a b) : w (key a b) = 0 := by
  classical
  apply Classical.byContradiction
  intro nonzero
  let val := fun a b => w (key a b)
  have flip (x y : Fin n) : val x y = val y x := congrArg w (key_comm x y)
  let F : Graph (Fin n) := {
    adj := fun x y => C.adj x y ∧ val x y = 0
    symm := fun {x y} h => ⟨C.symm h.1,(flip y x).trans h.2⟩
    irr := fun x h => C.irr x h.1 }
  obtain ⟨col⟩ := minimal.2 F (fun ⦃_ _⦄ h => h.1) ⟨a,b,ab,fun h => nonzero h.2⟩
  let color := fun x y => decide (0 < val x y ∨ (val x y = 0 ∧ col.red.adj x y))
  apply minimal.1 (coloring_of_bits C color ?_ ?_)
  · intro x y
    simp only [color,flip x y,show col.red.adj x y = col.red.adj y x from propext ⟨col.red.symm,col.red.symm⟩]
  · intro x y z tri eq₁ eq₂
    have sum := zero tri
    change val x y + val x z + val y z = 0 at sum
    by_cases red : color x y = true
    · have get {i j} (h : color i j = true) : 0 < val i j ∨ (val i j = 0 ∧ col.red.adj i j) := of_decide_eq_true h
      have p := get red
      have q := get (eq₁ ▸ red)
      have r := get (eq₂ ▸ red)
      exact col.redFree ⟨(p.resolve_left (by omega)).2,(q.resolve_left (by omega)).2,(r.resolve_left (by omega)).2⟩
    · have get {i j} (h : color i j ≠ true) : val i j ≤ 0 ∧ (val i j = 0 → ¬ col.red.adj i j) := by
        have no : ¬ (0 < val i j ∨ (val i j = 0 ∧ col.red.adj i j)) := fun yes => h (decide_eq_true yes)
        exact ⟨by omega,fun eq e => no (.inr ⟨eq,e⟩)⟩
      have p := get red
      have q := get (eq₁ ▸ red)
      have r := get (eq₂ ▸ red)
      have blue {i j} (e : C.adj i j) (eq : val i j = 0) (nr : val i j = 0 → ¬ col.red.adj i j) :=
        (col.edge.mp (show F.adj i j from ⟨e,eq⟩)).resolve_left (nr eq)
      exact col.blueFree ⟨blue tri.1 (by omega) p.2,blue tri.2.1 (by omega) q.2,blue tri.2.2 (by omega) r.2⟩

def indicator {V : Type} [DecidableEq V] (x y : V) : Int := if y = x then 1 else 0

private theorem dot_unit {V : Type} [DecidableEq V] (xs : List V) (nd : xs.Nodup) (x : V) (w : V → Int) :
    dot xs (indicator x) w = if x ∈ xs then w x else 0 := by
  induction xs with
  | nil => simp [dot]
  | cons y ys ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    change indicator x y * w y + dot ys (indicator x) w = _
    rw [ih tail]
    by_cases eq : y = x
    · subst y; simp [indicator,outside]
    · by_cases mem : x ∈ ys <;> simp [indicator,eq,Ne.symm eq,mem]

def incidence (t : TriKey n) (e : EdgeKey n) : Int :=
  indicator (t.1,t.2.1) e + indicator (t.1,t.2.2) e + indicator (t.2.1,t.2.2) e

private theorem dot_add {V : Type} (xs : List V) (a b w : V → Int) :
    dot xs (fun x => a x + b x) w = dot xs a w + dot xs b w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (a x + b x) * w x + dot xs (fun y => a y + b y) w =
      (a x * w x + dot xs a w) + (b x * w x + dot xs b w)
    rw [ih]; grind only

theorem triangle_row {a b c : Fin n} (h : (a,b,c) ∈ C.triKeys) (w : EdgeKey n → Int) :
    dot C.edgeKeys (incidence (a,b,c)) w = w (key a b) + w (key a c) + w (key b c) := by
  obtain ⟨lt,gt,ab,ac,bc⟩ := triKeys_mem.mp h
  have outer : a < c := by omega
  change dot C.edgeKeys (fun e => indicator (a,b) e + indicator (a,c) e + indicator (b,c) e) w = _
  rw [dot_add,dot_add]
  simp [dot_unit _ (edgeKeys_nodup C),lt,gt,outer,ab,ac,bc,key_lt]

/-- Full column rank, expressed without a choice of coefficient field. -/
theorem EdgeMinimal.trivial_kernel (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ t ∈ C.triKeys, dot C.edgeKeys (incidence t) w = 0) :
    ∀ e ∈ C.edgeKeys, w e = 0 := by
  have inc (a b c : Fin n) (ab : a < b) (bc : b < c) (t : C.Triangle a b c) :=
    (triangle_row (triKeys_mem.mpr ⟨ab,bc,t⟩) w).symm.trans (zero _ (triKeys_mem.mpr ⟨ab,bc,t⟩))
  have full {a b c : Fin n} (t : C.Triangle a b c) : w (key a b) + w (key a c) + w (key b c) = 0 := by
    obtain ⟨ab,ac,bc⟩ := t
    have ne {i j} (h : C.adj i j) : i ≠ j := fun e => C.irr j (e ▸ h)
    have := ne ab; have := ne ac; have := ne bc
    have perm : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨ (b < c ∧ c < a)
        ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega
    have kab := key_comm a b; have kac := key_comm a c; have kbc := key_comm b c
    rcases perm with h|h|h|h|h|h
    · exact inc _ _ _ h.1 h.2 ⟨ab,ac,bc⟩
    · have := inc _ _ _ h.1 h.2 ⟨ac,ab,C.symm bc⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ab,bc,ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨bc,C.symm ab,C.symm ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ac,C.symm bc,ab⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm bc,C.symm ac,C.symm ab⟩; grind only
  rintro ⟨a,b⟩ mem
  obtain ⟨lt,ab⟩ := edgeKeys_mem.mp mem
  simpa [key_lt lt] using minimal.zero_weights w full ab

theorem EdgeMinimal.edges_le_triangles (minimal : C.EdgeMinimal) : C.edgeKeys.length ≤ C.triKeys.length := by
  apply Nat.le_of_not_gt
  intro fewer
  obtain ⟨w,⟨e,mem,ne⟩,zero⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (C.triKeys.map incidence) (by simpa using fewer)
  exact ne (minimal.trivial_kernel w (fun t ht => zero _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) e mem)

theorem EdgeMinimal.incidence_inequality (minimal : C.EdgeMinimal) :
    total C.activeVertices (fun v => 3 * (C.neighbors v).length) ≤ total C.activeVertices (fun v => 2 * C.linkEdges v) := by
  rw [total_scale,total_scale,count_degrees,count_links]
  have := minimal.edges_le_triangles
  omega


end
end Erdos151Global.Graph
end

section
/- A finite certificate for the saturated links. Its leaves use triangle-freeness,
the edge count, the cut obstruction or a relabeling that increases the adjacency
word. Surviving graphs are identified by an explicit permutation. -/
namespace Erdos151LinkForms
open Erdos151PivotLoss Erdos151MarkerExchange
abbrev I := Fin 8
abbrev K := Fin 28
abbrev Word := K → Bool
def slots : List (I × I) := [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(4,5),(3,5),(2,5),(1,5),(0,5),(3,4),(2,4),(1,4),(0,4),(2,3),(1,3),(0,3),(1,2),(0,2),(0,1)]
def ends (k : K) : I × I := slots[k.val]'(by exact k.isLt)
def index (i j : I) : K :=
  ⟨27 - (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val), by omega⟩
def read (w : Word) (i j : I) : Bool := (i != j) && w (index i j)
def bits (n : Nat) : Word := fun k => n.testBit k.val
def card (w : Word) := ((List.finRange 28).filter w).length
def inside (w : Word) (s : Nat) : Word := fun k =>
  w k && (s.testBit (ends k).1.val == s.testBit (ends k).2.val)
def score (w : Word) := total (List.finRange 28) fun k => if w k then 2^k.val else 0

def permWord (w : Word) (p : I → I) : Word := fun k => read w (p (ends k).1) (p (ends k).2)
def swap (a b x : I) : I := if x = a then b else if x = b then a else x

def ladder (i j : I) : Bool := decide ((i.val + 1) % 8 = j.val ∨
  (j.val + 1) % 8 = i.val ∨ (i.val + 4) % 8 = j.val)
def other (i j : I) : Bool :=
  [(0,1),(0,2),(0,3),(0,4),(5,6),(5,7),(5,1),(5,2),(3,6),(3,7),(4,6),(4,7)].any
    (fun (e : I × I) => (i,j) == e || (j,i) == e)

structure Perm8 where
  f : I → I
  inv : I → I
  leftInv : ∀ i, inv (f i) = i
  rightInv : ∀ i, f (inv i) = i

def Perm8.transpose (a b : I) : Perm8 :=
  ⟨swap a b,swap a b,by intro x; unfold swap; split <;> split <;> grind,by intro x; unfold swap; split <;> split <;> grind⟩

structure Admissible (w : Word) : Prop where
  twelve : card w = 12
  triangle : ∀ i j k, read w i j = true → read w i k = true → read w j k ≠ true
  cut : ∀ s, 2 ≤ card (inside w s)
  lex : ∀ a b, score (permWord w (swap a b)) ≤ score w

def Fits (w : Word) (shape : I → I → Bool) := ∃ p : Perm8, ∀ i j, read w (p.f i) (p.f j) = shape i j

def Below (a b : Word) := ∀ i, a i = true → b i = true
private theorem card_mono {a b : Word} (h : Below a b) : card a ≤ card b :=
  ((List.nodup_finRange 28).sublist List.filter_sublist).length_le_of_subset
    (fun i hi => List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1,h i (List.mem_filter.mp hi).2⟩)
private theorem read_mono {a b : Word} (h : Below a b) {i j : I} (e : read a i j = true) :
    read b i j = true := by
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp e).1,h _ (Bool.and_eq_true_iff.mp e).2⟩
private theorem score_mono {a b : Word} (h : Below a b) : score a ≤ score b :=
  total_le (fun i _ => by
    by_cases v : a i = true
    · simp [v,h i v]
    · simp [v])

inductive Trace where
  | count
  | triangle (i j k : I)
  | cut (mask : Nat)
  | order (a b : I)
  | form (second : Bool) (perm : Nat)
  | branch (bit : K) (yes no : Trace)

def target (b : Bool) := if b then other else ladder
def accept (perms : Nat → Perm8) (lo hi : Nat) : Trace → Bool
  | .count => decide (12 < card (bits lo) ∨ card (bits hi) < 12)
  | .triangle i j k => read (bits lo) i j && read (bits lo) i k && read (bits lo) j k
  | .cut s => decide (card (inside (bits hi) s) < 2)
  | .order a b => decide (score (bits hi) < score (permWord (bits lo) (swap a b)))
  | .form q p => decide (∀ i j, read (bits lo) ((perms p).f i) ((perms p).f j) = target q i j ∧
      read (bits hi) ((perms p).f i) ((perms p).f j) = target q i j)
  | .branch k y n => accept perms (lo ||| 2^k.val) hi y && accept perms lo (hi &&& (2^28-1-2^k.val)) n

private theorem clear_mask : ∀ i j : K, (2^28-1-2^i.val : Nat).testBit j.val = decide (i ≠ j) := by decide
theorem sound (perms : Nat → Perm8) (w : Word) (ok : Admissible w) (t : Trace) (lo hi : Nat)
    (low : Below (bits lo) w) (high : Below w (bits hi)) (valid : accept perms lo hi t = true) :
    Fits w ladder ∨ Fits w other := by
  induction t generalizing lo hi with
  | count =>
    have h : 12 < card (bits lo) ∨ card (bits hi) < 12 := of_decide_eq_true valid
    have := card_mono low; have := card_mono high; have := ok.twelve; omega
  | triangle i j k =>
    obtain ⟨both,c⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    exact False.elim (ok.triangle i j k (read_mono low a) (read_mono low b) (read_mono low c))
  | cut s =>
    have h : card (inside (bits hi) s) < 2 := of_decide_eq_true valid
    have le := card_mono (a := inside w s) (b := inside (bits hi) s) (fun i e =>
      Bool.and_eq_true_iff.mpr ⟨high i (Bool.and_eq_true_iff.mp e).1,(Bool.and_eq_true_iff.mp e).2⟩)
    have := ok.cut s; omega
  | order a b =>
    have h : score (bits hi) < score (permWord (bits lo) (swap a b)) := of_decide_eq_true valid
    have le := score_mono (a := permWord (bits lo) (swap a b)) (b := permWord w (swap a b)) (fun _ e => read_mono low e)
    have := score_mono high; have := ok.lex a b; omega
  | form q p =>
    have h : ∀ i j, read (bits lo) ((perms p).f i) ((perms p).f j) = target q i j ∧
        read (bits hi) ((perms p).f i) ((perms p).f j) = target q i j := of_decide_eq_true valid
    have fit : Fits w (target q) := by
      refine ⟨perms p,fun i j => ?_⟩
      have ⟨l,r⟩ := h i j
      cases c : target q i j with
      | true => exact read_mono low (l.trans c)
      | false => exact Bool.eq_false_iff.mpr (fun yes => by rw [read_mono high yes,c] at r; contradiction)
    cases q <;> simp [target] at fit <;> grind only
  | branch k y n iy iN =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp valid
    by_cases h : w k = true
    · apply iy _ _ ?_ high p
      intro i ei
      simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ei
      rcases ei with old | same
      · exact low i old
      · exact (Fin.ext same) ▸ h
    · apply iN _ _ low ?_ q
      intro i ei
      have ne : k ≠ i := fun eq => h (eq ▸ ei)
      simp only [bits,Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨high i ei,(clear_mask k i).trans (decide_eq_true ne)⟩

end Erdos151LinkForms
end

section
/- Certificate for the eight-vertex equality cases. Indices in a branch
refer to the unordered pairs in slots. Each leaf names its checked reason. -/
namespace Erdos151LinkForms

private def p0 : Perm8 := ⟨fun i => #[0,3,4,1,2,7,5,6][i.val], fun i => #[0,3,4,1,2,6,7,5][i.val], by decide, by decide⟩
private def p1 : Perm8 := ⟨fun i => #[0,1,2,3,4,5,6,7][i.val], fun i => #[0,1,2,3,4,5,6,7][i.val], by decide, by decide⟩
private def p2 : Perm8 := ⟨fun i => #[3,6,7,0,4,5,1,2][i.val], fun i => #[3,6,7,0,4,5,1,2][i.val], by decide, by decide⟩
private def p3 : Perm8 := ⟨fun i => #[1,5,6,0,4,7,2,3][i.val], fun i => #[3,0,6,7,4,1,2,5][i.val], by decide, by decide⟩
private def p4 : Perm8 := ⟨fun i => #[0,2,6,5,1,4,7,3][i.val], fun i => #[0,4,1,7,5,3,2,6][i.val], by decide, by decide⟩
private def p5 : Perm8 := ⟨fun i => #[0,1,5,6,2,4,7,3][i.val], fun i => #[0,1,4,7,5,2,3,6][i.val], by decide, by decide⟩
private def p6 : Perm8 := ⟨fun i => #[1,0,3,4,5,2,6,7][i.val], fun i => #[1,0,5,2,3,4,6,7][i.val], by decide, by decide⟩
private def witnesses (i : Nat) : Perm8 :=
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | _ => p0

set_option maxRecDepth 16000 in
private def node0 : Trace := (.branch 14 (.triangle 0 3 5) (.branch 13 (.triangle 0 4 5) (.branch 12 (.branch 11 (.triangle 0 1 6) (.branch 10 (.triangle 0 2 6) (.branch 9 (.triangle 0 3 6) (.branch 8 (.triangle 0 4 6) (.branch 7 (.triangle 0 5 6) (.cut 126)))))) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 6 7) (.cut 62)) (.branch 6 (.order 6 7) (.cut 62))) (.branch 7 (.order 4 5) (.branch 6 (.order 6 7) (.cut 62)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 6 7) (.cut 62))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.order 2 5) (.branch 6 (.order 6 7) (.cut 62)))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 1 5) (.cut 126)))))))))
set_option maxRecDepth 16000 in
private def node1 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.branch 3 .count (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.branch 2 .count (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97))))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 0 5) (.branch 6 (.order 5 7) (.cut 94)))))))) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) (.cut 30)))) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 6 7) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.order 2 3) .count)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.order 3 4) (.branch 1 (.triangle 1 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.order 3 4) .count))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.form true 0) .count) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 30)) (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.branch 1 (.triangle 1 5 7) .count) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count) .count) .count))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form true 1)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))))
set_option maxRecDepth 16000 in
private def node2 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 5 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 30))) (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.cut 30)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node3 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 1 4) (.branch 12 (.order 5 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.branch 6 (.order 5 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node4 : Trace := (.branch 19 (.triangle 0 2 4) (.branch 18 (.triangle 0 3 4) (.branch 17 (.branch 16 (.triangle 0 1 5) (.branch 15 (.triangle 0 2 5) node0)) (.branch 16 (.branch 15 node1 node2) (.branch 15 (.order 1 2) node3)))))
set_option maxRecDepth 16000 in
private def node5 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 .count (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 14)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 .count (.form true 2)) (.cut 78))) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))))
set_option maxRecDepth 16000 in
private def node6 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.form true 3) .count) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 14)))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))))
set_option maxRecDepth 16000 in
private def node7 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 0 4) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110))))))))))
set_option maxRecDepth 16000 in
private def node8 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 (.order 4 7) (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14)))) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 57))) (.branch 1 (.order 4 5) (.cut 78))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 49)) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.order 4 5) .count)))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113)))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count)))))))))))
set_option maxRecDepth 16000 in
private def node9 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.form false 4) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 5 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) .count) .count) .count))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form false 5)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node10 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node11 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 4 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node12 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 4 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.cut 97))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 2 3) (.cut 113))))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node13 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node14 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node5 node6) (.branch 15 (.order 1 2) node7))) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node8 node9) (.branch 15 (.order 1 2) node10)))) (.branch 18 (.order 2 3) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 (.order 4 5) node11) (.branch 15 node12 node13)))))
set_option maxRecDepth 16000 in
private def node15 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node16 : Trace := (.branch 23 (.triangle 0 1 3) (.branch 22 (.triangle 0 2 3) (.branch 21 (.branch 20 (.triangle 0 1 4) node4) (.branch 20 node14 (.branch 19 (.order 1 2) (.branch 18 (.order 1 3) (.branch 17 (.order 4 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node15)))))))))
set_option maxRecDepth 16000 in
private def node17 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 6)))) (.cut 121)) (.cut 121)))))) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 6 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node18 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 5 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.cut 121)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node19 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node20 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 4 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.branch 0 .count (.form true 6)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.order 6 7) .count) .count)) (.cut 121))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node21 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.order 6 7) .count)) (.cut 121))))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count))))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node22 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node23 : Trace := (.branch 19 (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 node17 node18) (.branch 15 (.order 1 2) node19)))) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 4 5) node20) (.branch 15 node21 node22)))))
set_option maxRecDepth 16000 in
private def node24 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.order 4 5) .count))))))))
set_option maxRecDepth 16000 in
private def node25 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 3 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 3 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.order 3 5) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.order 4 5) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node26 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.order 3 4) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count))) (.branch 2 (.order 3 4) (.cut 98))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.order 3 4) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node27 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node28 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 3 5) node25) (.branch 15 node26 node27)))))
set_option maxRecDepth 16000 in
private def node29 : Trace := (.branch 14 (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count))))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node30 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node31 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node32 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node33 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.cut 118)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 4 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node34 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node35 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node29 node30))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node31 node32)))) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node33))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node34)))))
set_option maxRecDepth 16000 in
private def node36 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 3 7) .count)) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node37 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 4 6) .count))))))
set_option maxRecDepth 16000 in
private def node38 : Trace := (.branch 19 (.order 1 2) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node36))) (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node37)))))
set_option maxRecDepth 16000 in
private def node39 : Trace := (.branch 23 (.branch 22 (.branch 21 (.order 3 4) (.branch 20 node23 (.branch 19 (.order 1 2) (.branch 18 (.order 0 3) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node24))))))) (.branch 21 (.order 3 4) (.branch 20 node28 node35))) (.branch 22 (.order 1 2) (.branch 21 (.order 3 4) (.branch 20 (.order 3 4) node38))))
set_option maxRecDepth 16000 in
private def node40 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 2 7) .count)))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 2 7) .count))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) .count))))))))
set_option maxRecDepth 16000 in
private def node41 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 2 5) (.branch 6 (.order 2 7) .count))))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)) (.branch 6 (.order 2 7) .count)) (.branch 7 (.branch 6 (.order 2 7) .count) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node42 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) .count) .count))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) .count))))))
set_option maxRecDepth 16000 in
private def node43 : Trace := (.branch 19 (.branch 18 (.triangle 2 3 4) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 node40 node41)))) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 4 5) node42)))))
set_option maxRecDepth 16000 in
private def node44 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 3 5) (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 3 6) .count))))))))))
set_option maxRecDepth 16000 in
private def node45 : Trace := (.branch 23 (.order 0 1) (.branch 22 (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node43)) (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node44))))
set_option maxRecDepth 16000 in
private def node46 : Trace := (.branch 19 (.order 0 2) (.branch 18 (.order 0 3) (.branch 17 (.order 1 5) (.branch 16 (.order 0 1) (.branch 15 (.order 0 2) (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.cut 63))))))))
set_option maxRecDepth 16000 in
private def tree : Trace := (.branch 27 (.branch 26 (.branch 25 (.triangle 0 1 2) (.branch 24 node16 node39)) (.branch 25 (.order 0 1) (.branch 24 (.order 2 3) node45))) (.branch 26 (.order 1 2) (.branch 25 (.order 0 1) (.branch 24 (.order 1 3) (.branch 23 (.order 0 1) (.branch 22 (.order 0 2) (.branch 21 (.order 1 4) (.branch 20 (.order 0 1) node46))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem checked : accept witnesses 0 (2^28-1) tree = true := by decide

theorem classify (w : Word) (a : Admissible w) : Fits w ladder ∨ Fits w other :=
  sound witnesses w a tree _ _ (fun i h => by simp [bits] at h)
    (fun i _ => (Nat.testBit_two_pow_sub_one 28 i.val).trans (decide_eq_true i.isLt)) checked

end Erdos151LinkForms
end

section
/- Transport the finite equality classification to actual core neighborhoods. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}

structure Frame (C : Graph (Fin n)) (v : Fin n) where
  pt : I → Fin n
  inj : ∀ {i j}, pt i = pt j → i = j
  covers : ∀ x, C.adj v x ↔ ∃ i, pt i = x

structure LinkModel (C : Graph (Fin n)) (v : Fin n) (shape : I → I → Bool) extends Frame C v where
  adj : ∀ i j, C.adj (pt i) (pt j) ↔ shape i j = true

theorem Frame.near (f : Frame C v) (i : I) : C.adj v (f.pt i) := (f.covers _).mpr ⟨i,rfl⟩

private theorem exists_frame (h : (C.neighbors v).length = 8) : Nonempty (Frame C v) := by
  let L := C.neighbors v
  have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  let pt := fun (i : I) => L[i.val]'(by have := i.isLt; change L.length = 8 at h; omega)
  refine ⟨pt,fun {i j} eq => Fin.ext ((List.getElem_inj nd).mp eq),?_⟩
  intro x
  rw [←mem_neighbors,List.mem_iff_getElem]
  exact ⟨fun ⟨i,lt,eq⟩ => ⟨⟨i,by omega⟩,eq⟩,fun ⟨i,eq⟩ => ⟨i.val,by have := i.isLt; omega,eq⟩⟩

def Frame.word (f : Frame C v) : Word := fun k => @decide (C.adj (f.pt (ends k).1) (f.pt (ends k).2)) (Classical.propDecidable _)

theorem ends_index : ∀ i j : I, i ≠ j → ends (index i j) = (i,j) ∨ ends (index i j) = (j,i) := by decide
theorem index_ends : ∀ k : K, index (ends k).1 (ends k).2 = k := by decide
private theorem index_flip : ∀ i j : I, index i j = index j i := by decide

theorem Frame.read_word (f : Frame C v) (i j : I) : read f.word i j = true ↔ C.adj (f.pt i) (f.pt j) := by
  by_cases eq : i = j
  · subst j; simp [Erdos151LinkForms.read,C.irr]
  · rcases ends_index i j eq with h|h
    · simp [Erdos151LinkForms.read,eq,Frame.word,h]
    · simp [Erdos151LinkForms.read,eq,Frame.word,h,show C.adj (f.pt j) (f.pt i) ↔ C.adj (f.pt i) (f.pt j) from ⟨C.symm,C.symm⟩]

def Frame.relabel (f : Frame C v) (p : Perm8) : Frame C v where
  pt := fun i => f.pt (p.f i)
  inj := fun {i j} h => (p.leftInv i).symm.trans ((congrArg p.inv (f.inj h)).trans (p.leftInv j))
  covers x := (f.covers x).trans ⟨fun ⟨j,e⟩ => ⟨p.inv j,by simpa [p.rightInv] using e⟩,fun ⟨i,e⟩ => ⟨_,e⟩⟩

private theorem Frame.permuted (f : Frame C v) (p : Perm8) : (f.relabel p).word = permWord f.word p.f := by
  classical
  funext k
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (f.read_word _ _).symm

private theorem Frame.card_word (f : Frame C v) : card f.word = C.linkEdges v := by
  classical
  let L := C.neighbors v
  let S := select (pairs L L) (fun e => e.1 < e.2 ∧ C.adj e.1 e.2)
  let T := (List.finRange 28).filter f.word
  let edge := fun k : K => key (f.pt (ends k).1) (f.pt (ends k).2)
  have count : S.length = C.linkEdges v := by
    rw [show S.length = total (pairs L L) (fun e => flag (e.1 < e.2 ∧ C.adj e.1 e.2)) from (total_flag ..).symm,total_pairs]
    exact total_eq (fun a _ => total_flag L _)
  have matchKey {a b d e : Fin n} (h : key a b = key d e) : (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
    simp only [key] at h
    split at h <;> split at h <;> grind only [Prod.mk.inj]
  have inj {k l : K} (eq : edge k = edge l) : k = l := by
    rcases matchKey eq with h|h
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2]
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2,index_flip]
  have ndT : T.Nodup := (List.nodup_finRange 28).sublist List.filter_sublist
  have ndE : (T.map edge).Nodup := List.Nodup.map (f := edge) (fun {_ _} h => inj h) ndT
  have ndL : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have ndS : S.Nodup := (pairs_nodup ndL ndL).sublist List.filter_sublist
  have eq : (T.map edge).Perm S := by
    apply (List.perm_ext_iff_of_nodup ndE ndS).mpr
    rintro ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨k,mem,eq⟩ := List.mem_map.mp h
      let x := f.pt (ends k).1
      let y := f.pt (ends k).2
      have xy : C.adj x y := of_decide_eq_true (List.mem_filter.mp mem).2
      have hx : x ∈ L := mem_neighbors.mpr (f.near _)
      have hy : y ∈ L := mem_neighbors.mpr (f.near _)
      have ne : x ≠ y := fun e => C.irr y (e ▸ xy)
      change (if x < y then (x,y) else (y,x)) = (a,b) at eq
      split at eq
      · rw [←eq]; exact mem_select.mpr ⟨mem_pairs hx hy,by assumption,xy⟩
      · have yx : y < x := by omega
        rw [←eq]; exact mem_select.mpr ⟨mem_pairs hy hx,yx,C.symm xy⟩
    · intro mem
      obtain ⟨m,lt,ab⟩ := mem_select.mp mem
      obtain ⟨x,hx,bs⟩ := List.mem_flatMap.mp m
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp bs
      cases eq
      obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx)
      obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy)
      have ne : i ≠ j := fun h => C.irr _ (h ▸ ab)
      refine List.mem_map.mpr ⟨index i j,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,?_⟩
      · exact (Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2
      · rcases ends_index i j ne with h|h
        · simp [edge,h,key_lt lt]
        · simp [edge,h,key_comm (f.pt j) (f.pt i),key_lt lt]
  simpa [card,T] using eq.length_eq.trans count

private theorem Frame.cut_bound (f : Frame C v) (minimal : C.EdgeMinimal) (s : Nat) :
    2 ≤ card (inside f.word s) := by
  classical
  apply Nat.le_of_not_gt
  intro few
  let cutEdges := (List.finRange 28).filter (inside f.word s)
  have short : cutEdges.length ≤ 1 := by change cutEdges.length < 2 at few; omega
  obtain ⟨k,hk⟩ : ∃ k : K, ∀ l ∈ cutEdges, l = k := by
    cases e : cutEdges with
    | nil => exact ⟨0,by simp⟩
    | cons k rest =>
      have : rest = [] := List.length_eq_zero_iff.mp (by rw [e] at short; simp only [List.length_cons] at short; omega)
      subst rest; exact ⟨k,by simp⟩
  let side := fun x => ∃ i : I, f.pt i = x ∧ s.testBit i.val = true
  have idxSide (i : I) : side (f.pt i) ↔ s.testBit i.val = true :=
    ⟨fun ⟨j,eq,yes⟩ => f.inj eq ▸ yes,fun yes => ⟨i,rfl,yes⟩⟩
  apply minimal.no_almost_cut_link ⟨f.pt 0,f.near 0⟩ (fun e => mem_neighbors.mpr e)
  refine ⟨side,f.pt (ends k).1,f.pt (ends k).2,?_⟩
  intro x hx y hy e same
  obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx)
  obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy)
  have ab := e.2.2
  have ne : i ≠ j := fun eq => C.irr _ (eq ▸ ab)
  have sides : s.testBit i.val = s.testBit j.val :=
    Bool.eq_iff_iff.mpr ((idxSide i).symm.trans (same.trans (idxSide j)))
  have mem : index i j ∈ cutEdges := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2,?_⟩⟩
    rcases ends_index i j ne with h|h <;> simp [h,sides]
  rw [←hk _ mem]
  rcases ends_index i j ne with h|h <;> simp [h,SameEdge]

theorem saturated_models (minimal : C.EdgeMinimal) (four : C.FourFree)
    (eight : (C.neighbors v).length = 8) (tight : C.linkEdges v = 12) :
    Nonempty (LinkModel C v ladder) ∨ Nonempty (LinkModel C v other) := by
  obtain ⟨initial⟩ := exists_frame eight
  obtain ⟨f,_,opt⟩ := minimize (fun _ : Frame C v => True) (fun f => 268435455 - score f.word) (seed := initial) trivial
  have cap (w : Word) : score w ≤ 268435455 := by
    have h : score w ≤ score (fun _ => true) := total_le (fun i _ => by cases w i <;> simp)
    exact Nat.le_trans h (by decide)
  have ok : Admissible f.word := {
    twelve := f.card_word.trans tight
    triangle := fun i j k a b c => four (f.near i) (f.near j) (f.near k) ((f.read_word _ _).mp a) ((f.read_word _ _).mp b) ((f.read_word _ _).mp c)
    cut := f.cut_bound minimal
    lex := fun a b => by
      have h := opt (f.relabel (.transpose a b)) trivial
      rw [f.permuted] at h
      change 268435455 - score f.word ≤ 268435455 - score (permWord f.word (swap a b)) at h
      have := cap f.word; have := cap (permWord f.word (swap a b)); omega }
  have convert {g} (h : Fits f.word g) : Nonempty (LinkModel C v g) := by
    obtain ⟨p,good⟩ := h
    exact ⟨f.relabel p,fun i j => (f.read_word _ _).symm.trans (by rw [good])⟩
  exact (classify f.word ok).elim (fun h => .inl (convert h)) (fun h => .inr (convert h))

end
end Erdos151Global.Graph
end

section
/- Equality of the global incidence counts leaves no redundant triangle equation.
The eight faces of an octahedron supply such a redundancy by alternating signs. -/
namespace Erdos151Global.Graph
open Erdos151Incidence Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}

def RegularEight (C : Graph (Fin n)) := ∀ v ∈ C.activeVertices, (C.neighbors v).length = 8

private theorem tight_rows {V : Type} {xs : List V} {f g : V → Nat}
    (le : ∀ x ∈ xs, f x ≤ g x) (ge : total xs g ≤ total xs f) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hd := le x (by simp)
    have tail : ∀ y ∈ xs, f y ≤ g y := fun y hy => le y (by simp [hy])
    have ht := total_le tail
    simp only [total_cons] at ge
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · exact ih tail (by omega) y mem

theorem EdgeMinimal.saturation (minimal : C.EdgeMinimal) (four : C.FourFree) (regular : C.RegularEight) :
    (∀ v ∈ C.activeVertices, C.linkEdges v = 12) ∧ C.triKeys.length = C.edgeKeys.length := by
  have localLe (v) (hv : v ∈ C.activeVertices) : 2 * C.linkEdges v ≤ 3 * (C.neighbors v).length := by
    have h := regular v hv
    have := minimal.link_edges_le_twelve four h
    omega
  have rank := minimal.incidence_inequality
  have point := tight_rows localLe rank
  refine ⟨fun v hv => by have := point v hv; have := regular v hv; omega,?_⟩
  have back := total_le localLe
  rw [total_scale,total_scale,count_degrees,count_links] at back
  have := minimal.edges_le_triangles
  omega

private def sorted (a b c : Fin n) : TriKey n :=
  if a < b then if b < c then (a,b,c) else if a < c then (a,c,b) else (c,a,b)
  else if a < c then (b,a,c) else if b < c then (b,c,a) else (c,b,a)

private theorem sorted_vertices (a b c x : Fin n) :
    x ∈ [(sorted a b c).1,(sorted a b c).2.1,(sorted a b c).2.2] ↔ x ∈ [a,b,c] := by
  unfold sorted
  split <;> split <;> (try split) <;> simp [or_left_comm,or_comm]

private theorem sorted_face {a b c : Fin n} (t : C.Triangle a b c) :
    sorted a b c ∈ C.triKeys ∧ ∀ w : EdgeKey n → Int,
    dot C.edgeKeys (incidence (sorted a b c)) w = w (key a b) + w (key a c) + w (key b c) := by
  obtain ⟨ab,ac,bc⟩ := t
  have ne {i j} (h : C.adj i j) : i ≠ j := fun e => C.irr j (e ▸ h)
  have := ne ab; have := ne ac; have := ne bc
  have ba := C.symm ab; have ca := C.symm ac; have cb := C.symm bc
  have e₁ := key_comm a b; have e₂ := key_comm a c; have e₃ := key_comm b c
  unfold sorted
  split <;> split <;> (try split) <;> constructor
  all_goals first
    | exact triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩
    | intro w
      rw [triangle_row (triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩)] <;> grind only

structure Octahedron (C : Graph (Fin n)) where
  p : Bool → Fin n
  q : Bool → Fin n
  r : Bool → Fin n
  pNe : p false ≠ p true
  qNe : q false ≠ q true
  rNe : r false ≠ r true
  pq : ∀ i j, C.adj (p i) (q j)
  pr : ∀ i k, C.adj (p i) (r k)
  qr : ∀ j k, C.adj (q j) (r k)

theorem EdgeMinimal.no_octahedron (minimal : C.EdgeMinimal) (square : C.triKeys.length ≤ C.edgeKeys.length)
    (o : Octahedron C) : False := by
  classical
  let face := fun i j k => sorted (o.p i) (o.q j) (o.r k)
  have tri (i j k : Bool) : C.Triangle (o.p i) (o.q j) (o.r k) := ⟨o.pq i j,o.pr i k,o.qr j k⟩
  have mem (i j k : Bool) := (sorted_face (tri i j k)).1
  let t := face false false false
  let rest := C.triKeys.erase t
  have shorter : (rest.map incidence).length < C.edgeKeys.length := by
    have len := (List.perm_cons_erase (mem false false false)).length_eq
    change C.triKeys.length = (t :: rest).length at len
    simp only [List.length_cons,List.length_map] at *
    omega
  obtain ⟨w,⟨e,he,nonzero⟩,ann⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (rest.map incidence) shorter
  have off (s : TriKey n) (hs : s ∈ C.triKeys) (ne : s ≠ t) : dot C.edgeKeys (incidence s) w = 0 :=
    ann _ (List.mem_map.mpr ⟨s,(List.mem_erase_of_ne ne).mpr hs,rfl⟩)
  have distinct {x y} (edge : C.adj x y) : x ≠ y := fun h => C.irr y (h ▸ edge)
  have missing (i j k : Bool) (different : i = true ∨ j = true ∨ k = true) : face i j k ≠ t := by
    intro same
    have inside (x : Fin n) (h : x ∈ [o.p i,o.q j,o.r k]) : x ∈ [o.p false,o.q false,o.r false] := by
      have prev := (sorted_vertices _ _ _ x).mpr h
      change x ∈ [(face i j k).1,(face i j k).2.1,(face i j k).2.2] at prev
      rw [same] at prev
      exact (sorted_vertices _ _ _ x).mp prev
    rcases different with rfl|rfl|rfl
    · have h := inside (o.p true) (by simp)
      simp [Ne.symm o.pNe,distinct (o.pq true false),distinct (o.pr true false)] at h
    · have h := inside (o.q true) (by simp)
      simp [Ne.symm o.qNe,Ne.symm (distinct (o.pq false true)),distinct (o.qr true false)] at h
    · have h := inside (o.r true) (by simp)
      simp [Ne.symm o.rNe,Ne.symm (distinct (o.pr false true)),Ne.symm (distinct (o.qr false true))] at h
  have known (i j k : Bool) (d : i = true ∨ j = true ∨ k = true) :
      w (key (o.p i) (o.q j)) + w (key (o.p i) (o.r k)) + w (key (o.q j) (o.r k)) = 0 :=
    ((sorted_face (tri i j k)).2 w).symm.trans (off _ (mem i j k) (missing i j k d))
  have last : dot C.edgeKeys (incidence t) w = 0 := by
    rw [(sorted_face (tri false false false)).2 w]
    have := known false false true (by simp)
    have := known false true false (by simp)
    have := known true false false (by simp)
    have := known false true true (by simp)
    have := known true false true (by simp)
    have := known true true false (by simp)
    have := known true true true (by simp)
    omega
  exact nonzero (minimal.trivial_kernel w (fun s hs => by
    by_cases eq : s = t
    · exact eq ▸ last
    · exact off s hs eq) e he)

end
end Erdos151Global.Graph
end

section
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}

def codegree (C : Graph (Fin n)) (u v : Fin n) :=
  (select (List.finRange n) (fun z => C.adj u z ∧ C.adj v z)).length

theorem codegree_symm (C : Graph (Fin n)) (u v : Fin n) : C.codegree u v = C.codegree v u := by
  have eq : (fun z => C.adj u z ∧ C.adj v z) = (fun z => C.adj v z ∧ C.adj u z) :=
    funext (fun _ => propext And.comm)
  simp only [codegree,eq]

def formDegree (g : I → I → Bool) (i : I) := ((List.finRange 8).filter (g i)).length

theorem LinkModel.codegree {g} (m : LinkModel C v g) (i : I) :
    C.codegree v (m.pt i) = formDegree g i := by
  let ix := (List.finRange 8).filter (g i)
  let ns := select (List.finRange n) (fun z => C.adj v z ∧ C.adj (m.pt i) z)
  have clean : ix.Nodup := (List.nodup_finRange 8).sublist List.filter_sublist
  have nd : (ix.map m.pt).Nodup :=
    List.Nodup.map (f := m.pt) (fun {_ _} h => m.inj h) clean
  have nds : ns.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have perm : ns.Perm (ix.map m.pt) := by
    apply (List.perm_ext_iff_of_nodup nds nd).mpr
    intro z
    constructor
    · intro hz
      obtain ⟨vz,iz⟩ := (mem_select.mp hz).2
      obtain ⟨j,rfl⟩ := (m.covers z).mp vz
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,(m.adj _ _).mp iz⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact mem_select.mpr ⟨List.mem_finRange _,m.near _,(m.adj _ _).mpr (List.mem_filter.mp hj).2⟩
  change ns.length = ix.length
  simpa only [List.length_map] using perm.length_eq

private def DegreeRules (g : I → I → Bool) := ∀ i j, g i j = true →
  (formDegree g i = 2 → formDegree g j = 4) ∧ (formDegree g i = 4 → formDegree g j ≠ 4)
private theorem rules_ladder : DegreeRules ladder := by unfold DegreeRules; decide
private theorem rules_other : DegreeRules other := by unfold DegreeRules; decide

theorem EdgeMinimal.ladder_links (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight)
    {v : Fin n} (active : v ∈ C.activeVertices) : Nonempty (LinkModel C v ladder) := by
  let forms := fun (z : Fin n) (hz : z ∈ C.activeVertices) =>
    saturated_models minimal four (reg z hz) ((minimal.saturation four reg).1 z hz)
  have rules {z x y : Fin n} (zx : C.adj z x) (zy : C.adj z y) (xy : C.adj x y) :
      (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) := by
    have lift {g} (m : LinkModel C z g) (r : DegreeRules g) :
        (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) := by
      obtain ⟨i,hi⟩ := (m.covers _).mp zx
      obtain ⟨j,hj⟩ := (m.covers _).mp zy
      exact (show (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) by
        rw [←hi,←hj,m.codegree,m.codegree]
        exact r i j ((m.adj _ _).mp (hi.symm ▸ hj.symm ▸ xy)))
    rcases forms z (mem_select.mpr ⟨List.mem_finRange _,x,zx⟩) with hm | hm
    · exact hm.elim (fun m => lift m rules_ladder)
    · exact hm.elim (fun m => lift m rules_other)
  rcases forms v active with good | hm
  · exact good
  · obtain ⟨m⟩ := hm
    let x := m.pt 1
    let z := m.pt 0
    have vx : C.adj v x := m.near _
    have vz : C.adj v z := m.near _
    have xz : C.adj x z := (m.adj 1 0).mpr (by decide)
    have two : C.codegree v x = 2 := (m.codegree 1).trans (by decide)
    have a := (rules vx vz xz).1 two
    have b := (rules (C.symm vx) xz vz).1 ((codegree_symm C x v).trans two)
    exact False.elim ((rules (C.symm vz) (C.symm xz) vx).2 ((codegree_symm C z v).trans a) ((codegree_symm C z x).trans b))

end
end Erdos151Global.Graph
end

section
/- Boundary colorings for a Möbius ladder with vertex zero removed.
Each entry gives a family of two spoke assignments and their seven colors.
The kernel checks both assignments against all nine surviving edges. -/
namespace Erdos151LinkForms
abbrev Port := Fin 3
abbrev Family := Fin 4
def port (i : Port) : I := #[1,4,7][i.val]
def sideEdge (i : Fin 9) : I × I := #[(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,5),(2,6),(3,7)][i.val]
def mixed (a b c : Bool) : Bool := !((a == b) && (a == c))
def portColor (f : Family) (t : Bool) (i : Port) : Bool :=
  let first := if f.val < 2 then f.val == 1 else t
  if i.val == 0 then first else if i.val == 1 then (if f.val < 2 then t else f.val == 3) else !first

private def table : Array Nat := #[
  46424,46424,23253,46544,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23253,23253,46408,46408,46408,46408,23133,23189,23189,23189,12106,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,7709,23189,23189,23189,3914,19274,19274,19274,
  46424,46424,23403,46544,46408,46408,46408,46408,54616,54616,23189,53648,54600,54600,54600,53576,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,38288,38152,38152,38152,38152,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,23189,38152,38152,38152,38152,
  46424,46416,23253,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,14933,45392,46408,46408,46408,45376,23125,23125,23125,23125,11082,11082,11082,11074,
  46424,46416,6741,45392,46408,46408,46408,45376,6677,6677,6677,6677,2890,2890,2890,2882,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,55632,23189,53584,19274,19274,19274,53568,
  38232,38224,23339,37200,38216,38216,38216,37184,38168,38160,23189,37136,38152,38152,38152,37120,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  38232,38224,6955,37200,38216,38216,38216,37184,38168,38160,6677,37136,38152,38152,38152,37120,
  22229,23253,21205,21205,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  13917,23253,14037,21205,46408,46408,46408,46408,22109,23189,21141,21141,22093,19274,21069,21125,
  5725,23403,5995,21355,46408,46408,46408,46408,5661,23189,5781,21141,5645,19274,5645,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,54600,54600,54600,53576,
  22315,23339,21291,21291,38216,38216,38216,38216,22165,23189,21141,21141,38152,38152,38152,38152,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  5931,23339,5931,21291,38216,38216,38216,38216,5661,23189,5781,21141,38152,38152,38152,38152,
  23253,23253,21205,21205,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  13909,14933,12885,12885,46408,46408,46408,45376,23125,23125,21077,21077,10058,11082,21061,21061,
  5717,6741,4693,4693,46408,46408,46408,45376,5653,6677,4629,4629,5645,2890,4613,4613,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,53568,
  23339,23339,21291,21283,38216,38216,38216,37184,23189,23189,21141,21141,38152,38152,38152,37120,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  5931,6955,4907,4899,38216,38216,38216,37184,5653,6677,4629,4629,38152,38152,38152,37120]
set_option maxRecDepth 16000 in
private def entry (b : Fin 512) := table[b.val]'(by exact b.isLt)
def family (b : Fin 512) : Family := ⟨entry b % 4,Nat.mod_lt _ (by decide)⟩
def spoke (b : Fin 512) (t : Bool) (i : I) :=
  let w := if t then entry b / 512 else entry b / 4
  w.testBit (i.val-1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem valid_spokes : ∀ (b : Fin 512) (t : Bool),
    (∀ i : Fin 9, mixed (spoke b t (sideEdge i).1) (spoke b t (sideEdge i).2) (b.val.testBit i.val) = true) ∧
    (∀ i : Port, spoke b t (port i) = portColor (family b) t i) := by decide

def permutationAt (a b c : Port) (i : Port) : Port := #[a,b,c][i.val]

/-- If the two middle ports differ, the two families can choose compatible
assignments and a color for the edge joining the centers. -/
theorem align_ports : ∀ (a b c : Port), a ≠ b → a ≠ c → b ≠ c → b ≠ 1 →
    ∀ f g : Family, ∃ t u z : Bool, ∀ i : Port, mixed z (portColor f t i) (portColor g u (permutationAt a b c i)) = true := by decide

theorem edge_covered : ∀ i j : I, i ≠ 0 → j ≠ 0 → ladder i j = true →
    ∃ k : Fin 9, sideEdge k = (i,j) ∨ sideEdge k = (j,i) := by decide
theorem at_zero : ∀ i : I, ladder 0 i = true ↔ ∃ j : Port, port j = i := by decide
theorem port_inj : ∀ i j : Port, port i = port j → i = j := by decide

def encodeNine (f : Fin 9 → Bool) : Fin 512 :=
  let b := BitVec.ofBoolListLE (List.ofFn f)
  ⟨b.toNat,by have h := b.isLt; simpa [b] using h⟩

theorem encodeNine_bit (f : Fin 9 → Bool) (k : Fin 9) : (encodeNine f).val.testBit k.val = f k := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD k.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  have lt : k.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using k.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_ofFn]

end Erdos151LinkForms
end

section
/- A coloring extension over two adjacent centers. When their ladder chords
point to different common neighbors, the boundary colors always extend. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {u v : Fin n}

private theorem mix₁ : ∀ a b c : Bool, mixed a b c = mixed b a c := by decide
private theorem mix₂ : ∀ a b c : Bool, mixed a b c = mixed a c b := by decide
private theorem mix₃ : ∀ a b c : Bool, mixed a b c = mixed c b a := by decide

def Coloring.bit {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) :=
  @decide (col.red.adj x y) (Classical.propDecidable _)
theorem Coloring.bit_symm {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) : col.bit x y = col.bit y x := by
  classical
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((show col.red.adj x y ↔ col.red.adj y x from
    ⟨col.red.symm,col.red.symm⟩).trans decide_eq_true_iff.symm))
theorem Coloring.bit_mixed {G : Graph (Fin n)} (col : G.Coloring) {x y z : Fin n} (h : G.Triangle x y z) :
    mixed (col.bit x y) (col.bit x z) (col.bit y z) = true := by
  classical
  have red {a b} (h : col.bit a b = true) : col.red.adj a b := of_decide_eq_true h
  have blue {a b} (edge : G.adj a b) (no : col.bit a b = false) : col.blue.adj a b :=
    (col.edge.mp edge).resolve_left (fun r => Bool.noConfusion (no.symm.trans (decide_eq_true r)))
  cases a : col.bit x y <;> cases b : col.bit x z <;> cases c : col.bit y z <;> try rfl
  · exact False.elim (col.blueFree ⟨blue h.1 a,blue h.2.1 b,blue h.2.2 c⟩)
  · exact False.elim (col.redFree ⟨red a,red b,red c⟩)

private theorem glue {u v : Fin n} (uv : C.adj u v) (col : (C.erase u v).Coloring)
    (f g : Fin n → Bool) (z : Bool)
    (left : ∀ {a b}, C.Triangle u a b → a ≠ v → b ≠ v → mixed (f a) (f b) (col.bit a b) = true)
    (right : ∀ {a b}, C.Triangle v a b → a ≠ u → b ≠ u → mixed (g a) (g b) (col.bit a b) = true)
    (both : ∀ {a}, C.adj u a → C.adj v a → mixed z (f a) (g a) = true) : Nonempty C.Coloring := by
  let color := fun x y => if x = u then (if y = v then z else f y) else
    if y = u then (if x = v then z else f x) else if x = v then g y else if y = v then g x else col.bit x y
  have ne {a b} (ab : C.adj a b) : a ≠ b := fun eq => C.irr b (eq ▸ ab)
  have un := ne uv
  have flip (a b : Fin n) : color a b = color b a := by
    by_cases au : a = u <;> by_cases bu : b = u <;> by_cases av : a = v <;> by_cases bv : b = v <;>
      simp [color,au,bu,av,bv,un,Ne.symm un,col.bit_symm a b] at * <;> grind only
  have atU {a b : Fin n} (tri : C.Triangle u a b) :
      mixed (color u a) (color u b) (color a b) = true := by
    obtain ⟨ua,ub,ab⟩ := tri
    have au := Ne.symm (ne ua); have bu := Ne.symm (ne ub)
    by_cases av : a = v
    · subst a
      simpa [color,un,Ne.symm un,bu,Ne.symm (ne ab)] using both ub ab
    by_cases bv : b = v
    · subst b
      simpa [color,un,Ne.symm un,au,av,mix₁ (f a) z] using both ua (C.symm ab)
    simpa [color,au,bu,av,bv] using left ⟨ua,ub,ab⟩ av bv
  have atV {a b : Fin n} (tri : C.Triangle v a b) (au : a ≠ u) (bu : b ≠ u) :
      mixed (color v a) (color v b) (color a b) = true := by
    simpa [color,Ne.symm un,au,bu,Ne.symm (ne tri.1),Ne.symm (ne tri.2.1)] using right tri au bu
  apply coloring_of_bits C color flip
  intro a b c tri e₁ e₂
  have contradiction (ok : mixed (color a b) (color a c) (color b c) = true) : False := by
    simp [mixed,←e₁,←e₂] at ok
  apply contradiction
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases au : a = u
  · subst a; exact atU ⟨ab,ac,bc⟩
  by_cases bu : b = u
  · subst b; rw [flip a u,mix₂]; exact atU ⟨C.symm ab,bc,ac⟩
  by_cases cu : c = u
  · subst c; rw [flip a u,flip b u,mix₃,mix₁]; exact atU ⟨C.symm ac,C.symm bc,ab⟩
  by_cases av : a = v
  · subst a; exact atV ⟨ab,ac,bc⟩ bu cu
  by_cases bv : b = v
  · subst b; rw [flip a v,mix₂]; exact atV ⟨C.symm ab,bc,ac⟩ au cu
  by_cases cv : c = v
  · subst c; rw [flip a v,flip b v,mix₃,mix₁]; exact atV ⟨C.symm ac,C.symm bc,ab⟩ au bu
  have kept {a b : Fin n} (e : C.adj a b) (hu : a ≠ u) (hv : a ≠ v) : (C.erase u v).adj a b :=
    ⟨e,fun h => h.elim (fun z => hu z.1) (fun z => hv z.1)⟩
  simpa [color,au,bu,cu,av,bv,cv] using col.bit_mixed ⟨kept ab au av,kept ac au av,kept bc bu bv⟩

private def boundary {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool) : Fin 512 :=
  encodeNine (fun k => base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2))

private theorem local_paint {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool)
    (sym : ∀ a b, base a b = base b a) (t : Bool) :
    ∃ f : Fin n → Bool,
      (∀ {a b}, C.Triangle x a b → a ≠ m.pt 0 → b ≠ m.pt 0 → mixed (f a) (f b) (base a b) = true) ∧
      ∀ i : Port, f (m.pt (port i)) = portColor (family (boundary m base)) t i := by
  classical
  let b := boundary m base
  let f := fun z => if h : ∃ i, m.pt i = z then spoke b t (Classical.choose h) else false
  have actual (i : I) : f (m.pt i) = spoke b t i := by
    have h : ∃ j, m.pt j = m.pt i := ⟨i,rfl⟩
    simp [f,h,m.inj (Classical.choose_spec h)]
  refine ⟨f,?_,fun i => (actual _).trans ((valid_spokes b t).2 i)⟩
  intro a c tri a0 c0
  obtain ⟨i,rfl⟩ := (m.covers _).mp tri.1
  obtain ⟨j,rfl⟩ := (m.covers _).mp tri.2.1
  have ni : i ≠ 0 := fun h => a0 (congrArg m.pt h)
  have nj : j ≠ 0 := fun h => c0 (congrArg m.pt h)
  obtain ⟨k,h⟩ := edge_covered i j ni nj ((m.adj _ _).mp tri.2.2)
  have val := (valid_spokes b t).1 k
  have encoded : b.val.testBit k.val = base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2) := encodeNine_bit _ _
  rw [encoded] at val
  rw [actual,actual]
  rcases h with h|h
  · simpa [h] using val
  · simpa [h,sym (m.pt j) (m.pt i),mix₁ (spoke b t j) (spoke b t i)] using val

private theorem port_cover (m : LinkModel C u ladder) (root : m.pt 0 = v) {a : Fin n}
    (ua : C.adj u a) (va : C.adj v a) : ∃ i : Port, m.pt (port i) = a := by
  obtain ⟨i,rfl⟩ := (m.covers _).mp ua
  obtain ⟨k,hk⟩ := (at_zero i).mp ((m.adj 0 i).mp (root.symm ▸ va))
  exact ⟨k,congrArg m.pt hk⟩

/-- The chord through the other center must select the same common neighbor
at both ends of a core edge. -/
theorem EdgeMinimal.chords_agree (minimal : C.EdgeMinimal)
    (m : LinkModel C u ladder) (l : LinkModel C v ladder) (hm : m.pt 0 = v) (hl : l.pt 0 = u) :
    m.pt 4 = l.pt 4 := by
  classical
  apply Classical.byContradiction
  intro diff
  have uv : C.adj u v := hm ▸ m.near 0
  obtain ⟨col⟩ := minimal.2 (C.erase u v) (fun ⦃_ _⦄ h => h.1) ⟨u,v,uv,fun h => h.2 (.inl ⟨rfl,rfl⟩)⟩
  have find (i : Port) : ∃ j : Port, l.pt (port j) = m.pt (port i) := by
    apply port_cover l hl
    · rw [←hm]; exact (m.adj _ _).mpr ((at_zero _).mpr ⟨i,rfl⟩)
    · exact m.near _
  let p := fun i => Classical.choose (find i)
  have spec (i : Port) : l.pt (port (p i)) = m.pt (port i) := Classical.choose_spec (find i)
  have inj {i j : Port} (eq : p i = p j) : i = j :=
    port_inj _ _ (m.inj ((spec i).symm.trans ((congrArg (fun k => l.pt (port k)) eq).trans (spec j))))
  have different : p 1 ≠ 1 := fun eq => diff (by simpa [eq,port] using (spec 1).symm)
  obtain ⟨t,s,z,join⟩ := align_ports (p 0) (p 1) (p 2) (fun e => (by decide : (0:Port) ≠ 1) (inj e))
    (fun e => (by decide : (0:Port) ≠ 2) (inj e)) (fun e => (by decide : (1:Port) ≠ 2) (inj e)) different
    (family (boundary m col.bit)) (family (boundary l col.bit))
  obtain ⟨f,goodF,portsF⟩ := local_paint m col.bit col.bit_symm t
  obtain ⟨g,goodG,portsG⟩ := local_paint l col.bit col.bit_symm s
  apply minimal.1 (glue uv col f g z (hm ▸ goodF) (hl ▸ goodG) ?_)
  intro a ua va
  obtain ⟨i,rfl⟩ := port_cover m hm ua va
  rw [portsF,←spec i,portsG]
  have eq : permutationAt (p 0) (p 1) (p 2) i = p i := by
    have h := (by decide : ∀ k : Port, k = 0 ∨ k = 1 ∨ k = 2) i
    rcases h with rfl|rfl|rfl <;> rfl
  simpa only [eq] using join i

end
end Erdos151Global.Graph
end

section
/- An eight-regular K4-free minimal Ramsey core is impossible. Consistency
of ladder chords across adjacent centers forces an octahedron. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange Erdos151Threshold13
noncomputable section
variable {n : Nat} {C F : Graph (Fin n)} {v : Fin n}

private def rot (i j : I) : I := ⟨(i.val+j.val)%8,Nat.mod_lt _ (by decide)⟩
private def back (i j : I) : I := ⟨(j.val+8-i.val)%8,Nat.mod_lt _ (by decide)⟩
private def opp (i : I) := rot i 4
private theorem rotations : ∀ i j : I, back i (rot i j) = j ∧ rot i (back i j) = j := by decide
private theorem preserves : ∀ i j k : I, ladder (rot i j) (rot i k) = ladder j k := by decide
private theorem opp_preserves : ∀ i j : I, ladder (opp i) (opp j) = ladder i j := by decide
private theorem opp_twice : ∀ i : I, opp (opp i) = i := by decide
private theorem rot_zero : ∀ i : I, rot i 0 = i := by decide

private def LinkModel.rotate (m : LinkModel C v ladder) (i : I) : LinkModel C v ladder :=
  let p : Perm8 := ⟨rot i,back i,fun j => (rotations i j).1,fun j => (rotations i j).2⟩
  ⟨m.toFrame.relabel p,fun j k => (m.adj _ _).trans (by rw [preserves])⟩

private theorem mates (minimal : C.EdgeMinimal) {u v : Fin n} (m : LinkModel C u ladder) (l : LinkModel C v ladder)
    {i j : I} (a : m.pt i = v) (b : l.pt j = u) : m.pt (opp i) = l.pt (opp j) := by
  apply minimal.chords_agree (m.rotate i) (l.rotate j)
  · change m.pt (rot i 0) = v; rwa [rot_zero]
  · change l.pt (rot j 0) = u; rwa [rot_zero]

private theorem regular_octahedron (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight) :
    Nonempty (Octahedron C) := by
  have edge : ∃ u v, C.adj u v := by
    apply Classical.byContradiction
    intro none
    exact minimal.1 (coloring_of_bits C (fun _ _ => false) (fun _ _ => rfl)
      (fun {a b c} tri => False.elim (none ⟨a,b,tri.1⟩)))
  obtain ⟨v,w,vw⟩ := edge
  have model {x y} (e : C.adj x y) :=
    minimal.ladder_links four reg (mem_select.mpr ⟨List.mem_finRange _,y,e⟩)
  obtain ⟨h⟩ := model vw
  let a := h.pt 0
  let b := h.pt 1
  let c := h.pt 4
  let d := h.pt 5
  have va : C.adj v a := h.near _
  have vb : C.adj v b := h.near _
  have vc : C.adj v c := h.near _
  have vd : C.adj v d := h.near _
  have ab : C.adj a b := (h.adj 0 1).mpr (by decide)
  have ac : C.adj a c := (h.adj 0 4).mpr (by decide)
  have bd : C.adj b d := (h.adj 1 5).mpr (by decide)
  have cd : C.adj c d := (h.adj 4 5).mpr (by decide)
  obtain ⟨ma⟩ := model (C.symm va)
  obtain ⟨mb⟩ := model (C.symm vb)
  obtain ⟨i,hi⟩ := (ma.covers _).mp (C.symm va)
  obtain ⟨j,hj⟩ := (ma.covers _).mp ab
  obtain ⟨s,hs⟩ := (mb.covers _).mp (C.symm vb)
  obtain ⟨t,ht⟩ := (mb.covers _).mp (C.symm ab)
  have cpos : ma.pt (opp i) = c := mates minimal ma h hi (j := 0) rfl
  have dpos : mb.pt (opp s) = d := mates minimal mb h hs (j := 1) rfl
  let k := ma.pt (opp j)
  have kpos : k = mb.pt (opp t) := mates minimal ma mb hj ht
  have ak : C.adj a k := ma.near _
  have bk : C.adj b k := kpos ▸ mb.near (opp t)
  have parallel {x : Fin n} (m : LinkModel C x ladder) (i j : I) (e : C.adj (m.pt i) (m.pt j)) :
      C.adj (m.pt (opp i)) (m.pt (opp j)) := (m.adj _ _).mpr ((opp_preserves _ _).trans ((m.adj _ _).mp e))
  have ck : C.adj c k := cpos ▸ parallel ma i j (by rw [hi,hj]; exact vb)
  have dk : C.adj d k := by rw [←dpos,kpos]; exact parallel mb s t (by rw [hs,ht]; exact va)
  have vk : v ≠ k := by
    intro eq
    have ij : i = opp j := ma.inj (hi.trans eq)
    have cb : c = b := cpos.symm.trans ((congrArg (fun l => ma.pt (opp l)) ij).trans (by rw [opp_twice,hj]))
    exact (by decide : (4:I) ≠ 1) (h.inj cb)
  let p := fun z : Bool => if z then k else v
  let q := fun z : Bool => if z then d else a
  let r := fun z : Bool => if z then c else b
  refine ⟨p,q,r,vk,fun eq => (by decide : (0:I) ≠ 5) (h.inj eq),fun eq => (by decide : (1:I) ≠ 4) (h.inj eq),?_,?_,?_⟩
  all_goals intro x y; cases x <;> cases y <;> simp only [p,q,r,Bool.false_eq_true,ite_false,ite_true] <;>
    first | assumption | apply C.symm; assumption

/-- Isolated vertices may remain in the spanning representation. Regularity
here concerns exactly the vertices incident with a core edge. -/
theorem EdgeMinimal.not_eight_regular (minimal : C.EdgeMinimal) (four : C.FourFree) : ¬ C.RegularEight := by
  intro regular
  obtain ⟨o⟩ := regular_octahedron minimal four regular
  exact minimal.no_octahedron (Nat.le_of_eq (minimal.saturation four regular).2) o

theorem EdgeMinimal.exists_degree_ne_eight (minimal : C.EdgeMinimal) (four : C.FourFree) :
    ∃ v ∈ C.activeVertices, (C.neighbors v).length ≠ 8 := by
  apply Classical.byContradiction
  intro none
  exact minimal.not_eight_regular four (fun v hv => Classical.byContradiction (fun ne => none ⟨v,hv,ne⟩))

theorem EdgeMinimal.exists_degree_at_least_nine (minimal : C.EdgeMinimal) (four : C.FourFree) (order : 7 ≤ n) :
    ∃ v ∈ C.activeVertices, 9 ≤ (C.neighbors v).length := by
  obtain ⟨v,hv,ne⟩ := minimal.exists_degree_ne_eight four
  have lower := minimal.degree_at_least_eight four order (mem_select.mp hv).2
  change 8 ≤ (C.neighbors v).length at lower
  exact ⟨v,hv,by omega⟩

/-- The outstanding numerical input for the existing threshold-thirteen reduction. -/
def PivotBounds (F C : Graph (Fin n)) := ∀ v ∈ C.activeVertices, 9 ≤ (F.anchors C v).length →
  2 * C.linkEdges v + 7 * (C.neighbors v).length + 4 * (n - 1 - (F.anchors C v).length) ≤
    22 * (F.anchors C v).length + allowance (F.anchors C v).length

theorem ReducedCore.bounds_of_pivots (h : ReducedCore F C) (pivot : PivotBounds F C) : CoreBounds F C :=
  ⟨h.minimal.incidence_inequality,h.minimal.exists_degree_ne_eight (fun ⦃_ _ _ _⦄ ab ac ad bc bd cd =>
    h.four (h.sub ab) (h.sub ac) (h.sub ad) (h.sub bc) (h.sub bd) (h.sub cd)),pivot⟩

theorem safe_thirteen_of_pivot_bounds (order : 61 ≤ n) (threshold : RamseyThreshold n 13)
    (pivots : ∀ F C : Graph (Fin n), ReducedCore F C → PivotBounds F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 13 :=
  safe_thirteen_of_core_bounds order threshold (fun F C h => h.bounds_of_pivots (pivots F C h)) G four

end
end Erdos151Global.Graph
end

section
/- Small Ramsey bounds used for the outsiders at a pivot. All bounds
count vertices and refer to lists without repetitions. -/
namespace Erdos151SmallRamsey
open Erdos151PivotLoss Erdos151MarkerExchange
variable {V : Type} {E : V → V → Prop}

def Hom (R : V → V → Prop) (L : List V) :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b

def Cap (R : V → V → Prop) (L : List V) (k : Nat) :=
  ∀ T : List V, T ⊆ L → T.Nodup → Hom R T → T.length ≤ k

private abbrev Opp (E : V → V → Prop) := fun a b => ¬ E a b

def Ramsey (E : V → V → Prop) (c i k : Nat) :=
  ∀ L : List V, L.Nodup → Cap E L c → Cap (fun a b => ¬ E a b) L i → L.length ≤ k

theorem Cap.restrict {R : V → V → Prop} {K L : List V} {k : Nat}
    (cap : Cap R L k) (sub : K ⊆ L) : Cap R K k :=
  fun T h => cap T (fun _ hx => sub (h hx))

private theorem homCons {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {x : V} {T : List V} (h : Hom R T) (all : ∀ a ∈ T, R x a) : Hom R (x :: T) := by
  intro a ha b hb ne
  rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
  · exact False.elim (ne rfl)
  · exact all _ hb'
  · exact sym (all _ ha')
  · exact h _ ha' _ hb' ne

private theorem capNear {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {x : V} {L : List V} {k : Nat} (nd : (x :: L).Nodup) (cap : Cap R (x :: L) (k+1)) :
    Cap R (select L (R x)) k := by
  intro T sub dist h
  have inc : T ⊆ L := fun _ ht => (mem_select.mp (sub ht)).1
  have xout : x ∉ T := fun hx => (List.nodup_cons.mp nd).1 (inc hx)
  have bound := cap (x :: T) (List.cons_subset_cons _ inc) (List.nodup_cons.mpr ⟨xout,dist⟩)
    (homCons sym h (fun _ ht => (mem_select.mp (sub ht)).2))
  simpa using bound

private theorem opposite_of_one {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {L : List V} (cap : Cap R L 1) : Hom (Opp R) L := by
  intro a ha b hb ne edge
  have sub : [a,b] ⊆ L := by simp [ha,hb]
  have pair : Hom R [a,b] := homCons sym (fun x hx y hy h => by simp_all)
    (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ edge)
  have lim := cap [a,b] sub (by simp [ne]) pair
  simp at lim

theorem clique_one (sym : ∀ {a b}, E a b → E b a) (i : Nat) : Ramsey E 1 i i :=
  fun L nd c p => p L (fun _ h => h) nd (opposite_of_one sym c)

theorem independent_one (sym : ∀ {a b}, E a b → E b a) (c : Nat) : Ramsey E c 1 c := by
  intro L nd p i
  apply p L (fun _ h => h) nd
  have h := opposite_of_one (R := Opp E) (fun q r => q (sym r)) i
  exact fun a ha b hb ne => Classical.byContradiction (h a ha b hb ne)

private theorem degree_bounds (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    {L : List V} (nd : L.Nodup) (pc : Cap E L (c+1)) (pi' : Cap (Opp E) L (i+1))
    {x : V} (hx : x ∈ L) :
    (nbrs E L x).length ≤ A ∧ L.length ≤ (nbrs E L x).length + B + 1 := by
  classical
  let T := L.erase x
  have perm : L.Perm (x :: T) := List.perm_cons_erase hx
  have nd' : (x :: T).Nodup := perm.nodup_iff.mp nd
  have sub : (x :: T) ⊆ L := fun _ h => perm.mem_iff.mpr h
  have near := capNear (R := E) sym nd' (pc.restrict sub)
  have far := capNear (R := Opp E) (fun q r => q (sym r)) nd' (pi'.restrict sub)
  have into {P : V → Prop} : select T P ⊆ L :=
    fun _ h => sub (List.mem_cons_of_mem _ (mem_select.mp h).1)
  have b1 := adj _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) near (pi'.restrict into)
  have b2 := miss _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) (pc.restrict into) far
  have count : (nbrs E L x).length = (select T (E x)).length := by
    simpa [nbrs,select,irr x] using (perm.filter (fun y => decide (E x y))).length_eq
  have part := length_split (V := V) T (fun y => E x y)
  have size := perm.length_eq
  change (select T (fun y => ¬ E x y)).length ≤ B at b2
  simp only [List.length_cons] at size
  change (select T (E x)).length ≤ A at b1
  rw [count]
  refine ⟨b1,?_⟩
  calc
    L.length = T.length + 1 := size
    _ = ((select T (E x)).length + (select T (fun y => ¬ E x y)).length) + 1 := congrArg (· + 1) part.symm
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left b2 _) 1

private theorem recurrence (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B) :
    Ramsey E (c+1) (i+1) (A+B+1) := by
  intro L nd p q
  cases L with
  | nil => simp
  | cons x T =>
    have h := degree_bounds (E := E) sym irr adj miss nd p q (List.mem_cons_self (a := x) (l := T))
    omega

private theorem even_sum (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) (L : List V) :
    ∃ k, total L (fun y => (nbrs E L y).length) = 2*k := by
  classical
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons x T ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k + (nbrs E T x).length,?_⟩
    have rows := total_eq (xs := T) (f := fun y => (nbrs E (x :: T) y).length)
      (g := fun y => (nbrs E T y).length + flag (E x y)) (by
        intro y _
        by_cases e : E x y
        · simp [nbrs,select,flag,e,sym e]
        · have back : ¬ E y x := fun yx => e (sym yx)
          simp [nbrs,select,flag,e,back])
    rw [total_cons,rows,total_add,h,total_flag]
    have self : (nbrs E (x :: T) x).length = (nbrs E T x).length := by simp [nbrs,select,irr x]
    rw [self]; change _ + (2*k + (nbrs E T x).length) = _; omega

private theorem parity_nine (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    (sum : A+B+1 = 9) (odd : A % 2 = 1) : Ramsey E (c+1) (i+1) 8 := by
  intro L nd p q
  have lim := recurrence (E := E) sym irr adj miss L nd p q
  apply Classical.byContradiction; intro large
  have nine : L.length = 9 := by omega
  have degrees := total_eq (xs := L) (f := fun y => (nbrs E L y).length) (g := fun _ => A) (by
    intro x hx
    have h := degree_bounds (E := E) sym irr adj miss nd p q hx
    omega)
  obtain ⟨k,hk⟩ := even_sum (E := E) sym irr L
  rw [total_const,nine,hk] at degrees
  omega

theorem ramsey22 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 2 5 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 2) (independent_one (E := E) sym 2)

theorem ramsey23 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 3 8 :=
  parity_nine (E := E) sym irr (clique_one (E := E) sym 3) (ramsey22 (E := E) sym irr) rfl rfl

theorem ramsey32 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 2 8 :=
  parity_nine (E := E) sym irr (ramsey22 (E := E) sym irr) (independent_one (E := E) sym 3) rfl rfl

theorem ramsey33 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 3 17 :=
  recurrence (E := E) sym irr (ramsey23 (E := E) sym irr) (ramsey32 (E := E) sym irr)

theorem cap_of_triangle_free {L : List V}
    (tri : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, E a b → E a c → ¬ E b c) : Cap E L 2 := by
  intro T sub nd h
  exact Erdos151ElevenPivots.at_most_two nd (fun a ha b hb c hc ab ac bc =>
    tri a (sub ha) b (sub hb) c (sub hc) (h a ha b hb ab) (h a ha c hc ac) (h b hb c hc bc))

theorem cap_of_four_free (four : ∀ {a b c d}, E a b → E a c → E a d → E b c → E b d → ¬ E c d)
    (L : List V) : Cap E L 3 := by
  intro T _ nd h
  cases T with
  | nil => simp
  | cons a T =>
    have inT {x : V} (hx : x ∈ T) := List.mem_cons_of_mem a hx
    have spoke {x : V} (hx : x ∈ T) := h a (by simp) x (inT hx)
      (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hx))
    have bound := Erdos151ElevenPivots.at_most_two (List.nodup_cons.mp nd).2 (fun b hb c hc d hd bc bd cd =>
      four (spoke hb) (spoke hc) (spoke hd) (h b (inT hb) c (inT hc) bc)
        (h b (inT hb) d (inT hd) bd) (h c (inT hc) d (inT hd) cd))
    simp only [List.length_cons]; omega
end Erdos151SmallRamsey
end

section
/- The outsider deficit bounds in Exten298's threshold-thirteen reduction.
For a host neighborhood of size d, deleting its pivot leaves room for
at most 13-d participants. Charges below are counted in half units. -/
namespace Erdos151OutsiderPivots
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151ElevenPivots Erdos151ElevenCenter Erdos151SmallRamsey
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}

private theorem append_free {T R : List V} (sym : ∀ {x y}, E x y → E y x)
    (base : Free E R) (added : Free E T) (one : ∀ x ∈ T, Eligible E R x)
    (mix : ∀ x ∈ T, ∀ y ∈ T, ∀ t ∈ R, E x y → E x t → ¬ E y t) : Free E (T ++ R) := by
  constructor
  · intro a ha b hb ab
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR
    · exact added.1 a aT b bT ab
    · exact (one a aT).1 b bR ab
    · obtain ⟨z,bz,az⟩ := (one b bT).1 a aR (sym ab)
      exact ⟨z,az,bz⟩
    · exact base.1 a aR b bR ab
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR <;>
      rcases List.mem_append.mp hc with cT | cR
    · exact added.2 a aT b bT c cT ab ac bc
    · exact mix a aT b bT c cR ab ac bc
    · exact mix a aT c cT b bR ac ab (sym bc)
    · exact (one a aT).2 b bR c cR ab ac bc
    · exact mix b bT c cT a aR bc (sym ab) (sym ac)
    · exact (one b bT).2 a aR c cR (sym ab) bc ac
    · exact (one c cT).2 a aR b bR (sym ac) (sym bc) ab
    · exact base.2 a aR b bR c cR ab ac bc

/-- Any positive participants whose adjacent pairs have a strong endpoint
can be inserted together after deleting the pivot. -/
theorem pivot_swap_bound (G : Neighborhood E S X 12) {s : V} (hs : s ∈ S) {K : List V}
    (sub : K ⊆ X) (nd : K.Nodup) (pos : ∀ x ∈ K, 0 < points E S x s)
    (pairs : ∀ x ∈ K, ∀ y ∈ K, E x y → Strong E (nbrs E S x) x s ∨ Strong E (nbrs E S y) y s) :
    K.length + S.length ≤ 13 := by
  let R := select S (· ≠ s)
  have spoke {x : V} (hx : x ∈ K) : E x s := (mem_select.mp (positive_info (pos x hx)).1).2
  have strongTri {x y t : V} (hx : x ∈ K) (hy : y ∈ K) (ht : t ∈ R)
      (strong : Strong E (nbrs E S x) x s) (xy : E x y) (xt : E x t) (yt : E y t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm (spoke hy)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke hx)) (G.symm (spoke hy)) (joined t (mem_select.mpr ⟨ts,xt⟩) ne) xy xt yt
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,
    fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safe := append_free (E := E) G.symm safeR (free_of_common_center (E := E) G.symm G.four (fun _ h => spoke h))
    (fun x hx => eligible_of_clear (positive_info (pos x hx)).2) (by
      intro x hx y hy t ht xy xt yt
      rcases pairs x hx y hy xy with st | st
      · exact strongTri hx hy ht st xy xt yt
      · exact strongTri hy hx ht st (G.symm xy) yt xt)
  have dist : (K ++ R).Nodup := List.nodup_append.mpr ⟨nd,G.distinct.sublist List.filter_sublist,
    fun _ hx _ ht eq => G.exterior _ (sub hx) (eq ▸ (mem_select.mp ht).1)⟩
  have bound := G.cap (K ++ R) dist safe
  have size := select_omit_length G.distinct hs
  change R.length + 1 = S.length at size
  rw [List.length_append] at bound
  omega

/-- The total half-unit load on one pivot is at most four times the
number of outsiders that could be inserted after its deletion. -/
theorem pivot_load (G : Neighborhood E S X 12) {s : V} (hs : s ∈ S) :
    total X (fun x => points E S x s) ≤ 4 * (13 - S.length) := by
  classical
  let f := fun x => points E S x s
  let D := select X (fun x => 0 < f x)
  let strong := fun x => Strong E (nbrs E S x) x s
  let A := select D strong
  let W := select D (fun x => ¬ strong x)
  have inD {x : V} (mem : x ∈ D) : x ∈ X ∧ 0 < f x := mem_select.mp mem
  have aD {x : V} (mem : x ∈ A) : x ∈ D := (mem_select.mp mem).1
  have wD {x : V} (mem : x ∈ W) : x ∈ D := (mem_select.mp mem).1
  have dw : D.Nodup := G.distinctOutside.sublist List.filter_sublist
  have wa : A.Nodup := dw.sublist List.filter_sublist
  have ww : W.Nodup := dw.sublist List.filter_sublist
  have spoke {x : V} (mem : x ∈ W) : E x s := (mem_select.mp (positive_info (inD (wD mem)).2).1).2
  have safeW := free_of_common_center (E := E) G.symm G.four (fun x (h : x ∈ W) => spoke h)
  have weakCap := G.cap W ww safeW
  have tri := cap_of_triangle_free safeW.2
  have exchange (J : List V) (sub : J ⊆ W) (nd : J.Nodup) (h : Hom (fun a b => ¬ E a b) J) :
      A.length + J.length + S.length ≤ 13 := by
    have inside {x : V} (hx : x ∈ A ++ J) : x ∈ D := (List.mem_append.mp hx).elim aD (fun j => wD (sub j))
    have dist : (A ++ J).Nodup := List.nodup_append.mpr ⟨wa,nd,fun x hx y hy eq =>
      (mem_select.mp (sub hy)).2 (eq ▸ (mem_select.mp hx).2)⟩
    have cap := pivot_swap_bound G hs (fun _ hx => (inD (inside hx)).1) dist (fun _ hx => (inD (inside hx)).2) (by
      intro x hx y hy xy
      rcases List.mem_append.mp hx with ax | jx
      · exact .inl (mem_select.mp ax).2
      rcases List.mem_append.mp hy with ay | jy
      · exact .inr (mem_select.mp ay).2
      exact False.elim (h x jx y jy (fun eq => G.irr y (eq ▸ xy)) xy))
    simpa only [List.length_append] using cap
  let r := 13 - S.length - A.length
  have base := exchange [] (by simp) (by simp) (by simp [Hom])
  simp only [List.length_nil,Nat.add_zero] at base
  have cap : Cap (fun a b => ¬ E a b) W r := by
    intro T sub nd h
    have lim := exchange T sub nd h
    dsimp [r]; omega
  have weak : W.length ≤ 4*r := by
    by_cases zero : r = 0
    · cases val : W with
      | nil => simp
      | cons x T =>
        have work := cap [x] (by simp [val]) (by simp) (by simp [Hom])
        simp [zero] at work
    by_cases one : r = 1
    · have lim := independent_one (E := E) G.symm 2 W ww tri (one ▸ cap)
      omega
    by_cases two : r = 2
    · have lim := ramsey22 (E := E) G.symm G.irr W ww tri (two ▸ cap)
      omega
    omega
  have aLoad := total_le (xs := A) (f := f) (g := fun _ => 4)
    (fun _ _ => (points_bounds (E := E) (S := S)).1)
  have wLoad := total_le (xs := W) (f := f) (g := fun _ => 1)
    (fun _ h => (points_bounds (E := E) (S := S)).2.2 (mem_select.mp h).2)
  rw [total_const] at aLoad wLoad
  have split := total_split D strong f
  have onlyPos := total_select X (fun x => 0 < f x) f (fun x _ hx => by omega)
  change total A f + total W f = total D f at split
  change total X f = total D f at onlyPos
  change total X f ≤ _
  dsimp [r] at weak
  omega

/-- Compatible outsiders form a K4-free graph. Every independent subset
can be added to the entire starting neighborhood. -/
private theorem compatible_cap (G : Neighborhood E S X 12) :
    Cap (fun a b => ¬ E a b) (compatible E S X) (12 - S.length) := by
  intro T sub nd h
  have into {x : V} (hx : x ∈ T) : x ∈ X ∧ Eligible E S x := mem_select.mp (sub hx)
  have safe := appendIndependent (E := E) G.symm G.irr S T G.safe (fun _ hx => (into hx).2) (by
    intro x hx y hy xy
    exact h x hx y hy (fun eq => G.irr y (eq ▸ xy)) xy)
  have dist : (T ++ S).Nodup := List.nodup_append.mpr ⟨nd,G.distinct,
    fun _ hx _ hy eq => G.exterior _ (into hx).1 (eq ▸ hy)⟩
  have lim := G.cap _ dist safe
  rw [List.length_append] at lim; omega

private theorem compatible_sizes (G : Neighborhood E S X 12) :
    (S.length = 9 → (compatible E S X).length ≤ 17) ∧
    (S.length = 10 → (compatible E S X).length ≤ 8) ∧
    (S.length = 12 → (compatible E S X).length = 0) := by
  let Y := compatible E S X
  have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist
  have c := cap_of_four_free (E := E) G.four Y
  have i : Cap (fun a b => ¬ E a b) Y (12 - S.length) := compatible_cap G
  refine ⟨fun d => ramsey33 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey32 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),?_⟩
  intro d
  change Y.length = 0
  cases val : Y with
  | nil => rfl
  | cons x T =>
    have lim := i [x] (by simp [val]) (by simp) (by simp [Hom])
    simp [d] at lim

private theorem point_of_eligible {x s : V} (h : Eligible E S x) (mem : s ∈ S) (xs : E x s) :
    0 < points E S x s := by
  classical
  by_cases single : Single E S x s
  · simp [points,single]
  · have clear : Clear E (nbrs E S x) x s :=
      ⟨fun a ha _ b => b.2 (h.1 a (mem_select.mp ha).1 b.1),
       fun a ha _ b hb _ => h.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1
         (mem_select.mp ha).2 (mem_select.mp hb).2⟩
    simpa only [points,if_neg single,charge] using
      (positive_iff (E := E) (nbrs E S x) x s).mpr ⟨mem_select.mpr ⟨mem,xs⟩,clear⟩

private theorem no_double_at_nonsingle (G : Neighborhood E S X 12) (d : S.length = 11)
    {x s : V} (hx : x ∈ X) (hs : s ∈ S) (p : 0 < points E S x s) (ns : ¬ Single E S x s) :
    ¬ Double E S X s := by
  classical
  rintro ⟨a,ha,b,hb,ab,sa,sb⟩
  have xa : x ≠ a := fun eq => ns (eq ▸ sa)
  have xb : x ≠ b := fun eq => ns (eq ▸ sb)
  have lim := pivot_swap_bound G hs (K := [x,a,b]) (by simp [hx,ha,hb]) (by simp [xa,xb,ab]) (by
    intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact p
    · simp [points,sa]
    · simp [points,sb]) (by
    intro u hu w hw edge
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu hw
    rcases hu with rfl | rfl | rfl
    · rcases hw with rfl | rfl | rfl
      · exact False.elim (G.irr _ edge)
      · exact .inr sa.strong
      · exact .inr sb.strong
    · exact .inl sa.strong
    · exact .inl sb.strong)
  simp [d] at lim

/-- If there are three compatible outsiders, they form a triangle. Each
of its edges must have a common neighbor in S, and two such witnesses
at the same triangle vertex must be different by K4-freeness. -/
private theorem rebate_at_eleven (G : Neighborhood E S X 12) (d : S.length = 11)
    (large : 3 ≤ (compatible E S X).length) : ∃ s ∈ S, ¬ Double E S X s := by
  classical
  let Y := compatible E S X
  have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist
  have common {x y z : V} (hx : x ∈ Y) (hy : y ∈ Y) (xz : E x z) (yz : E y z) (ne : x ≠ y) :
      ∃ t ∈ S, E x t ∧ E y t := by
    apply Classical.byContradiction; intro miss
    obtain ⟨xX,xOK⟩ := mem_select.mp hx
    obtain ⟨yX,yOK⟩ := mem_select.mp hy
    have joint := eligibleCons (E := E) G.symm G.irr xOK (fun _ => ⟨z,xz,yz⟩)
      (fun t ht _ xt yt => miss ⟨t,ht,xt,yt⟩)
    have dist : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
    have lim := G.cap _ dist (freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr G.safe yOK) joint)
    simp [d] at lim
  change 3 ≤ Y.length at large
  match ey : Y with
  | x :: y :: z :: T =>
    have dist : (x :: y :: z :: T).Nodup := ey ▸ nd
    have hx : x ∈ Y := by simp [ey]
    have hy : y ∈ Y := by simp [ey]
    have hz : z ∈ Y := by simp [ey]
    have xy : x ≠ y := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq])
    have xz : x ≠ z := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq])
    have yz : y ≠ z := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp dist).2).1 (by simp [eq])
    have e1 := compatible_adjacent G d hx hy xy
    have e2 := compatible_adjacent G d hx hz xz
    have e3 := compatible_adjacent G d hy hz yz
    obtain ⟨s,hs,xs,ys⟩ := common (x := x) (y := y) (by simp) (by simp) e2 e3 xy
    obtain ⟨t,ht,xt,zt⟩ := common (x := x) (y := z) (by simp) (by simp) e1 (G.symm e3) xz
    have diff : t ≠ s := fun eq => G.four e1 e2 xs e3 ys (eq ▸ zt)
    obtain ⟨xX,xOK⟩ := mem_select.mp hx
    exact ⟨s,hs,no_double_at_nonsingle G d xX hs (point_of_eligible xOK hs xs)
      (fun one => diff (one.2 t (mem_select.mpr ⟨ht,xt⟩)))⟩
  | [] | [_] | [_,_] => simp at large

private theorem eleven_total (G : Neighborhood E S X 12) (d : S.length = 11) :
    total S (fun s => total X (fun x => points E S x s)) + 2*(compatible E S X).length ≤ 92 := by
  classical
  let load := fun s => total X (fun x => points E S x s)
  have size := compatible_at_most_three G d
  by_cases small : (compatible E S X).length ≤ 2
  · have lim := total_le (xs := S) (f := load) (g := fun _ => 8) (fun s hs => (pivot_capacity G d hs).1)
    rw [total_const,d] at lim
    change total S load + _ ≤ _
    omega
  · obtain ⟨s,hs,save⟩ := rebate_at_eleven G d (by omega)
    have lim := total_le (xs := S) (f := fun t => load t + 2 * flag (t = s)) (g := fun _ => 8) (by
      intro t ht
      by_cases eq : t = s
      · subst t
        have saved : load s ≤ 6 := (pivot_capacity G d hs).2 save
        simp [flag]; omega
      · simpa [flag,eq] using (pivot_capacity G d ht).1)
    rw [total_add,total_scale,total_flag,total_const,d] at lim
    have one := List.length_pos_of_mem (mem_select.mpr ⟨hs,rfl⟩ : s ∈ select S (fun t => t = s))
    change total S load + _ ≤ _
    omega

/-- Outsider deficit in ordinary (whole) units. The four bounds in
increasing order of host degree are 89, 68, 46 and 24. -/
theorem outsider_deficit (G : Neighborhood E S X 12) (lo : 9 ≤ S.length) (hi : S.length ≤ 12)
    (hit : ∀ x ∈ X, ∃ s ∈ S, E x s) :
    total X (fun x => 4 - cost E S x) ≤ allowance S.length := by
  have rows := total_le (xs := X) (fun x hx => charged_row G (hit x hx))
  rw [total_scale,total_add,total_scale,total_flag,total_swap X S] at rows
  change 2 * total X (fun x => 4 - cost E S x) ≤
    total S (fun s => total X (fun x => points E S x s)) + 2 * (compatible E S X).length at rows
  have pivots := total_le (xs := S) (fun s hs => pivot_load G (s := s) hs)
  rw [total_const] at pivots
  have sz := compatible_sizes G
  rcases (show S.length = 9 ∨ S.length = 10 ∨ S.length = 11 ∨ S.length = 12 by omega) with d | d | d | d
  · have good := sz.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 89; omega
  · have good := sz.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 68; omega
  · have joint := eleven_total G d
    rw [d]; change _ ≤ 46; omega
  · have good := sz.2.2 d
    simp only [d] at pivots ⊢
    change _ ≤ 24; omega

end
end Erdos151OutsiderPivots
end

section
/- Combining the pivot deficit with the host incidence count on the
same neighborhood in the selected graph. -/
namespace Erdos151Global.Graph
open Erdos151Threshold13 Erdos151PivotLoss Erdos151MarkerExchange Erdos151OutsiderPivots
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}

/-- Ordinary exterior edges use one slot and bare edges use one more.
A core neighbor has at least eight nonbare edges in the host. -/
private theorem incidence_cost (h : ReducedCore F C) (v : Fin n) (order : 7 ≤ n)
    (G : Neighborhood F.adj (F.anchors C v) (F.exterior v) 12) :
    total (F.exterior v) (cost F.adj (F.anchors C v)) + 2*C.linkEdges v + 7*(C.neighbors v).length ≤
      22*(F.anchors C v).length := by
  let A := C.neighbors v
  let P := F.extras C v
  let S := F.anchors C v
  let X := F.exterior v
  have spoke {s : Fin n} (hs : s ∈ S) := F.symm ((mem_anchors h.sub).mp hs)
  have deg (s : Fin n) := G.degree_le_cap (world_nodup h.sub v) s
  have ordinary := total_le (xs := S) (fun s hs => exterior_degree S X (spoke hs) (deg s))
  rw [total_add,total_const] at ordinary
  have core := total_le (xs := A) (fun a ha => core_bare S X (deg a)
    (Nat.le_trans (h.min_eight order a ⟨v,C.symm (mem_neighbors.mp ha)⟩) (local_nonbare h.sub h.minimal v a)))
  rw [total_const] at core
  have extra := total_le (xs := P) (f := fun p => (select X (Bare F.adj p)).length) (g := fun _ => 11) (by
    intro p hp
    have bd := exterior_degree S X (spoke (List.mem_append_right A hp)) (deg p)
    have sub := select_mono (xs := X) (p := Bare F.adj p) (q := F.adj p) (fun _ b => b.1)
    change (select X (Bare F.adj p)).length ≤ (nbrs F.adj X p).length at sub
    omega)
  rw [total_const] at extra
  have count := total_cost_by_anchor (E := F.adj) F.symm S X
  change _ = _ + total (A ++ P) (fun s => (select X (Bare F.adj s)).length) at count
  rw [total_append] at count
  have internal : 2*C.linkEdges v ≤ total S (fun a => (nbrs F.adj S a).length) := link_le_host h.sub v
  have size : S.length = A.length + P.length := List.length_append
  change total X (cost F.adj S) + 2*C.linkEdges v + 7*A.length ≤ 22*S.length
  omega

/-- Each active core center of host degree at least nine satisfies the
outsider pivot inequality, with no extra inequality hypotheses. -/
theorem ReducedCore.pivot_bounds (h : ReducedCore F C) : PivotBounds F C := by
  intro v _ lo
  let S := F.anchors C v
  let X := F.exterior v
  have order := world_order h.sub v
  change (v :: (S ++ X)).length = n at order
  simp only [List.length_cons,List.length_append] at order
  have d : 9 ≤ S.length := lo
  have G : Neighborhood F.adj S X 12 := neighborhood_under_no_thirteen (E := F.adj) F.symm F.irr
    (fun e => h.four e) (world_nodup h.sub v) (fun _ hs => F.symm ((mem_anchors h.sub).mp hs)) h.bad
  have deficit := outsider_deficit G d (h.degree_bound v) (by
    intro x hx
    have outside := mem_exterior.mp hx
    obtain ⟨s,vs,xs⟩ := h.radius v x (Ne.symm outside.1) outside.2
    exact ⟨s,(mem_anchors h.sub).mpr vs,xs⟩)
  have costBound := incidence_cost h v (by omega) G
  change total X (cost F.adj S) + 2*C.linkEdges v + 7*(C.neighbors v).length ≤ 22*S.length at costBound
  have pay := total_le (xs := X) (f := fun _ => 4)
    (g := fun x => cost F.adj S x + (4 - cost F.adj S x)) (fun _ _ => by omega)
  rw [total_add,total_const] at pay
  change 2*C.linkEdges v + 7*(C.neighbors v).length + 4*(n-1-S.length) ≤ 22*S.length + allowance S.length
  omega

theorem safe_thirteen_of_threshold_ge61 (order : 61 ≤ n) (threshold : RamseyThreshold n 13)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 13 :=
  safe_thirteen_of_pivot_bounds order threshold (fun _ _ h => h.pivot_bounds) G four

end
end Erdos151Global.Graph
end

/- Interface with the graph definitions and the accepted lemmas in the
registered reduction by @shawnveltman. -/
namespace Erdos151H3Mathlib
open SimpleGraph
open Erdos151Global.Graph

private def fromSimple {n : Nat} (G : SimpleGraph (Fin n)) : Erdos151Global.Graph (Fin n) where
  adj := G.Adj
  symm := fun h => h.symm
  irr := fun _ h => G.irrefl h

private def toSimple {n : Nat} (F : Erdos151Global.Graph (Fin n)) : SimpleGraph (Fin n) where
  Adj := F.adj
  symm := ⟨fun _ _ h => F.symm h⟩
  loopless := ⟨F.irr⟩

/-- The supremum in the registered H(n) is attained, so every triangle-free
graph supplies the independent list used in the Ramsey-core argument. -/
private theorem threshold {n : Nat} (h : Erdos151.H n = 13) : RamseyThreshold n 13 := by
  classical
  intro F tf
  have three : (toSimple F).CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact tf (a := a) (b := b) (c := c) ⟨ab,ac,bc⟩
  obtain ⟨I,ind⟩ := Erdos151.Pack_FullNeighborhood_Threshold13Support_H_attained (toSimple F) three
  refine ⟨I.toList,I.nodup_toList,by rw [Finset.length_toList,ind.card_eq,h],?_⟩
  intro a ha b hb ab
  have ne : a ≠ b := by rintro rfl; exact F.irr a ab
  exact ind.isIndepSet (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) ne ab

/-- Convert the safe list to the finset tested by the registered transversal
number. In a K4-free graph its two defining properties exclude every
nontrivial maximal clique from the finset. -/
theorem bound {n : Nat} (order : 61 ≤ n) (h : Erdos151.H n = 13)
    (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  have f4 : (fromSimple G).FourFree := by
    intro s a b c sa sb sc ab ac bc
    exact Erdos151.Pack_Clique151Pivot_not_four_clique four sa sb sc ab ac bc
  obtain ⟨L,nd,size,safe⟩ := safe_thirteen_of_threshold_ge61 order (threshold h) (fromSimple G) f4
  apply Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G L.toFinset
  · rw [h,List.toFinset_card_of_nodup nd,size]
  · apply (Erdos151.Pack_Clique151Pivot_free_iff_no_tri_no_lone four L.toFinset).2
    constructor
    · intro a ha b hb c hc tri
      exact safe.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc)
        tri.1 tri.2.1 tri.2.2
    · intro a ha b hb ab
      obtain ⟨z,az,bz⟩ := safe.1 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) ab
      exact ⟨z,(show G.Adj a z from az).symm,(show G.Adj b z from bz).symm⟩

end Erdos151H3Mathlib

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3.H3 := by
  intro n lo _ h G four
  exact Erdos151H3Mathlib.bound lo h G four
