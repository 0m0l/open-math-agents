import OMAStatements.S_mo_219101

/-!
# Exactly when HOD goes down
Source: https://mathoverflow.net/questions/219101/when-does-hodvg-subseteq-v
Credit: @Cameron-Lyons

Let B be the Boolean completion and C the least complete subalgebra
containing the Boolean values of the following tests:
  In the new V_α, does the first-order formula φ hold on the given
  finite tuple of ordinals less than α?
Use every α and every formula. Then

* HOD of the extension is contained in V for every generic iff C is
  atomic.
* Equivalently, densely many individual conditions settle ALL the
  tests simultaneously. They may settle them in different ways.
* For one generic this containment holds precisely if its Boolean
  filter contains an atom of C. The exact forcing value is the join
  of the atoms of C. Off that join one fixed name for an OD set of
  ordinal codes is forced to be new.

Here are the details connecting the Boolean formulation to HOD. They
also explain why no uniform forcing truth predicate for the entire
universe, or quantification over a proper class of generics, is used.

In an extension W let T_θ be the set of true tests with α < θ. Code a
test by a finite tuple of ordinals, using the formula's natural number
code. In Lean the ordinal parameters are positions in a well-order of
type α, read by typein. Use the actual ordinals in the set-theoretic
coding. Truth for set structures is uniform. Hence T_θ is OD from θ
and is hereditarily OD. Even the default conventions for insufficient
argument lists amount only to extra definable bits. Thus HOD of W
contained in V implies every T_θ belongs to V.

Conversely suppose all these truth sets are in V. Every OD subset X
of an ordinal β in W can be recovered in V from one of them. Choose
an ordinal-parameter membership definition. By reflection in W a
single V_α above the parameters and β gets the definition right on
every ξ < β, so T_{α+1} suffices. And every x in HOD of W has an OD
ordinal code. Enumerate the transitive closure of {x} by the canonical
well-order of HOD, recording membership and the index of x. Code
this by a subset of an ordinal by absolute ordinal pairing. The
collapse of that ground relation is the same in V by well-foundedness
and uniqueness of transitive collapse. This proves x belongs to V.

In particular oldAt θ is exactly the value that T_θ is in V: take
the join over ground sets s of the meets expressing bit-for-bit
agreement. The usual Boolean-valued forcing theorem supplies the
interpretation. For clarity about the rank quantifier in value,
a name of height δ evaluates to a set of rank at most δ. Conversely
an object of rank δ has locally such a name of height at most δ.
By induction take possible members from names of smaller height and
use as coefficients the values of membership in a name for the
object. One uses set-sized lists of representatives. At each stage
one can use the previous set of names as domains with arbitrary
Boolean weights, merging duplicate children by joins, and take unions
at limits. This supplies a set of representatives even though the
raw tree coding allows arbitrary small index types. These are the
standard rank semantics for Boolean names.

Crucially the values of the tests form a SET in B, uniformly defined
by forcing set satisfaction, and each has a witness of some rank.
Choose one such witness for each value and bound their levels by θ.
It now suffices that T_θ is old. In fact the proof shows the values
oldAt η stabilize at this θ. One can therefore use this single Boolean
value for the HOD inclusion, even when ground membership is viewed
externally. It is also the value of the assertion in the question for
an individual generic.

Lean proves the cutoff, the exact join calculation, atomicity and
the dense criterion. The key observation is that a nonzero condition
deciding the generators decides their complete closure. Its least
upper cover in C is an atom. We also verify the action on names and
all test values of every Boolean automorphism, recovering weak
homogeneity as a sufficient condition. For the related result about
the full fixed algebra over L see mathoverflow.net/questions/251184.
Here C uses only ordinal tests and the criterion works over any V.

Finally if P belongs to HOD of V as in the question, containment in V
for even one extension implies containment in HOD of V for that same
extension. Below the atom met by the generic take a condition from P
in the generic. This one condition decides all the tests and is OD in
V, as is P. Each T_η can therefore be defined in V using ordinal
parameters by the forcing relation with this condition. Its members
are ordinal codes. Repeat the reflection and collapse argument inside
ground HOD. This last strengthening uses hereditary definability of
P, which was unnecessary for the criterion itself.
-/

namespace OMA.S_mo_219101

open Set Function Order
open scoped Classical

noncomputable section

/-! ## One ordinal bounds the required tests -/

section

variable {B : Type} [CompleteBooleanAlgebra B] {p q b c : B} {θ η : O}

def sees (B : Type) [CompleteBooleanAlgebra B] (θ : O) :=
  ∀ t : Test, ∃ u : Below θ, truth B u.val = truth B t

lemma cutoff (B : Type) [CompleteBooleanAlgebra B] : ∃ θ : O, ∀ η ≥ θ, sees B η := by
  let rep : range (truth B) → Test := fun x => x.property.choose
  have e (x : range (truth B)) : truth B (rep x) = x.val := x.property.choose_spec
  let levels := fun x => (rep x).level
  obtain ⟨α,h⟩ := Ordinal.bddAbove_of_small (s := range levels)
  refine ⟨succ α,fun η k t => ?_⟩
  let a : range (truth B) := ⟨_,t,rfl⟩
  have w : (rep a).level ≤ α := h (mem_range_self a)
  exact ⟨⟨rep a,(w.trans_lt (lt_succ _)).trans_le k⟩,e a⟩

lemma bounded_test (h : sees B η) (p : B) :
    decidesAll p ↔ ∀ t : Below η, p ≤ truth B t.val ∨ p ≤ (truth B t.val)ᶜ := by
  refine ⟨fun g t => g t.val,?_⟩
  intro g t
  obtain ⟨u,e⟩ := h t
  rw [← e]
  exact g u

lemma decided_old (h : decidesAll p) (θ : O) : p ≤ oldAt B θ := by
  let s : Set (Below θ) := {t | p ≤ truth B t.val}
  refine le_iSup_of_le s (le_iInf fun t => ?_)
  split
  next a => exact a
  next a => exact (h t.val).resolve_left a

lemma old_iff (h : sees B θ) : oldAt B θ = sSup {b : B | decidesAll b} := by
  apply le_antisymm
  · apply iSup_le
    intro s
    apply le_sSup
    apply (bounded_test h _).mpr
    intro u
    by_cases a : u ∈ s
    · left
      exact iInf_le_of_le u (by rw [if_pos a])
    · right
      exact iInf_le_of_le u (by rw [if_neg a])
  · exact sSup_le fun _ k => decided_old k θ

lemma hod_iff (B : Type) [CompleteBooleanAlgebra B] :
    hodInGround B = sSup {b : B | decidesAll b} := by
  obtain ⟨θ,h⟩ := cutoff B
  apply le_antisymm
  · exact (iInf_le (oldAt B) θ).trans (old_iff (h θ le_rfl)).le
  · exact sSup_le fun _ k => le_iInf (decided_old k)

end

/-! ## Decisions propagate through complete generation -/

section

variable {B : Type} [CompleteBooleanAlgebra B] {p q b c : B} {θ η : O}

lemma truth_gen (B : Type) [CompleteBooleanAlgebra B] (t : Test) :
    truth B t ∈ generated B := fun _ h _ _ => h t

lemma gen_compl (h : b ∈ generated B) : bᶜ ∈ generated B :=
  fun C a k l => k b (h C a k l)

lemma gen_sup {A : Set B} (h : A ⊆ generated B) : sSup A ∈ generated B :=
  fun C a k l => l A fun _ hx => h hx C a k l

lemma gen_iSup {I : Sort*} {f : I → B} (h : ∀ i, f i ∈ generated B) :
    (⨆ i, f i) ∈ generated B := by
  apply gen_sup
  rintro _ ⟨i,rfl⟩
  exact h i

lemma gen_iInf {I : Sort*} {f : I → B} (h : ∀ i, f i ∈ generated B) :
    (⨅ i, f i) ∈ generated B := by
  have a := gen_compl (gen_iSup fun i => gen_compl (h i))
  simpa only [compl_iSup,compl_compl] using a

lemma gen_meet (h : b ∈ generated B) (k : c ∈ generated B) : b ⊓ c ∈ generated B := by
  have a : ({bᶜ,cᶜ} : Set B) ⊆ generated B := by
    rintro z (rfl|e)
    · exact gen_compl h
    · rw [Set.mem_singleton_iff.mp e]
      exact gen_compl k
  simpa only [sSup_pair,compl_sup,compl_compl] using gen_compl (gen_sup a)

lemma decide_gen (h : decidesAll p) (b : B) (e : b ∈ generated B) :
    p ≤ b ∨ p ≤ bᶜ := by
  apply e {x | p ≤ x ∨ p ≤ xᶜ}
  · exact h
  · intro x a
    rcases a with a|a
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl a
  · intro A a
    by_cases w : ∃ x ∈ A, p ≤ x
    · obtain ⟨x,k,u⟩ := w
      exact Or.inl (u.trans (le_sSup k))
    · right
      apply le_compl_comm.mpr
      apply sSup_le
      intro x hx
      exact le_compl_comm.mp ((a hx).resolve_left (fun z => w ⟨x,hx,z⟩))

end

/-! ## The exact Boolean value -/

section

variable {B : Type} [CompleteBooleanAlgebra B] {p q b c : B} {θ η : O}

def envelope (p : B) : B := ⨅ x, ⨅ _ : x ∈ generated B, ⨅ _ : p ≤ x, x

lemma le_envelope (p : B) : p ≤ envelope p :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun e => e

lemma envelope_le (h : p ≤ b) (e : b ∈ generated B) : envelope p ≤ b :=
  iInf_le_of_le b (iInf_le_of_le e (iInf_le_of_le h le_rfl))

lemma envelope_mem (p : B) : envelope p ∈ generated B :=
  gen_iInf fun _ => gen_iInf fun h => gen_iInf fun _ => h

lemma zero_of_both (x : p ≤ b) (y : p ≤ bᶜ) : p = ⊥ := by
  have h := le_inf x y
  rw [inf_compl_eq_bot] at h
  exact bot_unique h

lemma envelope_atom (ne : p ≠ ⊥) (h : decidesAll p) : atom (envelope p) := by
  have hp := le_envelope p
  refine ⟨envelope_mem p,fun z => ne (bot_unique (hp.trans z.le)),?_⟩
  intro c k l nz
  rcases decide_gen h c k with w|w
  · exact le_antisymm l (envelope_le w k)
  · exact (nz (zero_of_both le_rfl (l.trans (envelope_le w (gen_compl k))))).elim

lemma atom_decides (h : atom b) : decidesAll b := by
  intro t
  by_cases e : b ⊓ truth B t = ⊥
  · exact Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e))
  · exact Or.inl (inf_eq_left.mp (h.2.2 _ (gen_meet h.1 (truth_gen B t)) inf_le_left e))

lemma hod_value (B : Type) [CompleteBooleanAlgebra B] :
    hodInGround B = sSup {b : B | atom b} := by
  rw [hod_iff]
  apply le_antisymm
  · apply sSup_le
    intro p h
    by_cases e : p = ⊥
    · exact e.le.trans bot_le
    · exact (le_envelope _).trans (le_sSup (envelope_atom e h))
  · exact sSup_le fun _ h => le_sSup (atom_decides h)

end

/-! ## The local and global criteria -/

section

variable {B : Type} [CompleteBooleanAlgebra B] {p q b c : B} {θ η : O}

lemma meets_join {S : Set B} (k : p ≤ sSup S) (ne : p ≠ ⊥) :
    ∃ b ∈ S, p ⊓ b ≠ ⊥ := by
  by_contra! h
  exact ne (zero_of_both k (le_compl_comm.mpr
    (sSup_le fun _ a => le_compl_comm.mp (le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr (h _ a))))))

lemma outside (h : ¬ p ≤ b) : p ⊓ bᶜ ≠ ⊥ := by
  intro e
  have t := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e)
  rw [compl_compl] at t
  exact h t

lemma dense_test (p : B) : p ≤ hodInGround B ↔
    ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ decidesAll r := by
  rw [hod_iff]
  constructor
  · intro h q l n
    obtain ⟨b,d,k⟩ := meets_join (l.trans h) n
    refine ⟨q ⊓ b,inf_le_left,k,fun t => ?_⟩
    exact (d t).imp (inf_le_right.trans ·) (inf_le_right.trans ·)
  · intro h
    by_contra w
    obtain ⟨r,k,n,u⟩ := h _ inf_le_left (outside w)
    exact n (zero_of_both (le_sSup u) (k.trans inf_le_right))

lemma top_test (B : Type) [CompleteBooleanAlgebra B] :
    hodInGround B = ⊤ ↔ atomic B := by
  rw [hod_value]
  constructor
  · intro h c hc ne
    have l : c ≤ sSup {b : B | atom b} := h.symm ▸ le_top
    obtain ⟨b,hb,n⟩ := meets_join l ne
    have e := hb.2.2 _ (gen_meet hc hb.1) inf_le_right n
    exact ⟨b,e.ge.trans inf_le_left,hb⟩
  · intro h
    have k : sSup {b : B | atom b} ∈ generated B := gen_sup (fun _ t => t.1)
    apply top_unique
    by_contra! u
    have nz : (sSup {b : B | atom b})ᶜ ≠ ⊥ := by
      simpa only [top_inf_eq] using outside u
    obtain ⟨b,l,t⟩ := h _ (gen_compl k) nz
    exact t.2.1 (zero_of_both (le_sSup t) l)

end

/-! ## Automorphisms on well-founded names -/

section

variable {B : Type} [CompleteBooleanAlgebra B] {p q b c : B} {θ η : O}

lemma auto_compl (e : B ≃o B) (x : B) : e (xᶜ) = (e x)ᶜ :=
  ((e.isCompl_iff.mp isCompl_compl).compl_eq).symm

def move (e : B ≃o B) : Name B → Name B
  | .node I f p => .node I (fun i => move e (f i)) (fun i => e (p i))

lemma move_back (e : B ≃o B) (x : Name B) : move e.symm (move e x) = x := by
  induction x with
  | node I f p ih => simp only [move,ih,OrderIso.symm_apply_apply]

def permute (e : B ≃o B) : Name B ≃ Name B :=
  ⟨move e,move e.symm,move_back e,move_back e.symm⟩

lemma move_height (e : B ≃o B) (x : Name B) : height (move e x) = height x := by
  induction x with
  | node I f p ih => simp only [move,height,ih]

lemma move_numeral (e : B ≃o B) (α : O) : move e (numeral B α) = numeral B α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    unfold numeral at *
    rw [WellFounded.fix_eq]
    simp only [move,OrderIso.map_top]
    congr 1
    funext i
    exact ih _ (Ordinal.typein_lt_self i)

lemma move_eq (e : B ≃o B) (x y : Name B) :
    e (eqVal x y) = eqVal (move e x) (move e y) := by
  induction x generalizing y with
  | node I f p ih =>
    cases y with
    | node J g q =>
      simp only [move,eqVal,OrderIso.map_inf,OrderIso.map_iInf,OrderIso.map_sup,
        OrderIso.map_iSup,auto_compl,ih]

lemma move_mem (e : B ≃o B) (x y : Name B) :
    e (memVal x y) = memVal (move e x) (move e y) := by
  cases y with
  | node J g q => simp only [move,memVal,OrderIso.map_inf,OrderIso.map_iSup,move_eq]

end

/-! ## Preservation of all ordinal tests and weak homogeneity -/

section

variable {B : Type} [CompleteBooleanAlgebra B] {p q b c : B} {θ η : O}

lemma move_lookup (e : B ≃o B) (v : List (Name B)) (i : ℕ) :
    lookup (v.map (move e)) i = move e (lookup v i) := by
  rw [lookup,lookup,List.getElem?_map]
  cases v[i]? with
  | none => exact (move_numeral e 0).symm
  | some => rfl

lemma move_value (e : B ≃o B) (α : O) (φ : Formula) (v : List (Name B)) :
    e (value α φ v) = value α φ (v.map (move e)) := by
  induction φ generalizing v with
  | eq i j => rw [value,value,move_eq,move_lookup,move_lookup]
  | mem i j => rw [value,value,move_mem,move_lookup,move_lookup]
  | neg f ih => rw [value,value,auto_compl,ih]
  | conj f g ih jh => rw [value,value,OrderIso.map_inf,ih,jh]
  | ex f ih =>
    rw [value,value,OrderIso.map_iSup]
    let d := Equiv.subtypeEquiv (permute e) (p := fun x => height x < α)
      (q := fun x => height x < α) (fun x => by
        change height x < α ↔ height (move e x) < α
        rw [move_height])
    apply d.iSup_congr
    intro x
    exact (ih (x.val :: v)).symm

lemma truth_fixed (e : B ≃o B) (t : Test) : e (truth B t) = truth B t := by
  unfold truth
  rw [move_value,List.map_map]
  simp only [comp_def,move_numeral]

lemma generated_fixed (e : B ≃o B) (b : B) (hb : b ∈ generated B) : e b = b := by
  apply hb {x | e x = x}
  · exact truth_fixed e
  · intro x h
    change e x = x at h
    change e xᶜ = xᶜ
    rw [auto_compl,h]
  · intro A h
    change e (sSup A) = sSup A
    rw [OrderIso.map_sSup,sSup_eq_iSup]
    exact iSup_congr fun x => iSup_congr fun k => h k

lemma homogeneous (h : ∀ p q : B, p ≠ ⊥ → q ≠ ⊥ → ∃ e : B ≃o B, e p ⊓ q ≠ ⊥) :
    hodInGround B = ⊤ := by
  apply top_unique
  rw [hod_iff]
  apply le_sSup
  intro t
  by_cases a : truth B t = ⊥
  · right
    simp [a]
  left
  by_contra n
  have b : (truth B t)ᶜ ≠ ⊥ := by simpa only [top_inf_eq] using outside n
  obtain ⟨e,w⟩ := h _ _ a b
  rw [truth_fixed,inf_compl_eq_bot] at w
  exact w rfl

end

end

end OMA.S_mo_219101

open OMA.S_mo_219101

theorem OMA.solution : type_of% @OMA.S_mo_219101.main := by
  intro B _
  obtain ⟨θ,h⟩ := cutoff B
  exact ⟨hod_value B,top_test B,dense_test,generated_fixed,homogeneous,θ,fun η k =>
    ⟨(old_iff (h η k)).trans (hod_iff B).symm,bounded_test (h η k)⟩⟩
