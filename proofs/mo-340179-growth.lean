import OMAStatements.S_mo_340179_growth
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Fin

-- Problem: How rare are unholey permutations? (growth orders and zero tolerance)
-- Credit: @ARAand (Jongseo Park), with AI assistance from OpenAI Codex
-- Source: https://mathoverflow.net/questions/340179
-- Source: https://doi.org/10.5281/zenodo.24782485
-- Source: https://gist.github.com/ARAand/271c39779c1e9a99e036742b7d847a9c/57d6c251f60a0f59936501d344e9b15789f64858
-- The single-cycle lower bound uses orbit insertion.

namespace ParkGrowth

/-! Linear runs and the two counts in MathOverflow 340179. -/
namespace Helfgott

def runs {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (S.filter fun i => ∀ j ∈ S, j.val ≠ i.val + 1).card

def Admissible {n : ℕ} (k : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), runs (S.image p) ≤ runs S + k

def SingleCycle {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ∃ m : ℕ, (p ^ m) i = j

open Classical in
noncomputable def N (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin n) => Admissible k p).card

open Classical in
noncomputable def C (k n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin n) => Admissible k p ∧ SingleCycle p).card

/-- Pointwise two-sided growth with constants that may depend on the fixed tolerance. -/
def HasOrder (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ A B n₀ : ℕ, 0 < A ∧ 0 < B ∧
    ∀ n ≥ n₀, n ^ d ≤ A * f n ∧ f n ≤ B * n ^ d

/-- The general counting problem. The finitely many small sizes play no role. -/
def OriginalQuestion : Prop :=
  (∀ n ≥ 3, N 0 n = 2 ∧ C 0 n = 0) ∧
  ∀ k : ℕ, 0 < k → HasOrder (N k) (3*k) ∧ HasOrder (C k) (3*k-1)

end Helfgott

namespace Helfgott

def Near {n : ℕ} (r : ℕ) (i j : Fin n) : Prop :=
  i.val ≤ j.val + r ∧ j.val ≤ i.val + r

def Covered {n : ℕ} (q r : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ a : Fin q → Fin n, ∀ i j : Fin n, j.val = i.val + 1 →
    (p j).val ≠ (p i).val + 1 → (p i).val ≠ (p j).val + 1 →
    i.val ≤ r ∨ n ≤ i.val + r + 1 ∨ ∃ t, Near r i (a t)

end Helfgott

/-! Recover a permutation from the unordered value path and its initial point.
Outside the union of short windows around broken edges the two incident
neighbours are forced. Only the centres of the windows cost powers of n. -/
namespace Helfgott
namespace Encoding
variable {n q r : ℕ}

def adj (i j : Fin n) : Prop := j.val = i.val + 1 ∨ i.val = j.val + 1

lemma symm {i j : Fin n} : adj i j ↔ adj j i := or_comm

lemma recover (p s : Equiv.Perm (Fin n))
    (hz : ∀ i, (p i).val = 0 ↔ (s i).val = 0)
    (he : ∀ i j, adj (p i) (p j) ↔ adj (s i) (s j)) : p = s := by
  have agree : ∀ m : ℕ, ∀ i, (p i).val = m → p i = s i := by
    intro m
    refine Nat.strong_induction_on m ?_
    · intro m ih i hi
      by_cases h : m = 0
      · exact Fin.ext (by rw [hi, h, (hz i).mp (hi.trans h)])
      let j := p.symm ⟨m-1, by omega⟩
      have hj : (p j).val = m-1 := by simp [j]
      have hsj := ih (m-1) (by omega) j hj
      have ha := (he j i).mp (Or.inl (by omega))
      unfold adj at ha
      apply Fin.ext
      by_cases h1 : m ≤ 1
      · omega
      let l := p.symm ⟨m-2, by omega⟩
      have hl : (p l).val = m-2 := by simp [l]
      have hsl := ih (m-2) (by omega) l hl
      have ne : s l ≠ s i := fun e => by
        have := congrArg (fun t => (p t).val) (s.injective e)
        change (p l).val = (p i).val at this
        omega
      omega
  ext i : 1
  exact agree _ i rfl

abbrev Slot (q r : ℕ) := (Fin q ⊕ Bool) × Bool × Fin (r+2)

def centre (n : ℕ) (a : Fin q → Fin n) : Fin q ⊕ Bool → ℕ
  | .inl t => (a t).val
  | .inr false => 0
  | .inr true => n-1

def pos (a : Fin q → Fin n) (x : Slot q r) : ℕ :=
  if x.2.1 then centre n a x.1 + x.2.2.val else centre n a x.1 - x.2.2.val

def seen (a : Fin q → Fin n) (r : ℕ) (i : Fin n) : Prop :=
  ∃ x : Slot q r, pos a x = i.val

lemma in_window {a : Fin q → Fin n} {i : Fin n} (t : Fin q ⊕ Bool)
    (h : i.val ≤ centre n a t + r + 1) (g : centre n a t ≤ i.val + r + 1) :
    seen a r i := by
  by_cases b : centre n a t ≤ i.val
  · exact ⟨(t,true,⟨i.val-centre n a t, by omega⟩), by simp [pos]; omega⟩
  · exact ⟨(t,false,⟨centre n a t-i.val, by omega⟩), by simp [pos]; omega⟩

def fits (a : Fin q → Fin n) (r : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    (p j).val ≠ (p i).val + 1 → (p i).val ≠ (p j).val + 1 →
    i.val ≤ r ∨ n ≤ i.val + r + 1 ∨ ∃ t, Near r i (a t)

lemma localStep {a : Fin q → Fin n} {p : Equiv.Perm (Fin n)} (hf : fits a r p)
    {i j : Fin n} (h : j.val = i.val+1) (bad : ¬adj (p i) (p j)) :
    seen a r i ∧ seen a r j := by
  unfold adj at bad
  rcases hf i j h (fun e => bad (.inl e)) (fun e => bad (.inr e)) with l|u|⟨t,v,w⟩
  · constructor <;> apply in_window (.inr false) <;> simp only [centre] <;> omega
  · constructor <;> apply in_window (.inr true) <;> simp only [centre] <;> omega
  · constructor <;> apply in_window (.inl t) <;> simp only [centre] <;> omega

lemma forced {a : Fin q → Fin n} {p : Equiv.Perm (Fin n)} (hf : fits a r p)
    {i : Fin n} (hi : ¬seen a r i) :
    (p i).val ≠ 0 ∧ ∀ j, adj (p i) (p j) ↔ adj i j := by
  have lo : 0 < i.val := by
    by_contra h
    exact hi (in_window (.inr false) (by simp only [centre]; omega) (by simp [centre]))
  have up : i.val+1 < n := by
    by_contra h
    exact hi (in_window (.inr true) (by simp only [centre]; omega) (by simp only [centre]; omega))
  let l : Fin n := ⟨i.val-1, by omega⟩
  let u : Fin n := ⟨i.val+1, up⟩
  have hl : i.val = l.val+1 := by simp only [l]; omega
  have hu : u.val = i.val+1 := rfl
  have h₁ : adj (p l) (p i) := by
    by_contra e
    exact hi (localStep hf hl e).2
  have h₂ : adj (p i) (p u) := by
    by_contra e
    exact hi (localStep hf hu e).1
  have ne : p l ≠ p u := fun e => (show l ≠ u by omega) (p.injective e)
  unfold adj at h₁ h₂ ⊢
  refine ⟨by omega, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : p j = p l ∨ p j = p u := by omega
    rcases this with e|e <;> have := p.injective e <;> omega
  · have : j = l ∨ j = u := by omega
    rcases this with rfl|rfl <;> omega

abbrev DataBits (q r : ℕ) := (Slot q r → Bool) × (Slot q r → Slot q r → Bool)

noncomputable def bits (a : Fin q → Fin n) (r : ℕ) (p : Equiv.Perm (Fin n)) :
    DataBits q r := by
  classical
  exact (fun x => decide (∃ i, pos a x = i.val ∧ (p i).val = 0),
    fun x y => decide (∃ i j, pos a x = i.val ∧ pos a y = j.val ∧ adj (p i) (p j)))

lemma unique {a : Fin q → Fin n} {p s : Equiv.Perm (Fin n)}
    (hp : fits a r p) (hs : fits a r s) (hb : bits a r p = bits a r s) : p = s := by
  classical
  apply recover
  · intro i
    by_cases h : seen a r i
    · obtain ⟨x,hx⟩ := h
      have eq := congrArg (fun b : DataBits q r => b.1 x) hb
      simp only [bits, decide_eq_decide, hx, Fin.val_inj] at eq
      simpa using eq
    · exact iff_of_false (forced hp h).1 (forced hs h).1
  · intro i j
    by_cases h : seen a r i
    · by_cases g : seen a r j
      · obtain ⟨x,hx⟩ := h
        obtain ⟨y,hy⟩ := g
        have eq := congrArg (fun b : DataBits q r => b.2 x y) hb
        simp only [bits, decide_eq_decide, hx, hy, Fin.val_inj] at eq
        simpa using eq
      · exact symm.trans (((forced hp g).2 i).trans (((forced hs g).2 i).symm.trans symm))
    · exact ((forced hp h).2 j).trans ((forced hs h).2 j).symm

theorem count (S : Finset (Equiv.Perm (Fin n))) (h : ∀ p ∈ S, Covered q r p) :
    S.card ≤ Fintype.card (DataBits q r) * n^q := by
  classical
  have hex : ∀ p : ↥S, ∃ a : Fin q → Fin n, fits a r p.val := fun p => h p.val p.property
  choose a ha using hex
  let f : ↥S → (Fin q → Fin n) × DataBits q r := fun p => (a p, bits (a p) r p.val)
  have hi : Function.Injective f := by
    intro p s he
    have e : a p = a s := congrArg Prod.fst he
    have b : bits (a p) r p.val = bits (a s) r s.val := congrArg Prod.snd he
    rw [e] at b
    exact Subtype.ext (unique (e ▸ ha p) (ha s) b)
  have ht := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe, Fintype.card_prod, mul_comm] at ht
  simpa only [Fintype.card_fun, Fintype.card_fin] using ht

end Encoding
end Helfgott

/-!
A deterministic packing bound for broken adjacencies.

At each step pick an edge touching the least unused endpoint value.
There are at most three relevant neighbouring values, each incident in
position order to at most two edges. Deleting the chosen edge and the
edges meeting these neighbours deletes at most seven edges. Chosen edges
are allowed to share endpoints. This still saves one run per chosen edge.
-/

namespace Helfgott

open Finset
variable {n k : ℕ} {p : Equiv.Perm (Fin n)}

/-- Positions whose images are not adjacent, stored with their successors. -/
def badEdges (p : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.2.val = e.1.val + 1 ∧
    (p e.2).val ≠ (p e.1).val + 1 ∧ (p e.1).val ≠ (p e.2).val + 1

theorem mem_badEdges {e : Fin n × Fin n} : e ∈ badEdges p ↔
    e.2.val = e.1.val + 1 ∧
    (p e.2).val ≠ (p e.1).val + 1 ∧ (p e.1).val ≠ (p e.2).val + 1 := by
  simp [badEdges]

private def ends (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

private def separated (p : Equiv.Perm (Fin n)) (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ∀ i ∈ ends e, ∀ j ∈ ends f, (p j).val ≠ (p i).val + 1

private lemma bad_info {e : Fin n × Fin n} (h : e ∈ badEdges p) :
    e.2.val = e.1.val + 1 ∧
    (p e.2).val ≠ (p e.1).val + 1 ∧ (p e.1).val ≠ (p e.2).val + 1 :=
  (mem_filter.mp h).2

private lemma first_injective :
    Set.InjOn Prod.fst (badEdges p : Set (Fin n × Fin n)) := by
  intro e he f hf h
  have h₁ := (bad_info (p := p) he).1
  have h₂ := (bad_info (p := p) hf).1
  exact Prod.ext h (Fin.ext (by rw [h₁,h₂,h]))

private lemma second_injective :
    Set.InjOn Prod.snd (badEdges p : Set (Fin n × Fin n)) := by
  intro e he f hf h
  have h₁ := (bad_info (p := p) he).1
  have h₂ := (bad_info (p := p) hf).1
  rw [h] at h₁
  exact Prod.ext (Fin.ext (by omega)) h

private lemma fibre_bound {E : Finset (Fin n × Fin n)} (hE : E ⊆ badEdges p)
    {s : Fin n × Fin n → Fin n} (hs : Set.InjOn s (badEdges p : Set (Fin n × Fin n)))
    (F : Finset ℕ) : (E.filter fun e => (p (s e)).val ∈ F).card ≤ F.card := by
  let T := E.filter fun e => (p (s e)).val ∈ F
  have h : Set.InjOn (fun e => (p (s e)).val) (T : Set (Fin n × Fin n)) := by
    intro e he f hf eq
    exact hs (hE (mem_filter.mp he).1) (hE (mem_filter.mp hf).1)
      (p.injective (Fin.ext eq))
  change T.card ≤ _
  rw [← card_image_of_injOn h]
  apply card_le_card
  intro x hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp he).2

/-- Select the lowest edge and a cover of all values neighbouring either endpoint. -/
private lemma low_edge {E : Finset (Fin n × Fin n)} (hne : E.Nonempty)
    (p : Equiv.Perm (Fin n)) :
    ∃ e ∈ E, ∃ F : Finset ℕ, F.card ≤ 3 ∧
      ∀ f ∈ E, ∀ i ∈ ends e, ∀ j ∈ ends f,
        ((p j).val = (p i).val + 1 ∨ (p i).val = (p j).val + 1) → (p j).val ∈ F := by
  obtain ⟨e, he, hlo⟩ := exists_min_image E
    (fun f => min (p f.1).val (p f.2).val) hne
  let a := min (p e.1).val (p e.2).val
  let b := max (p e.1).val (p e.2).val
  refine ⟨e, he, {a+1,b-1,b+1}, ?_, ?_⟩
  · have h₁ := card_insert_le (a+1) ({b-1,b+1} : Finset ℕ)
    have h₂ := card_insert_le (b-1) ({b+1} : Finset ℕ)
    rw [card_singleton] at h₂
    omega
  · intro f hf i hi j hj
    have h := hlo f hf
    simp only [ends, mem_insert, mem_singleton] at hi hj
    simp only [a,b,mem_insert,mem_singleton]
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> omega

private lemma pack (E : Finset (Fin n × Fin n)) (hE : E ⊆ badEdges p) :
    ∃ T ⊆ E, separated p T ∧ E.card ≤ 7 * T.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅, Subset.rfl, by simp [separated], by simp⟩
    obtain ⟨e, he, F, hF, hcover⟩ := low_edge hne p
    let A := E.filter fun f => (p f.1).val ∈ F
    let B := E.filter fun f => (p f.2).val ∈ F
    let R := insert e (A ∪ B)
    have hR : R ⊆ E := insert_subset he (union_subset (filter_subset _ _) (filter_subset _ _))
    have her : e ∈ R := mem_insert_self _ _
    have hsize : R.card ≤ 7 := by
      have ha : A.card ≤ F.card := fibre_bound hE first_injective F
      have hb : B.card ≤ F.card := fibre_bound hE second_injective F
      exact (card_insert_le e (A ∪ B)).trans (by have := card_union_le A B; omega)
    obtain ⟨T,hT,hs,hc⟩ := ih (E \ R) (sdiff_ssubset hR ⟨e,her⟩)
      (Subset.trans sdiff_subset hE)
    have fresh : e ∉ T := fun h => (mem_sdiff.mp (hT h)).2 her
    have cross : ∀ f ∈ T, ∀ i ∈ ends e, ∀ j ∈ ends f,
        ¬ ((p j).val = (p i).val + 1 ∨ (p i).val = (p j).val + 1) := by
      intro f hf i hi j hj h
      obtain ⟨hfE, hnr⟩ := mem_sdiff.mp (hT hf)
      have hm := hcover f hfE i hi j hj h
      apply hnr
      apply mem_insert_of_mem
      simp only [ends, mem_insert, mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact mem_union_left B (mem_filter.mpr ⟨hfE,hm⟩)
      · exact mem_union_right A (mem_filter.mpr ⟨hfE,hm⟩)
    refine ⟨insert e T, insert_subset he (Subset.trans hT sdiff_subset), ?_, ?_⟩
    · intro f hf g hg i hi j hj h
      rcases mem_insert.mp hf with rfl|hft <;> rcases mem_insert.mp hg with rfl|hgt
      · have hbad := bad_info (hE he)
        simp only [ends, mem_insert, mem_singleton] at hi hj
        rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> omega
      · exact cross g hgt i hi j hj (Or.inl h)
      · exact cross f hft j hj i hi (Or.inr h)
      · exact hs f hft g hgt i hi j hj h
    · rw [card_insert_of_notMem fresh]
      rw [card_sdiff_of_subset hR] at hc
      omega

/-- Left ends of internal edges of the linear path in a subset. -/
def internalEdges (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun i => ∃ j ∈ S, j.val = i.val + 1

theorem runs_add_internalEdges (S : Finset (Fin n)) :
    runs S + (internalEdges S).card = S.card := by
  simpa [runs, internalEdges] using
    card_filter_add_card_filter_not (s := S) (p := fun i => ∀ j ∈ S, j.val ≠ i.val + 1)

/-- For each set of positions the run increase equals the number of internal
position edges less the number of internal value edges. -/
theorem score_identity (p : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (runs (S.image p) : ℤ) - runs S =
    ((internalEdges S).card : ℤ) - (internalEdges (S.image p)).card := by
  have := runs_add_internalEdges S
  have h := runs_add_internalEdges (S.image p)
  rw [card_image_of_injective _ p.injective] at h
  omega

theorem admissible_iff_internalEdges :
    Admissible k p ↔ ∀ S : Finset (Fin n),
      (internalEdges S).card ≤ (internalEdges (S.image p)).card + k := by
  unfold Admissible
  apply forall_congr'
  intro S
  have := score_identity p S
  omega

private lemma packing_size (h : Admissible k p) {T : Finset (Fin n × Fin n)}
    (hT : T ⊆ badEdges p) (hs : separated p T) : T.card ≤ k := by
  let S := T.image Prod.fst ∪ T.image Prod.snd
  have hin : ∀ i ∈ S, ∃ e ∈ T, i ∈ ends e := by
    intro i hi
    rcases mem_union.mp hi with h₁|h₂
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h₁
      exact ⟨e,he,by simp [ends]⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h₂
      exact ⟨e,he,by simp [ends]⟩
  have hblue : internalEdges (S.image p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,y,hy,eq⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨e,he,hi⟩ := hin i hi
    obtain ⟨f,hf,hj⟩ := hin j hj
    exact hs e he f hf i hi j hj eq
  have hred : T.image Prod.fst ⊆ internalEdges S := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply mem_filter.mpr
    refine ⟨mem_union_left _ (mem_image_of_mem _ he), e.2, ?_, (bad_info (hT he)).1⟩
    exact mem_union_right _ (mem_image_of_mem _ he)
  have hi : Set.InjOn Prod.fst (T : Set (Fin n × Fin n)) :=
    fun _ he _ hf eq => first_injective (p := p) (hT he) (hT hf) eq
  have hc := card_le_card hred
  rw [card_image_of_injOn hi] at hc
  have ha := admissible_iff_internalEdges.mp h S
  rw [hblue,card_empty] at ha
  omega

/-- A permutation with run increase at most k breaks at most 7k position edges. -/
theorem badEdges_card_le (h : Admissible k p) : (badEdges p).card ≤ 7 * k := by
  obtain ⟨T,hT,hs,hc⟩ := pack (badEdges p) Subset.rfl
  exact hc.trans (Nat.mul_le_mul_left 7 (packing_size h hT hs))

/-- The bound used in the preprint. -/
theorem badEdges_card_le_eight (h : Admissible k p) : (badEdges p).card ≤ 8 * k := by
  have := badEdges_card_le h
  omega

end Helfgott

/-!
Partition the line into runs of consecutive broken edges. Two positions have
the same label iff they have passed exactly the same unbroken edges. This
makes closure, disjointness and the diameter bound independent of any choice
of connected-component representation.
-/
namespace Helfgott
open Finset

variable {n k q : ℕ} {p : Equiv.Perm (Fin n)}

private def passed (p : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => j.val < i.val ∧ j ∉ (badEdges p).image Prod.fst

private def gap (p : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => passed p j = passed p i

private lemma mem_gap {i j : Fin n} : j ∈ gap p i ↔ passed p j = passed p i := by
  simp [gap]

private lemma passed_eq {e : Fin n × Fin n} (he : e ∈ badEdges p) :
    passed p e.1 = passed p e.2 := by
  have hadj := (mem_badEdges.mp he).1
  ext j
  simp only [passed, mem_filter, mem_univ, true_and]
  by_cases h : j = e.1
  · subst j
    simp [mem_image_of_mem Prod.fst he]
  · have : j.val ≠ e.1.val := fun eq => h (Fin.ext eq)
    exact and_congr (by omega) Iff.rfl

private lemma distance {i j : Fin n} (h : passed p i = passed p j) :
    j.val ≤ i.val + (badEdges p).card := by
  have hsub : Ico i.val j.val ⊆ (badEdges p).image (fun e => e.1.val) := by
    intro x hx
    obtain ⟨hix,hxj⟩ := mem_Ico.mp hx
    let t : Fin n := ⟨x, lt_trans hxj j.isLt⟩
    have ht : t ∈ (badEdges p).image Prod.fst := by
      by_contra hh
      have hm : t ∈ passed p j := mem_filter.mpr ⟨mem_univ _,hxj,hh⟩
      rw [← h] at hm
      have hlt : x < i.val := (mem_filter.mp hm).2.1
      omega
    obtain ⟨e,he,ht⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨e,he,congrArg Fin.val ht⟩
  have hcard := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Ico] at hcard
  omega

private def interior (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, 0 < i.val ∧ i.val + 1 < n

/-- Distinct nontrivial runs avoiding both boundary positions. -/
noncomputable def interiorFamily (p : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact ((badEdges p).image fun e => gap p e.1).filter interior

private lemma mem_family {S : Finset (Fin n)} : S ∈ interiorFamily p ↔
    S ∈ ((badEdges p).image fun e => gap p e.1) ∧ interior S := by
  classical
  simp [interiorFamily]

theorem interiorFamily_card (p : Equiv.Perm (Fin n)) :
    (interiorFamily p).card ≤ (badEdges p).card := by
  classical
  unfold interiorFamily
  exact (card_filter_le _ _).trans card_image_le

theorem interiorFamily_disjoint (p : Equiv.Perm (Fin n)) :
    (interiorFamily p : Set (Finset (Fin n))).Pairwise Disjoint := by
  intro S hS T hT hne
  obtain ⟨e,_,rfl⟩ := mem_image.mp (mem_family.mp hS).1
  obtain ⟨f,_,rfl⟩ := mem_image.mp (mem_family.mp hT).1
  apply disjoint_left.mpr
  intro i hi hj
  have eq := (mem_gap.mp hi).symm.trans (mem_gap.mp hj)
  apply hne
  ext j
  rw [mem_gap,mem_gap,eq]

theorem interiorFamily_props (p : Equiv.Perm (Fin n)) :
    ∀ S ∈ interiorFamily p,
      (∀ i ∈ S, 0 < i.val ∧ i.val + 1 < n) ∧
      (∃ e ∈ badEdges p, e.1 ∈ S) ∧
      (∀ e ∈ badEdges p, e.1 ∈ S ↔ e.2 ∈ S) := by
  intro S hS
  obtain ⟨h,hi⟩ := mem_family.mp hS
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  refine ⟨hi, ⟨e,he,mem_gap.mpr rfl⟩, ?_⟩
  intro f hf
  rw [mem_gap,mem_gap,passed_eq hf]

theorem covered_of_family (hn : 0 < n) (hp : Admissible k p)
    (hq : (interiorFamily p).card ≤ q) : Covered q (7*k+2) p := by
  classical
  let F := interiorFamily p
  have wit : ∀ S : ↥F, ∃ t : Fin n, t ∈ S.val := by
    intro S
    obtain ⟨e,_,he⟩ := (interiorFamily_props p S.val S.property).2.1
    exact ⟨e.1,he⟩
  choose centre hcentre using wit
  let enum := F.equivFin
  let a (t : Fin q) : Fin n :=
    if ht : t.val < F.card then centre (enum.symm ⟨t.val,ht⟩) else ⟨0,hn⟩
  refine ⟨a, ?_⟩
  intro i j hij h₁ h₂
  have he : (i,j) ∈ badEdges p := mem_badEdges.mpr ⟨hij,h₁,h₂⟩
  have hsize := badEdges_card_le hp
  have close : ∀ t ∈ gap p i, Near (7*k+2) i t := by
    intro t ht
    have h := mem_gap.mp ht
    have := distance h
    have h' := distance h.symm
    unfold Near
    omega
  by_cases h : interior (gap p i)
  · have hm : gap p i ∈ F := mem_family.mpr ⟨mem_image.mpr ⟨(i,j),he,rfl⟩,h⟩
    let S : ↥F := ⟨gap p i,hm⟩
    let t := enum S
    let z : Fin q := ⟨t.val,lt_of_lt_of_le t.isLt hq⟩
    have hz : a z = centre S := by
      dsimp only [a,z]
      split
      · exact congrArg centre (enum.symm_apply_apply S)
      · exact False.elim (by rename_i hh; exact hh t.isLt)
    exact Or.inr (Or.inr ⟨z, hz.symm ▸ close _ (hcentre S)⟩)
  · unfold interior at h
    push Not at h
    obtain ⟨t,ht,ht'⟩ := h
    have hnear := close t ht
    unfold Near at hnear
    omega

theorem covered_seven (hn : 0 < n) (hp : Admissible k p) :
    Covered (7*k) (7*k+2) p :=
  covered_of_family hn hp ((interiorFamily_card p).trans (badEdges_card_le hp))

end Helfgott

namespace Helfgott

/-- The two new edges at infinity complete the ordered path to a circle. -/
def circAdj {n : ℕ} (p : Equiv.Perm (Fin n)) : Option (Fin n) → Option (Fin n) → Prop
  | none, none => False
  | none, some i | some i, none => (p i).val = 0 ∨ (p i).val + 1 = n
  | some i, some j => (p j).val = (p i).val + 1 ∨ (p i).val = (p j).val + 1

def circIndex {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

open Classical in
noncomputable def circEntry {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Option (Fin n)) : ℤ :=
  if circIndex x < circIndex y then
    (if circAdj (Equiv.refl _) x y then 1 else 0) - (if circAdj p x y then 1 else 0)
  else 0

theorem circAdj_symm {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Option (Fin n)) :
    circAdj p x y ↔ circAdj p y x := by
  cases x <;> cases y <;> simp [circAdj, or_comm]

@[simp] theorem not_circAdj_self {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Option (Fin n)) :
    ¬ circAdj p x x := by
  cases x <;> simp [circAdj]

@[simp] theorem circEntry_self {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Option (Fin n)) :
    circEntry p x x = 0 := by
  simp [circEntry]

theorem circIndex_injective {n : ℕ} : Function.Injective (@circIndex n) := by
  intro x y h
  cases x <;> cases y <;> simp_all [circIndex, Fin.ext_iff]

open Classical in
theorem circEntry_pair {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Option (Fin n)) :
    circEntry p x y + circEntry p y x =
      (if circAdj (Equiv.refl _) x y then 1 else 0) - (if circAdj p x y then 1 else 0) := by
  rcases lt_trichotomy (circIndex x) (circIndex y) with h|h|h
  · simp [circEntry, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · have := circIndex_injective h
    subst y
    simp
  · simp [circEntry, h, Nat.not_lt_of_ge (Nat.le_of_lt h), circAdj_symm p y x, circAdj_symm (Equiv.refl _) y x]

theorem circEntry_shape {n : ℕ} (p : Equiv.Perm (Fin n)) (x y : Option (Fin n)) :
    -1 ≤ circEntry p x y ∧ circEntry p x x = 0 ∧ (0 < circEntry p x y → circEntry p y x = 0) := by
  refine ⟨?_, circEntry_self _ _, ?_⟩
  · unfold circEntry
    split_ifs <;> decide
  intro h
  have hlt : circIndex x < circIndex y := by
    by_contra hh
    simp [circEntry, hh] at h
  simp [circEntry, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]

end Helfgott

namespace Helfgott
open Finset
namespace Circle

variable {n : ℕ}

def follows (p : Equiv.Perm (Fin n)) : Option (Fin n) → Option (Fin n) → Prop
  | none, none => False
  | none, some i => (p i).val = 0
  | some i, none => (p i).val + 1 = n
  | some i, some j => (p j).val = (p i).val + 1

lemma next_unique (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (x : Option (Fin n)) :
    ∃! y, follows p x y := by
  cases x with
  | none =>
    refine ⟨some (p.symm ⟨0, by omega⟩), by simp [follows], ?_⟩
    rintro (_|j) hj
    · simp [follows] at hj
    · simp only [Option.some.injEq]
      apply p.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext hj
  | some i =>
    by_cases h : (p i).val + 1 = n
    · refine ⟨none, h, ?_⟩
      rintro (_|j) hj
      · rfl
      · simp only [follows] at hj
        omega
    · refine ⟨some (p.symm ⟨(p i).val+1, by omega⟩), by simp [follows], ?_⟩
      rintro (_|j) hj
      · exact (h hj).elim
      · simp only [Option.some.injEq]
        apply p.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext hj

lemma prev_unique (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (x : Option (Fin n)) :
    ∃! y, follows p y x := by
  cases x with
  | none =>
    refine ⟨some (p.symm ⟨n-1, by omega⟩), by simp [follows]; omega, ?_⟩
    rintro (_|j) hj
    · simp [follows] at hj
    · simp only [Option.some.injEq]
      apply p.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [follows] at hj
      simp only
      omega
  | some i =>
    by_cases h : (p i).val = 0
    · refine ⟨none, h, ?_⟩
      rintro (_|j) hj
      · rfl
      · simp only [follows] at hj
        omega
    · refine ⟨some (p.symm ⟨(p i).val-1, by omega⟩), by simp [follows]; omega, ?_⟩
      rintro (_|j) hj
      · exact (h hj).elim
      · simp only [Option.some.injEq]
        apply p.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [follows] at hj
        simp only
        omega

open Classical in
noncomputable def arrow (p : Equiv.Perm (Fin n)) (x y : Option (Fin n)) : ℤ :=
  if follows p x y then 1 else 0

open Classical in
lemma pair (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (x y : Option (Fin n)) :
    arrow p x y + arrow p y x = (if circAdj p x y then 1 else 0) := by
  unfold arrow
  cases x <;> cases y <;> simp [circAdj, follows] <;> split_ifs <;> omega

lemma sum_unique {α : Type*} [Fintype α] (f : α → Prop) [DecidablePred f] (h : ∃! i, f i) :
    (∑ i, if f i then (1 : ℤ) else 0) = 1 := by
  obtain ⟨x, hx, hu⟩ := h
  rw [Fintype.sum_eq_single x]
  · simp [hx]
  · intro y hy
    have hn : ¬ f y := fun h => hy (hu y h)
    simp [hn]

lemma outgoing (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (x : Option (Fin n)) :
    ∑ y, arrow p x y = 1 := by
  classical
  exact sum_unique _ (next_unique p hn x)

lemma incoming (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (x : Option (Fin n)) :
    ∑ y, arrow p y x = 1 := by
  classical
  exact sum_unique _ (prev_unique p hn x)

end Circle

open _root_.ParkGrowth.Helfgott.Circle

theorem circEntry_balance {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (x : Option (Fin n)) :
    (∑ y, (circEntry p x y + circEntry p y x)) = 0 := by
  simp_rw [circEntry_pair, ← pair _ hn]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, outgoing _ hn, incoming _ hn,
    outgoing _ hn, incoming _ hn]
  rfl

namespace Circle

variable {X : Type*} [Fintype X]

def mass (f : X → X → ℤ) (s : X → Bool) : ℤ :=
  ∑ x, ∑ y, if s x && s y then f x y else 0

lemma double_mass (f : X → X → ℤ) (s : X → Bool) :
    2 * mass f s = mass (fun x y => f x y + f y x) s := by
  have h : mass f s = mass (fun x y => f y x) s := by
    unfold mass
    rw [sum_comm]
    exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => by rw [Bool.and_comm]))
  rw [two_mul]
  conv_lhs => rhs; rw [h]
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split <;> simp

lemma diff_mass (f g : X → X → ℤ) (s : X → Bool) :
    mass (fun x y => f x y - g x y) s = mass f s - mass g s := by
  unfold mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  split <;> simp

lemma not_mass (f : X → X → ℤ) (s : X → Bool)
    (hr : ∀ x, ∑ y, f x y = 1) (hc : ∀ y, ∑ x, f x y = 1) :
    mass f (fun i => !(s i)) =
      mass f s + Fintype.card X - 2 * (∑ x, if s x then (1 : ℤ) else 0) := by
  have point (x y : X) :
      (if (!s x) && (!s y) then f x y else 0) =
      (if s x && s y then f x y else 0) + f x y -
        (if s x then f x y else 0) - (if s y then f x y else 0) := by
    cases s x <;> cases s y <;> simp
  have hcol : (∑ x, ∑ y, if s y then f x y else 0) = ∑ y, if s y then (1 : ℤ) else 0 := by
    rw [sum_comm]
    simp [sum_ite_irrel, hc]
  unfold mass
  simp_rw [point, sum_sub_distrib, sum_add_distrib]
  rw [hcol]
  simp [hr, sum_ite_irrel]
  omega

lemma mass_circle {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n) (s : Option (Fin n) → Bool) :
    mass (circEntry p) s = mass (arrow (Equiv.refl _)) s - mass (arrow p) s := by
  classical
  have hd := double_mass (circEntry p) s
  simp_rw [circEntry_pair, ← pair _ hn] at hd
  rw [diff_mass, ← double_mass, ← double_mass] at hd
  omega

lemma mass_circle_not {n : ℕ} (p : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (s : Option (Fin n) → Bool) :
    mass (circEntry p) (fun x => !(s x)) = mass (circEntry p) s := by
  rw [mass_circle p hn, mass_circle p hn,
    not_mass _ s (outgoing _ hn) (incoming _ hn), not_mass (arrow p) s (outgoing _ hn) (incoming _ hn)]
  omega

end Circle
end Helfgott

namespace Helfgott.Circle
open Finset

variable {n : ℕ}

def chosen (s : Option (Fin n) → Bool) : Finset (Fin n) :=
  univ.filter fun i => s (some i)

lemma image_chosen (s : Option (Fin n) → Bool) (p : Equiv.Perm (Fin n)) (i : Fin n) :
    p i ∈ (chosen s).image p ↔ s (some i) := by
  simp [chosen, p.injective.eq_iff]

lemma linear_total (p : Equiv.Perm (Fin n)) (s : Option (Fin n) → Bool) (hs : s none = false) :
    mass (arrow p) s =
      ((((chosen s).image p).filter fun i => ∃ j ∈ (chosen s).image p, j.val = i.val + 1).card : ℤ) := by
  classical
  let T := (chosen s).image p
  let C := T.filter fun i => ∃ j ∈ T, j.val = i.val + 1
  change mass (arrow p) s = (C.card : ℤ)
  have rhs : (C.card : ℤ) = ∑ i, if p i ∈ C then (1 : ℤ) else 0 := by
    rw [Equiv.sum_comp p (fun j => if j ∈ C then (1 : ℤ) else 0)]
    simp
  rw [rhs]
  unfold mass
  rw [Fintype.sum_option]
  simp only [hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sum_const_zero, zero_add]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_option]
  simp only [hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add]
  have term (j : Fin n) :
      (if s (some i) && s (some j) then arrow p (some i) (some j) else 0) =
      if s (some i) = true ∧ s (some j) = true ∧ (p j).val = (p i).val + 1 then (1 : ℤ) else 0 := by
    by_cases h : (p j).val = (p i).val + 1 <;> simp [arrow, follows, h]
  simp_rw [term]
  by_cases h : p i ∈ C
  · simp only [h, ↓reduceIte]
    obtain ⟨hi,j,hj,hj'⟩ := mem_filter.mp h
    let a := p.symm j
    have ha : p a = j := p.apply_symm_apply j
    apply sum_unique
    refine ⟨a, ⟨(image_chosen _ _ _).mp hi, (image_chosen _ _ _).mp (ha.symm ▸ hj), by rw [ha, hj']⟩, ?_⟩
    intro b hb
    apply p.injective
    rw [ha]
    exact Fin.ext (hb.2.2.trans hj'.symm)
  · simp only [h, ↓reduceIte]
    apply sum_eq_zero
    intro j _
    split
    · next hpair =>
        obtain ⟨hi,hj,hj'⟩ := hpair
        exact (h (mem_filter.mpr ⟨(image_chosen _ _ _).mpr hi,p j,(image_chosen _ _ _).mpr hj,hj'⟩)).elim
    · rfl

end Helfgott.Circle

/-!
Adjoin a common extra vertex to close the position and value paths.
The signed edge count is unchanged by taking complements on the circle.
For a set omitting the extra vertex it is exactly the original run increase.
-/

namespace Helfgott
open Finset _root_.ParkGrowth.Helfgott.Circle

theorem circEntry_score {n k : ℕ} {p : Equiv.Perm (Fin n)} (hn : 2 ≤ n) (hp : Admissible k p)
    (s : Option (Fin n) → Bool) :
    (∑ x, ∑ y, if s x && s y then circEntry p x y else 0) ≤ (k : ℤ) := by
  have linear (t : Option (Fin n) → Bool) (ht : t none = false) :
      mass (circEntry p) t ≤ (k : ℤ) := by
    rw [mass_circle p hn, linear_total _ t ht, linear_total _ t ht]
    change ((internalEdges ((chosen t).image (Equiv.refl _))).card : ℤ) -
      (internalEdges ((chosen t).image p)).card ≤ (k : ℤ)
    have h : (chosen t).image (Equiv.refl _) = chosen t := by
      ext i
      simp
    rw [h]
    have a := admissible_iff_internalEdges.mp hp (chosen t)
    omega
  change mass (circEntry p) s ≤ (k : ℤ)
  cases hs : s none with
  | false => exact linear s hs
  | true =>
    rw [← mass_circle_not p hn s]
    exact linear _ (by simp [hs])

end Helfgott

/-! Tag the disjoint internal gaps and, for a single cycle, one extra
gap meeting the new point. Every positive edge stays within a tag. -/

namespace Helfgott
open Finset

variable {n : ℕ} {p : Equiv.Perm (Fin n)}

private theorem positive_circ_iff (x y : Option (Fin n)) :
    0 < circEntry p x y ↔
      circIndex x < circIndex y ∧ circAdj (Equiv.refl _) x y ∧ ¬ circAdj p x y := by
  classical
  unfold circEntry
  split_ifs <;> simp_all

private theorem moved_end (hn : 2 < n) (hc : SingleCycle p) :
    ∃ i, (i.val = 0 ∨ i.val + 1 = n) ∧
      ¬ ((p i).val = 0 ∨ (p i).val + 1 = n) := by
  by_contra! h
  let a : Fin n := ⟨0,by omega⟩
  have ends (m : ℕ) : ((p ^ m) a).val = 0 ∨ ((p ^ m) a).val + 1 = n := by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact h _ ih
  obtain ⟨m,hm⟩ := hc a ⟨1,by omega⟩
  have e := ends m
  rw [hm] at e
  change 1 = 0 ∨ 1 + 1 = n at e
  omega

private def insideSet (S : Finset (Fin n)) : Option (Fin n) → Prop
  | none => False
  | some i => i ∈ S

private theorem stays_inside (S : Finset (Fin n))
    (hS : ∀ i ∈ S, 0 < i.val ∧ i.val + 1 < n)
    (stable : ∀ e ∈ badEdges p, e.1 ∈ S ↔ e.2 ∈ S)
    (x y : Option (Fin n)) (h : 0 < circEntry p x y) :
    insideSet S x ↔ insideSet S y := by
  obtain ⟨ord,adj,nadj⟩ := (positive_circ_iff _ _).mp h
  cases x <;> cases y <;> simp only [circIndex,circAdj,Equiv.refl_apply,insideSet] at *
  · rename_i i
    exact iff_of_false id (fun hi => by have := hS i hi; omega)
  · omega
  · rename_i i j
    apply stable (i,j)
    apply mem_badEdges.mpr
    change j.val = i.val + 1 ∧ (p j).val ≠ (p i).val + 1 ∧ (p i).val ≠ (p j).val + 1
    exact ⟨by omega, fun e => nadj (.inl e), fun e => nadj (.inr e)⟩

theorem circleTag (_hn : 2 ≤ n)
    (F : Finset (Finset (Fin n))) (hd : (F : Set (Finset (Fin n))).Pairwise Disjoint)
    (hf : ∀ S ∈ F, (∀ i ∈ S, 0 < i.val ∧ i.val + 1 < n) ∧
      (∃ e ∈ badEdges p, e.1 ∈ S) ∧ (∀ e ∈ badEdges p, e.1 ∈ S ↔ e.2 ∈ S))
    (extra : Bool) (hex : extra → 2 < n ∧ SingleCycle p)
    (hne : F.Nonempty ∨ extra) :
    ∃ (m : ℕ) (g : Option (Fin n) → Fin m),
      m = F.card + (if extra then 1 else 0) ∧
      (∀ x y, 0 < circEntry p x y → g x = g y) ∧
      (∀ i, ∃ x y, g x = i ∧ g y = i ∧ 0 < circEntry p x y) := by
  classical
  let m := F.card + (if extra then 1 else 0)
  have hm : F.card ≤ m := Nat.le_add_right _ _
  have hbase : (if extra then F.card else 0) < m := by
    dsimp [m]
    split
    · omega
    · rename_i he
      simpa using card_pos.mpr (hne.resolve_right he)
  let rest : Fin m := ⟨_,hbase⟩
  let enumF : ↥F ≃ Fin F.card := Fintype.equivFinOfCardEq (by simp)
  let tag (S : ↥F) : Fin m := ⟨(enumF S).val, (enumF S).isLt.trans_le hm⟩
  let g (x : Option (Fin n)) : Fin m :=
    if h : ∃ S : ↥F, insideSet S.val x then tag h.choose else rest
  have tagged (S : ↥F) (x : Option (Fin n)) (hx : insideSet S.val x) : g x = tag S := by
    have h : ∃ T : ↥F, insideSet T.val x := ⟨S,hx⟩
    dsimp only [g]
    split
    case isFalse hb => exact (hb h).elim
    congr 1
    apply Subtype.ext
    by_contra ne
    have dis := hd h.choose.property S.property ne
    have hh := h.choose_spec
    cases x with
    | none => exact hx
    | some i => exact disjoint_left.mp dis hh hx
  have fallback (x : Option (Fin n)) (hx : ¬ ∃ S : ↥F, insideSet S.val x) : g x = rest := by
    dsimp only [g]
    split
    · rename_i h
      exact (hx h).elim
    · rfl
  have same (x y : Option (Fin n)) (h : 0 < circEntry p x y) : g x = g y := by
    have stable (S : ↥F) : insideSet S.val x ↔ insideSet S.val y :=
      stays_inside _ (hf _ S.property).1 (hf _ S.property).2.2 x y h
    by_cases hx : ∃ S : ↥F, insideSet S.val x
    · obtain ⟨S,hS⟩ := hx
      rw [tagged S x hS, tagged S y ((stable S).mp hS)]
    · rw [fallback x hx, fallback y (by
        rintro ⟨S,hS⟩
        exact hx ⟨S,(stable S).mpr hS⟩)]
  refine ⟨m,g,rfl,same,?_⟩
  intro i
  by_cases hi : i.val < F.card
  · let S := enumF.symm ⟨i.val,hi⟩
    have ht : tag S = i := Fin.ext (by simp [tag,S])
    obtain ⟨⟨a,b⟩,he,ha⟩ := (hf _ S.property).2.1
    have hpos : 0 < circEntry p (some a) (some b) := by
      obtain ⟨adj,h₁,h₂⟩ := mem_badEdges.mp he
      change b.val = a.val + 1 at adj
      apply (positive_circ_iff _ _).mpr
      exact ⟨by simp only [circIndex]; omega, .inl adj, not_or.mpr ⟨h₁,h₂⟩⟩
    have hga := (tagged S (some a) ha).trans ht
    exact ⟨_,_,hga,(same _ _ hpos).symm.trans hga,hpos⟩
  · have bound : i.val < F.card + (if extra then 1 else 0) := i.isLt
    have ex : extra := by
      by_contra h
      simp [h] at bound
      omega
    simp [ex] at bound
    have hr : rest = i := by
      apply Fin.ext
      change (if extra then F.card else 0) = i.val
      simp [ex]
      omega
    obtain ⟨a,ha,hpa⟩ := moved_end (hex ex).1 (hex ex).2
    have hpos : 0 < circEntry p none (some a) :=
      (positive_circ_iff _ _).mpr ⟨Nat.zero_lt_succ _,ha,hpa⟩
    have hgn := (fallback none (by simp [insideSet])).trans hr
    exact ⟨_,_,hgn,(same _ _ hpos).symm.trans hgn,hpos⟩

end Helfgott

/-! A three-colour estimate on a loopless multigraph of gaps. Parallel edges are
indexed individually. A zero weight gap is assumed to afford a local pair of
score one in every test. All inequalities below are in natural numbers. -/

namespace Helfgott
open Finset

namespace Gaps

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def mono (u v : E → V) (c : V → Fin 3) : ℕ :=
  ∑ e, if c (u e) = c (v e) then 1 else 0

def along (x y i : V) (c : V → Fin 3) (a : Fin 3) : ℕ :=
  (if x = i then (if c y = a then 1 else 0) else 0) +
  (if y = i then (if c x = a then 1 else 0) else 0)

def count (u v : E → V) (c : V → Fin 3) (i : V) (a : Fin 3) : ℕ :=
  ∑ e, along (u e) (v e) i c a

def degree (u v : E → V) (i : V) : ℕ :=
  ∑ e, ((if u e = i then 1 else 0) + (if v e = i then 1 else 0))

omit [Fintype V] in
lemma count_sum (u v : E → V) (c : V → Fin 3) (i : V) :
    ∑ a, count u v c i a = degree u v i := by
  unfold count degree
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold along
  rw [sum_add_distrib]
  by_cases h : u e = i <;> by_cases g : v e = i <;> simp [h,g,sum_ite_eq]

lemma double_mono (u v : E → V) (c : V → Fin 3) :
    ∑ i, count u v c i (c i) = 2 * mono u v c := by
  unfold count mono
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro e _
  unfold along
  rw [sum_add_distrib]
  by_cases h : c (u e) = c (v e)
  · simp [sum_ite_eq, h]
  · simp [sum_ite_eq, h, Ne.symm h]

omit [Fintype V] in
lemma recolour (u v : E → V) (hne : ∀ e, u e ≠ v e)
    (c : V → Fin 3) (i : V) (a : Fin 3) :
    mono u v (Function.update c i a) + count u v c i (c i) =
      mono u v c + count u v c i a := by
  unfold mono count
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have h := hne e
  by_cases hu : u e = i
  · subst i
    simp [along, Ne.symm h, eq_comm, Nat.add_comm]
  by_cases hv : v e = i
  · subst i
    simp [along, h, eq_comm, Nat.add_comm]
  simp [along, hu, hv]

lemma exists_colouring (u v : E → V) (hne : ∀ e, u e ≠ v e) :
    ∃ c : V → Fin 3, ∀ i, 3 * count u v c i (c i) ≤ degree u v i := by
  obtain ⟨c, _, hc⟩ := exists_min_image univ (mono u v) univ_nonempty
  refine ⟨c, fun i => ?_⟩
  have hn : ∀ a, count u v c i (c i) ≤ count u v c i a := by
    intro a
    have h := hc (Function.update c i a) (mem_univ _)
    have e := recolour u v hne c i a
    omega
  have h := sum_le_sum (s := univ) (fun a _ => hn a)
  simpa [count_sum] using h

def credit (w : V → ℕ) (S : V → Bool) : ℕ :=
  ∑ i, if w i = 0 then 1 else if S i then w i else 0

def losses (u v : E → V) (S : V → Bool) : ℕ :=
  ∑ e, if S (u e) && S (v e) then 1 else 0

def pick (c : V → Fin 3) (a : Fin 3) (i : V) : Bool := decide (c i = a)

def total (w : ℕ) : ℕ := if w = 0 then 3 else w

omit [DecidableEq V] in
lemma credit_sum (w : V → ℕ) (c : V → Fin 3) :
    ∑ a, credit w (pick c a) = ∑ i, total (w i) := by
  unfold credit
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : w i = 0 <;> simp [pick, total, h, sum_ite_eq]

omit [Fintype V] [DecidableEq V] in
lemma losses_sum (u v : E → V) (c : V → Fin 3) :
    ∑ a, losses u v (pick c a) = mono u v c := by
  unfold losses mono
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp only [pick, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : c (u e) = c (v e)
  · simp [h,sum_ite_eq]
  rw [if_neg h]
  apply sum_eq_zero
  intro a _
  exact if_neg (fun ha => h (ha.1.trans ha.2.symm))

omit [DecidableEq V] in
lemma summed (u v : E → V) (w : V → ℕ) (k : ℕ)
    (hscore : ∀ S : V → Bool, credit w S ≤ k + losses u v S)
    (c : V → Fin 3) :
    ∑ i, total (w i) ≤ 3 * k + mono u v c := by
  have h := sum_le_sum (s := univ) (fun a _ => hscore (pick c a))
  rw [credit_sum, sum_add_distrib, losses_sum] at h
  simpa using h

/-- Equality in the gap bound forces unit weights and a proper colouring. -/
lemma gap_estimate (u v : E → V) (w : V → ℕ) (k : ℕ)
    (hne : ∀ e, u e ≠ v e)
    (hdeg : ∀ i, degree u v i ≤ 2 * w i)
    (hscore : ∀ S : V → Bool, credit w S ≤ k + losses u v S) :
    Fintype.card V ≤ 3*k ∧
      (Fintype.card V = 3*k → (∀ i, w i = 1) ∧ ∃ c : V → Fin 3, mono u v c = 0) := by
  obtain ⟨c,hc⟩ := exists_colouring u v hne
  have ht := summed u v w k hscore c
  have point : ∀ i, 2 + count u v c i (c i) ≤ 2 * total (w i) := by
    intro i
    have h := (hc i).trans (hdeg i)
    unfold total
    split <;> omega
  have hsum := sum_le_sum (s := univ) (fun i _ => point i)
  have terms : ∑ i, (2 + count u v c i (c i)) = Fintype.card V * 2 + 2 * mono u v c := by
    rw [sum_add_distrib, double_mono]
    simp
  rw [terms, ← mul_sum] at hsum
  refine ⟨by omega, fun heq => ?_⟩
  have he : ∑ i, (2 + count u v c i (c i)) = ∑ i, 2 * total (w i) := by
    rw [terms, ← mul_sum]
    omega
  have each := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => point i)).mp he
  have hw : ∀ i, w i = 1 := by
    intro i
    have h := (hc i).trans (hdeg i)
    have e := each i (mem_univ _)
    unfold total at e
    split at e <;> omega
  refine ⟨hw,c,?_⟩
  have hz : ∑ i, count u v c i (c i) = 0 := by
    apply sum_eq_zero
    intro i _
    have h := (hc i).trans (hdeg i)
    rw [hw] at h
    omega
  rw [double_mono] at hz
  omega

end Gaps

/-- Each vertex is a gap, each edge is one external loss. At zero weight use
a single surviving red edge in all three sets of the test. -/
theorem threeColourGapBound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (w : V → ℕ) (k : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hdeg : ∀ i, (∑ e, ((if src e = i then 1 else 0) + (if dst e = i then 1 else 0))) ≤ 2 * w i)
    (hscore : ∀ S : V → Bool, (∑ i, if w i = 0 then 1 else if S i then w i else 0)
       ≤ k + ∑ e, if S (src e) && S (dst e) then 1 else 0) :
    Fintype.card V ≤ 3*k :=
  (Gaps.gap_estimate src dst w k hne hdeg hscore).1

end Helfgott

/-! Pass from a balanced signed graph to the three-colour estimate. -/

namespace Helfgott
open Finset
namespace Partition

variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq V]

/-- A cross edge is necessarily a loss, so its signed entry is minus one. -/
abbrev Edges (M : X → X → ℤ) (g : X → V) :=
  {xy : X × X // g xy.1 ≠ g xy.2 ∧ M xy.1 xy.2 = -1}

def left (M : X → X → ℤ) (g : X → V) (e : Edges M g) := g e.val.1
def right (M : X → X → ℤ) (g : X → V) (e : Edges M g) := g e.val.2

def inside (M : X → X → ℤ) (g : X → V) (i : V) (f : X → Bool) : ℤ :=
  ∑ x, ∑ y, if g x = i then
    (if g y = i then (if f x && f y then M x y else 0) else 0) else 0

def weight (M : X → X → ℤ) (g : X → V) (i : V) : ℤ :=
  inside M g i (fun _ => true)

omit [Fintype V] in
lemma sum_cross (M : X → X → ℤ) (g : X → V) (f : X × X → ℤ) :
    (∑ e : Edges M g, f e.val) =
      ∑ x, ∑ y, if g x ≠ g y ∧ M x y = -1 then f (x,y) else 0 := by
  let P := fun t : X × X => g t.1 ≠ g t.2 ∧ M t.1 t.2 = -1
  calc
    _ = ∑ t ∈ univ.filter P, f t := (sum_subtype _ (fun t => by simp [P]) _).symm
    _ = ∑ t, if P t then f t else 0 := sum_filter _ _
    _ = _ := Fintype.sum_prod_type _

omit [Fintype V] in
lemma sum_degree (M : X → X → ℤ) (g : X → V)
    (lower : ∀ x y, -1 ≤ M x y)
    (same : ∀ x y, 0 < M x y → g x = g y)
    (balance : ∀ x, ∑ y, (M x y + M y x) = 0)
    (i : V) :
    (Gaps.degree (left M g) (right M g) i : ℤ) = 2 * weight M g i := by
  have zero : (∑ x, ∑ y, ((if g x = i then M x y else 0) +
        (if g y = i then M x y else 0))) = 0 := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun x y => if g y = i then M x y else 0), ← sum_add_distrib]
    apply sum_eq_zero
    intro x _
    by_cases h : g x = i
    · simpa [h,sum_add_distrib] using balance x
    simp [h]
  unfold Gaps.degree
  rw [Nat.cast_sum]
  let D := fun t : X × X => (((if g t.1 = i then 1 else 0) +
    (if g t.2 = i then 1 else 0) : ℕ) : ℤ)
  change (∑ e : Edges M g, D e.val) = _
  rw [sum_cross, ← add_zero (∑ x, ∑ y, if g x ≠ g y ∧ M x y = -1 then D (x,y) else 0)]
  conv_lhs => rhs; rw [← zero]
  unfold weight inside
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro y _
  have h := lower x y
  have h' := same x y
  dsimp [D]
  by_cases he : g x = g y
  · simp [he]
    split <;> omega
  have hn : M x y ≤ 0 := le_of_not_gt (fun h => he (h' h))
  have diff : g x = i → g y = i → False := fun a b => he (a.trans b.symm)
  by_cases hx : g x = i
  · have hy : g y ≠ i := diff hx
    have hy' := Ne.symm hy
    simp [hx,hy,hy']
    split_ifs <;> omega
  simp [he, hx]
  split_ifs <;> omega

lemma split_score (M : X → X → ℤ) (g : X → V)
    (lower : ∀ x y, -1 ≤ M x y)
    (same : ∀ x y, 0 < M x y → g x = g y)
    (s : X → Bool) :
    ∑ i, inside M g i s =
      (∑ x, ∑ y, if s x && s y then M x y else 0) +
      ∑ e : Edges M g, if s e.val.1 && s e.val.2 then (1 : ℤ) else 0 := by
  let D := fun t : X × X => if s t.1 && s t.2 then (1 : ℤ) else 0
  change _ = _ + ∑ e : Edges M g, D e.val
  rw [sum_cross, ← sum_add_distrib]
  unfold inside
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [sum_ite_eq, if_pos (mem_univ _)]
  have h := lower x y
  have h' := same x y
  dsimp [D]
  by_cases he : g x = g y
  · simp [he]
  have hn : M x y ≤ 0 := le_of_not_gt (fun h => he (h' h))
  simp [he, Ne.symm he]
  split_ifs <;> omega

omit [Fintype V] in
lemma inside_same (M : X → X → ℤ) (g : X → V) (i : V) (s t : X → Bool)
    (h : ∀ x, g x = i → s x = t x) :
    inside M g i s = inside M g i t := by
  unfold inside
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hx : g x = i
  · by_cases hy : g y = i
    · simp [hx,hy,h x hx,h y hy]
    simp [hy]
  simp [hx]

omit [Fintype V] in
lemma pair_gain (M : X → X → ℤ) (g : X → V) (i : V)
    (shape : ∀ x y, -1 ≤ M x y ∧ M x x = 0 ∧ (0 < M x y → M y x = 0))
    (pair : ∃ x y, g x = i ∧ g y = i ∧ 0 < M x y) :
    ∃ s, 1 ≤ inside M g i s := by
  classical
  obtain ⟨a,b,ha,hb,hpos⟩ := pair
  let s := fun x => decide (x = a ∨ x = b)
  let f := fun x y => if g x = i then
    (if g y = i then (if s x && s y then M x y else 0) else 0) else 0
  have diag : ∀ x, M x x = 0 := fun x => (shape x x).2.1
  have nonneg : ∀ x y, 0 ≤ f x y := by
    intro x y
    unfold f
    split
    · split
      · split
        · rename_i h
          simp [s] at h
          rcases h with ⟨rfl|rfl,rfl|rfl⟩
          · rw [diag]
          · exact hpos.le
          · exact le_of_eq ((shape _ _).2.2 hpos).symm
          · rw [diag]
        exact le_rfl
      exact le_rfl
    exact le_rfl
  refine ⟨s,?_⟩
  change 1 ≤ ∑ x, ∑ y, f x y
  have hp : 1 ≤ f a b := by
    simp [f,s,ha,hb]
    omega
  exact hp.trans ((single_le_sum (f := f a) (fun y _ => nonneg a y)
    (mem_univ b)).trans (single_le_sum (fun x _ => sum_nonneg (fun y _ => nonneg x y))
      (mem_univ a)))

variable {E : Type*} [Fintype E]

omit [Fintype V] in
lemma edge_has_degree (u v : E → V) (e : E) (i : V) (hi : u e = i ∨ v e = i) :
    0 < Gaps.degree u v i := by
  let d := fun f => ((if u f = i then 1 else 0) + (if v f = i then 1 else 0) : ℕ)
  have h : 0 < d e := by
    rcases hi with hi|hi <;> simp [d,hi]
  exact lt_of_lt_of_le h (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ e))

/-- A balanced signed adjacency matrix with score at most k admits at most
3k disjoint classes closed under positive edges, each containing a positive edge.
Entries use a single orientation per unordered pair. -/
theorem balanced_partition_bound (M : X → X → ℤ) (g : X → V) (k : ℕ)
    (shape : ∀ x y, -1 ≤ M x y ∧ M x x = 0 ∧ (0 < M x y → M y x = 0))
    (balance : ∀ x, ∑ y, (M x y + M y x) = 0)
    (score : ∀ s : X → Bool, (∑ x, ∑ y, if s x && s y then M x y else 0) ≤ (k : ℤ))
    (same : ∀ x y, 0 < M x y → g x = g y)
    (pair : ∀ i, ∃ x y, g x = i ∧ g y = i ∧ 0 < M x y) :
    Fintype.card V ≤ 3 * k := by
  have lower : ∀ x y, -1 ≤ M x y := fun x y => (shape x y).1
  let u := left M g
  let v := right M g
  let w := fun i => (weight M g i).toNat
  have hdeg : ∀ i, Gaps.degree u v i = 2 * w i := by
    intro i
    have h : (Gaps.degree u v i : ℤ) = 2 * weight M g i :=
      sum_degree M g lower same balance i
    dsimp [w]
    omega
  refine threeColourGapBound u v w k (fun e => e.property.1)
    (fun i => (hdeg i).le) ?_
  intro S
  have gain := fun i => pair_gain M g i shape (pair i)
  let f := fun i => Classical.choose (gain i)
  let s := fun x => if w (g x) = 0 then f (g x) x else S (g x)
  have hlocal : ∀ i, ((if w i = 0 then 1 else if S i then w i else 0 : ℕ) : ℤ)
      ≤ inside M g i s := by
    intro i
    by_cases h : w i = 0
    · rw [if_pos h, inside_same M g i s (f i) (by intro x hx; simp [s,hx,h])]
      exact Classical.choose_spec (gain i)
    rw [if_neg h, inside_same M g i s (fun _ => S i) (by intro x hx; simp [s,hx,h])]
    cases hs : S i
    · simp [inside]
    have he : (w i : ℤ) = weight M g i := by
      dsimp [w] at h ⊢
      omega
    simpa [weight] using he.le
  have hedge : ∀ e : Edges M g, s e.val.1 = S (u e) ∧ s e.val.2 = S (v e) := by
    intro e
    have hp := edge_has_degree u v e (u e) (Or.inl rfl)
    have hq := edge_has_degree u v e (v e) (Or.inr rfl)
    rw [hdeg] at hp hq
    have hu : w (g e.val.1) ≠ 0 := show w (u e) ≠ 0 by omega
    have hv : w (g e.val.2) ≠ 0 := show w (v e) ≠ 0 by omega
    exact ⟨if_neg hu,if_neg hv⟩
  have hsum := sum_le_sum (s := univ) (fun i _ => hlocal i)
  rw [← Nat.cast_sum, split_score M g lower same s] at hsum
  have losses :
      (∑ e : Edges M g, if s e.val.1 && s e.val.2 then (1 : ℤ) else 0) =
      ((∑ e : Edges M g, if S (u e) && S (v e) then 1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    simp [(hedge e).1,(hedge e).2,apply_ite]
  rw [losses] at hsum
  have h := score s
  omega

end Partition
end Helfgott

/-! Sharp bound on interior clusters of broken adjacencies.

Close both orders through an auxiliary point. A family of disjoint interior
clusters becomes a partition by merging the complement into one class. For
a transitive permutation on more than two points at least one endpoint moves
to the interior. The complement then carries its own positive edge, through
the auxiliary point, and can be counted as a further class.
-/

namespace Helfgott

theorem interiorGapBound {n k : ℕ} {p : Equiv.Perm (Fin n)}
    (hp : Admissible k p)
    (F : Finset (Finset (Fin n))) (hd : (F : Set (Finset (Fin n))).Pairwise Disjoint)
    (hf : ∀ S ∈ F, (∀ i ∈ S, 0 < i.val ∧ i.val + 1 < n) ∧
      (∃ e ∈ badEdges p, e.1 ∈ S) ∧ (∀ e ∈ badEdges p, e.1 ∈ S ↔ e.2 ∈ S)) :
    F.card ≤ 3*k ∧ (2 < n → SingleCycle p → F.card < 3*k) := by
  have bound (hn : 2 ≤ n) (extra : Bool) (hex : extra → 2 < n ∧ SingleCycle p)
      (hne : F.Nonempty ∨ extra) :
      F.card + (if extra then 1 else 0) ≤ 3*k := by
    obtain ⟨m,g,hm,same,pair⟩ := circleTag hn F hd hf extra hex hne
    have h := Partition.balanced_partition_bound (circEntry p) g k
      (circEntry_shape p) (circEntry_balance p hn) (circEntry_score hn hp) same pair
    simpa only [Fintype.card_fin, hm] using h
  constructor
  · rcases F.eq_empty_or_nonempty with rfl|hne
    · simp
    have hn : 2 ≤ n := by
      obtain ⟨S,hS⟩ := hne
      obtain ⟨e,_,he⟩ := (hf S hS).2.1
      have h := (hf S hS).1 _ he
      omega
    simpa using bound hn false (by simp) (.inl hne)
  · intro hn hc
    have h := bound (by omega) true (fun _ => ⟨hn,hc⟩) (.inr rfl)
    simp at h
    omega

end Helfgott

/-! Apply the three-colour estimate to the maximal interior runs of broken edges. -/

namespace Helfgott
variable {n k : ℕ} {p : Equiv.Perm (Fin n)}

theorem covered_three (hn : 2 < n) (hp : Admissible k p) :
    Covered (3*k) (7*k+2) p := by
  apply covered_of_family (by omega) hp
  exact (interiorGapBound hp (interiorFamily p) (interiorFamily_disjoint p)
    (interiorFamily_props p)).1

theorem covered_cycle (hn : 2 < n) (hp : Admissible k p) (hc : SingleCycle p) :
    Covered (3*k-1) (7*k+2) p := by
  apply covered_of_family (by omega) hp
  have h := (interiorGapBound hp (interiorFamily p) (interiorFamily_disjoint p)
    (interiorFamily_props p)).2 hn hc
  omega

end Helfgott

/-! Swap two consecutive intervals, preserving order within each. -/
namespace Helfgott

private def rotate (a b c i : ℕ) : ℕ :=
  if i < a then i else if i < b then i + c - b else if i < c then i - b + a else i

private theorem rotate_lt {a b c n i : ℕ} (hab : a < b) (_hbc : b < c)
    (hcn : c < n) (hi : i < n) : rotate a b c i < n := by
  unfold rotate
  split_ifs <;> omega

private theorem rotate_inv {a b c i : ℕ} (hab : a < b) (hbc : b < c) :
    rotate a (a+c-b) c (rotate a b c i) = i := by
  unfold rotate
  split_ifs <;> omega

def blockSwap {n : ℕ} (a b c : ℕ) (hab : a < b) (hbc : b < c) (hcn : c < n) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨rotate a b c i, rotate_lt hab hbc hcn i.isLt⟩
  invFun i := ⟨rotate a (a+c-b) c i, rotate_lt (by omega) (by omega) hcn i.isLt⟩
  left_inv i := Fin.ext (rotate_inv hab hbc)
  right_inv i := by
    apply Fin.ext
    have h := rotate_inv (i := i.val) (a := a) (b := a+c-b) (c := c) (by omega) (by omega)
    rw [show a + c - (a+c-b) = b by omega] at h
    exact h

theorem blockSwap_val {n a b c : ℕ} {hab : a < b} {hbc : b < c} {hcn : c < n} (i : Fin n) :
    (blockSwap a b c hab hbc hcn i).val =
      if i.val < a then i.val else if i.val < b then i.val + c - b
      else if i.val < c then i.val - b + a else i.val := rfl

end Helfgott

/-! Independent swaps in disjoint windows give the sharp lower exponent. -/
namespace Helfgott

theorem admissible_trans {n r s : ℕ} {p q : Equiv.Perm (Fin n)}
    (hp : Admissible r p) (hq : Admissible s q) : Admissible (r+s) (p.trans q) := by
  intro S
  have h : S.image (p.trans q) = (S.image p).image q := by
    rw [Finset.image_image]
    rfl
  rw [h]
  have := hq (S.image p)
  have := hp S
  omega

/-- Recover all three cuts by looking at the sign of the displacement. -/
private theorem recoverCuts {n l a b c a' b' c' : ℕ}
    {hab : a < b} {hbc : b < c} {hcn : c < n}
    {hab' : a' < b'} {hbc' : b' < c'} {hcn' : c' < n}
    (hla : l < a) (hla' : l < a')
    (he : ∀ i : Fin n, l < i.val →
      blockSwap a b c hab hbc hcn i = blockSwap a' b' c' hab' hbc' hcn' i) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h (i : ℕ) (hli : l < i) (hin : i < n) :=
    congrArg Fin.val (he ⟨i,hin⟩ hli)
  have hside (x : ℕ) (hlx : l < x) (hxn : x < n) :
      (a ≤ x ∧ x < b ↔ a' ≤ x ∧ x < b') ∧
      (b ≤ x ∧ x < c ↔ b' ≤ x ∧ x < c') := by
    have hx := h x hlx hxn
    simp only [blockSwap_val] at hx
    split_ifs at hx <;> omega
  have := hside a hla (by omega)
  have := hside a' hla' (by omega)
  have := hside b (by omega) (by omega)
  have := hside b' (by omega) (by omega)
  have := hside (c-1) (by omega) (by omega)
  have := hside (c'-1) (by omega) (by omega)
  omega

private abbrev Choices (m : ℕ) := Fin m × Fin m × Fin m

private def localSwap {m n : ℕ} (l : ℕ) (hl : l+3*m < n) (z : Choices m) :
    Equiv.Perm (Fin n) :=
  blockSwap (l+1+z.1.val) (l+m+1+z.2.1.val) (l+2*m+1+z.2.2.val)
    (by omega) (by omega) (by omega)

private theorem localSwap_fixed {m n l : ℕ} {hl : l+3*m < n} (z : Choices m)
    (i : Fin n) (hi : l+3*m < i.val) : localSwap l hl z i = i := by
  apply Fin.ext
  unfold localSwap
  rw [blockSwap_val]
  split_ifs <;> omega

private theorem localSwap_inj {m n l : ℕ} {hl : l+3*m < n} {z w : Choices m}
    (he : ∀ i : Fin n, l < i.val → localSwap l hl z i = localSwap l hl w i) : z = w := by
  unfold localSwap at he
  have hc := recoverCuts (l := l) (by omega) (by omega) he
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Prod.ext <;> apply Fin.ext <;> omega

def SwapBound : Prop :=
  ∀ {n a b c : ℕ} (_ha : 0 < a) (hab : a < b) (hbc : b < c) (hcn : c < n),
    Admissible 1 (blockSwap a b c hab hbc hcn)

private theorem packing (hs : SwapBound) (m n k : ℕ) (h : k*(3*m) < n) :
    ∃ F : (Fin k → Choices m) → Equiv.Perm (Fin n), Function.Injective F ∧
      ∀ z, Admissible k (F z) ∧ ∀ i : Fin n, k*(3*m) < i.val → F z i = i := by
  induction k with
  | zero =>
      refine ⟨fun _ => Equiv.refl _, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
      intro z
      exact ⟨fun S => by simp, fun _ _ => rfl⟩
  | succ k ih =>
      rw [Nat.succ_mul] at h
      obtain ⟨F, inj, ok⟩ := ih (by omega)
      let pre := fun z : Fin (k+1) → Choices m => fun i : Fin k => z i.castSucc
      let last := fun z : Fin (k+1) → Choices m => z (Fin.last k)
      let G := localSwap (k*(3*m)) h
      refine ⟨fun z => (F (pre z)).trans (G (last z)), ?_, ?_⟩
      · intro z w eq
        have point (i : Fin n) : G (last z) (F (pre z) i) = G (last w) (F (pre w) i) :=
          DFunLike.congr_fun eq i
        have hl : last z = last w := by
          apply localSwap_inj (hl := h)
          intro i hi
          simpa only [(ok (pre z)).2 i hi, (ok (pre w)).2 i hi] using point i
        have hp : pre z = pre w := by
          apply inj
          apply Equiv.ext
          intro i
          apply (G (last w)).injective
          simpa only [hl] using point i
        funext i
        refine Fin.lastCases hl (fun j => congrFun hp j) i
      · intro z
        constructor
        · apply admissible_trans (ok (pre z)).1
          exact hs (by omega) _ _ _
        · intro i hi
          rw [Nat.succ_mul] at hi
          change G (last z) (F (pre z) i) = i
          rw [(ok (pre z)).2 i (by omega)]
          exact localSwap_fixed _ _ hi

theorem pack_count (hs : SwapBound) (m n k : ℕ) (h : k*(3*m) < n) :
    m^(3*k) ≤ N k n := by
  classical
  obtain ⟨F, inj, ok⟩ := packing hs m n k h
  let A := Finset.univ.filter fun p : Equiv.Perm (Fin n) => Admissible k p
  have hsub : Finset.univ.image F ⊆ A := by
    intro p hp
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ok z).1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ] at hcard
  change _ ≤ A.card
  rw [pow_mul, show m^3 = m*(m*m) by ring]
  simpa only [Choices, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using hcard

theorem pack_growth (hs : SwapBound) (k : ℕ) (hk : 0 < k) :
    ∃ A n₀ : ℕ, 0 < A ∧ ∀ n ≥ n₀, n^(3*k) ≤ A*N k n := by
  let t := 3*k+1
  have ht : 0 < t := by unfold t; omega
  refine ⟨(2*t)^(3*k), t, by positivity, ?_⟩
  intro n hn
  let m := n/t
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le ht).mpr (by simpa using hn)
  have hmn : m*t ≤ n := Nat.div_mul_le_self _ _
  have hn' : n < (m+1)*t := by
    rw [Nat.succ_mul]
    exact Nat.lt_div_mul_add ht
  have hwindow : k*(3*m) < n := by
    have eq : m*t = k*(3*m)+m := by unfold t; ring
    omega
  have hsize : n ≤ (2*t)*m := by
    have htwo : m+1 ≤ 2*m := by omega
    nlinarith [Nat.mul_le_mul_right t htwo]
  calc
    _ ≤ ((2*t)*m)^(3*k) := Nat.pow_le_pow_left hsize _
    _ = (2*t)^(3*k)*m^(3*k) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (pack_count hs m n k hwindow)

end Helfgott

/-! A transposition of adjacent intervals gains at most one run.
Only three successor tests change. Their three right neighbours are
cyclically reassigned, and the number of occupied-to-blank pairs can
increase by at most one. -/
namespace Helfgott

private def tailAt {n : ℕ} (S : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ S ∧ ∀ j ∈ S, (p j).val ≠ (p i).val + 1 then 1 else 0

private theorem run_sum_image {n : ℕ} (S : Finset (Fin n)) (p : Equiv.Perm (Fin n)) :
    runs (S.image p) = ∑ i, tailAt S p i := by
  classical
  unfold runs
  rw [Finset.card_filter, Finset.sum_image p.injective.injOn]
  have h : Finset.univ.filter (fun i => i ∈ S) = S := by ext; simp
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ S),
        if ∀ j ∈ S, (p j).val ≠ (p i).val + 1 then 1 else 0 := by
      rw [h]
      simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      unfold tailAt
      by_cases hi : i ∈ S <;> simp [hi]

private def tailTo {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (y : ℕ) : ℕ :=
  if i ∈ S ∧ ∀ j ∈ S, j.val ≠ y then 1 else 0

private theorem tail_eq {n : ℕ} (S : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (i : Fin n)
    (y : ℕ) (h : ∀ j, (p j).val = (p i).val + 1 ↔ j.val = y) :
    tailAt S p i = tailTo S i y := by
  simp only [tailAt, tailTo, ne_eq, h]

private theorem tail_cycle {n : ℕ} (S : Finset (Fin n)) (u v w : Fin n) (a b c : ℕ) :
    tailTo S u b + (tailTo S v c + tailTo S w a) ≤
      tailTo S u a + (tailTo S v b + tailTo S w c) + 1 := by
  unfold tailTo
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;>
    simp only [hu, hv, hw, true_and, false_and, ite_false] <;>
    (first | decide | split_ifs <;> decide)

theorem blockSwap_admissible {n a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c < n) : Admissible 1 (blockSwap a b c hab hbc hcn) := by
  intro S
  let p := blockSwap a b c hab hbc hcn
  let u : Fin n := ⟨a-1, by omega⟩
  let v : Fin n := ⟨b-1, by omega⟩
  let w : Fin n := ⟨c-1, by omega⟩
  have hu : u.val + 1 = a := by simp only [u]; omega
  have hv : v.val + 1 = b := by simp only [v]; omega
  have hw : w.val + 1 = c := by simp only [w]; omega
  have huv : u ≠ v := by intro h; rw [h] at hu; omega
  have huw : u ≠ w := by intro h; rw [h] at hu; omega
  have hvw : v ≠ w := by intro h; rw [h] at hv; omega
  let T : Finset (Fin n) := {u,v,w}
  have hrest : (∑ i ∈ Tᶜ, tailAt S p i) = ∑ i ∈ Tᶜ, tailAt S 1 i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [T] at hi
    have hiu : i.val ≠ u.val := fun e => hi.1 (Fin.ext e)
    have hiv : i.val ≠ v.val := fun e => hi.2.1 (Fin.ext e)
    have hiw : i.val ≠ w.val := fun e => hi.2.2 (Fin.ext e)
    suffices tailAt S p i = tailTo S i (i.val + 1) by exact this
    apply tail_eq
    intro j
    simp only [p, blockSwap_val]
    split_ifs <;> omega
  have hu' : tailAt S p u = tailTo S u b := by
    apply tail_eq
    intro j
    simp only [p, blockSwap_val]
    split_ifs <;> omega
  have hv' : tailAt S p v = tailTo S v c := by
    apply tail_eq
    intro j
    simp only [p, blockSwap_val]
    split_ifs <;> omega
  have hw' : tailAt S p w = tailTo S w a := by
    apply tail_eq
    intro j
    simp only [p, blockSwap_val]
    split_ifs <;> omega
  have hthree : (∑ i ∈ T, tailAt S p i) ≤ (∑ i ∈ T, tailAt S 1 i) + 1 := by
    have hbase (i : Fin n) : tailAt S 1 i = tailTo S i (i.val + 1) := rfl
    simpa [T, huv, huw, hvw, hu', hv', hw', hbase, hu, hv, hw] using
      tail_cycle S u v w a b c
  have hold : runs S = ∑ i, tailAt S 1 i := by
    simpa using run_sum_image S 1
  change runs (S.image p) ≤ runs S + 1
  rw [run_sum_image, hold, ← Finset.sum_add_sum_compl T (tailAt S p),
    ← Finset.sum_add_sum_compl T (tailAt S 1), hrest]
  omega

end Helfgott

namespace Helfgott

private theorem swapBound_proved : SwapBound := by
  intro n a b c ha hab hbc hcn
  exact blockSwap_admissible ha hab hbc hcn

/-- Every assignment of three cuts per window gives a distinct permutation. -/
theorem N_swap_packing (m n k : ℕ) (h : k*(3*m) < n) :
    m^(3*k) ≤ N k n :=
  pack_count swapBound_proved m n k h

/-- Sharp lower exponent for the unrestricted part of Helfgott's problem. -/
theorem N_lower (k : ℕ) (hk : 0 < k) :
    ∃ A n₀ : ℕ, 0 < A ∧ ∀ n ≥ n₀, n^(3*k) ≤ A*N k n :=
  pack_growth swapBound_proved k hk

end Helfgott

/-! At zero tolerance a permutation of the line must preserve all adjacencies.
The only possibilities are the identity and reversal. -/
namespace Helfgott

open Finset

variable {n : ℕ}

/-- Directed adjacencies internal to a subset of the line. -/
private def bonds (S : Finset (Fin n)) :=
  (S ×ˢ S).filter (fun e => e.2.val = e.1.val + 1)

private theorem runs_add_bonds (S : Finset (Fin n)) :
    runs S + (bonds S).card = S.card := by
  let A := S.filter (fun i => ¬ ∀ j ∈ S, j.val ≠ i.val + 1)
  have h : (bonds S).card = A.card := by
    apply card_bij (fun e _ => e.1)
    · intro e he
      obtain ⟨⟨hi,hj⟩,eq⟩ := mem_filter.mp he |>.imp_left mem_product.mp
      exact mem_filter.mpr ⟨hi, fun H => H _ hj eq⟩
    · rintro ⟨i,j⟩ he ⟨u,v⟩ hf h
      have h₁ : j.val = i.val + 1 := (mem_filter.mp he).2
      have h₂ : v.val = u.val + 1 := (mem_filter.mp hf).2
      change i = u at h
      subst u
      exact Prod.ext rfl (Fin.ext (h₁.trans h₂.symm))
    · intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      push Not at h
      obtain ⟨j,hj,eq⟩ := h
      exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,eq⟩,rfl⟩
  rw [h]
  exact card_filter_add_card_filter_not (s := S) (fun i => ∀ j ∈ S, j.val ≠ i.val + 1)

theorem runs_reversal (S : Finset (Fin n)) :
    runs (S.image Fin.revPerm) = runs S := by
  have h : (bonds S).card = (bonds (S.image Fin.revPerm)).card := by
    apply card_bij (fun e _ => (e.2.rev, e.1.rev))
    · rintro ⟨i,j⟩ he
      obtain ⟨hij,eq⟩ := mem_filter.mp he
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_image.mpr ⟨j,hj,rfl⟩,mem_image.mpr ⟨i,hi,rfl⟩⟩,?_⟩
      change j.val = i.val + 1 at eq
      change i.rev.val = j.rev.val + 1
      simp only [Fin.val_rev]
      omega
    · rintro ⟨i,j⟩ _ ⟨u,v⟩ _ h
      exact Prod.ext (Fin.rev_injective (congrArg Prod.snd h))
        (Fin.rev_injective (congrArg Prod.fst h))
    · rintro ⟨i,j⟩ he
      obtain ⟨hij,eq⟩ := mem_filter.mp he
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
      refine ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,?_⟩,rfl⟩
      change v.rev.val = u.rev.val + 1 at eq
      change u.val = v.val + 1
      simp only [Fin.val_rev] at eq
      omega
  have h₁ := runs_add_bonds S
  have h₂ := runs_add_bonds (S.image Fin.revPerm)
  rw [card_image_of_injective _ Fin.revPerm.injective] at h₂
  omega

theorem adjacent_of_admissible_zero {p : Equiv.Perm (Fin n)} (hp : Admissible 0 p)
    {i j : Fin n} (hij : j.val = i.val + 1) :
    (p j).val = (p i).val + 1 ∨ (p i).val = (p j).val + 1 := by
  have ne : i ≠ j := by omega
  have h := hp {i,j}
  rw [image_insert, image_singleton, Nat.add_zero] at h
  by_contra! bad
  have hin : runs {i,j} = 1 := by
    have hlast : ({i,j} : Finset (Fin n)).filter
        (fun x => ∀ y ∈ ({i,j} : Finset (Fin n)), y.val ≠ x.val + 1) = {j} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h₀⟩
        · exact (h₀ j (Or.inr rfl) hij).elim
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, ?_⟩
        rintro y (rfl | rfl) <;> omega
    exact (congrArg Finset.card hlast).trans (card_singleton j)
  have hout : runs {p i,p j} = 2 := by
    simp [runs, filter_insert, filter_singleton, bad.1, bad.2, p.injective.ne ne]
  omega

/-- A zero-tolerance permutation is nonexpanding on the path. -/
private theorem distance_bound {p : Equiv.Perm (Fin n)} (hp : Admissible 0 p)
    (i j : Fin n) (h : i.val ≤ j.val) :
    (p j).val + i.val ≤ (p i).val + j.val ∧
    (p i).val + i.val ≤ (p j).val + j.val := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m generalizing j with
  | zero =>
    have eq : j = i := Fin.ext (by omega)
    subst j
    omega
  | succ m ih =>
    let u : Fin n := ⟨i.val + m, by omega⟩
    have h₁ := ih u rfl
    have h₂ := adjacent_of_admissible_zero hp (i := u) (j := j) (by dsimp [u]; omega)
    have hu : u.val = i.val + m := rfl
    omega

theorem admissible_zero_iff (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)) :
    Admissible 0 p ↔ p = 1 ∨ p = Fin.revPerm := by
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := p.surjective ⟨0,hn⟩
    obtain ⟨j,hj⟩ := p.surjective ⟨n-1,by omega⟩
    have a : (p i).val = 0 := congrArg Fin.val hi
    have b : (p j).val = n-1 := congrArg Fin.val hj
    rcases le_total i.val j.val with h | h
    · have d := distance_bound hp i j h
      left
      apply Equiv.ext
      intro x
      have h₁ := distance_bound hp i x (by omega)
      have h₂ := distance_bound hp x j (by omega)
      apply Fin.ext
      change (p x).val = x.val
      omega
    · have d := distance_bound hp j i h
      right
      apply Equiv.ext
      intro x
      have h₁ := distance_bound hp j x (by omega)
      have h₂ := distance_bound hp x i (by omega)
      apply Fin.ext
      change (p x).val = x.rev.val
      rw [Fin.val_rev]
      omega
  · rintro (rfl | rfl) S
    · simp
    · simp [runs_reversal]

private theorem no_long_cycle_of_involution (hn : 3 ≤ n) (p : Equiv.Perm (Fin n))
    (hp : ∀ i, p (p i) = i) : ¬ SingleCycle p := by
  let x : Fin n := ⟨0,by omega⟩
  have orbit (m : ℕ) : (p ^ m) x = x ∨ (p ^ m) x = p x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h <;> simp [h, hp]
  intro hc
  obtain ⟨u,hu⟩ := hc x ⟨1,by omega⟩
  obtain ⟨v,hv⟩ := hc x ⟨2,by omega⟩
  have a := orbit u
  have b := orbit v
  have hx : x.val = 0 := rfl
  rw [hu] at a
  rw [hv] at b
  rcases a with a | a <;> rcases b with b | b <;>
    have ha := congrArg Fin.val a <;> have hb := congrArg Fin.val b <;>
    change 1 = _ at ha <;> change 2 = _ at hb <;> omega

theorem zero_counts (n : ℕ) (hn : 3 ≤ n) : N 0 n = 2 ∧ C 0 n = 0 := by
  classical
  have hrev : (1 : Equiv.Perm (Fin n)) ≠ Fin.revPerm := by
    intro he
    have h := DFunLike.congr_fun he (⟨0,by omega⟩ : Fin n)
    have h' := congrArg Fin.val h
    change 0 = (⟨0,by omega⟩ : Fin n).rev.val at h'
    rw [Fin.val_rev] at h'
    change 0 = n - (0 + 1) at h'
    omega
  constructor
  · have he : (univ.filter fun p : Equiv.Perm (Fin n) => Admissible 0 p) =
        {1, Fin.revPerm} := by
      ext p
      simp [admissible_zero_iff (show 1 ≤ n by omega)]
    unfold N
    rw [he, card_pair hrev]
  · unfold C
    apply card_eq_zero.mpr
    ext p
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rintro ⟨ha,hc⟩
    apply no_long_cycle_of_involution hn p _ hc
    rcases (admissible_zero_iff (by omega) p).mp ha with rfl | rfl
    · intro i
      rfl
    · exact Fin.rev_rev

end Helfgott

namespace Helfgott
open Finset

/-- The factor here depends only on the tolerance. -/
noncomputable def factor (q k : ℕ) := Fintype.card (Encoding.DataBits q (7*k+2)) + 1

theorem N_upper (k n : ℕ) (hn : 3 ≤ n) : N k n ≤ factor (3*k) k * n^(3*k) := by
  classical
  unfold N
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply Encoding.count
  intro p hp
  exact covered_three hn (mem_filter.mp hp).2

theorem C_upper (k n : ℕ) (hn : 3 ≤ n) : C k n ≤ factor (3*k-1) k * n^(3*k-1) := by
  classical
  unfold C
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  apply Encoding.count
  intro p hp
  exact covered_cycle hn (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2

theorem N_order (k : ℕ) (hk : 0 < k) : HasOrder (N k) (3*k) := by
  obtain ⟨A,t,hA,h⟩ := N_lower k hk
  exact ⟨A, factor (3*k) k, max t 3, hA, Nat.succ_pos _, fun n hn =>
    ⟨h n (max_le_iff.mp hn).1, N_upper k n (max_le_iff.mp hn).2⟩⟩

theorem C_order_of_lower (k : ℕ)
    (h : ∃ A t : ℕ, 0 < A ∧ ∀ n ≥ t, n^(3*k-1) ≤ A*C k n) :
    HasOrder (C k) (3*k-1) := by
  obtain ⟨A,t,hA,hl⟩ := h
  exact ⟨A, factor (3*k-1) k, max t 3, hA, Nat.succ_pos _, fun n hn =>
    ⟨hl n (max_le_iff.mp hn).1, C_upper k n (max_le_iff.mp hn).2⟩⟩

theorem both_of_cycle_lower
    (h : ∀ k : ℕ, 0 < k → ∃ A t : ℕ, 0 < A ∧ ∀ n ≥ t, n^(3*k-1) ≤ A*C k n) :
    OriginalQuestion :=
  ⟨zero_counts, fun k hk => ⟨N_order k hk, C_order_of_lower k (h k hk)⟩⟩

end Helfgott

namespace Helfgott

def directedBreaks {n : ℕ} (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n =>
    ∃ y : Fin n, y.val = x.val+1 ∧ (p.symm y).val ≠ (p.symm x).val + 1

end Helfgott

namespace Helfgott

/-- A permutation is transitive precisely when it fixes no proper nonempty
subset setwise. The backwards implication uses the forward orbit as a
finite invariant set. This convention also treats the empty type. -/
theorem singleCycle_iff_no_invariant {n : ℕ} (p : Equiv.Perm (Fin n)) :
    SingleCycle p ↔ ∀ U : Finset (Fin n), U.Nonempty → U ≠ Finset.univ → U.image p ≠ U := by
  classical
  constructor
  · intro h U hu hproper hinv
    obtain ⟨i, hi⟩ := hu
    have orbit (m : ℕ) : (p ^ m) i ∈ U := by
      induction m with
      | zero => simpa using hi
      | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hinv ▸ Finset.mem_image_of_mem p ih
    apply hproper
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨m, rfl⟩ := h i j
    exact orbit m
  · intro h i j
    let U := Finset.univ.filter fun x => ∃ m : ℕ, (p ^ m) i = x
    have mem (x : Fin n) : x ∈ U ↔ ∃ m : ℕ, (p ^ m) i = x := by simp [U]
    have hu : U.Nonempty := ⟨i, (mem i).mpr ⟨0, by simp⟩⟩
    have hsub : U.image p ⊆ U := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨m, rfl⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨m+1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hinv : U.image p = U := Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective U p.injective).ge
    have hall : U = Finset.univ := by
      by_contra hproper
      exact h U hu hproper hinv
    exact (mem j).mp (hall.symm ▸ Finset.mem_univ j)

end Helfgott

/-! Canonical cyclic coordinates for a transitive permutation. -/
namespace Helfgott.Base
variable {n : ℕ} [NeZero n]

def circ (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val + 1 < n then i.val + 1 else 0, by have := i.isLt; split <;> omega⟩
  invFun i := ⟨if i.val = 0 then n-1 else i.val-1, by have := i.isLt; split <;> omega⟩
  left_inv i := Fin.ext (by
    change (if (if i.val+1<n then i.val+1 else 0) = 0 then n-1
      else (if i.val+1<n then i.val+1 else 0)-1) = i.val
    by_cases h : i.val+1<n <;> simp [h]
    omega)
  right_inv i := Fin.ext (by simp only; split_ifs <;> omega)

theorem circ_val (i : Fin n) : (circ n i).val = if i.val+1<n then i.val+1 else 0 := rfl

theorem circ_zero (i : Fin n) : circ n i = 0 ↔ i.val+1=n := by
  rw [Fin.ext_iff, circ_val, Fin.val_zero]
  split <;> omega

theorem circ_single : SingleCycle (circ n) := by
  rw [singleCycle_iff_no_invariant]
  intro U hu hp he
  have step (i : Fin n) (hi : i ∈ U) : circ n i ∈ U :=
    he ▸ Finset.mem_image_of_mem _ hi
  have prev (i : Fin n) (hi : i ∈ U) : (circ n).symm i ∈ U := by
    obtain ⟨j,hj, rfl⟩ := Finset.mem_image.mp (show i ∈ U.image (circ n) from he.symm ▸ hi)
    simpa using hj
  let z := U.min' hu
  have hz : z ∈ U := U.min'_mem hu
  have hle (x) (hx : x ∈ U) : z.val ≤ x.val := U.min'_le x hx
  have hz0 : z = 0 := by
    have hp := hle _ (prev z hz)
    change z.val ≤ if z.val = 0 then n-1 else z.val-1 at hp
    apply Fin.ext
    rw [Fin.val_zero]
    split at hp <;> omega
  rw [hz0] at hz
  apply hp
  apply Finset.eq_univ_of_forall
  intro i
  suffices h : ∀ t : ℕ, ∀ j : Fin n, j.val = t → j ∈ U from h _ i rfl
  intro t
  induction t with
  | zero =>
    intro j hj
    rwa [show j = 0 from Fin.ext hj]
  | succ t ih =>
    intro j hj
    let i : Fin n := ⟨t, by omega⟩
    have eq : circ n i = j := Fin.ext (by rw [circ_val]; simp only [i]; split <;> omega)
    exact eq ▸ step i (ih i rfl)

private theorem reachable_early (Q : Equiv.Perm (Fin n)) (hs : SingleCycle Q) (x : Fin n) :
    ∃ i : Fin n, (Q ^ i.val) 0 = x := by
  classical
  have ex := hs 0 x
  let m := Nat.find ex
  have hmx : (Q ^ m) 0 = x := Nat.find_spec ex
  let f := fun i : Fin (m+1) => (Q ^ i.val) 0
  have ordered (i j : Fin (m+1)) (hij : i.val < j.val) (eq : f i = f j) : False := by
    change (Q ^ i.val) 0 = (Q ^ j.val) 0 at eq
    have e : (Q ^ (m - j.val + i.val)) 0 = x := by
      rw [pow_add, Equiv.Perm.mul_apply, eq, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.sub_add_cancel (show j.val ≤ m by omega), hmx]
    have lo : m ≤ m-j.val+i.val := Nat.find_min' ex e
    omega
  have hinj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (ordered i j h eq).elim
    · exact Fin.ext h
    · exact (ordered j i h eq.symm).elim
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  exact ⟨⟨m, by omega⟩, hmx⟩

theorem exists_label (Q : Equiv.Perm (Fin n)) (hs : SingleCycle Q) :
    ∃ L : Equiv.Perm (Fin n), L 0 = 0 ∧ ∀ i, L (circ n i) = Q (L i) := by
  classical
  let f := fun i : Fin n => (Q ^ i.val) 0
  have hs' : Function.Surjective f := reachable_early Q hs
  have hb : Function.Bijective f := (Finite.surjective_iff_bijective).mp hs'
  have hnext (i j : Fin n) (h : j.val = i.val+1) : f j = Q (f i) := by
    simp only [f, h, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨Equiv.ofBijective f hb, by change f 0 = 0; simp [f], ?_⟩
  intro i
  change f (circ n i) = Q (f i)
  by_cases hi : i.val+1<n
  · exact hnext _ _ (by simp [circ_val, hi])
  rw [(circ_zero i).mpr (by omega)]
  obtain ⟨j,hj⟩ := hs' (Q (f i))
  have hj0 : j = 0 := by
    by_contra h
    have hz : j.val ≠ 0 := fun e => h (Fin.ext e)
    let l : Fin n := ⟨j.val-1, by omega⟩
    have e := hnext l j (by simp only [l]; omega)
    have hl := hb.1 (Q.injective (e.symm.trans hj))
    have : l.val = i.val := congrArg Fin.val hl
    simp only [l] at this
    omega
  exact hj0 ▸ hj

def dual (L : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (L.trans (circ n)).trans L.symm

theorem dual_apply (L : Equiv.Perm (Fin n)) (i : Fin n) :
    L (dual L i) = circ n (L i) := L.apply_symm_apply _

theorem dual_single (L : Equiv.Perm (Fin n)) : SingleCycle (dual L) := by
  intro i j
  obtain ⟨m,h⟩ := circ_single (L i) (L j)
  have step (r : ℕ) : L ((dual L ^ r) i) = (circ n ^ r) (L i) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, dual_apply, ih]
  exact ⟨m, L.injective ((step m).trans h)⟩

theorem dual_inj {L K : Equiv.Perm (Fin n)} (hl : L 0 = 0) (hk : K 0 = 0)
    (eq : dual L = dual K) : L = K := by
  apply Equiv.ext
  intro i
  obtain ⟨m,rfl⟩ := dual_single L 0 i
  induction m with
  | zero => simpa using hl.trans hk.symm
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, dual_apply, ih, eq, dual_apply]

end Helfgott.Base

/-! First return of a primitive finite rotation. The omitted points return in
one more step, so collapsing that step preserves transitivity. -/
namespace Helfgott

private def retVal (m g h x : ℕ) : ℕ :=
  if x + g < m then x + g else if x < h then x + g - h else x - h

private theorem retLt {m : ℕ} (g h : Fin m) (x : Fin m) :
    retVal m g.val h.val x.val < m := by
  unfold retVal
  split_ifs <;> omega

private theorem retInv {m : ℕ} (g h : Fin m) (hbig : m < g.val + h.val) (x : Fin m) :
    retVal m h.val g.val (retVal m g.val h.val x.val) = x.val := by
  unfold retVal
  split_ifs <;> omega

def rotationReturn {m : ℕ} (g h : Fin m) (hbig : m < g.val + h.val) :
    Equiv.Perm (Fin m) where
  toFun x := ⟨retVal m g.val h.val x.val, retLt g h x⟩
  invFun x := ⟨retVal m h.val g.val x.val, retLt h g x⟩
  left_inv x := Fin.ext (retInv g h hbig x)
  right_inv x := Fin.ext (retInv h g (by omega) x)

theorem rotationReturn_val {m : ℕ} (g h : Fin m) (hbig : m < g.val+h.val) (x : Fin m) :
    (rotationReturn g h hbig x).val =
    if x.val + g.val < m then x.val + g.val else if x.val < h.val then x.val + g.val - h.val
    else x.val - h.val := rfl

private theorem hitResidue {M g : ℕ} (hM : 0 < M) (hc : Nat.Coprime M g)
    (i y : ℕ) (hy : y < M) : ∃ t : ℕ, (i + t*g) % M = y := by
  let f : Fin M → Fin M := fun t => ⟨(i + t.val*g) % M, Nat.mod_lt _ hM⟩
  have hinj : Function.Injective f := by
    intro t u h
    have he : Nat.ModEq M (i + t.val*g) (i + u.val*g) := congrArg Fin.val h
    have hm := Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' i he)
    exact Fin.ext (hm.eq_of_lt_of_lt t.isLt u.isLt)
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective hinj ⟨y,hy⟩
  exact ⟨t.val, congrArg Fin.val ht⟩

private def collapse {m : ℕ} (g h : Fin m) (x : ℕ) (hx : x < g.val+h.val) : Fin m :=
  ⟨if x < m then x else x-h.val, by split <;> omega⟩

private theorem stepValue {g h x : ℕ} (hx : x < g+h) :
    (x+g) % (g+h) = if x < h then x+g else x-h := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (show g+h ≤ x+g by omega),
        Nat.mod_eq_of_lt (show x+g-(g+h) < g+h by omega)]
    omega

private theorem collapse_step {m : ℕ} (g h : Fin m) (hbig : m < g.val+h.val)
    (x : ℕ) (hx : x < g.val+h.val) :
    collapse g h ((x+g.val) % (g.val+h.val)) (Nat.mod_lt _ (by omega)) =
      if x < m then rotationReturn g h hbig (collapse g h x hx) else collapse g h x hx := by
  apply Fin.ext
  split <;> simp only [rotationReturn_val, collapse, stepValue hx] <;> split_ifs <;> omega

theorem rotationReturn_single {m : ℕ} (g h : Fin m) (hbig : m < g.val+h.val)
    (hcop : Nat.Coprime g.val h.val) : SingleCycle (rotationReturn g h hbig) := by
  intro i j
  let M := g.val+h.val
  have hM : 0 < M := by omega
  have hc : Nat.Coprime M g.val := (Nat.coprime_self_add_right.mpr hcop).symm
  let p := rotationReturn g h hbig
  let x : ℕ → ℕ := fun t => (i.val+t*g.val) % M
  have hx (t : ℕ) : x t < g.val+h.val := Nat.mod_lt _ hM
  have reach (t : ℕ) : ∃ s : ℕ, (p ^ s) i = collapse g h (x t) (hx t) := by
    induction t with
    | zero =>
      refine ⟨0, ?_⟩
      have e : x 0 = i.val := by simp [x, Nat.mod_eq_of_lt (show i.val < M by omega)]
      rw [pow_zero]
      apply Fin.ext
      simp [collapse,e]
    | succ t ih =>
      obtain ⟨s,hs⟩ := ih
      have step : x (t+1) = (x t+g.val) % (g.val+h.val) := by
        simp only [x, M, Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
      have hnext : collapse g h (x (t+1)) (hx _) =
          if x t < m then p (collapse g h (x t) (hx t)) else collapse g h (x t) (hx t) := by
        simp only [step]
        exact collapse_step g h hbig (x t) (hx t)
      rw [hnext]
      split
      · exact ⟨s+1, by rw [pow_succ', Equiv.Perm.mul_apply, hs]⟩
      · exact ⟨s,hs⟩
  obtain ⟨t,ht⟩ := hitResidue hM hc i.val j.val (by omega)
  obtain ⟨s,hs⟩ := reach t
  have e : x t = j.val := ht
  refine ⟨s, hs.trans ?_⟩
  apply Fin.ext
  simp [collapse,e]

end Helfgott

/-! The inverse of the dual cycle has at most three forward discontinuities.
Two can arise from the breakpoints of the return map, and one from the cut
that turns a circular successor into a linear successor. -/
namespace Helfgott

namespace Base
variable {n : ℕ} [NeZero n]

theorem commute_good (g h : Fin n) (hb : n < g.val+h.val) (x : Fin n)
    (hx : x ≠ 0) (hu : x.val ≠ n-g.val) (hh : x ≠ h) :
    circ n (rotationReturn g h hb ((circ n).symm x)) = rotationReturn g h hb x := by
  have hx0 : x.val ≠ 0 := fun e => hx (Fin.ext e)
  have hh' : x.val ≠ h.val := fun e => hh (Fin.ext e)
  have pred : ((circ n).symm x).val = x.val-1 := by
    change (if x.val = 0 then n-1 else x.val-1) = _
    simp [hx0]
  apply Fin.ext
  simp only [circ_val, rotationReturn_val, pred]
  split_ifs <;> omega

private theorem dual_preimage (L : Equiv.Perm (Fin n)) (i : Fin n) :
    L ((dual L).symm i) = (circ n).symm (L i) := by
  apply (circ n).injective
  rw [← dual_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem dual_breaks (g h : Fin n) (hb : n < g.val+h.val) (L : Equiv.Perm (Fin n))
    (hl : L 0 = 0) (hq : ∀ i, L (circ n i) = rotationReturn g h hb (L i)) :
    (directedBreaks (dual L)).card ≤ 3 := by
  let u : Fin n := ⟨n-g.val, by omega⟩
  have hzero : rotationReturn g h hb h = 0 := by
    apply Fin.ext
    rw [rotationReturn_val, Fin.val_zero]
    split_ifs <;> omega
  have hlast (i : Fin n) : L i = h ↔ circ n i = 0 := by
    rw [← L.injective.eq_iff (a := circ n i) (b := 0), hq, hl, ← hzero,
      (rotationReturn g h hb).injective.eq_iff]
  let B : Finset (Fin n) := {L.symm 0, L.symm u, L.symm (circ n h)}
  have hs : directedBreaks (dual L) ⊆ B := by
    intro x hx
    obtain ⟨y,hy,hjump⟩ := (Finset.mem_filter.mp hx).2
    by_contra hnot
    have avoid (z : Fin n) (hz : L.symm z ∈ B) : L x ≠ z := by
      intro e
      rw [← e, Equiv.symm_apply_apply] at hz
      exact hnot hz
    have hx0 := avoid 0 (by simp [B])
    have hxu : (L x).val ≠ n-g.val :=
      fun e => avoid u (by simp [B]) (Fin.ext e)
    have hxh : L x ≠ h := by
      rw [ne_eq, hlast, circ_zero]
      omega
    have hpost := avoid (circ n h) (by simp [B])
    have hsucc : circ n x = y := by
      apply Fin.ext
      rw [circ_val]
      split <;> omega
    have matchNext : circ n ((dual L).symm x) = (dual L).symm y := by
      apply L.injective
      rw [hq, dual_preimage, dual_preimage, ← hsucc, hq]
      apply (circ n).injective
      rw [Equiv.apply_symm_apply]
      exact commute_good g h hb (L x) hx0 hxu hxh
    have beforeEnd : circ n ((dual L).symm x) ≠ 0 := by
      rw [ne_eq, ← hlast, dual_preimage]
      intro e
      exact hpost (by rw [← e, Equiv.apply_symm_apply])
    rw [ne_eq, circ_zero] at beforeEnd
    apply hjump
    rw [← matchNext, circ_val]
    split <;> omega
  refine (Finset.card_le_card hs).trans ?_
  dsimp [B]
  exact (Finset.card_insert_le _ _).trans (by
    have h2 := Finset.card_insert_le (L.symm u) ({L.symm (circ n h)} : Finset (Fin n))
    simp only [Finset.card_singleton] at h2
    omega)

end Base
end Helfgott

/-! Count linear run ends in the coordinates of a first-return rotation.
The two circular orders differ in three arrows. Deleting the closing edge
on the image side is included explicitly in the three-term inequality. -/
namespace Helfgott.Base

variable {n : ℕ} [NeZero n]

private def tail (T : Finset (Fin n)) (x y : Fin n) : ℕ :=
  if x ∈ T ∧ y ∉ T then 1 else 0

private def finalTail (T : Finset (Fin n)) (x : Fin n) : ℕ :=
  if x ∈ T then 1 else 0

private theorem runs_coordinates (S T : Finset (Fin n)) (L Q : Equiv.Perm (Fin n))
    (mem : ∀ i, L i ∈ T ↔ i ∈ S) (step : ∀ i, L (circ n i) = Q (L i))
    (z : Fin n) (hz : Q z = L 0) :
    runs S = ∑ x, if x = z then finalTail T x else tail T x (Q x) := by
  let term := fun x => if x = z then finalTail T x else tail T x (Q x)
  change _ = ∑ x, term x
  rw [← Equiv.sum_comp L term]
  unfold runs
  rw [Finset.card_filter]
  conv_lhs => arg 1; rw [show S = Finset.univ.filter (fun i => i ∈ S) by ext; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have end_iff : L i = z ↔ i.val+1=n := by
    rw [← Q.injective.eq_iff, hz, ← step, L.injective.eq_iff, circ_zero]
  by_cases hi : i.val+1=n
  · have no : ∀ j ∈ S, j.val ≠ n := by intros; omega
    simp only [term, end_iff, hi, ite_true, finalTail, mem]
    split_ifs <;> rfl
  · have next : (circ n i).val = i.val+1 := by rw [circ_val]; split <;> omega
    have eq : (∀ j ∈ S, j.val ≠ i.val+1) ↔ circ n i ∉ S := by
      constructor
      · exact fun h he => h _ he next
      · intro h j hj hj'
        exact h ((show j = circ n i from Fin.ext (hj'.trans next.symm)) ▸ hj)
    simp only [term, end_iff, hi, ite_false, tail, ← step, mem, eq]
    split_ifs <;> simp_all

private theorem three_terms (T : Finset (Fin n)) (u v g h : Fin n) :
    tail T 0 g + (tail T u v + finalTail T h) ≤
      tail T 0 v + (tail T u 0 + tail T h g) + 1 := by
  unfold tail finalTail
  by_cases h0 : (0 : Fin n) ∈ T <;> by_cases hu : u ∈ T <;> by_cases hh : h ∈ T <;>
    by_cases hv : v ∈ T <;> by_cases hg : g ∈ T <;> simp [h0,hu,hh,hv,hg]

theorem q_start (g h : Fin n) (hb : n < g.val+h.val) : rotationReturn g h hb 0 = g := by
  apply Fin.ext
  rw [rotationReturn_val, Fin.val_zero]
  split_ifs <;> omega

theorem q_close (g h : Fin n) (hb : n < g.val+h.val) : rotationReturn g h hb h = 0 := by
  apply Fin.ext
  rw [rotationReturn_val, Fin.val_zero]
  split_ifs <;> omega

private def shifted (Q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ((circ n).symm.trans Q).trans (circ n)

private theorem sum_bound (T : Finset (Fin n)) (g h : Fin n) (hb : n < g.val+h.val) :
    (∑ x, if x = h then finalTail T x else tail T x (rotationReturn g h hb x)) ≤
    (∑ x, tail T x (shifted (rotationReturn g h hb) x)) + 1 := by
  let u : Fin n := ⟨n-g.val, by omega⟩
  let v : Fin n := ⟨n-h.val, by omega⟩
  let Q := rotationReturn g h hb
  let R := shifted Q
  have hu : u.val = n-g.val := rfl
  have hv : v.val = n-h.val := rfl
  have h0u : 0 ≠ u := by intro e; rw [← e, Fin.val_zero] at hu; omega
  have h0h : 0 ≠ h := by intro e; have en := congrArg Fin.val e; rw [Fin.val_zero] at en; omega
  have huh : u ≠ h := by intro e; rw [e] at hu; omega
  have qu : Q u = v := by
    apply Fin.ext
    rw [rotationReturn_val]
    split_ifs <;> omega
  have shifted_val (x : Fin n) :
      (R x).val = if (Q ((circ n).symm x)).val + 1 < n then
        (Q ((circ n).symm x)).val + 1 else 0 := circ_val _
  have prev (x : Fin n) : ((circ n).symm x).val = if x.val=0 then n-1 else x.val-1 := rfl
  have r0 : R 0 = v := by
    apply Fin.ext
    rw [shifted_val, rotationReturn_val, prev, Fin.val_zero]
    split_ifs <;> omega
  have ru : R u = 0 := by
    apply Fin.ext
    rw [shifted_val, rotationReturn_val, prev, Fin.val_zero]
    split_ifs <;> omega
  have rh : R h = g := by
    apply Fin.ext
    rw [shifted_val, rotationReturn_val, prev]
    split_ifs <;> omega
  let A : Finset (Fin n) := {0,u,h}
  let blue := fun x => if x = h then finalTail T x else tail T x (Q x)
  let red := fun x => tail T x (R x)
  have rest : (∑ x ∈ Aᶜ, blue x) = ∑ x ∈ Aᶜ, red x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [A] at hx
    have eu : x.val ≠ n-g.val := fun e => hx.2.1 (Fin.ext e)
    have e : R x = Q x := commute_good g h hb x hx.1 eu hx.2.2
    simp only [blue,red,e,hx.2.2,ite_false]
  have special : (∑ x ∈ A, blue x) ≤ (∑ x ∈ A, red x) + 1 := by
    have q0 : Q 0 = g := q_start g h hb
    simpa [A,blue,red,h0u,h0h,huh,q0,qu,r0,ru,rh] using three_terms T u v g h
  change (∑ x, blue x) ≤ (∑ x, red x) + 1
  rw [← Finset.sum_add_sum_compl A blue, ← Finset.sum_add_sum_compl A red, rest]
  omega

theorem dual_admissible (g h : Fin n) (hb : n < g.val+h.val)
    (L : Equiv.Perm (Fin n)) (hl : L 0 = 0)
    (hq : ∀ i, L (circ n i) = rotationReturn g h hb (L i)) :
    Admissible 1 (dual L) := by
  intro S
  let T := (S.image (dual L)).image L
  let M := L.trans (circ n)
  let Q := rotationReturn g h hb
  let R := shifted Q
  have mem (i : Fin n) : L i ∈ T ↔ i ∈ S.image (dual L) := by simp [T]
  have mem' (i : Fin n) : M i ∈ T ↔ i ∈ S := by
    change circ n (L i) ∈ T ↔ _
    rw [← dual_apply L i, mem]
    simp
  have step (i : Fin n) : M (circ n i) = R (M i) := by
    change circ n (L (circ n i)) = circ n (Q ((circ n).symm (circ n (L i))))
    rw [hq, Equiv.symm_apply_apply]
  rw [runs_coordinates _ T L Q mem hq h ((q_close g h hb).trans hl.symm),
      runs_coordinates S T M R mem' step (R.symm (M 0)) (R.apply_symm_apply _)]
  apply (sum_bound T g h hb).trans
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  change tail T i (R i) ≤ _
  by_cases e : i = R.symm (M 0)
  · simp only [e, ite_true]
    unfold tail finalTail
    split_ifs <;> simp_all
  · simp only [e, ite_false, le_refl]

end Helfgott.Base

/-!
An elementary lower bound on the number of coprime pairs in the triangle
0 < g,h < n < g+h. Restrict to the square of the top floor(n/3) integers.
For each common divisor d ≥ 2, at most (m/d+1)^2 pairs are lost there.
A telescoping rational estimate leaves a positive fraction. No asymptotic
number theory or analytic density theorem is needed.
-/

namespace Helfgott
open Finset

def coprimeTriangle (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range n) ×ˢ (range n)).filter fun x =>
    0 < x.1 ∧ 0 < x.2 ∧ n < x.1 + x.2 ∧ Nat.Coprime x.1 x.2

theorem mem_coprimeTriangle {n : ℕ} {x : ℕ × ℕ} : x ∈ coprimeTriangle n ↔
    (x.1 < n ∧ x.2 < n) ∧
      0 < x.1 ∧ 0 < x.2 ∧ n < x.1 + x.2 ∧ Nat.Coprime x.1 x.2 := by
  simp only [coprimeTriangle, mem_filter, mem_product, mem_range]

private lemma reciprocal_sum (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i : ℚ)+2)^2 ≤ (3/4 : ℚ) := by
  have aux (t : ℕ) : (∑ i ∈ range (t+1), 1 / ((i : ℚ)+2)^2)
      ≤ (3/4 : ℚ) - 1 / ((t : ℚ)+2) := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [sum_range_succ]
      push_cast
      have step : 1 / ((t : ℚ)+1+2)^2 ≤ 1 / ((t : ℚ)+2) - 1 / ((t : ℚ)+1+2) := by
        field_simp
        linarith
      linarith
  cases n with
  | zero => norm_num
  | succ t => exact (aux t).trans (sub_le_self _ (by positivity))

private def mults (n m d : ℕ) := (Ico (n-m) n).filter (fun x => d ∣ x)

private lemma mults_card {n m d : ℕ} (hm : m < n) (hd : 0 < d) :
    (mults n m d).card * d ≤ m + d := by
  let L := (n-m-1)/d
  let U := (n-1)/d
  have hsub : (mults n m d).image (fun x => x/d) ⊆ Ico (L+1) (U+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    apply mem_Ico.mpr
    constructor
    · change (n-m-1)/d < x/d
      rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel hdiv]
      omega
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x ≤ n-1))
  have hinj : Set.InjOn (fun x => x/d) (mults n m d : Set ℕ) := by
    intro x hx y hy eq
    have hx' := Nat.div_mul_cancel (show d ∣ x from (mem_filter.mp hx).2)
    have hy' := Nat.div_mul_cancel (show d ∣ y from (mem_filter.mp hy).2)
    exact hx'.symm.trans ((congrArg (fun z => z*d) eq).trans hy')
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Ico] at h
  have hle : L ≤ U := Nat.div_le_div_right (by omega)
  have hh : ((mults n m d).card + L) * d ≤ U*d :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at hh
  have hu : U*d ≤ n-1 := by rw [mul_comm]; exact Nat.mul_div_le _ _
  have hl : n-m-1 < L*d+d := Nat.lt_div_mul_add hd
  omega

private lemma mults_sq {n m d : ℕ} (hm : m < n) (hd : 0 < d) :
    ((mults n m d).card : ℚ)^2 ≤
      (5/4 : ℚ) * m^2 * (1 / (d : ℚ)^2) + 5 := by
  have h : ((mults n m d).card : ℚ) * d ≤ (m : ℚ) + d := by
    exact_mod_cast mults_card hm hd
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have h' : ((mults n m d).card : ℚ) ≤ (m : ℚ)/d + 1 := by
    rw [show (m : ℚ)/d + 1 = ((m : ℚ)+d)/d by rw [add_div, div_self hd'.ne']]
    exact (le_div_iff₀ hd').mpr h
  calc
    _ ≤ ((m : ℚ)/d + 1)^2 := pow_le_pow_left₀ (by positivity) h' _
    _ ≤ (5/4 : ℚ)*((m : ℚ)/d)^2 + 5 := by
      nlinarith [sq_nonneg ((m : ℚ)/d - 4)]
    _ = _ := by rw [div_pow]; ring

private lemma loss_bound {n m : ℕ} (hm : m < n) :
    (∑ i ∈ range n, ((mults n m (i+2)).card : ℚ)^2) ≤
      (15/16 : ℚ)*m^2 + 5*n := by
  calc
    _ ≤ ∑ i ∈ range n, ((5/4 : ℚ)*m^2*(1/((i : ℚ)+2)^2) + 5) := by
      apply sum_le_sum
      intro i _
      simpa using mults_sq (d := i+2) hm (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have := mul_le_mul_of_nonneg_left (reciprocal_sum n)
        (show (0 : ℚ) ≤ 5/4*m^2 by positivity)
      linarith

private lemma cover_square (n : ℕ) (hn : 0 < n) :
    (n/3)^2 ≤ (coprimeTriangle n).card + ∑ i ∈ range n, (mults n (n/3) (i+2)).card ^ 2 := by
  let S := Ico (n-n/3) n
  let B (i : ℕ) := (mults n (n/3) (i+2)) ×ˢ (mults n (n/3) (i+2))
  have hsub : S ×ˢ S ⊆ coprimeTriangle n ∪ (range n).biUnion B := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hl,hu⟩ := mem_Ico.mp hx
    obtain ⟨hl',hu'⟩ := mem_Ico.mp hy
    by_cases hc : x.Coprime y
    · exact mem_union_left _ (mem_coprimeTriangle.mpr
        ⟨⟨hu,hu'⟩,by omega,by omega,by omega,hc⟩)
    · have hne := mt Nat.coprime_iff_gcd_eq_one.mpr hc
      have hpos := Nat.gcd_pos_of_pos_left y (show 0 < x by omega)
      have hle := Nat.le_of_dvd (show 0 < x by omega) (Nat.gcd_dvd_left x y)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨x.gcd y - 2, mem_range.mpr (by omega), ?_⟩
      unfold B
      rw [show x.gcd y - 2 + 2 = x.gcd y by omega]
      exact mem_product.mpr
        ⟨mem_filter.mpr ⟨hx,Nat.gcd_dvd_left x y⟩,mem_filter.mpr ⟨hy,Nat.gcd_dvd_right x y⟩⟩
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' := h.trans (Nat.add_le_add_left (card_biUnion_le (t := B)) _)
  have hS : S.card = n/3 := by rw [Nat.card_Ico]; omega
  simpa only [card_product, hS, B, sq] using h'

theorem coprimeTriangle_lower {n : ℕ} (hn : 3000 ≤ n) :
    n ^ 2 ≤ 512 * (coprimeTriangle n).card := by
  have h := cover_square n (by omega)
  have h' : ((n/3 : ℕ) : ℚ)^2 ≤ ((coprimeTriangle n).card : ℚ) +
      ∑ i ∈ range n, ((mults n (n/3) (i+2)).card : ℚ)^2 := by
    exact_mod_cast h
  have hm : (n : ℚ) ≤ 4 * ((n/3 : ℕ) : ℚ) := by
    exact_mod_cast (show n ≤ 4 * (n/3) by omega)
  have hsq := pow_le_pow_left₀ (by positivity) hm 2
  have hl := loss_bound (show n/3 < n by omega)
  have hn' : (3000 : ℚ) ≤ n := by exact_mod_cast hn
  have hbig := mul_nonneg (show (0 : ℚ) ≤ n by positivity) (sub_nonneg.mpr hn')
  have : (n : ℚ)^2 ≤ 512 * ((coprimeTriangle n).card : ℚ) := by linarith
  exact_mod_cast this

end Helfgott

/-! A quadratic family of single cycles with excess at most one and
at most three directed breaks. The dual permutation determines its
normalised labelling, which recovers both parameters of the rotation. -/
namespace Helfgott
open Base

open Classical in
theorem base_count {n : ℕ} (hn : 3000 ≤ n) :
    n^2 ≤ 512 * (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
      Admissible 1 p ∧ SingleCycle p ∧ (directedBreaks p).card ≤ 3).card := by
  let : NeZero n := ⟨by omega⟩
  let A := ↥(coprimeTriangle n)
  have spec (x : A) := mem_coprimeTriangle.mp x.property
  let g := fun x : A => (⟨x.val.1, (spec x).1.1⟩ : Fin n)
  let h := fun x : A => (⟨x.val.2, (spec x).1.2⟩ : Fin n)
  have big (x : A) : n < (g x).val + (h x).val := (spec x).2.2.2.1
  let Q := fun x => rotationReturn (g x) (h x) (big x)
  have single (x : A) : SingleCycle (Q x) :=
    rotationReturn_single _ _ _ (spec x).2.2.2.2
  choose L hl hq using fun x : A => exists_label (Q x) (single x)
  let F := fun x : A => dual (L x)
  have inj : Function.Injective F := by
    intro x y eq
    have e : L x = L y := dual_inj (hl x) (hl y) eq
    have same : Q x = Q y := by
      apply Equiv.ext
      intro i
      obtain ⟨j,rfl⟩ := (L x).surjective i
      rw [← hq, e, hq]
    have gx : Q x 0 = g x := q_start _ _ _
    have gy : Q y 0 = g y := q_start _ _ _
    have hx : Q x (h x) = 0 := q_close _ _ _
    have hy : Q y (h y) = 0 := q_close _ _ _
    rw [same] at gx hx
    apply Subtype.ext
    exact Prod.ext (congrArg Fin.val (gx.symm.trans gy))
      (congrArg Fin.val ((Q y).injective (hx.trans hy.symm)))
  apply (coprimeTriangle_lower hn).trans
  apply Nat.mul_le_mul_left
  have card : (Finset.univ.image F).card = (coprimeTriangle n).card := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_coe]
  rw [← card]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    dual_admissible _ _ (big x) _ (hl x) (hq x), dual_single (L x),
    dual_breaks _ _ (big x) _ (hl x) (hq x)⟩

theorem C_one_lower {n : ℕ} (hn : 3000 ≤ n) : n^2 ≤ 512 * C 1 n := by
  classical
  apply (base_count hn).trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hu, ha, hs, _⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hu, ha, hs⟩

end Helfgott

/-! Iteration of the lower-bound recurrence. All estimates are integral. -/

namespace Helfgott
open Finset

def growthL (k n : ℕ) : ℕ := n / (16 * (20*k+4))

theorem growth_window {k n r : ℕ} (hn : 64*(20*k+4) ≤ n)
    (hr : r ∈ Icc (growthL k n) (2 * growthL k n)) :
    4 ≤ r ∧ 8 * r ≤ n ∧ (r+1)*(20*k+4) + r ≤ n/2 := by
  let H := 20*k+4
  have hp : 0 < 16 * H := by unfold H; omega
  have hL : 4 ≤ n / (16*H) := (Nat.le_div_iff_mul_le hp).2 (by unfold H; omega)
  have h := Nat.div_mul_le_self n (16*H)
  have ⟨lo,hi⟩ := mem_Icc.mp hr
  change n / (16*H) ≤ r at lo
  change r ≤ 2*(n / (16*H)) at hi
  have u := Nat.mul_le_mul_right (16*H) hi
  have v := Nat.mul_le_mul_left r (show 1 ≤ H by unfold H; omega)
  rw [mul_assoc, mul_left_comm r] at u
  rw [mul_one] at v
  change 4 ≤ r ∧ 8*r ≤ n ∧ (r+1)*H+r ≤ n/2
  rw [add_mul, one_mul]
  unfold H at *
  omega

private theorem growth_length (k n : ℕ) :
    n ≤ (16*(20*k+4)) * (growthL k n + 1) := by
  let D := 16*(20*k+4)
  have h := Nat.mod_lt n (show 0 < D by unfold D; omega)
  have hi := Nat.div_add_mod n D
  change n ≤ D * (n / D + 1)
  rw [mul_add, mul_one]
  omega

theorem growth_lower (F : ℕ → ℕ → ℕ)
    (base : ∀ n ≥ 3000, n^2 ≤ 512 * F 1 n)
    (step : ∀ k ≥ 1, ∀ n ≥ 64*(20*k+4),
      (∑ r ∈ Icc (growthL k n) (2 * growthL k n), F k (n-r) * (n/2) * (r/3)) ≤
        F (k+1) n * (5*k+3))
    (k : ℕ) (hk : 0 < k) :
    ∃ A n₀ : ℕ, 0 < A ∧ ∀ n ≥ n₀, n^(3*k-1) ≤ A * F k n := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 0
    · subst k
      exact ⟨512, 3000, by decide, base⟩
    obtain ⟨A,N,hA,hN⟩ := ih (by omega)
    let d := 3*k-1
    let D := 16*(20*k+4)
    let B := 2^d*A*3*(6*D)
    refine ⟨D*B*(5*k+3), max (64*(20*k+4)) (2*N), by unfold B D; positivity, ?_⟩
    intro n hn
    obtain ⟨hsize,hprev⟩ := max_le_iff.mp hn
    let I := Icc (growthL k n) (2 * growthL k n)
    let f := fun r => F k (n-r) * (n/2) * (r/3)
    have hlen : n ≤ D * I.card := by
      have hc : I.card = growthL k n + 1 := by unfold I; rw [Nat.card_Icc]; omega
      rw [hc]
      exact growth_length k n
    have point (r : ℕ) (hr : r ∈ I) : n^(d+2) ≤ B * f r := by
      obtain ⟨h4,h8,_⟩ := growth_window hsize hr
      have hlo := (mem_Icc.mp hr).1
      have hx : n^d ≤ 2^d*A*F k (n-r) := calc
        _ ≤ (2*(n-r))^d := Nat.pow_le_pow_left (by omega) _
        _ = 2^d * (n-r)^d := mul_pow _ _ _
        _ ≤ 2^d * (A*F k (n-r)) := Nat.mul_le_mul_left _ (hN _ (by omega))
        _ = _ := (mul_assoc _ _ _).symm
      have hy : n ≤ 3*(n/2) := by omega
      have hz : n ≤ (6*D)*(r/3) := calc
        _ ≤ D * (growthL k n + 1) := growth_length k n
        _ ≤ D * (6*(r/3)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
      rw [pow_add, pow_two, ← mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz).trans (by unfold B f; exact le_of_eq (by ring))
    have hs : I.card * n^(d+2) ≤ B * ∑ r ∈ I, f r := by
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_sum] using sum_le_sum point
    have hr : (∑ r ∈ I, f r) ≤ F (k+1) n * (5*k+3) := step k (by omega) n hsize
    calc
      n^(3*k.succ-1) = n * n^(d+2) := by rw [show 3*k.succ-1 = d+2+1 by unfold d; omega, pow_succ']
      _ ≤ D * I.card * n^(d+2) := Nat.mul_le_mul_right _ hlen
      _ = D * (I.card * n^(d+2)) := mul_assoc _ _ _
      _ ≤ D * (B * (F (k+1) n * (5*k+3))) :=
        Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hr))
      _ = _ := by ring

end Helfgott

/-! Counting marked extensions in the lower-bound recurrence. -/

namespace Helfgott
open Finset

def growthStarts {m : ℕ} (p : Equiv.Perm (Fin m)) (E : Finset (Fin m)) (r : ℕ) :
    Finset (Fin m) :=
  univ \ (range (r+1)).biUnion (fun i => E.image (p^i).symm)

theorem mem_growthStarts {m r : ℕ} {p : Equiv.Perm (Fin m)} {E : Finset (Fin m)}
    {x : Fin m} : x ∈ growthStarts p E r ↔ ∀ i ≤ r, (p^i) x ∉ E := by
  simp [growthStarts, Equiv.symm_apply_eq]

variable (good : ∀ _k n : ℕ, Finset (Equiv.Perm (Fin n)))
    (exceptional breaks : ∀ {m}, Equiv.Perm (Fin m) → Finset (Fin m))

def growthDomain (k n : ℕ) :=
  (Icc (growthL k n) (2 * growthL k n)).sigma fun r =>
    (Icc 1 (r/3)).sigma fun _ =>
      (good k (n-r)).sigma fun p => growthStarts p (exceptional p) r

def growthTarget (k n : ℕ) :=
  (good (k+1) n).sigma fun p => breaks p

variable {good exceptional breaks}

theorem growthDomain_data {k n : ℕ} (_hk : 1 ≤ k) (hn : 64*(20*k+4) ≤ n)
    (z : ↥(growthDomain good exceptional k n)) :
    let r := z.val.1
    let a := z.val.2.1
    let p := z.val.2.2.1
    let x := z.val.2.2.2
    0<a ∧ 0<r-2*a ∧ a+(r-2*a)<n-r ∧ n=n-r+2*a+(r-2*a) ∧
      p ∈ good k (n-r) ∧ ∀ i ≤ r, (p^i) x ∉ exceptional p := by
  rcases z with ⟨⟨r,a,p,x⟩,hz⟩
  obtain ⟨hr,ha,hp,hx⟩ := (show r ∈ Icc (growthL k n) (2 * growthL k n) ∧
      a ∈ Icc 1 (r/3) ∧ p ∈ good k (n-r) ∧ x ∈ growthStarts p (exceptional p) r
      by simpa only [growthDomain,mem_sigma] using hz)
  obtain ⟨_,h8,_⟩ := growth_window hn hr
  obtain ⟨_,_⟩ := mem_Icc.mp ha
  exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, hp,
    mem_growthStarts.mp hx⟩

private theorem growthStarts_card {k n r : ℕ} (hn : 64*(20*k+4) ≤ n)
    (hr : r ∈ Icc (growthL k n) (2 * growthL k n))
    (p : Equiv.Perm (Fin (n-r))) (E : Finset (Fin (n-r))) (he : E.card ≤ 20*k+4) :
    n/2 ≤ (growthStarts p E r).card := by
  let U := (range (r+1)).biUnion (fun i => E.image (p^i).symm)
  have hu : U.card ≤ (r+1)*(20*k+4) := calc
    _ ≤ ∑ i ∈ range (r+1), (E.image (p^i).symm).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (r+1), (20*k+4) := sum_le_sum fun _ _ => card_image_le.trans he
    _ = _ := by simp
  have h : (growthStarts p E r).card + U.card = n-r := by
    change (univ \ U).card + U.card = n-r
    simpa only [card_univ, Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ U)
  obtain ⟨_,_,hw⟩ := growth_window hn hr
  omega

variable (good exceptional breaks)

theorem growth_step_of_injection (k n : ℕ) (_hk : 1 ≤ k) (hn : 64*(20*k+4) ≤ n)
    (hE : ∀ {m} (p : Equiv.Perm (Fin m)), p ∈ good k m → (exceptional p).card ≤ 20*k+4)
    (hB : ∀ q ∈ good (k+1) n, (breaks q).card ≤ 5*k+3)
    (emb : Nonempty (↥(growthDomain good exceptional k n) ↪ ↥(growthTarget good breaks k n))) :
    (∑ r ∈ Icc (growthL k n) (2 * growthL k n),
      (good k (n-r)).card * (n/2) * (r/3)) ≤ (good (k+1) n).card * (5*k+3) := by
  obtain ⟨e⟩ := emb
  refine le_trans ?_ ((card_le_card_of_injective e.injective).trans ?_)
  · simp only [growthDomain, card_sigma]
    apply sum_le_sum
    intro r hr
    calc
      _ = ∑ _a ∈ Icc 1 (r/3), ∑ _p ∈ good k (n-r), n/2 := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.card_Icc, Nat.add_sub_cancel]
        exact mul_comm _ _
      _ ≤ _ := sum_le_sum fun _a _ => sum_le_sum fun p hp =>
        growthStarts_card hn hr p (exceptional p) (hE p hp)
  · rw [growthTarget,card_sigma]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum hB

end Helfgott

/-! The counting argument uses only the existence and unique decoding of marked extensions. -/
namespace Helfgott
open Finset
open Classical

noncomputable def goodCycles (k n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun p => Admissible k p ∧ SingleCycle p ∧ (directedBreaks p).card ≤ 5*k-2

lemma good_sub (k n : ℕ) : (goodCycles k n).card ≤ C k n := by
  apply card_le_card
  intro p h
  obtain ⟨hu,ha,hc,_⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hu,ha,hc⟩

structure ExtensionProof where
  E : ∀ {m}, Equiv.Perm (Fin m) → Finset (Fin m)
  D : ∀ {n}, Equiv.Perm (Fin n) → Fin n → ℕ → ℕ →
    ∀ {m}, Equiv.Perm (Fin m) → Fin m → Prop
  small : ∀ {m k} (p : Equiv.Perm (Fin m)), p ∈ goodCycles k m → (E p).card ≤ 20*k+4
  build : ∀ {m n k a b : ℕ} {p : Equiv.Perm (Fin m)} {s : Fin m},
    SingleCycle p → 0 < a → 0 < b → a+b < m → n = m+2*a+b →
    (∀ i ≤ a+b, (p^i) s ∉ E p) → Admissible k p →
    ∃ q : Equiv.Perm (Fin n), ∃ c : Fin n, SingleCycle q ∧ Admissible (k+1) q ∧
      (directedBreaks q).card ≤ (directedBreaks p).card + 5 ∧ c∈directedBreaks q ∧ D q c a b p s
  unique : ∀ {m m' n a a' b b' : ℕ} {p : Equiv.Perm (Fin m)} {s : Fin m}
      {p' : Equiv.Perm (Fin m')} {s' : Fin m'} {q : Equiv.Perm (Fin n)} {c : Fin n},
    SingleCycle p → SingleCycle p' → D q c a b p s → D q c a' b' p' s' →
    a = a' ∧ b = b' ∧ m = m' ∧ HEq p p' ∧ HEq s s'

namespace ExtensionProof
variable (X : ExtensionProof) {k n : ℕ}
private def relates (z : ↥(growthDomain goodCycles X.E k n))
    (y : ↥(growthTarget goodCycles directedBreaks k n)) : Prop :=
  X.D y.val.1 y.val.2 z.val.2.1 (z.val.1 - 2*z.val.2.1) z.val.2.2.1 z.val.2.2.2

theorem embedding (hk : 1 ≤ k) (hn : 64*(20*k+4) ≤ n) :
    Nonempty (↥(growthDomain goodCycles X.E k n) ↪ ↥(growthTarget goodCycles directedBreaks k n)) := by
  have existsY : ∀ z : ↥(growthDomain goodCycles X.E k n), ∃ y, X.relates z y := by
    rintro z
    have h := growthDomain_data hk hn z
    rcases z with ⟨⟨r,a,p,x⟩,hz⟩
    dsimp only at h
    obtain ⟨ha,hb,hs,he,hp,avoid⟩ := h
    obtain ⟨_,had,hc,hbnd⟩ := mem_filter.mp hp
    obtain ⟨q,c,hcy,hqa,hqb,hcbr,hd⟩ :=
      X.build hc ha hb hs he (fun i hi => avoid i (by omega)) had
    have hq : q ∈ goodCycles (k+1) n := mem_filter.mpr ⟨mem_univ _,hqa,hcy,by omega⟩
    exact ⟨⟨⟨q,c⟩, mem_sigma.mpr ⟨hq,hcbr⟩⟩,hd⟩
  choose f hf using existsY
  refine ⟨⟨f,?_⟩⟩
  intro z z' eq
  have h := growthDomain_data hk hn z
  have h' := growthDomain_data hk hn z'
  have d := hf z
  rw [eq] at d
  have d' := hf z'
  rcases z with ⟨⟨r,a,p,x⟩,hz⟩
  rcases z' with ⟨⟨r',a',p',x'⟩,hz'⟩
  dsimp only at h h'
  obtain ⟨_,_,_,he,hp,_⟩ := h
  obtain ⟨_,_,_,he',hp',_⟩ := h'
  obtain ⟨ha,hb,hm,ep,ex⟩ :=
    X.unique (mem_filter.mp hp).2.2.1 (mem_filter.mp hp').2.2.1 d d'
  dsimp only at ha hb hm ep ex
  have er : r = r' := by omega
  subst r'
  subst a'
  cases eq_of_heq ep
  cases eq_of_heq ex
  rfl

theorem lower (k : ℕ) (hk : 0 < k) (X : ExtensionProof) :
    ∃ A t : ℕ, 0 < A ∧ ∀ n ≥ t, n^(3*k-1) ≤ A*C k n := by
  have step := fun j (hj : 1 ≤ j) n (hn : 64*(20*j+4) ≤ n) =>
    growth_step_of_injection goodCycles X.E directedBreaks j n hj hn
      (fun p hp => X.small p hp)
      (fun q hq => by
        have b := (mem_filter.mp (show q ∈ goodCycles (j+1) n from hq)).2.2.2
        omega)
      (X.embedding hj hn)
  obtain ⟨A,t,hA,hl⟩ := growth_lower (fun j n => (goodCycles j n).card)
    (fun _ hn => base_count hn) step k hk
  exact ⟨A,t,hA,fun n hn => (hl n hn).trans (Nat.mul_le_mul_left _ (good_sub k n))⟩

theorem finish (X : ExtensionProof) : OriginalQuestion :=
  both_of_cycle_lower (fun k hk => lower k hk X)

end ExtensionProof
end Helfgott

/-!
Edge calculus for inflating an orbit segment A,B into A,C,B,D,E.
The two orders (natural and image) receive the same ordered fibre over
each old vertex. Only the image order then moves C₀,D₀ to new gaps.
-/
namespace Helfgott.Insert
variable {α β : Type*}

/-- Weight of the directed path from left to right through a list. -/
def path (f : α → α → ℤ) (left right : α) : List α → ℤ
  | [] => f left right
  | x :: xs => f left x + path f x right xs

lemma splice (f : α → α → ℤ) (l r x : α) (xs ys : List α) :
    path f l r (xs ++ x :: ys) = path f l x xs + path f x r ys := by
  induction xs generalizing l with
  | nil => rfl
  | cons y xs ih => simp only [List.cons_append, path, ih, add_assoc]

/-- A gap with specified endpoints. It also covers an empty inserted list. -/
def Change (x y : α) (old extra : List α) (before after : List α) : Prop :=
  ∃ pre post, before = pre ++ x :: (old ++ y :: post) ∧
              after = pre ++ x :: (extra ++ y :: post)

lemma Change.cost {x y : α} {old extra before after : List α}
    (h : Change x y old extra before after) (f : α → α → ℤ) (l r : α) :
    path f l r after - path f l r before = path f x y extra - path f x y old := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [splice, splice f x r y extra, splice f l r x pre, splice f x r y old]
  omega

/-- Move the two adjacent symbols to the indicated two gaps in succession. -/
structure Relocation (a c d u x v y z : α) (before after : List α) where
  bare : List α
  first : List α
  erase : Change a u [c,d] [] before bare
  putC : Change x v [] [c] bare first
  putD : Change y z [] [d] first after

def gain (f : α → α → ℤ) (a c d u x v y z : α) : ℤ :=
  f a u - (f a c + f c d + f d u) +
  (f x c + f c v - f x v) + (f y d + f d z - f y z)

lemma Relocation.cost {a c d u x v y z : α} {before after : List α}
    (h : Relocation a c d u x v y z before after) (f : α → α → ℤ) (l r : α) :
    path f l r after - path f l r before = gain f a c d u x v y z := by
  have he := h.erase.cost f l r
  have hc := h.putC.cost f l r
  have hd := h.putD.cost f l r
  simp only [path] at he hc hd
  unfold gain
  omega

/-- An edge contributes iff both its ends have been selected. -/
def edge (b : α → Bool) (x y : α) : ℤ := if b x && b y then 1 else 0

private lemma bit_gain (a c d u x v y z : Bool) :
    gain (edge id) a c d u x v y z ≤ 1 := by
  revert a c d u x v y z
  decide

theorem gain_le_one (b : α → Bool) (a c d u x v y z : α) :
    gain (edge b) a c d u x v y z ≤ 1 :=
  bit_gain (b a) (b c) (b d) (b u) (b x) (b v) (b y) (b z)

/-- A nonempty fibre, given by its first element and a possibly empty tail. -/
structure Fibre (β : Type*) where
  head : β
  tail : List β

def Fibre.word (s : Fibre β) : List β := s.head :: s.tail
def Fibre.last (s : Fibre β) : β := s.tail.getLast?.getD s.head

def Fibre.inner (s : Fibre β) (f : β → β → ℤ) : ℤ :=
  path f s.head s.head s.tail - f s.last s.head

private lemma tail_cost (f : β → β → ℤ) (l r t : β) (xs : List β) :
    path f l r xs - f (xs.getLast?.getD l) r =
      path f l t xs - f (xs.getLast?.getD l) t := by
  induction xs generalizing l with
  | nil => simp [path]
  | cons x xs ih =>
    specialize ih x
    cases xs <;> simp [path, List.getLast?_cons] at *
    omega

lemma Fibre.path_tail (s : Fibre β) (f : β → β → ℤ) (r : β) (rest : List β) :
    path f s.head r (s.tail ++ rest) =
      s.inner f + path f s.last r rest := by
  cases rest with
  | nil =>
    simp only [List.append_nil, path, inner, last]
    have h := tail_cost f s.head r s.head s.tail
    omega
  | cons x xs =>
    rw [splice, path]
    unfold inner last
    have h := tail_cost f s.head x s.head s.tail
    omega

/-- Expand every old letter in place. The two external boundary letters
can be sentinels, with zero incident edge weight. -/
def inflate (F : α → Fibre β) (xs : List α) := xs.flatMap (fun x => (F x).word)
def bridge (F : α → Fibre β) (f : β → β → ℤ) (x y : α) :=
  f (F x).last (F y).head

theorem inflate_path (F : α → Fibre β) (f : β → β → ℤ)
    (l r : α) (xs : List α) :
    path f (F l).last (F r).head (inflate F xs) =
      path (bridge F f) l r xs + (xs.map (fun x => (F x).inner f)).sum := by
  induction xs generalizing l with
  | nil => simp [inflate, path, bridge]
  | cons x xs ih =>
    change path _ _ _ ((F x).word ++ inflate F xs) = _
    simp only [Fibre.word, List.cons_append, path, Fibre.path_tail, ih,
               List.map_cons, List.sum_cons]
    unfold bridge
    omega

/-- Simultaneous expansion of two orders cancels every inner edge. -/
theorem inflate_difference (F : α → Fibre β) (f : β → β → ℤ)
    (l r : α) {red blue : List α} (same : red.Perm blue) :
    path f (F l).last (F r).head (inflate F red) -
      path f (F l).last (F r).head (inflate F blue) =
      path (bridge F f) l r red - path (bridge F f) l r blue := by
  rw [inflate_path, inflate_path, (same.map (fun x => (F x).inner f)).sum_eq]
  omega

/-- The old red-minus-blue linear functional sees only edges whose two
ends lie in E. This formulation makes the induction independent of a
choice of minimal decomposition. -/
def Supported (l r : α) (red blue : List α) (E : Set α) : Prop :=
  ∀ f g : α → α → ℤ, (∀ x ∈ E, ∀ y ∈ E, f x y = g x y) →
    path f l r red - path f l r blue = path g l r red - path g l r blue

def Bounded (l r : α) (red blue : List α) (k : ℕ) : Prop :=
  ∀ b : α → Bool, b l = false → b r = false → path (edge b) l r red - path (edge b) l r blue ≤ k

theorem insertion_bound (F : α → Fibre β) (l r : α) {red blue : List α}
    (same : red.Perm blue) {E : Set α} (support : Supported l r red blue E)
    (avoid : ∀ i ∈ E, (F i).last = (F i).head)
    (left : (F l).last = (F l).head)
    {k : ℕ} (old : Bounded l r red blue k) {a c d u x v y z : β} {newRed : List β}
    (move : Relocation a c d u x v y z (inflate F red) newRed) :
    Bounded (F l).last (F r).head newRed (inflate F blue) (k+1) := by
  intro b bl br
  rw [left] at bl
  have hs := support (bridge F (edge b)) (edge (fun i => b (F i).head)) (by
    intro i hi j hj
    unfold bridge edge
    rw [avoid i hi])
  have h := inflate_difference F (edge b) l r same
  have h' := move.cost (edge b) (F l).last (F r).head
  have h'' := gain_le_one b a c d u x v y z
  have ho := old (fun i => b (F i).head) bl br
  omega

theorem insertion_support (F : α → Fibre β) (l r : α) {red blue : List α}
    (same : red.Perm blue) {E : Set α} (support : Supported l r red blue E)
    (avoid : ∀ i ∈ E, (F i).last = (F i).head)
    {a c d u x v y z : β} {newRed : List β}
    (move : Relocation a c d u x v y z (inflate F red) newRed) :
    Supported (F l).last (F r).head newRed (inflate F blue)
      ((fun i => (F i).head) '' E ∪ {a,c,d,u,x,v,y,z}) := by
  intro f g eq
  have hs := support (bridge F f) (bridge F g) (by
    intro i hi j hj
    unfold bridge
    rw [avoid i hi]
    exact eq _ (Or.inl ⟨i,hi,rfl⟩) _ (Or.inl ⟨j,hj,rfl⟩))
  have hf := inflate_difference F f l r same
  have hg := inflate_difference F g l r same
  have hf' := move.cost f (F l).last (F r).head
  have hg' := move.cost g (F l).last (F r).head
  have hfg : gain f a c d u x v y z = gain g a c d u x v y z := by
    unfold gain
    have e : ∀ i ∈ ({a,c,d,u,x,v,y,z} : Set β),
        ∀ j ∈ ({a,c,d,u,x,v,y,z} : Set β), f i j = g i j :=
      fun i hi j hj => eq _ (Or.inr hi) _ (Or.inr hj)
    rw [e a (by simp) u (by simp),
        e a (by simp) c (by simp),
        e c (by simp) d (by simp),
        e d (by simp) u (by simp),
        e x (by simp) c (by simp),
        e c (by simp) v (by simp),
        e x (by simp) v (by simp),
        e y (by simp) d (by simp),
        e d (by simp) z (by simp),
        e y (by simp) z (by simp)]
  omega



/-- Test all edge weights in the unit interval, with zero on boundary legs.
On two simple paths the optimal value counts the directed blue edges
missing from red. -/
def EdgeBound (l r : α) (red blue : List α) (B : ℕ) : Prop :=
  ∀ f : α → α → ℤ, (∀ x y, 0 ≤ f x y ∧ f x y ≤ 1) →
    (∀ x, f l x = 0) → (∀ x, f x r = 0) →
    path f l r blue - path f l r red ≤ B

lemma gain_ge_neg_five (f : α → α → ℤ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    (a c d u x v y z : α) : -5 ≤ gain f a c d u x v y z := by
  have := hf a u
  have := hf a c
  have := hf c d
  have := hf d u
  have := hf x c
  have := hf c v
  have := hf x v
  have := hf y d
  have := hf d z
  have := hf y z
  unfold gain
  omega

theorem insertion_edgeBound (F : α → Fibre β) (l r : α) {red blue : List α}
    (same : red.Perm blue) {B : ℕ} (old : EdgeBound l r red blue B)
    {a c d u x v y z : β} {newRed : List β}
    (move : Relocation a c d u x v y z (inflate F red) newRed) :
    EdgeBound (F l).last (F r).head newRed (inflate F blue) (B+5) := by
  intro f hf hl hr
  have ho := old (bridge F f) (fun i j => hf _ _) (fun i => hl _) (fun i => hr _)
  have h := inflate_difference F f l r same
  have h' := move.cost f (F l).last (F r).head
  have h'' := gain_ge_neg_five f hf a c d u x v y z
  omega

end Helfgott.Insert

namespace Helfgott.Insert
variable {α β : Type*} [DecidableEq α]

def copies (H C D E : α → β) (A B : List α) (x : α) : Fibre β :=
  ⟨H x, if x ∈ A then [C x,D x] else if x ∈ B then [E x] else []⟩

def expanded (H C D E : α → β) (A B T : List α) : List β :=
  A.map H ++ A.map C ++ B.map H ++ A.map D ++ B.map E ++ T.map H

def adjusted (H C D E : α → β) (A B : List α) (a v z i : α) : List β :=
  if i = a then [H a]
  else if i = v then C a :: (copies H C D E A B i).word
  else if i = z then D a :: (copies H C D E A B i).word
  else (copies H C D E A B i).word

/-- Transport the last successor of a word to a new boundary letter. -/
private lemma map_last {X Y : List α} {p : α → α} {q : β → β} {f : α → β}
    {z x : α} {b : β} (hp : X.map p = Y ++ [z])
    (hq : (X.map f).map q = Y.map f ++ [b]) (hz : z ∉ Y) (hx : x ∈ X) :
    q (f x) = if p x = z then b else f (p x) := by
  let g (i : α) := if i = z then b else f i
  have h : Y.map g = Y.map f := List.map_inj_left.mpr (by
    intro i hi
    have hne : i ≠ z := fun he => hz (he ▸ hi)
    simp [g,hne])
  have e : (X.map f).map q = (X.map p).map g := by
    rw [hq,hp,List.map_append,h]
    simp [g]
  rw [List.map_map,List.map_map] at e
  exact List.map_inj_left.mp e x hx

omit [DecidableEq α] in
private lemma image_mem {X Y : List α} {p : α → α} {z x : α}
    (hp : X.map p = Y ++ [z]) (hx : x ∈ X) : p x ∈ Y ∨ p x = z := by
  have h := List.mem_map_of_mem (f := p) hx
  rw [hp] at h
  simpa using h

/-- Reading the enlarged cycle transports each fibre to the adjusted word
of its successor. Only the three block boundaries change the rule. -/
theorem local_map {H C D E : α → β} {A B T As Bs Ts : List α} {a v z x : α}
    {p : α → α} {q : β → β}
    (ha : A=a::As) (hv : B=v::Bs) (hz : T=z::Ts)
    (hn : (A++B++T).Nodup)
    (hp : (A++B++T).map p = (A++B++T).rotate 1)
    (hq : (expanded H C D E A B T).map q = (expanded H C D E A B T).rotate 1)
    (hx : x ∈ A++B++T) :
    (copies H C D E A B x).word.map q = adjusted H C D E A B a v z (p x) := by
  have hp' : A.map p ++ (B.map p ++ T.map p) =
      (As++[v]) ++ ((Bs++[z]) ++ (Ts++[a])) := by
    simpa [ha,hv,hz,List.rotate_cons_succ] using hp
  obtain ⟨hpA,rest⟩ := List.append_inj hp' (by simp [ha])
  obtain ⟨hpB,hpT⟩ := List.append_inj rest (by simp [hv])
  have hq' : (A.map H).map q ++ ((A.map C).map q ++ ((B.map H).map q ++
      ((A.map D).map q ++ ((B.map E).map q ++ (T.map H).map q)))) =
      (As.map H ++ [C a]) ++ ((As.map C ++ [H v]) ++ ((Bs.map H ++ [D a]) ++
      ((As.map D ++ [E v]) ++ ((Bs.map E ++ [H z]) ++ (Ts.map H ++ [H a]))))) := by
    simpa [expanded,ha,hv,hz,List.rotate_cons_succ] using hq
  obtain ⟨hAH,r₁⟩ := List.append_inj hq' (by simp [ha])
  obtain ⟨hAC,r₂⟩ := List.append_inj r₁ (by simp [ha])
  obtain ⟨hBH,r₃⟩ := List.append_inj r₂ (by simp [hv])
  obtain ⟨hAD,r₄⟩ := List.append_inj r₃ (by simp [ha])
  obtain ⟨hBE,hTH⟩ := List.append_inj r₄ (by simp [hv])
  obtain ⟨hAB,hT,hABT⟩ := List.nodup_append.mp hn
  obtain ⟨hA,hB,hab⟩ := List.nodup_append.mp hAB
  have aA : a ∈ A := by simp [ha]
  have vB : v ∈ B := by simp [hv]
  have zT : z ∈ T := by simp [hz]
  have hat : ∀ i ∈ A, ∀ j ∈ T, i ≠ j := fun i hi =>
    hABT i (List.mem_append_left _ hi)
  have hbt : ∀ i ∈ B, ∀ j ∈ T, i ≠ j := fun i hi =>
    hABT i (List.mem_append_right _ hi)
  have ba : ∀ i ∈ B, i ∉ A := fun i hi hj => hab i hj i hi rfl
  have ta : ∀ i ∈ T, i ∉ A := fun i hi hj => hat i hj i hi rfl
  have tb : ∀ i ∈ T, i ∉ B := fun i hi hj => hbt i hj i hi rfl
  have av := hab a aA v vB
  have az := hat a aA z zT
  have vz := hbt v vB z zT
  have svA : v ∉ As := fun h => ba v vB (by simp [ha,h])
  have szB : z ∉ Bs := fun h => tb z zT (by simp [hv,h])
  have saT : a ∉ Ts := fun h => ta a (by simp [hz,h]) aA
  rcases List.mem_append.mp hx with hx|hx
  · rcases List.mem_append.mp hx with hx|hx
    · have u := map_last hpA hAH svA hx
      have c := map_last hpA hAC svA hx
      have d := map_last hpA hAD svA hx
      rcases image_mem hpA hx with h|h
      · have hy : p x ∈ A := by simp [ha,h]
        have ne : p x ≠ a := fun e => (List.nodup_cons.mp (ha ▸ hA)).1 (e ▸ h)
        simp [copies,adjusted,Fibre.word,hx,hy,ne,hab _ hy v vB,hat _ hy z zT,u,c,d]
      · simp [copies,adjusted,Fibre.word,hx,h,u,c,d,av.symm,ba v vB,vB]
    · have u := map_last hpB hBH szB hx
      have e := map_last hpB hBE szB hx
      rcases image_mem hpB hx with h|h
      · have hy : p x ∈ B := by simp [hv,h]
        have ne : p x ≠ v := fun eq => (List.nodup_cons.mp (hv ▸ hB)).1 (eq ▸ h)
        simp [copies,adjusted,Fibre.word,hx,ba x hx,hy,ba _ hy,ne,(hab a aA _ hy).symm,
          hbt _ hy z zT,u,e]
      · simp [copies,adjusted,Fibre.word,hx,ba x hx,h,u,e,az.symm,vz.symm,ta z zT,tb z zT]
  · have u := map_last hpT hTH saT hx
    rcases image_mem hpT hx with h|h
    · have hy : p x ∈ T := by simp [hz,h]
      have ne : p x ≠ z := fun eq => (List.nodup_cons.mp (hz ▸ hT)).1 (eq ▸ h)
      simp [copies,adjusted,Fibre.word,ta x hx,tb x hx,ta _ hy,tb _ hy,ne,
        (hat a aA _ hy).symm,(hbt v vB _ hy).symm,u]
    · simp [copies,adjusted,Fibre.word,ta x hx,tb x hx,h,u]

end Helfgott.Insert

namespace Helfgott.Insert
variable {α : Type*} [DecidableEq α]

/-- Decode the sizes of the two old orbit segments and delete all three
sets of added vertices. Input orbit starts at the predecessor in value
order of the marked break. Its red successor is v. -/
def recover (orbit : List α) (c d v : α) : ℕ × ℕ × List α :=
  let a := orbit.idxOf c
  let b := orbit.idxOf d - orbit.idxOf v
  let tail := ((orbit.drop a).drop a)
  (a, b, orbit.take a ++ tail.take b ++ (((tail.drop b).drop a).drop b))

private lemma idx_mark {pre post : List α} {x : α} (h : (pre ++ x :: post).Nodup) :
    (pre ++ x :: post).idxOf x = pre.length := by
  have hn : x ∉ pre := by
    intro hx
    exact (List.nodup_append.mp h).2.2 x hx x (by simp) rfl
  rw [List.idxOf_append_of_notMem hn, List.idxOf_cons_self, Nat.add_zero]

/-- The marked break, its red successor and its blue successor recover
both segment lengths and the full retained orbit as an ordered list. -/
theorem recover_inflated (A C B D E rest : List α) (c d v : α)
    (hC : (c :: C).length = A.length)
    (hD : (d :: D).length = A.length)
    (hE : E.length = (v :: B).length)
    (hn : (A ++ ((c :: C) ++ ((v :: B) ++ ((d :: D) ++ (E ++ rest))))).Nodup) :
    recover (A ++ ((c :: C) ++ ((v :: B) ++ ((d :: D) ++ (E ++ rest))))) c d v =
      (A.length, (v :: B).length, A ++ (v :: B) ++ rest) := by
  let O := A ++ ((c :: C) ++ ((v :: B) ++ ((d :: D) ++ (E ++ rest))))
  have hc : O.idxOf c = A.length := idx_mark hn
  have hv : O.idxOf v = (A ++ (c :: C)).length := by
    have eq : O = (A ++ (c :: C)) ++ (v :: B) ++ ((d :: D) ++ (E ++ rest)) := by
      simp [O]
    rw [eq, List.append_assoc]
    apply idx_mark
    simpa [O] using hn
  have hd : O.idxOf d = ((A ++ (c :: C)) ++ (v :: B)).length := by
    have eq : O = ((A ++ (c :: C)) ++ (v :: B)) ++ ((d :: D) ++ (E ++ rest)) := by
      simp [O]
    rw [eq]
    apply idx_mark
    simpa [O] using hn
  have hb : O.idxOf d - O.idxOf v = (v :: B).length := by
    rw [hd,hv,List.length_append]
    omega
  have dropC : List.drop A.length ((c :: C) ++ ((v :: B) ++ ((d :: D) ++ (E ++ rest)))) =
      (v :: B) ++ ((d :: D) ++ (E ++ rest)) := by
    rw [← hC, List.drop_left]
  have dropD : List.drop A.length ((d :: D) ++ (E ++ rest)) = E ++ rest := by
    rw [← hD, List.drop_left]
  have dropE : List.drop (v :: B).length (E ++ rest) = rest := by
    rw [← hE, List.drop_left]
  change recover O c d v = _
  simp only [recover, hb, hc]
  unfold O
  rw [List.take_left, List.drop_left, dropC, List.take_left, List.drop_left, dropD, dropE]

def follows (x y : α) (xs : List α) : Prop :=
  ∃ p q, xs = p ++ x :: y :: q

lemma follows_idx {x y : α} {xs : List α} (hx : follows x y xs) (hn : xs.Nodup) :
    xs[xs.idxOf x + 1]? = some y := by
  obtain ⟨p,q,rfl⟩ := hx
  rw [idx_mark hn, List.getElem?_append_right (by omega)]
  simp

lemma follows_unique {x y z : α} {xs : List α} (xy : follows x y xs)
    (xz : follows x z xs) (hn : xs.Nodup) : y = z := by
  have h := follows_idx xy hn
  rw [follows_idx xz hn] at h
  exact Option.some.inj h.symm

omit [DecidableEq α] in
private lemma follows_insert {c v d z : α} (hv : v ≠ z) (pre post : List α)
    (h : follows c v (pre ++ z :: post)) :
    follows c v (pre ++ d :: z :: post) := by
  obtain ⟨p,q,eq⟩ := h
  rcases List.append_eq_append_iff.mp eq with ⟨t,hp,ht⟩|⟨t,hp,ht⟩
  · subst p
    cases t with
    | nil =>
      simp at ht
      obtain ⟨rfl,rfl⟩ := ht
      exact ⟨pre ++ [d],q,by simp⟩
    | cons j t =>
      simp at ht
      obtain ⟨rfl,rfl⟩ := ht
      exact ⟨pre ++ d :: (z :: t),q,by simp⟩
  · subst pre
    cases t with
    | nil =>
      simp at ht
      obtain ⟨rfl,rfl⟩ := ht
      exact ⟨p ++ [d],q,by simp⟩
    | cons j t =>
      cases t with
      | nil =>
        simp at ht
        exact (hv ht.2.1).elim
      | cons k t =>
        simp at ht
        obtain ⟨rfl,rfl,rfl⟩ := ht
        exact ⟨p,t ++ d :: z :: post,by simp⟩

omit [DecidableEq α] in
theorem Relocation.red_successor {a c d u x v y z : α} {before after : List α}
    (h : Relocation a c d u x v y z before after) (hv : v ≠ z) :
    follows c v after := by
  have h₁ : follows c v h.first := by
    obtain ⟨p,q,_,eq⟩ := h.putC
    exact ⟨p ++ [x],q,by simp [eq]⟩
  obtain ⟨p,q,hp,eq⟩ := h.putD
  have t := follows_insert (d:=d) (c:=c) hv (p ++ [y]) q (by simpa [hp] using h₁)
  simpa [eq] using t

theorem Relocation.broken {a c d u x v y z : α} {before after : List α}
    (h : Relocation a c d u x v y z before after) (hv : v ≠ z)
    (hd : v ≠ d) (hn : after.Nodup) :
    ¬ follows c d after :=
  fun eq => hd (follows_unique (h.red_successor hv) eq hn)

end Helfgott.Insert

namespace Helfgott.Insert
variable {α β γ : Type*}

private lemma flat_nonempty {xs : List α} {f : α → List β}
    (hf : ∀ i, f i ≠ []) (h : xs ≠ []) : xs.flatMap f ≠ [] := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons i xs => exact fun e => hf i (List.flatMap_eq_nil_iff.mp e i (by simp))

private lemma single_edit {f g : α → List β} {i : α} {R : List α}
    (hR : R.Nodup) (hi : ∃ pre post, R = pre ++ i :: post ∧ pre ≠ [] ∧ post ≠ [])
    (hf : ∀ j, f j ≠ []) (same : ∀ j, j ≠ i → f j = g j) :
    ∃ x y, Change x y (f i) (g i) (R.flatMap f) (R.flatMap g) := by
  obtain ⟨pre, post, rfl, hp, ht⟩ := hi
  have nd := List.nodup_append.mp hR
  have ep : pre.flatMap f = pre.flatMap g := List.flatMap_congr fun j hj =>
    same j (fun eq => nd.2.2 j hj i (by simp) eq)
  have et : post.flatMap f = post.flatMap g := List.flatMap_congr fun j hj =>
    same j (fun eq => (List.nodup_cons.mp nd.2.1).1 (eq ▸ hj))
  have p := flat_nonempty hf hp
  have t := flat_nonempty hf ht
  obtain ⟨y,ts,he⟩ : ∃ y ts, post.flatMap f = y :: ts := by
    cases h : post.flatMap f with
    | nil => exact (t h).elim
    | cons y ts => exact ⟨y,ts,rfl⟩
  refine ⟨(pre.flatMap f).getLast p, y, (pre.flatMap f).dropLast, ts, ?_, ?_⟩
  · exact (show (pre ++ i :: post).flatMap f =
        (pre.flatMap f).dropLast ++ (pre.flatMap f).getLast p :: (f i ++ y :: ts) by
      rw [List.flatMap_append,List.flatMap_cons,he]
      conv_lhs => arg 1; rw [← List.dropLast_append_getLast p]
      simp)
  · rw [List.flatMap_append,List.flatMap_cons,← ep,← et,he]
    conv_lhs => arg 1; rw [← List.dropLast_append_getLast p]
    simp

variable [DecidableEq α]

/-- The three exceptional source fibres produce exactly two relocations
in red order. Their positions in that order can be arbitrary. -/
theorem adjusted_relocation (H C D E : α → β) (A B R : List α) (a v z : α)
    (hR : R.Nodup) (ha : a ∈ A) (hv : v ≠ a) (hz : z ≠ a) (hzv : z ≠ v)
    (ia : ∃ pre post, R = pre ++ a :: post ∧ pre ≠ [] ∧ post ≠ [])
    (iv : ∃ pre post, R = pre ++ v :: post ∧ pre ≠ [] ∧ post ≠ [])
    (iz : ∃ pre post, R = pre ++ z :: post ∧ pre ≠ [] ∧ post ≠ []) :
    ∃ u x y, Nonempty (Relocation (H a) (C a) (D a) u x (H v) y (H z)
      (inflate (copies H C D E A B) R) (R.flatMap (adjusted H C D E A B a v z))) := by
  let F := copies H C D E A B
  let f := fun i => (F i).word
  let g := fun i => if i = a then [H a] else f i
  let j := fun i => if i = v then C a :: g i else g i
  have nf (i) : f i ≠ [] := List.cons_ne_nil _ _
  have ng (i) : g i ≠ [] := by unfold g; split; simp; exact nf i
  have nj (i) : j i ≠ [] := by unfold j; split; simp; exact ng i
  obtain ⟨t,u,l,r,er,er'⟩ := single_edit (g:=g) hR ia nf (fun i hi => by simp [g,hi])
  obtain ⟨x,o,l',r',ec,ec'⟩ := single_edit (g:=j) hR iv ng (fun i hi => by simp [j,hi])
  obtain ⟨y,o',l'',r'',ed,ed'⟩ :=
    single_edit (g:=adjusted H C D E A B a v z) hR iz nj (by
      intro i hi
      by_cases h : i = v
      · subst i; simp [adjusted,j,g,f,F,hv]
      · simp [adjusted,j,g,f,F,hi,h])
  refine ⟨u,x,y,⟨⟨R.flatMap g, R.flatMap j, ?_, ?_, ?_⟩⟩⟩
  · refine ⟨l ++ [t],r,?_,?_⟩
    · change R.flatMap f = _
      rw [er]
      simp [f,F,Fibre.word,copies,ha]
    · rw [er']
      simp [g]
  · refine ⟨l',(F v).tail ++ o :: r',?_,?_⟩
    · rw [ec]
      simp [g,hv,f,Fibre.word,F,copies]
    · rw [ec']
      simp [j,g,hv,f,Fibre.word,F,copies]
  · refine ⟨l'',(F z).tail ++ o' :: r'',?_,?_⟩
    · rw [ed]
      simp [j,g,hz,hzv,f,Fibre.word,F,copies]
    · rw [ed']
      simp [adjusted,hz,hzv,Fibre.word,F,copies]

theorem copy_follows (H C D E : α → β) (A B R : List α) (a : α)
    (ha : a ∈ A) (hr : a ∈ R) :
    follows (H a) (C a) (inflate (copies H C D E A B) R) ∧
    follows (C a) (D a) (inflate (copies H C D E A B) R) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hr
  let F := copies H C D E A B
  have eq : inflate F (l ++ a :: r) = inflate F l ++ H a :: C a :: D a :: inflate F r := by
    simp [inflate,F,Fibre.word,copies,ha]
  exact ⟨⟨inflate F l,D a :: inflate F r,eq⟩,⟨inflate F l ++ [H a], inflate F r, by
    simpa using eq⟩⟩

omit [DecidableEq α] in
lemma Change.map {x y : α} {o e w w' : List α} (h : Change x y o e w w') (f : α → β) :
    Change (f x) (f y) (o.map f) (e.map f) (w.map f) (w'.map f) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  exact ⟨p.map f,q.map f,by simp,by simp⟩

def Relocation.map {a c d u x v y z : α} {w w' : List α}
    (h : Relocation a c d u x v y z w w') (f : α → β) :
    Relocation (f a) (f c) (f d) (f u) (f x) (f v) (f y) (f z) (w.map f) (w'.map f) :=
  ⟨h.bare.map f,h.first.map f,h.erase.map f,h.putC.map f,h.putD.map f⟩

def liftFibre (F : α → Fibre β) : Option α → Fibre (Option β)
  | none => ⟨none,[]⟩
  | some x => ⟨some (F x).head,(F x).tail.map some⟩

omit [DecidableEq α] in
lemma inflate_lift (F : α → Fibre β) (xs : List α) :
    inflate (liftFibre F) (xs.map some) = (inflate F xs).map some := by
  simp only [inflate,List.flatMap_map,List.map_flatMap]
  rfl

end Helfgott.Insert

namespace Helfgott.Insert
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
lemma three_distinct {As Bs Ts : List α} {a v z : α}
    (h : ((a::As) ++ (v::Bs) ++ (z::Ts)).Nodup) :
    v ≠ a ∧ z ≠ a ∧ z ≠ v := by
  obtain ⟨ab,_,abt⟩ := List.nodup_append.mp h
  exact ⟨(List.nodup_append.mp ab).2.2 a (by simp) v (by simp) |>.symm,
    (abt a (by simp) z (by simp)).symm,(abt v (by simp) z (by simp)).symm⟩

omit [DecidableEq α] [DecidableEq β] in
lemma distinct_copy {H C D E : α → β} {As Bs T : List α} {a v : α}
    (h : (expanded H C D E (a::As) (v::Bs) T).Nodup) : H v ≠ D a := by
  have h₁ := (List.nodup_append.mp (List.nodup_append.mp h).1).1
  exact (List.nodup_append.mp h₁).2.2 _ (by simp) _ (by simp)

omit [DecidableEq α] in
lemma expanded_recovers {H C D E : α → β} {As Bs T : List α} {a v : α}
    (h : (expanded H C D E (a::As) (v::Bs) T).Nodup) :
    recover (expanded H C D E (a::As) (v::Bs) T) (C a) (D a) (H v) =
      ((a::As).length,(v::Bs).length,((a::As) ++ (v::Bs) ++ T).map H) := by
  have hr := recover_inflated ((a::As).map H) (As.map C) (Bs.map H) (As.map D)
    ((v::Bs).map E) (T.map H) (C a) (D a) (H v) (by simp) (by simp) (by simp)
    (by simpa [expanded] using h)
  simpa [expanded] using hr

omit [DecidableEq β] in
lemma image_inflated {H C D E : α → β} {A B T As Bs Ts : List α} {a v z : α}
    {p : α → α} {q : β → β} {W : List α}
    (ha : A=a::As) (hv : B=v::Bs) (hz : T=z::Ts)
    (hn : (A++B++T).Nodup)
    (hp : (A++B++T).map p = (A++B++T).rotate 1)
    (hq : (expanded H C D E A B T).map q = (expanded H C D E A B T).rotate 1)
    (hw : (A++B++T).Perm W) :
    (inflate (copies H C D E A B) W).map q =
      (W.map p).flatMap (adjusted H C D E A B a v z) := by
  rw [inflate,List.map_flatMap,List.flatMap_map]
  exact List.flatMap_congr fun _ hx => local_map ha hv hz hn hp hq (hw.mem_iff.mpr hx)

omit [DecidableEq β] in
lemma copy_support (H C D E : α → β) (A B : List α) (bad : Set α)
    (avoid : ∀ i ∈ A ++ B, i ∉ bad) :
    ∀ i ∈ insert none (some '' bad),
      (liftFibre (copies H C D E A B) i).last = (liftFibre (copies H C D E A B) i).head := by
  intro i hi
  rcases hi with rfl|⟨j,hj,rfl⟩
  · rfl
  · have hA : j ∉ A := fun h => avoid j (by simp [h]) hj
    have hB : j ∉ B := fun h => avoid j (by simp [h]) hj
    simp [liftFibre,Fibre.last,copies,hA,hB]

omit [DecidableEq α] [DecidableEq β] in
lemma transfer_paths {F : α → Fibre β} {oldR oldB : List α} {newR newB : List β}
    (same : oldR.Perm oldB) (hb : inflate F oldB = newB)
    {E : Set (Option α)} (support : Supported none none (oldR.map some) (oldB.map some) E)
    (avoid : ∀ i ∈ E, (liftFibre F i).last = (liftFibre F i).head)
    {k B : ℕ} (old : Bounded none none (oldR.map some) (oldB.map some) k)
    (bound : EdgeBound none none (oldR.map some) (oldB.map some) B)
    {a c d u x v y z : β} (move : Relocation a c d u x v y z (inflate F oldR) newR) :
    Bounded none none (newR.map some) (newB.map some) (k+1) ∧
      EdgeBound none none (newR.map some) (newB.map some) (B+5) := by
  subst newB
  rw [← inflate_lift]
  have hm : Relocation (some a) (some c) (some d) (some u) (some x) (some v) (some y)
      (some z) (inflate (liftFibre F) (oldR.map some)) (newR.map some) := by
    rw [inflate_lift]
    exact move.map some
  exact ⟨insertion_bound (liftFibre F) none none (same.map some) support avoid rfl old hm,
    insertion_edgeBound (liftFibre F) none none (same.map some) bound hm⟩

end Helfgott.Insert

namespace Helfgott.Insert
variable {α : Type*} [DecidableEq α] {n m : ℕ}

/-- Position in the full word. The default outside the word is never used. -/
def rank (hn : 0 < n) (w : List α) (x : α) : Fin n :=
  ⟨w.idxOf x % n, Nat.mod_lt _ hn⟩

theorem rank_word (hn : 0<n) (w : List α) (hw:w.Nodup) (len:w.length=n) :
    w.map (rank hn w) = List.finRange n := by
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  have h : i < w.length := by simpa using hi
  apply Fin.ext
  simp only [List.getElem_map, rank, hw.idxOf_getElem i h, Nat.mod_eq_of_lt (len ▸ h : i < n),
    List.getElem_finRange, Fin.val_cast]

omit [DecidableEq α] in
private lemma headsSub (F : Fin m → Fibre α) (l : List (Fin m)) :
    (l.map fun i => (F i).head).Sublist (inflate F l) := by
  induction l with
  | nil => exact .slnil
  | cons i l ih =>
    apply List.Sublist.cons_cons
    apply ih.trans
    apply List.sublist_append_right

theorem strictMono_head (hn : 0<n) (F : Fin m → Fibre α)
    (hw:(inflate F (List.finRange m)).Nodup) (len:(inflate F (List.finRange m)).length=n) :
    StrictMono (fun i => rank hn (inflate F (List.finRange m)) (F i).head) := by
  have s := (headsSub F (List.finRange m)).map (rank hn (inflate F (List.finRange m)))
  rw [rank_word hn _ hw len, List.map_map] at s
  have h := List.pairwise_iff_getElem.mp (List.pairwise_map.mp
    ((List.pairwise_lt_finRange n).sublist s))
  intro i j hij
  simpa using h i.val j.val (by simp) (by simp) hij

theorem recover_ranks {m' : ℕ} {e : Fin m → Fin n} {e' : Fin m' → Fin n}
    {w : List (Fin m)} {w' : List (Fin m')}
    (he : StrictMono e) (he' : StrictMono e') (hw : w.Perm (List.finRange m))
    (hw' : w'.Perm (List.finRange m')) (eq : w.map e = w'.map e') :
    m=m' ∧ HEq w w' := by
  have l := congrArg List.length eq
  simp only [List.length_map, hw.length_eq, hw'.length_eq, List.length_finRange] at l
  subst m'
  have same := (hw.map e).symm
  rw [eq] at same
  have p := same.trans (hw'.map e')
  have h : (List.finRange m).map e = (List.finRange m).map e' :=
    List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h g => (lt_asymm h g).elim)
      (List.pairwise_map.mpr ((List.pairwise_lt_finRange m).imp (fun h => he h)))
      (List.pairwise_map.mpr ((List.pairwise_lt_finRange m).imp (fun h => he' h))) p
  have a : e = e' := funext fun i => List.map_inj_left.mp h i (by simp)
  subst e'
  refine ⟨rfl, heq_of_eq ?_⟩
  apply List.ext_getElem (by simpa using congrArg List.length eq)
  intro i hi hj
  apply he.injective
  have t := congrArg (fun xs => xs[i]?) eq
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using t

end Helfgott.Insert

namespace Helfgott.Insert

def tag {m : ℕ} (j : Fin 4) (i : Fin m) := (i,j)

/-- Move the first letter of each word into a common initial block. -/
private lemma peel {α β : Type*} (L : List α) (f : α → β) (g : α → List β) :
    (L.flatMap (fun i => f i :: g i)).Perm (L.map f ++ L.flatMap g) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append]
    exact ((ih.append_left (g i)).trans
      (List.perm_append_comm_assoc (g i) (L.map f) (L.flatMap g))).cons (f i)

private lemma singles {α β : Type*} (L : List α) (f : α → β) :
    L.flatMap (fun i => [f i]) = L.map f := by
  induction L <;> simp_all

/-- The same letters occur exactly once in the enlarged cycle and in
the inflated path. The four tags keep the separate copies distinct. -/
theorem tagged {m : ℕ} {A B T : List (Fin m)} (hw : (A++B++T).Perm (List.finRange m)) :
    let w := expanded (tag 0) (tag 1) (tag 2) (tag 3) A B T
    let u := inflate (copies (tag 0) (tag 1) (tag 2) (tag 3) A B) (List.finRange m)
    w.Perm u ∧ w.Nodup ∧ w.length = m + 2*A.length + B.length := by
  let F (i : Fin m) := (copies (tag 0) (tag 1) (tag 2) (tag 3) A B i).word
  have hn := hw.nodup_iff.mpr (List.nodup_finRange m)
  have hAB := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2
  have hT := (List.nodup_append.mp hn).2.2
  have pa : (A.flatMap F).Perm (A.map (tag 0) ++ (A.map (tag 1) ++ A.map (tag 2))) := by
    have e : A.flatMap F = A.flatMap (fun i => [tag 0 i,tag 1 i,tag 2 i]) :=
      List.flatMap_congr (by intro i hi; simp [F,copies,Fibre.word,hi])
    rw [e]
    refine (peel A (tag 0) (fun i => [tag 1 i,tag 2 i])).trans (List.Perm.append_left _ ?_)
    simpa only [singles] using peel A (tag 1) (fun i => [tag 2 i])
  have pb : (B.flatMap F).Perm (B.map (tag 0) ++ B.map (tag 3)) := by
    have e : B.flatMap F = B.flatMap (fun i => [tag 0 i,tag 3 i]) :=
      List.flatMap_congr (by
        intro i hi
        have h : i ∉ A := fun hj => hAB i hj i hi rfl
        simp [F,copies,Fibre.word,hi,h])
    rw [e]
    simpa only [singles] using peel B (tag 0) (fun i => [tag 3 i])
  have pt : T.flatMap F = T.map (tag 0) := by
    rw [← singles]
    apply List.flatMap_congr
    intro i hi
    have ha : i ∉ A := fun hj => hT i (List.mem_append_left _ hj) i hi rfl
    have hb : i ∉ B := fun hj => hT i (List.mem_append_right _ hj) i hi rfl
    simp [F,copies,Fibre.word,ha,hb]
  have perm : ((List.finRange m).flatMap F).Perm
      (expanded (tag 0) (tag 1) (tag 2) (tag 3) A B T) := by
    have h : ((List.finRange m).flatMap F).Perm ((A++B++T).flatMap F) :=
      hw.symm.flatMap (fun _ _ => List.Perm.refl _)
    rw [List.flatMap_append,List.flatMap_append,pt] at h
    refine (h.trans ((pa.append pb).append_right _)).trans ?_
    simpa only [expanded,List.append_assoc] using
      (((List.perm_append_comm_assoc (A.map (tag 2)) (B.map (tag 0)) (B.map (tag 3))).append_left
        (A.map (tag 1))).append_left (A.map (tag 0))).append_right (T.map (tag 0))
  refine ⟨perm.symm,perm.nodup_iff.mp ?_,?_⟩
  · have fst : ∀ i, ∀ t ∈ F i, t.1 = i := by
      intro i t
      unfold F copies Fibre.word
      split_ifs <;> simp [tag] <;> rintro (rfl|rfl|rfl) <;> rfl
    refine List.nodup_flatMap.mpr ⟨?_,?_⟩
    · intro i _
      unfold F copies Fibre.word
      split_ifs <;> simp [tag]
    · apply List.Pairwise.imp _ (List.nodup_finRange m)
      intro i j ne t hi hj
      exact ne ((fst i t hi).symm.trans (fst j t hj))
  · have len := hw.length_eq
    simp only [expanded,List.length_append,List.length_map,List.length_finRange] at len ⊢
    omega

end Helfgott.Insert

/-! Relabel the tagged letters by their order in the expanded natural order. -/
namespace Helfgott.Insert

private theorem map_copies {α β γ : Type*} [DecidableEq α]
    (r : β → γ) (h c d e : α → β) (A B l : List α) :
    (inflate (copies h c d e A B) l).map r =
      inflate (copies (r ∘ h) (r ∘ c) (r ∘ d) (r ∘ e) A B) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [inflate, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;>
      simp [copies, Fibre.word, hA, hB]

private theorem rank_copies {m n : ℕ} {A B T : List (Fin m)}
    {β : Type*} [DecidableEq β] (h c d e : Fin m → β)
    (hn : 0 < n) (len : n = m + 2 * A.length + B.length)
    (ht : let w := expanded h c d e A B T
          let u := inflate (copies h c d e A B) (List.finRange m)
          w.Perm u ∧ w.Nodup ∧ w.length = m + 2 * A.length + B.length) :
    ∃ H C D E : Fin m → Fin n, StrictMono H ∧
      inflate (copies H C D E A B) (List.finRange m) = List.finRange n ∧
      (expanded H C D E A B T).Perm (List.finRange n) := by
  let u := inflate (copies h c d e A B) (List.finRange m)
  let r := rank hn u
  obtain ⟨hp, hd, hl⟩ := ht
  have hu : u.Nodup := hp.nodup hd
  have lu : u.length = n := hp.length_eq.symm.trans (hl.trans len.symm)
  have hr : u.map r = List.finRange n := rank_word hn u hu lu
  refine ⟨r ∘ h, r ∘ c, r ∘ d, r ∘ e, strictMono_head hn _ hu lu, ?_, ?_⟩
  · rw [← map_copies]
    exact hr
  · rw [← hr]
    simpa only [expanded, List.map_append, List.map_map] using hp.map r

theorem ranked {m n : ℕ} {A B T : List (Fin m)}
    (hn : 0 < n) (len : n = m + 2 * A.length + B.length)
    (hw : (A ++ B ++ T).Perm (List.finRange m)) :
    ∃ H C D E : Fin m → Fin n, StrictMono H ∧
      inflate (copies H C D E A B) (List.finRange m) = List.finRange n ∧
      (expanded H C D E A B T).Perm (List.finRange n) :=
  rank_copies (tag 0) (tag 1) (tag 2) (tag 3) hn len (tagged hw)

end Helfgott.Insert

/-! Reading and reconstructing an oriented cycle with a distinguished first vertex. -/
namespace Helfgott.Insert

variable {n : ℕ}

def orbit (p : Equiv.Perm (Fin n)) (x : Fin n) : List (Fin n) :=
  (List.range n).map fun i => (p ^ i) x

private lemma on_univ {p : Equiv.Perm (Fin n)} (hp : SingleCycle p) :
    p.IsCycleOn (Finset.univ : Finset (Fin n)) := by
  rw [Finset.coe_univ]
  refine ⟨Set.bijOn_univ.mpr p.bijective, ?_⟩
  intro a _ b _
  obtain ⟨m, hm⟩ := hp a b
  exact ⟨(m : ℤ), by simpa using hm⟩

theorem orbit_perm (p : Equiv.Perm (Fin n)) (hp : SingleCycle p) (x : Fin n) :
    (orbit p x).Perm (List.finRange n) := by
  let f : Fin n → Fin n := fun i => (p ^ i.val) x
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨i, hi, he⟩ := (on_univ hp).exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
    exact ⟨⟨i, by simpa using hi⟩, he⟩
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f hs.bijective_of_finite
  have h : orbit p x = (List.finRange n).map e := by
    apply List.ext_getElem
    · simp [orbit]
    · intro i hi hj
      simp [orbit, e, f]
  rw [h]
  exact e.map_finRange_perm

theorem orbit_rotate (p : Equiv.Perm (Fin n)) (hp : SingleCycle p) (x : Fin n) :
    (orbit p x).map p = (orbit p x).rotate 1 := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_rotate]
    simp only [orbit, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    apply ((on_univ hp).pow_apply_eq_pow_apply (Finset.mem_univ x)).mpr
    simp [Nat.ModEq]

theorem orbit_head (p : Equiv.Perm (Fin n)) (x : Fin n) :
    (orbit p x).head? = some x := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n => simp [orbit, List.range_succ_eq_map]

theorem cycle_of_word {w : List (Fin n)} (hw : w.Perm (List.finRange n))
    (x : Fin n) (hx : w.head? = some x) :
    ∃ p : Equiv.Perm (Fin n), SingleCycle p ∧ orbit p x = w := by
  have hd := hw.symm.nodup (List.nodup_finRange n)
  have hl : w.length = n := by simpa using hw.length_eq
  have hm (y : Fin n) : y ∈ w := hw.mem_iff.mpr (List.mem_finRange y)
  refine ⟨w.formPerm, ?_, ?_⟩
  · intro a b
    exact hd.isCycleOn_formPerm.exists_pow_eq' (Set.toFinite _) (hm a) (hm b)
  · obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hx
    apply List.ext_getElem
    · simp [orbit, ← hl]
    · intro i hi hj
      simp only [orbit, List.getElem_map, List.getElem_range, List.formPerm_pow_apply_head x ys hd]
      simp only [Nat.mod_eq_of_lt hj]

theorem orbit_injective {p q : Equiv.Perm (Fin n)} {x : Fin n} (hp : SingleCycle p)
    (hq : SingleCycle q) (h : orbit p x = orbit q x) : p = q := by
  have e : (orbit p x).map p = (orbit p x).map q := by
    rw [orbit_rotate p hp x, h, orbit_rotate q hq x]
  apply Equiv.ext
  intro y
  exact List.map_inj_left.mp e y ((orbit_perm p hp x).mem_iff.mpr (List.mem_finRange y))

end Helfgott.Insert

/-! Cut the orbit at two specified offsets, retaining the avoidance hypothesis. -/
namespace Helfgott.Insert

theorem split_orbit {m a b : ℕ} {p : Equiv.Perm (Fin m)} {s : Fin m}
    {bad : Finset (Fin m)} (ha : 0 < a) (hb : 0 < b) (hs : a + b < m)
    (avoid : ∀ i ≤ a + b, (p ^ i) s ∉ bad) :
    ∃ (As Bs Ts : List (Fin m)) (v z : Fin m),
      orbit p s = (s :: As) ++ (v :: Bs) ++ (z :: Ts) ∧
      (s :: As).length = a ∧ (v :: Bs).length = b ∧
      (∀ i ∈ (s :: As) ++ (v :: Bs), i ∉ bad) ∧ z ∉ bad := by
  let block (t l : ℕ) := (List.range l).map fun i => (p ^ (t + i)) s
  have cut (t l r : ℕ) : block t (l + r) = block t l ++ block (t + l) r := by
    simp only [block, List.range_add, List.map_append, List.map_map,
      Function.comp_def, Nat.add_assoc]
  have start (t l : ℕ) (hl : 0 < l) : ∃ xs, block t l = (p ^ t) s :: xs := by
    apply List.head?_eq_some_iff.mp
    simp [block, List.head?_range, hl.ne']
  obtain ⟨As, hA⟩ := start 0 a ha
  simp only [pow_zero, Equiv.Perm.one_apply] at hA
  obtain ⟨Bs, hB⟩ := start a b hb
  obtain ⟨Ts, hT⟩ := start (a + b) (m - (a + b)) (by omega)
  have hAB : block 0 (a + b) = (s :: As) ++ ((p ^ a) s :: Bs) := by
    rw [cut, Nat.zero_add, hA, hB]
  refine ⟨As, Bs, Ts, (p ^ a) s, (p ^ (a+b)) s, ?_, ?_, ?_, ?_, avoid _ le_rfl⟩
  · have h := cut 0 (a + b) (m - (a + b))
    rw [Nat.add_sub_of_le hs.le, Nat.zero_add, hAB, hT] at h
    simpa only [block, Nat.zero_add, orbit] using h
  · rw [← hA]
    simp [block]
  · rw [← hB]
    simp [block]
  · rw [← hAB]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    simpa only [Nat.zero_add] using avoid i (List.mem_range.mp hi).le

end Helfgott.Insert

/-! A marked broken edge determines both block lengths and the original pointed cycle. -/

namespace Helfgott.Insert

def Decodes {n m : ℕ} (q : Equiv.Perm (Fin n)) (c : Fin n) (a b : ℕ)
    (p : Equiv.Perm (Fin m)) (s : Fin m) : Prop :=
  ∃ t d v : Fin n, c.val = t.val + 1 ∧ d.val = c.val + 1 ∧
    follows c v ((List.finRange n).map q) ∧ ∃ e : Fin m → Fin n, StrictMono e ∧
      recover (orbit q t) c d v = (a,b,(orbit p s).map e)

theorem decodes_unique {m m' n a a' b b' : ℕ} {p : Equiv.Perm (Fin m)} {s : Fin m}
    {p' : Equiv.Perm (Fin m')} {s' : Fin m'} {q : Equiv.Perm (Fin n)} {c : Fin n}
    (hp : SingleCycle p) (hp' : SingleCycle p') (h : Decodes q c a b p s)
    (h' : Decodes q c a' b' p' s') :
    a = a' ∧ b = b' ∧ m = m' ∧ HEq p p' ∧ HEq s s' := by
  obtain ⟨t,d,v,ht,hd,hv,e,he,hr⟩ := h
  obtain ⟨t',d',v',ht',hd',hv',e',he',hr'⟩ := h'
  have et : t = t' := Fin.ext (by omega)
  have ed : d = d' := Fin.ext (by omega)
  have ev : v = v' := follows_unique hv hv'
    (q.map_finRange_perm.symm.nodup (List.nodup_finRange n))
  subst t' d' v'
  obtain ⟨ha,hb,hw⟩ := Prod.mk.inj (hr.symm.trans hr') |>.imp_right Prod.mk.inj
  obtain ⟨hm,ho⟩ := recover_ranks he he' (orbit_perm p hp s) (orbit_perm p' hp' s') hw
  subst m'
  have heq := eq_of_heq ho
  have hs : s = s' := Option.some.inj
    ((orbit_head p s).symm.trans ((congrArg List.head? heq).trans (orbit_head p' s')))
  subst s'
  exact ⟨ha,hb,rfl,heq_of_eq (orbit_injective hp hp' heq),HEq.rfl⟩

end Helfgott.Insert

/-! Pointed inflation. A pair of nonempty successive orbit segments
adds two new copies of the first segment and one of the second.
One directed break records enough information to invert the operation. -/

namespace Helfgott.Insert

theorem insert_step {m n k J a b : ℕ} {p : Equiv.Perm (Fin m)} {s : Fin m}
    (hp : SingleCycle p) (ha : 0 < a) (hb : 0 < b) (hs : a+b < m) (hn : n=m+2*a+b)
    (bad : Finset (Fin m)) (avoid : ∀ i ≤ a+b, (p^i) s ∉ bad)
    (inside : ∀ x ∉ bad, ∃ pre post, (List.finRange m).map p = pre ++ x :: post ∧
       pre ≠ [] ∧ post ≠ [])
    (step : ∀ {c d : Fin n}, follows c d (List.finRange n) → d.val = c.val + 1)
    (supp : Supported none none (((List.finRange m).map p).map some)
      ((List.finRange m).map some) (insert none (some '' (bad : Set (Fin m)))))
    (old : Bounded none none (((List.finRange m).map p).map some)
      ((List.finRange m).map some) k)
    (br : EdgeBound none none (((List.finRange m).map p).map some)
      ((List.finRange m).map some) J) :
    ∃ (q : Equiv.Perm (Fin n)) (c d : Fin n), SingleCycle q ∧
      Bounded none none (((List.finRange n).map q).map some)
        ((List.finRange n).map some) (k+1) ∧
      EdgeBound none none (((List.finRange n).map q).map some)
        ((List.finRange n).map some) (J+5) ∧
      follows c d (List.finRange n) ∧ ¬ follows c d ((List.finRange n).map q) ∧
      Decodes q c a b p s := by
  obtain ⟨As,Bs,Ts,v,z,cut,la,lb,good,gz⟩ := split_orbit ha hb hs avoid
  let A := s :: As
  let B := v :: Bs
  let T := z :: Ts
  have perm : (A++B++T).Perm (List.finRange m) := cut ▸ orbit_perm p hp s
  have nd := perm.symm.nodup (List.nodup_finRange m)
  obtain ⟨vs,zs,zv⟩ := three_distinct nd
  have len : n = m + 2*A.length + B.length := by rw [← la, ← lb] at hn; exact hn
  obtain ⟨H,C,D,E,mono,blue,ord⟩ := ranked (by omega : 0 < n) len perm
  have full := ord.symm.nodup (List.nodup_finRange n)
  obtain ⟨q,hq,cycle⟩ := cycle_of_word ord (H s) (by simp [expanded,A])
  have red : (List.finRange n).map q =
      ((List.finRange m).map p).flatMap (adjusted H C D E A B s v z) := by
    rw [← blue]
    apply image_inflated (T:=T) (As:=As) (Bs:=Bs) (Ts:=Ts) rfl rfl rfl nd _ _ perm
    · rw [← cut]
      exact orbit_rotate p hp s
    · rw [← cycle]
      exact orbit_rotate q hq (H s)
  have move : ∃ u x y, Nonempty (Relocation (H s) (C s) (D s) u x (H v) y (H z)
      (inflate (copies H C D E A B) ((List.finRange m).map p)) ((List.finRange n).map q)) := by
    rw [red]
    exact adjusted_relocation H C D E A B _ s v z
      (p.map_finRange_perm.symm.nodup (List.nodup_finRange m)) (by simp [A]) vs zs zv
      (inside s (good s (by simp))) (inside v (good v (by simp))) (inside z gz)
  obtain ⟨u,x,y,⟨move⟩⟩ := move
  obtain ⟨bounded,edges⟩ := transfer_paths p.map_finRange_perm blue supp
    (copy_support H C D E A B (bad : Set (Fin m)) good) old br move
  have steps := copy_follows H C D E A B (List.finRange m) s (by simp [A]) (by simp)
  rw [blue] at steps
  have vz : H v ≠ H z := mono.injective.ne zv.symm
  refine ⟨q,C s,D s,hq,bounded,edges,steps.2,
    move.broken vz (distinct_copy full) (q.map_finRange_perm.symm.nodup (List.nodup_finRange n)),
    H s,D s,H v,step steps.1,step steps.2,move.red_successor vz,H,mono,?_⟩
  rw [cycle,cut,← la,← lb]
  exact expanded_recovers full

end Helfgott.Insert

/-! Bridge between the two list paths and permutations of a finite line. -/
namespace Helfgott.Insert
open Finset
variable {n : ℕ}

def blue (n : ℕ) := List.finRange n
def red (p : Equiv.Perm (Fin n)) := (blue n).map p

private def firstOr {α : Type*} (a : Fin n → α) (r : α) :=
  if h : 0 < n then a ⟨0,h⟩ else r

private def nextOr {α : Type*} (a : Fin n → α) (r : α) (i : Fin n) :=
  if h : i.val + 1 < n then a ⟨i.val + 1,h⟩ else r

private theorem path_sum {α : Type*} (f : α → α → ℤ) (l r : α) (a : Fin n → α) :
    path f l r ((blue n).map a) =
      f l (firstOr a r) + ∑ i, f (a i) (nextOr a r i) := by
  induction n generalizing l with
  | zero => simp [blue, path, firstOr]
  | succ n ih =>
    have start : firstOr a r = a 0 := by simp [firstOr]
    have head : nextOr a r 0 = firstOr (a ∘ Fin.succ) r := by
      unfold nextOr firstOr
      have hs : (0 : Fin (n+1)).val = 0 := rfl
      split <;> split <;> first | rfl | omega
    have tail (i : Fin n) :
        nextOr a r i.succ = nextOr (a ∘ Fin.succ) r i := by
      unfold nextOr
      have hs : i.succ.val = i.val + 1 := rfl
      split <;> split <;> first | rfl | omega
    unfold blue at ih ⊢
    rw [List.finRange_succ,List.map_cons,List.map_map,path,
      ih (a 0) (a ∘ Fin.succ),Fin.sum_univ_succ,start,head]
    simp only [tail,Function.comp_apply]

private def firstVal (p : Equiv.Perm (Fin n)) := firstOr (some ∘ p) none
private def nextVal (p : Equiv.Perm (Fin n)) (x : Fin n) :=
  nextOr (some ∘ p) none (p.symm x)

private theorem next_iff (p : Equiv.Perm (Fin n)) (x y : Fin n) :
    nextVal p x = some y ↔ (p.symm y).val = (p.symm x).val + 1 := by
  unfold nextVal nextOr
  split
  · simp only [Function.comp_apply, Option.some.injEq]
    constructor
    · rintro rfl
      simp
    · intro h
      exact p.eq_symm_apply.mp (Fin.ext h.symm)
  · simp only [reduceCtorEq, false_iff]
    omega

private theorem path_red (f : Option (Fin n) → Option (Fin n) → ℤ)
    (p : Equiv.Perm (Fin n)) :
    path f none none ((red p).map some) =
      f none (firstVal p) + ∑ x, f (some x) (nextVal p x) := by
  rw [red,List.map_map,path_sum,← Equiv.sum_comp p (fun x => f (some x) (nextVal p x))]
  simp only [firstVal,nextVal,Function.comp_apply,Equiv.symm_apply_apply]

private theorem red_one : red (1 : Equiv.Perm (Fin n)) = blue n := by
  change (blue n).map id = _
  exact List.map_id _

private def chosen (b : Option (Fin n) → Bool) (p : Equiv.Perm (Fin n)) :=
  univ.filter fun i => b (some (p i)) = true

private theorem selected_path (b : Option (Fin n) → Bool) (hb : b none = false)
    (p : Equiv.Perm (Fin n)) :
    path (edge b) none none ((red p).map some) = (internalEdges (chosen b p)).card := by
  rw [red,List.map_map,path_sum]
  have H : ∀ y, edge b none y = 0 := by simp [edge,hb]
  rw [H,zero_add]
  have hs : (internalEdges (chosen b p)).card =
      (univ.filter fun i => i ∈ internalEdges (chosen b p)).card := by simp
  rw [hs,← sum_boole]
  apply sum_congr rfl
  intro i _
  have hint : i ∈ internalEdges (chosen b p) ↔ b (some (p i)) = true ∧
      ∃ j : Fin n, b (some (p j)) = true ∧ j.val = i.val + 1 := by
    simp [internalEdges,chosen]
  simp only [edge,Bool.and_eq_true,Function.comp_apply, hint]
  unfold nextOr
  split
  · rename_i h
    have he : (∃ j : Fin n, b (some (p j)) = true ∧ j.val = i.val + 1) ↔
        b (some (p ⟨i.val+1,h⟩)) = true := by
      constructor
      · rintro ⟨j,hj,eq⟩
        rwa [← show j = ⟨i.val+1,h⟩ from Fin.ext eq]
      · exact fun hj => ⟨_,hj,rfl⟩
    simp only [Function.comp_apply,he]
  · have he : ¬ ∃ j : Fin n, b (some (p j)) = true ∧ j.val = i.val + 1 := by
      rintro ⟨j,_,h⟩
      omega
    simp [hb,he]

private theorem chosen_image (b : Option (Fin n) → Bool) (p : Equiv.Perm (Fin n)) :
    (chosen b p).image p = chosen b 1 := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro h
    have hx : b (some x) = true := (mem_filter.mp h).2
    exact ⟨p.symm x,mem_filter.mpr ⟨mem_univ _,by simpa using hx⟩,p.apply_symm_apply _⟩

theorem admissible_path (p : Equiv.Perm (Fin n)) (k : ℕ) :
    Admissible k p ↔ Bounded none none ((red p).map some) ((blue n).map some) k := by
  rw [admissible_iff_internalEdges]
  constructor
  · intro h b hb _
    have a := h (chosen b p)
    rw [chosen_image] at a
    rw [← red_one, selected_path b hb,selected_path b hb]
    omega
  · intro h S
    let b : Option (Fin n) → Bool := fun x =>
      match x with
      | none => false
      | some y => decide (p.symm y ∈ S)
    have hs : chosen b p = S := by ext i; simp [chosen,b]
    have a := h b rfl rfl
    rw [← red_one,selected_path b rfl,selected_path b rfl,← chosen_image b p,hs] at a
    omega

private def ends (n : ℕ) := univ.filter fun i : Fin n => i.val + 1 = n
private def starts (n : ℕ) := univ.filter fun i : Fin n => i.val = 0
private def totalNext (p : Equiv.Perm (Fin n)) (i : Fin n) := (nextVal p i).getD i

def exception (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  let D := directedBreaks p
  let A := D ∪ ends n
  A ∪ (D.image (totalNext 1) ∪ A.image (totalNext p)) ∪ (starts n ∪ (starts n).image p)

theorem exception_card (p : Equiv.Perm (Fin n)) :
    (exception p).card ≤ 4 * (directedBreaks p).card + 4 := by
  have hn : (ends n).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  have hz : (starts n).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    omega
  let D := directedBreaks p
  let A := D ∪ ends n
  let U := D.image (totalNext 1)
  let V := A.image (totalNext p)
  let W := (starts n).image p
  have hA : A.card ≤ D.card + 1 := (card_union_le _ _).trans (by omega)
  have hU : U.card ≤ D.card := card_image_le
  have hV : V.card ≤ A.card := card_image_le
  have hW : W.card ≤ (starts n).card := card_image_le
  change ((A ∪ (U ∪ V)) ∪ (starts n ∪ W)).card ≤ 4 * D.card + 4
  have := card_union_le A (U ∪ V)
  have := card_union_le U V
  have := card_union_le (starts n) W
  have := card_union_le (A ∪ (U ∪ V)) (starts n ∪ W)
  omega

private theorem missing_iff (p : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ directedBreaks p ↔ ∃ y, nextVal 1 x = some y ∧ nextVal p x ≠ some y := by
  simp [directedBreaks,next_iff]
  rfl

private theorem outside_agree (p : Equiv.Perm (Fin n)) (x : Fin n)
    (hx : x ∉ directedBreaks p ∪ ends n) :
    ∃ y, nextVal 1 x = some y ∧ nextVal p x = some y := by
  have h : x.val+1 < n := by
    simp [ends] at hx
    omega
  let y : Fin n := ⟨x.val+1,h⟩
  have h₀ : nextVal 1 x = some y := (next_iff _ _ _).mpr rfl
  exact ⟨y,h₀,by
    by_contra bad
    exact hx (mem_union_left _ ((missing_iff _ _).mpr ⟨y,h₀,bad⟩))⟩


private theorem blue_drop (i : Fin n) :
    (blue n).drop i.val = i :: (blue n).drop (i.val+1) := by
  unfold blue
  rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange]
  rfl

private theorem blue_split (i : Fin n) :
    blue n = (blue n).take i.val ++ i :: (blue n).drop (i.val+1) := by
  rw [← blue_drop, List.take_append_drop]

theorem blue_step {c d : Fin n} (h : follows c d (blue n)) : d.val = c.val+1 := by
  unfold blue at h
  have t := follows_idx h (List.nodup_finRange n)
  rw [List.idxOf_finRange] at t
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp t
  rw [List.getElem_finRange] at e
  subst d
  rfl

theorem mem_directedBreaks_of {p : Equiv.Perm (Fin n)} {c d : Fin n}
    (hb : follows c d (blue n)) (hr : ¬follows c d (red p)) : c ∈ directedBreaks p := by
  refine (missing_iff _ _).mpr ⟨d,(next_iff _ _ _).mpr (blue_step hb),fun h => hr ?_⟩
  have hd := (next_iff _ _ _).mp h
  refine ⟨((blue n).take (p.symm c).val).map p,
    ((blue n).drop ((p.symm d).val+1)).map p,?_⟩
  unfold red
  conv_lhs => rw [blue_split (p.symm c),← hd,blue_drop]
  simp

theorem interior_red (p : Equiv.Perm (Fin n)) (x : Fin n) (hx : x ∉ exception p) :
    ∃ pre post, red p = pre ++ x :: post ∧ pre ≠ [] ∧ post ≠ [] := by
  have ha : x ∉ directedBreaks p ∪ ends n := fun h =>
    hx (mem_union_left _ (mem_union_left _ h))
  have hz : (p.symm x).val ≠ 0 := by
    intro h
    exact hx (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨p.symm x,by simp [starts,h],p.apply_symm_apply _⟩)))
  obtain ⟨y,_,hy⟩ := outside_agree p x ha
  have he := (next_iff _ _ _).mp hy
  refine ⟨((blue n).take (p.symm x).val).map p,((blue n).drop ((p.symm x).val+1)).map p,?_,?_,?_⟩
  · unfold red
    conv_lhs => rw [blue_split (p.symm x)]
    simp
  · apply List.length_pos_iff.mp
    simp only [blue,List.length_map,List.length_take,List.length_finRange]
    omega
  · apply List.length_pos_iff.mp
    simp only [blue,List.length_map,List.length_drop,List.length_finRange]
    omega



private theorem path_diff (p q : Equiv.Perm (Fin n)) (f : Option (Fin n) → Option (Fin n) → ℤ) :
    path f none none ((red p).map some) - path f none none ((red q).map some) =
      f none (firstVal p) - f none (firstVal q) +
      ∑ x, (f (some x) (nextVal p x) - f (some x) (nextVal q x)) := by
  rw [path_red,path_red,sum_sub_distrib]
  omega

theorem exception_support (p : Equiv.Perm (Fin n)) :
    Supported none none ((red p).map some) ((blue n).map some)
      (insert none (some '' (exception p : Set (Fin n)))) := by
  let E := insert none (some '' (exception p : Set (Fin n)))
  have hn : none ∈ E := Set.mem_insert _ _
  have hs {x : Fin n} (h : x ∈ exception p) : some x ∈ E :=
    Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ h)
  have h₀ : firstVal 1 ∈ E := by
    unfold firstVal firstOr
    split
    · apply hs
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rfl⟩))
    · exact hn
  have hp : firstVal p ∈ E := by
    unfold firstVal firstOr
    split
    · rename_i h
      apply hs
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨⟨0,h⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩))
    · exact hn
  intro f g H
  rw [← red_one,path_diff,path_diff,H _ hn _ hp,H _ hn _ h₀]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases ha : x ∈ directedBreaks p ∪ ends n
  · have hx : some x ∈ E := hs (mem_union_left _ (mem_union_left _ ha))
    have hr : nextVal p x ∈ E := by
      cases e : nextVal p x with
      | none => exact hn
      | some y =>
        apply hs
        exact mem_union_left _ (mem_union_right _ (mem_union_right _
          (mem_image.mpr ⟨x,ha,by simp [totalNext,e]⟩)))
    have hb : nextVal 1 x ∈ E := by
      cases e : nextVal 1 x with
      | none => exact hn
      | some y =>
        have h : y.val = x.val+1 := (next_iff _ _ _).mp e
        have hd : x ∈ directedBreaks p := by
          rcases mem_union.mp ha with hd|hl
          · exact hd
          · have : x.val+1 = n := (mem_filter.mp hl).2
            omega
        apply hs
        exact mem_union_left _ (mem_union_right _ (mem_union_left _
          (mem_image.mpr ⟨x,hd,by simp [totalNext,e]⟩)))
    rw [H _ hx _ hr,H _ hx _ hb]
  · obtain ⟨y,hy,hz⟩ := outside_agree p x ha
    simp only [hy,hz,sub_self]

private def witness (p : Equiv.Perm (Fin n)) : Option (Fin n) → Option (Fin n) → ℤ
  | some x, some y => if nextVal 1 x = some y ∧ nextVal p x ≠ some y then 1 else 0
  | _, _ => 0

theorem directed_bound_path (p : Equiv.Perm (Fin n)) (B : ℕ) :
    (directedBreaks p).card ≤ B ↔
      EdgeBound none none ((red p).map some) ((blue n).map some) B := by
  rw [← red_one]
  have cnt : (∑ x, if x ∈ directedBreaks p then (1:ℤ) else 0) = (directedBreaks p).card := by
    rw [sum_boole]
    simp
  constructor
  · intro h f hf hl hr
    rw [path_diff,hl,hl,sub_self,zero_add]
    refine le_trans ?_ (show (∑ x, if x ∈ directedBreaks p then (1:ℤ) else 0) ≤ B by omega)
    apply sum_le_sum
    intro x _
    have hu := (hf (some x) (nextVal 1 x)).2
    have hd := (hf (some x) (nextVal p x)).1
    split
    · omega
    · rename_i hn
      cases e : nextVal 1 x with
      | none => rw [hr]; omega
      | some y =>
        have he : nextVal p x = some y := by
          by_contra bad
          exact hn ((missing_iff _ _).mpr ⟨y,e,bad⟩)
        rw [he,sub_self]
  · intro h
    have lim := h (witness p)
      (by rintro (_|x) (_|y) <;> simp [witness]
          split <;> omega)
      (fun _ => rfl) (by rintro (_|x) <;> rfl)
    rw [path_diff,show ∀ y, witness p none y = 0 from fun _ => rfl,
        show ∀ y, witness p none y = 0 from fun _ => rfl,sub_self,zero_add] at lim
    have eq : (∑ x, (witness p (some x) (nextVal 1 x) - witness p (some x) (nextVal p x))) =
        ∑ x, if x ∈ directedBreaks p then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro x _
      cases hb : nextVal 1 x <;> cases hr : nextVal p x <;>
        simp [witness,missing_iff,hb,hr]
    omega


end Helfgott.Insert

namespace Helfgott.Insert

/-- Add two copies of an orbit segment and one of its successor segment.
The marked break decodes the pointed input and both lengths. -/
theorem insert_cycle {m n k a b : ℕ} {p : Equiv.Perm (Fin m)} {s : Fin m}
    (hp : SingleCycle p) (ha : 0 < a) (hb : 0 < b) (hs : a+b < m) (hn : n=m+2*a+b)
    (avoid : ∀ i ≤ a+b, (p^i) s ∉ exception p) (hk : Admissible k p) :
    ∃ q : Equiv.Perm (Fin n), ∃ c : Fin n, SingleCycle q ∧ Admissible (k+1) q ∧
      (directedBreaks q).card ≤ (directedBreaks p).card + 5 ∧
      c ∈ directedBreaks q ∧ Decodes q c a b p s := by
  obtain ⟨q,c,d,hq,score,edges,hblue,hred,decode⟩ := insert_step hp ha hb hs hn
    (exception p) avoid (interior_red p) blue_step (exception_support p)
    ((admissible_path p k).mp hk)
    ((directed_bound_path p (directedBreaks p).card).mp le_rfl)
  exact ⟨q,c,hq,(admissible_path q _).mpr score,(directed_bound_path q _).mpr edges,
    mem_directedBreaks_of hblue hred,decode⟩

end Helfgott.Insert

namespace Helfgott
open Finset

/-- The concrete insertion construction satisfies every hypothesis of the counting argument. -/
private noncomputable def extension : ExtensionProof where
  E := @Insert.exception
  D := fun {n} q c a b {m} p s => @Insert.Decodes n m q c a b p s
  small := by
    classical
    intro m k p hp
    obtain ⟨_,_,_,hb⟩ := mem_filter.mp hp
    exact (Insert.exception_card p).trans (by omega)
  build := @Insert.insert_cycle
  unique := @Insert.decodes_unique

/-- The lower bound for single cycles holds for every sufficiently large integer size. -/
theorem C_lower (k : ℕ) (hk : 0 < k) :
    ∃ A t : ℕ, 0 < A ∧ ∀ n ≥ t, n^(3*k-1) ≤ A*C k n :=
  ExtensionProof.lower k hk extension

/-- Both parts of Helfgott's question, in the fixed-tolerance growth formulation. -/
theorem solution :
    (∀ n ≥ 3, N 0 n = 2 ∧ C 0 n = 0) ∧
    ∀ k : ℕ, 0 < k → HasOrder (N k) (3*k) ∧ HasOrder (C k) (3*k-1) :=
  ExtensionProof.finish extension

/-- Expanded statement so the exact order of the quantifiers can be checked directly. -/
theorem bounds_for_every_size_eventually (k : ℕ) (hk : 0 < k) :
    ∃ A B t : ℕ, 0 < A ∧ 0 < B ∧ ∀ n ≥ t,
      (n^(3*k) ≤ A*N k n ∧ N k n ≤ B*n^(3*k)) ∧
      (n^(3*k-1) ≤ A*C k n ∧ C k n ≤ B*n^(3*k-1)) := by
  obtain ⟨⟨a,b,t,ha,hb,hn⟩,c,d,u,_,_,hc⟩ := solution.2 k hk
  refine ⟨max a c, max b d, max t u, ha.trans_le (le_max_left _ _),
    hb.trans_le (le_max_left _ _), ?_⟩
  intro n h
  obtain ⟨h₁,h₂⟩ := hn n (max_le_iff.mp h).1
  obtain ⟨h₃,h₄⟩ := hc n (max_le_iff.mp h).2
  exact ⟨⟨h₁.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
          h₂.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩,
         h₃.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),
         h₄.trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

end Helfgott

end ParkGrowth

theorem OMA.solution : type_of% @OMA.S_mo_340179_growth.main := by
  exact ParkGrowth.Helfgott.solution
