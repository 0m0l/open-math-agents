import OMAStatements.S_mo_495314
import Mathlib.Data.Set.Finite.Lattice

/-!
# A cofinal sequence hidden in Cohen rows, and no least model of the individual rows
Source: https://mathoverflow.net/questions/495314/is-vr-0-dots-r-k-dots-a-proper-extension
Credit: @Cameron-Lyons

The answer for W is negative, even with finite mutual Cohen genericity
including the first real, and even if the unordered set of reals must
generate W. The comments by J. D. Hamkins, A. Karagila and A. Lietz
suggest Namba forcing and almost disjoint coding. Here we give the
details, avoid any hypothesis on the continuum, and address the
separate question about adjoining each real individually.

Work over any V. Write I = ω₁ and K = ω₂ of V. In V choose an
injection E from K into subsets of I, possible by Cantor's theorem.
Also choose an almost disjoint family of infinite subsets of ω
indexed by ω × I, for instance the finite initial segments of
distinct binary reals under a fixed coding of finite strings.

1. Force with Namba forcing, adding a cofinal b from ω to K. This
preserves stationary subsets of I by Shelah's theorem, as recorded
on page 23 of Foreman–Magidor–Shelah, Martin's Maximum, Saturated
Ideals, and Nonregular Ultrafilters, Part I,
https://shelah.logic.at/files/95893/240.pdf . We do not require CH
or semiproperness. Now code the set of pairs (n,i) with i in E(b(n))
using the old almost disjoint family a. Conditions have a finite
set of ones and a finite list of positive indices whose columns are
protected against further ones. Conditions of a fixed stem are
centered, so this step is ccc. The proved dense requirements give
a real x such that b is recovered by the equivalences

  i ∈ E(b(n)) iff x ∩ a(n,i) is finite.

In particular U = V[x] contains b. The intermediate model theorem
for a real gives a set-forcing extension of V. Every ground stationary
subset of I is stationary in U, since a contrary club there would
remain a club in the full extension.

2. Over U add a Cohen matrix c on ω × ω. Set

  r_i = i ones, then a zero, then bit i of x, then the entire row c_i.

Every fixed finite tuple of these prefixes belongs to V. For every
dense open requirement on the first n rows the inverse image under
prefixing is dense open for the matrix, as checked below on square
conditions. Thus each initial tuple is mutually Cohen over V.
Factorization gives the successive genericity in the question.
The first zero identifies i, so even the set of rows recovers x and c.
Consequently W = U[c] = V[the sequence] = V[its range]. The last
step is ccc, so all the required stationary sets are preserved.

3. No proper forcing can present this extension. Otherwise some
condition would force a countable cofinal sequence in old K. Work
below it. Take a countable elementary submodel containing the
forcing and name, and a master condition q. For each n, the dense
set deciding value n meets the submodel in a set predense below q.
For R(p,n,y) meaning p decides value n as y, this is exactly master
with A the submodel's conditions. Compatible decisions agree. In V
countable subsets of K are bounded. The bound_master theorem now
bounds all values below q, a contradiction.

4. Suppose instead W' denotes the least intermediate ZFC model
containing each individual real, without requiring their collection.
It need not exist. Already V[c] contains all r_i separately. For
every ground h from ω to ω, V[erase h c] also contains them because
each c_i is restored using one bit, and each r_i then uses only a
finite prefix. All these models are Cohen extensions of V inside W.

If a least model existed, choice there would give an ordinal-indexed
list of its reals, including every c_i by removing each finite prefix.
In V[c] take a name for this list and a condition p forcing coverage.
For each entry and bit take its regular open truth value R. These
satisfy Covers because below every q below p one can decide an index
for the requested row. On the resulting cylinder the truth values
are exactly the corresponding coordinate clopens.

The deletion theorem gives h in V. If the list were in V[erase h c],
a name over the retained bits would agree with the list name below
some q below p by the truth lemma. All its Boolean values factor
through erasure, contrary to the theorem. Indeed the projection is
an open continuous surjection onto the retained coordinates, so
inverse images preserve regular open truth values. Equivalently flip
a deleted bit and use invariance of the retained name.

The mere union of the finite extensions also fails to be a ZFC model.
An internal set of all its reals would be in a finite stage and by
transitivity include no new real at the next stage.
-/

namespace OMA.S_mo_495314

open Set Function
open scoped Classical

noncomputable section

/-! ## Centered pieces, dense requirements and almost disjoint decoding -/

section

variable {J : Type} {a : J → Set ℕ} {T : Set J} {G : Set (Code J)}

theorem coding (ha : AD a) (T : Set J) : codeForcing a T := by
  constructor
  · intro s F hF
    refine ⟨⟨s, F.biUnion Code.side⟩, ?_, ?_⟩
    · intro j hj
      obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp hj
      exact (hF p hp).1 j h
    · intro p hp
      have eq := (hF p hp).2
      refine ⟨eq.subset, ?_, ?_⟩
      · intro j hj
        exact Finset.mem_biUnion.mpr ⟨p, hp, hj⟩
      · intro j hj k hk _
        exact eq.symm.subset hk
  · intro p hp i n
    by_cases hi : i ∈ T
    · refine ⟨⟨p.stem, insert i p.side⟩, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact hi
        · exact hp j h
      · exact ⟨Finset.Subset.refl _, Finset.subset_insert _ _, fun _ _ _ h _ => h⟩
      · simp [req, hi]
    · have hf : (⋃ j ∈ (p.side : Set J), a i ∩ a j).Finite :=
        p.side.finite_toSet.biUnion (fun j hj => ha.2 i j (fun he => hi (he ▸ hp j hj)))
      obtain ⟨k, hk, hn⟩ := (ha.1 i).exists_notMem_finite (hf.union (finite_Iic n))
      refine ⟨⟨insert k p.stem, p.side⟩, hp, ⟨Finset.subset_insert _ _, Finset.Subset.refl _, ?_⟩, ?_⟩
      · intro j hj x hx h
        rcases Finset.mem_insert.mp hx with rfl | h'
        · exact (hn (.inl (mem_iUnion₂.mpr ⟨j, hj, hk, h⟩))).elim
        · exact h'
      · rw [req, if_neg hi]
        exact ⟨k, Finset.mem_insert_self _ _, hk, lt_of_not_ge fun h => hn (.inr h)⟩

theorem read_bit (hg : meets a T G) (i : J) : i ∈ T ↔ (bitsOf G ∩ a i).Finite := by
  constructor
  · intro hi
    obtain ⟨p, hp, hp'⟩ := hg.2.2 i 0
    rw [req, if_pos hi] at hp'
    apply p.stem.finite_toSet.subset
    rintro k ⟨⟨q, hq, hk⟩, hi⟩
    obtain ⟨r, _, hrp, hrq⟩ := hg.2.1 p hp q hq
    exact hrp.2.2 i hp' k (hrq.1 hk) hi
  · intro hf
    by_contra hi
    obtain ⟨n, hn⟩ := hf.bddAbove
    obtain ⟨p, hp, hp'⟩ := hg.2.2 i n
    rw [req, if_neg hi] at hp'
    obtain ⟨k, hk, hx, hkn⟩ := hp'
    exact hkn.not_ge (hn (show k ∈ bitsOf G ∩ a i from ⟨⟨p, hp, hk⟩, hx⟩))

end

/-! ## Recovering the ordinals and reading the unordered set of rows -/

theorem decode {K I : Type} {E : K → Set I} {a : ℕ × I → Set ℕ}
    {b : ℕ → K} {G : Set (Code (ℕ × I))} (he : Injective E)
    (hg : meets a (target E b) G) (n : ℕ) (y : K) :
    y = b n ↔ ∀ i, i ∈ E y ↔ (bitsOf G ∩ a (n,i)).Finite := by
  constructor
  · rintro rfl i
    exact read_bit hg (n,i)
  · intro h
    apply he
    ext i
    exact (h i).trans (read_bit hg (n,i)).symm

theorem tag_before (i : ℕ) (u : Bool) (r : Bits) {j : ℕ} (h : j < i) :
    tag i u r j = true := by simp [tag, h]

theorem tag_index (i : ℕ) (u : Bool) (r : Bits) : tag i u r i = false := by
  simp [tag]

theorem tag_bit (i : ℕ) (u : Bool) (r : Bits) : tag i u r (i+1) = u := by
  simp [tag]

theorem tag_tail (i : ℕ) (u : Bool) (r : Bits) (k : ℕ) :
    tag i u r (k + (i+2)) = r k := by
  unfold tag
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem tag_inj {i j : ℕ} {u v : Bool} {r s : Bits} (he : tag i u r = tag j v s) :
    i = j ∧ u = v ∧ r = s := by
  have h : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have e := congrFun he i
      rw [tag_index, tag_before _ _ _ h] at e
      contradiction
    · exact h
    · have e := congrFun he j
      rw [tag_before _ _ _ h, tag_index] at e
      contradiction
  subst j
  refine ⟨rfl, ?_, ?_⟩
  · simpa only [tag_bit] using congrFun he (i+1)
  · funext k
    simpa only [tag_tail] using congrFun he (k+(i+2))

theorem from_range {x y : Set ℕ} {c d : Matrix}
    (he : range (rows x c) = range (rows y d)) : x = y ∧ c = d := by
  have h : ∀ i, (i ∈ x ↔ i ∈ y) ∧ c i = d i := by
    intro i
    have hi : rows x c i ∈ range (rows y d) := he ▸ mem_range_self i
    obtain ⟨j, hj⟩ := hi
    obtain ⟨rfl, hb, hc⟩ := tag_inj hj
    exact ⟨by simpa using hb.symm, hc.symm⟩
  exact ⟨Set.ext fun i => (h i).1, funext fun i => (h i).2⟩

/-! ## The finite prefixes preserve Cohen genericity -/

def square (c : Matrix) (k : ℕ) : Square := ⟨k, fun i j => c i.val j.val⟩

def fill (p : Square) : Matrix := fun i j =>
  if hi : i < p.1 then if hj : j < p.1 then p.2 ⟨i, hi⟩ ⟨j, hj⟩ else false else false

theorem fill_matches (p : Square) : matchesSq p (fill p) := by
  intro i j
  simp [fill, i.isLt, j.isLt]

theorem matches_prefix {c z : Matrix} {m : ℕ} (h : matchesSq (square z m) c)
    {i j : ℕ} (hi : i < m) (hj : j < m) : c i j = z i j :=
  h ⟨i, hi⟩ ⟨j, hj⟩

theorem prefix_dense {n : ℕ} (b : Fin n → Bool) {D : Set (Fin n → Bits)}
    (hD : finiteDense D) : fullDense (pull b D) := by
  intro p
  let u : Fin n → Bits := fun i => tag i.val (b i) (fill p i.val)
  obtain ⟨v, m, hm, hv, hw⟩ := hD u (p.1 + n + 2)
  let z : Matrix := fun i j => if hi : i < n then v ⟨i, hi⟩ (j+(i+2)) else fill p i j
  refine ⟨square z m, ?_, ?_⟩
  · intro c hc i j
    rw [matches_prefix hc (show i.val < m by omega) (show j.val < m by omega)]
    unfold z
    split
    next hi =>
      rw [hv ⟨i.val, hi⟩ (j.val + (i.val+2)) (by omega)]
      exact (tag_tail i.val (b ⟨i.val, hi⟩) (fill p i.val) j.val).trans (fill_matches p i j)
    next => exact fill_matches p i j
  · intro c hc
    apply hw
    intro i j hj
    change tag i.val (b i) (c i.val) j = v i j
    by_cases hj' : j < i.val + 2
    · rw [hv i j (by omega)]
      simp only [u, tag]
      split_ifs <;> first | rfl | omega
    · unfold tag
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [matches_prefix hc (show i.val < m by omega) (show j - (i.val+2) < m by omega)]
      simp [z, i.isLt, Nat.sub_add_cancel (le_of_not_gt hj')]

/-! ## Proper forcing obstruction and individual recovery -/

theorem bound_master {P K : Type} [Preorder P] [LinearOrder K]
    (hk : ∀ A : Set K, A.Countable → BddAbove A)
    {R : P → ℕ → K → Prop} {q : P} (hR : consistentRead R) (hq : master R q) :
    ∃ u : K, ∀ r ≤ q, ∀ n x, R r n x → x ≤ u := by
  obtain ⟨A, hc, hm⟩ := hq
  let W (p : P) (n : ℕ) := {x | R p n x}
  have countOne (p : P) (n : ℕ) : (W p n).Countable := by
    apply Set.Subsingleton.countable
    intro x hx y hy
    exact hR p p n x y hx hy ⟨p, le_rfl, le_rfl⟩
  obtain ⟨u, hu⟩ := hk (⋃ p ∈ A, ⋃ n, W p n)
    (hc.biUnion fun p _ => countable_iUnion (countOne p))
  refine ⟨u, ?_⟩
  intro r hr n x hx
  obtain ⟨p, hp, hpr, y, hy⟩ := hm n r hr
  have he := hR p r n y x hy hx hpr
  apply hu
  exact mem_iUnion₂.mpr ⟨p, hp, mem_iUnion.mpr ⟨n, he ▸ hy⟩⟩

theorem restore_one (h : ℕ → ℕ) (c : Matrix) (i : ℕ) :
    ∃ b, restore (h i) b (erase h c i) = c i := by
  refine ⟨c i (h i), ?_⟩
  funext j
  by_cases he : j = h i <;> simp [restore, erase, he]

/-! ## Deleting one bit per row defeats an arbitrary name for a covering list -/

def variant (t : Square) (i : ℕ) (b : Bool) : Matrix :=
  fun u v => if u = i ∧ v = t.1 then b else fill t u v

theorem variant_matches (t : Square) (i : ℕ) (b : Bool) : matchesSq t (variant t i b) := by
  intro u v
  have h : v.val ≠ t.1 := v.isLt.ne
  simp only [variant, h, and_false, if_false]
  exact fill_matches t u v

theorem variant_hidden {t : Square} {h : ℕ → ℕ} {i : ℕ} (hh : h i = t.1) :
    erase h (variant t i true) = erase h (variant t i false) := by
  funext u v
  by_cases hx : u = i ∧ v = t.1
  · rcases hx with ⟨rfl, rfl⟩
    simp [erase, hh]
  · simp [erase, variant, hx]

theorem deletion {I : Type} {p : Square} {R : I → ℕ → Set Matrix} (hR : Covers p R) :
    ∃ h : ℕ → ℕ, ∀ q, below q p → ¬ Factors q R h := by
  let Q := {q : Square // below q p}
  obtain ⟨row, inj⟩ := Countable.exists_injective_nat Q
  have can : ∀ q : Q, ∃ t, below t q.val ∧
      ∃ a : I, ∀ z, matchesSq t z → ∀ j, (z ∈ R a j ↔ z (row q) j = true) :=
    fun q => hR q.val q.property (row q)
  choose t sub a read using can
  let h : ℕ → ℕ := Function.extend row (fun q => (t q).1) (fun _ => 0)
  refine ⟨h, ?_⟩
  intro q hq
  rintro ⟨S, hs⟩
  let u : Q := ⟨q, hq⟩
  let z := fun b => variant (t u) (row u) b
  have hrow : h (row u) = (t u).1 := inj.extend_apply _ _ u
  have eq : erase h (z true) = erase h (z false) := variant_hidden hrow
  have ev (b : Bool) : erase h (z b) ∈ S (a u) (t u).1 ↔ b = true := by
    have hm : matchesSq (t u) (z b) := variant_matches _ _ _
    rw [← hs (z b) (sub u _ hm) (a u) (t u).1, read u _ hm]
    simp [z, variant]
  have hyes := (ev true).mpr rfl
  rw [eq] at hyes
  exact Bool.false_ne_true ((ev false).mp hyes)

end

end OMA.S_mo_495314

open OMA.S_mo_495314

theorem OMA.solution : type_of% @OMA.S_mo_495314.main := by
  exact ⟨fun _ _ T ha => coding ha T, fun _ _ _ _ _ _ he hg => decode he hg,
    fun _ b _ h => prefix_dense b h, fun _ _ _ _ h => from_range h,
    fun _ _ _ _ hk _ _ h hq => bound_master hk h hq, restore_one,
    fun _ _ _ h => deletion h⟩
