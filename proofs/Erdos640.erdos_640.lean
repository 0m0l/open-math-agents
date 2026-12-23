import FormalConjectures.ErdosProblems.«640»
-- SPDX-License-Identifier: Apache-2.0

/-
# An elementary disproof of Erdős 640 by sparse tests on a tree

Tanmay Patil (@TanmayPatil-1) with OpenAI Codex, 20 December 2026.

The first Open Math Agents solution is Shubham Milind Phal's with Gemini,
https://github.com/lefttosolve2/open-math-agents/pull/192872 .
That proof uses antipodal spheres and gives the sharp three-color bound
with arbitrarily large odd girth. The present argument is independent
and proves a different quantitative statement sufficient for the question.
For the path formulation see Raphael Steiner's comment at
https://www.erdosproblems.com/forum/discuss/640 and Cameron and Clow,
On Gyárfás' Path-Colour Problem, https://arxiv.org/abs/2506.19100 .

For every N we build a finite graph requiring more than N colors whose
every simple path spans a six-colorable induced subgraph. A cycle has a
path with the same vertices, so k = 7 refutes the universal assertion.

The induction invariant Stage has a fixed finite set of labels. For any
prescribed number of paths and marks, the local coloring can reserve
one color on all marked vertices and use only two colors on the marked
vertices of any one requested label. Sibling graphs provide a branch
with prescribed colors, and independent terminal vertices test that branch.
A greedy construction covers every labeling while keeping enough distinct
positions in every small subfamily to apply Hall's theorem. This permits
the extra requests from marked terminals to be met simultaneously.
-/

noncomputable section

/- ## Counting distinct positions in small families -/

open Finset
open scoped Classical
namespace PathSpan

variable {A P : Type} (u : A → Finset P)

def inc (T : Finset A) (x : P) : Finset A := T.filter fun a => x ∈ u a

def grow (T : Finset A) (B : Finset P) : Finset P :=
  B ∪ B.biUnion (fun y => (inc u T y).biUnion u)

def ball (T : Finset A) (x : P) : ℕ → Finset P
  | 0 => {x}
  | n + 1 => grow u T (ball T x n)

theorem self_grow (T : Finset A) (B : Finset P) : B ⊆ grow u T B :=
  subset_union_left

theorem self_ball (T : Finset A) (x : P) (n : ℕ) : x ∈ ball u T x n := by
  induction n with
  | zero => simp [ball]
  | succ n h => exact self_grow u T _ h

theorem ball_mono {T R : Finset A} (h : T ⊆ R) (x : P) {n m : ℕ} (hn : n ≤ m) :
    ball u T x n ⊆ ball u R x m := by
  have hg : ∀ {B C : Finset P}, B ⊆ C → grow u T B ⊆ grow u R C := by
    intro B C hBC
    apply union_subset_union hBC
    intro z hz
    obtain ⟨y, hy, he⟩ := mem_biUnion.mp hz
    obtain ⟨a, ha, hz⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨y, hBC hy, mem_biUnion.mpr
      ⟨a, filter_subset_filter _ h ha, hz⟩⟩
  induction hn with
  | refl =>
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => exact hg ih
  | step hm ih => exact Subset.trans ih (self_grow u R _)

theorem card_ball {T : Finset A} {k D : ℕ} (hs : ∀ a : A, #(u a) ≤ k)
    (hd : ∀ x : P, #(inc u T x) ≤ D) (x : P) (n : ℕ) :
    #(ball u T x n) ≤ (1 + D*k)^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    let B := ball u T x n
    have aux (y : P) : #((inc u T y).biUnion u) ≤ D*k := by
      refine le_trans card_biUnion_le ?_
      calc
        _ ≤ ∑ _a ∈ inc u T y, k := sum_le_sum (fun a _ => hs a)
        _ = #(inc u T y)*k := by simp
        _ ≤ D*k := Nat.mul_le_mul_right k (hd y)
    rw [ball, grow, pow_succ]
    refine le_trans (card_union_le _ _) ?_
    have h : #(B.biUnion (fun y => (inc u T y).biUnion u)) ≤ #B * (D*k) := by
      refine le_trans card_biUnion_le ?_
      simpa using sum_le_sum (s := B)
        (fun y _ => aux y)
    change #B + _ ≤ _
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add ih (h.trans (Nat.mul_le_mul_right _ ih))

/-- A family with no short incidence cycles has one unit of slack on every
nonempty small subfamily. We maintain this counting condition directly. -/
def surplus (k q : ℕ) (T : Finset A) : Prop :=
  ∀ R ⊆ T, #R ≤ q → R.Nonempty → (k-1)*#R+1 ≤ #(R.biUnion u)

theorem close_ball {R : Finset A} {x : P} {n : ℕ}
    (hx : x ∈ R.biUnion u) (h : #(R.biUnion u) ≤ n) :
    ∃ B : Finset P, x ∈ B ∧ grow u R B ⊆ B ∧ B ⊆ ball u R x n := by
  have inside (i : ℕ) : ball u R x i ⊆ R.biUnion u := by
    induction i with
    | zero => simpa [ball] using hx
    | succ i ih =>
      rw [ball, grow]
      refine union_subset ih ?_
      intro y hy
      obtain ⟨z, _, hz⟩ := mem_biUnion.mp hy
      obtain ⟨a, ha, ha'⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, ha'⟩
  by_contra! hno
  have large (i : ℕ) (hi : i ≤ n) : i < #(ball u R x i) := by
    induction i with
    | zero => simp [ball]
    | succ i ih =>
      have hv := hno (ball u R x i) (self_ball u R x i)
      have hs : ¬grow u R (ball u R x i) ⊆ ball u R x i :=
        fun hsub => hv hsub (ball_mono u (Subset.refl R) x (by omega))
      exact lt_of_le_of_lt (ih (by omega)) (card_lt_card ⟨self_grow u R _, hs⟩)
  exact (large n le_rfl).not_ge ((card_le_card (inside n)).trans h)

end PathSpan

/- ## Adding a test on sufficiently separated positions -/

open Finset
open scoped Classical
namespace PathSpan
variable {A P : Type} (u : A → Finset P) {k q : ℕ} {T : Finset A}

theorem apart_surplus (hs : ∀ a : A, #(u a) ≤ k)
    (hT : surplus u k q T) {E : Finset P}
    (hE : ∀ x ∈ E, ∀ y ∈ E, y ∈ ball u T x (q*k) → y = x)
    (R : Finset A) (hR : R ⊆ T) (hm : #R ≤ q) :
    (k-1)*#R ≤ #((R.biUnion u) \ E) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hmeet : ∃ x ∈ E, x ∈ R.biUnion u
    · obtain ⟨x, hx, hy⟩ := hmeet
      have hb : #(R.biUnion u) ≤ q*k := by
        refine le_trans card_biUnion_le ?_
        have hi := sum_le_sum (s := R) (fun a _ => hs a)
        simp at hi
        exact hi.trans (Nat.mul_le_mul_right _ hm)
      obtain ⟨B, hxb, hclosed, hball⟩ := close_ball u hy hb
      let U := R.filter (fun a => (u a ∩ B).Nonempty)
      let W := R \ U
      have hUR : U ⊆ R := filter_subset _ _
      have hn : U.Nonempty := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hy
        exact ⟨a, mem_filter.mpr ⟨ha, x, mem_inter.mpr ⟨hxa, hxb⟩⟩⟩
      have hWR : W ⊂ R := sdiff_ssubset hUR hn
      have hu := hT U (Subset.trans hUR hR) ((card_le_card hUR).trans hm) hn
      have hw := ih W hWR (Subset.trans hWR.1 hR) ((card_le_card hWR.1).trans hm)
      have sub : U.biUnion u ⊆ B := by
        intro y hy
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
        obtain ⟨har, z, hz⟩ := mem_filter.mp ha
        obtain ⟨hza, hzb⟩ := mem_inter.mp hz
        exact hclosed (mem_union_right _ (mem_biUnion.mpr ⟨z, hzb, mem_biUnion.mpr
          ⟨a, mem_filter.mpr ⟨har, hza⟩, hya⟩⟩))
      have dis : Disjoint (U.biUnion u) (W.biUnion u) := by
        refine disjoint_left.mpr fun y hy hz => ?_
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hz
        obtain ⟨har, hau⟩ := mem_sdiff.mp ha
        exact hau (mem_filter.mpr ⟨har, y, mem_inter.mpr ⟨hya, sub hy⟩⟩)
      have small : #((U.biUnion u) ∩ E) ≤ 1 := by
        apply card_le_one.mpr
        have hx' : ∀ y ∈ U.biUnion u ∩ E, y = x := by
          intro y hy
          obtain ⟨hy₀, hy₁⟩ := mem_inter.mp hy
          exact hE x hx y hy₁ (ball_mono u hR x le_rfl (hball (sub hy₀)))
        exact fun i hi j hj => (hx' i hi).trans (hx' j hj).symm
      have eq : U ∪ W = R := union_sdiff_of_subset hUR
      have hsize : #R = #U + #W := by
        rw [← eq, card_union_of_disjoint disjoint_sdiff_self_right]
      rw [← eq, union_biUnion, union_sdiff_distrib, card_union_of_disjoint
        (dis.mono sdiff_subset sdiff_subset), eq, hsize, Nat.mul_add]
      have H := card_sdiff_add_card_inter (U.biUnion u) E
      omega
    · have eq : R.biUnion u \ E = R.biUnion u := by
        exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun x hx hy => hmeet ⟨x, hy, hx⟩)
      rw [eq]
      rcases R.eq_empty_or_nonempty with he|hn
      · simp [he]
      · exact Nat.le_of_succ_le (hT R hR hm hn)

theorem insert_surplus [DecidableEq A] (hk : 1 ≤ k) (hs : ∀ a : A, #(u a) = k)
    (hT : surplus u k q T) {a : A}
    (hE : ∀ x ∈ u a, ∀ y ∈ u a, y ∈ ball u T x (q*k) → y = x) :
    surplus u k q (insert a T) := by
  intro R hR hm hn
  by_cases ha : a ∈ R
  · have hh := apart_surplus u (fun b => (hs b).le) hT hE
      (R.erase a) (fun _ hx => (mem_insert.mp (hR (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1) ((card_erase_le).trans hm)
    have eu : R.biUnion u = u a ∪ (((R.erase a).biUnion u) \ u a) := by
      rw [union_sdiff_self_eq_union, ← biUnion_insert, insert_erase ha]
    rw [eu, card_union_of_disjoint disjoint_sdiff_self_right, hs,
      ← card_erase_add_one ha, Nat.mul_add, Nat.mul_one]
    omega
  · exact hT R (fun x hx => (mem_insert.mp (hR hx)).resolve_left
      (fun e => ha (e ▸ hx))) hm hn

end PathSpan

/- ## Choosing a low-degree position in each part -/

open Finset
open scoped Classical
namespace PathSpan

variable {A P : Type} (u : A → Finset P)
theorem neighbor_ball {T : Finset A} {x y : P} {a : A}
    (ha : a ∈ T) (hx : x ∈ u a) (hy : y ∈ u a) (n : ℕ) :
    ball u T x n ⊆ ball u T y (n+1) := by
  induction n with
  | zero =>
    rw [ball, singleton_subset_iff, ball]
    exact mem_union_right _ (mem_biUnion.mpr ⟨y, self_ball u T y 0,
      mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, hy⟩, hx⟩⟩)
  | succ n ih =>
    change grow u T (ball u T x n) ⊆ grow u T (ball u T y (n+1))
    unfold grow
    exact union_subset_union ih (biUnion_subset_biUnion_of_subset_left _ ih)

theorem ball_rev {T : Finset A} {x y : P} {n : ℕ}
    (h : x ∈ ball u T y n) : y ∈ ball u T x n := by
  induction n generalizing x with
  | zero => simpa [ball, eq_comm] using h
  | succ n ih =>
    rw [ball, grow] at h
    rcases mem_union.mp h with hm|hm
    · exact self_grow u T _ (ih hm)
    obtain ⟨z, hz, h⟩ := mem_biUnion.mp hm
    obtain ⟨a, ha, hx⟩ := mem_biUnion.mp h
    obtain ⟨ha', hz'⟩ := mem_filter.mp ha
    exact neighbor_ball u ha' hz' hx n (ih hz)

variable {I : Type} {L k D n : ℕ}

theorem fresh_point {T : Finset A} (f : A → I → Fin L) (i : I)
    (hm : 2 * #T < D * L)
    (B : Finset (I × Fin L)) (hb : 2 * #B ≤ L) :
    ∃ x : Fin L, (i,x) ∉ B ∧ #(T.filter (fun a => f a i = x)) < D := by
  let U := univ.filter fun x : Fin L => (i,x) ∉ B
  have hcc : L ≤ #U + #B := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
      (p := fun x => (i,x) ∈ B)
    have h' : #(univ.filter fun x : Fin L => (i,x) ∈ B) ≤ #B :=
      card_le_card_of_injOn (fun x => (i,x)) (by intro x hx; exact (mem_filter.mp hx).2)
        (by intro x _ y _ he; exact congrArg Prod.snd he)
    rw [card_univ, Fintype.card_fin] at h
    change _ ≤ #(univ.filter fun x : Fin L => (i,x) ∉ B) + _
    omega
  by_contra! hn
  have main : #U * D ≤ #T := by
    calc
      _ = ∑ _x ∈ U, D := by simp
      _ ≤ ∑ x ∈ U, #(T.filter fun a => f a i = x) :=
        sum_le_sum fun x hx => hn x (mem_filter.mp hx).2
      _ = #(U.biUnion fun x => T.filter fun a => f a i = x) := by
        symm
        apply card_biUnion
        intro x _ y _ hne
        exact disjoint_left.mpr fun a hx hy =>
          hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
      _ ≤ #T := card_le_card (biUnion_subset.mpr (fun _ _ => filter_subset _ _))
  have haux : L ≤ 2*#U := by omega
  have hmul := Nat.mul_le_mul_left D haux
  rw [show D*(2*#U) = 2*(#U*D) by ring] at hmul
  omega

variable [Fintype I]

def row (f : I → Fin L) : Finset (I × Fin L) :=
  univ.image fun i => (i,f i)

@[simp] theorem mem_row {i : I} {x : Fin L} {f : I → Fin L} :
    (i,x) ∈ row f ↔ f i = x := by simp [row]

@[simp] theorem card_row (f : I → Fin L) : #(row f) = Fintype.card I := by
  unfold row
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_univ]

theorem choose_row {T : Finset A} (f : A → I → Fin L)
    (hm : 2 * #T < D * L)
    (hd : ∀ x, #(inc (fun a => row (f a)) T x) ≤ D)
    (hl : 2 * (Fintype.card I * (1 + D*Fintype.card I)^n) ≤ L) :
    ∃ g : I → Fin L, (∀ x ∈ row g, #(inc (fun a => row (f a)) T x) < D) ∧
      ∀ x ∈ row g, ∀ y ∈ row g, y ∈ ball (fun a => row (f a)) T x n → y = x := by
  let w := fun a => row (f a)
  suffices ∀ S : Finset I, ∃ g : I → Fin L,
      (∀ i ∈ S, #(inc w T (i,g i)) < D) ∧
      (∀ i ∈ S, ∀ j ∈ S, (j,g j) ∈ ball w T (i,g i) n → i = j) by
    obtain ⟨g, h₁, h₂⟩ := this univ
    refine ⟨g, ?_, ?_⟩
    · rintro ⟨i,x⟩ hx
      rw [← mem_row.mp hx]
      exact h₁ i (mem_univ _)
    · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy
      rw [← mem_row.mp hx, ← mem_row.mp hy]
      intro h
      rw [h₂ i (mem_univ _) j (mem_univ _) h]
  intro S
  have hpos : 0 < L := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hm
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hpos⟩, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g, hdg, hgg⟩ := ih
    let B := S.biUnion fun j => ball w T (j,g j) n
    have hb : 2 * #B ≤ L := by
      apply le_trans _ hl
      apply Nat.mul_le_mul_left
      apply le_trans card_biUnion_le
      have h := sum_le_sum (s := S) (fun j _ =>
        card_ball w (fun a => (card_row (f a)).le) hd (j, g j) n)
      simp at h
      exact h.trans (Nat.mul_le_mul_right _ (card_le_univ S))
    obtain ⟨x, hx, hx'⟩ := fresh_point f i hm B hb
    have fresh : ∀ j ∈ S, (i,x) ∉ ball w T (j,g j) n :=
      fun j hj he => hx (mem_biUnion.mpr ⟨j,hj,he⟩)
    refine ⟨Function.update g i x, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · simpa [inc, w] using hx'
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
        exact hdg j h
    · intro j hj l hl'
      rcases mem_insert.mp hj with rfl|h
      · rw [Function.update_self]
        rcases mem_insert.mp hl' with rfl|h'
        · exact fun _ => rfl
        · rw [Function.update_of_ne (show l ≠ j from fun e => hi (e ▸ h'))]
          exact fun hh => (fresh l h' (ball_rev w hh)).elim
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
        rcases mem_insert.mp hl' with rfl|h'
        · rw [Function.update_self]
          exact fun hh => (fresh j h hh).elim
        · rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ h'))]
          exact hgg j h l h'

end PathSpan

/- ## Covering all labelings by a greedy argument -/

open Finset
open scoped Classical
namespace PathSpan

/-- Abstract greedy covering. If in a single step we can remove a fraction
at least 1/a of the remaining assignments, then a steps at least halve them. -/
theorem greedy_cover {A : Type} (good : Finset A → Prop) (w : Finset A → ℕ)
    (a b : ℕ) (ha : 0 < a) (he : good ∅) (hb : w ∅ < 2^b)
    (step : ∀ T, good T → #T < b*a →
      ∃ R, good R ∧ #R ≤ #T+1 ∧ w R+a*w R ≤ a*w T) :
    ∃ R, good R ∧ w R = 0 := by
  have many (T) (ht : good T) (m : ℕ) (hm : #T+m ≤ b*a) :
      ∃ R, good R ∧ #R ≤ #T+m ∧ (m+a)*w R ≤ a*w T := by
    induction m with
    | zero => exact ⟨T, ht, by simp⟩
    | succ m ih =>
      obtain ⟨U, hu, hu', hu''⟩ := ih (by omega)
      obtain ⟨R, hr, hr', hr''⟩ := step _ hu (by omega)
      refine ⟨R, hr, by omega, ?_⟩
      have hle : w R ≤ w U := Nat.le_of_mul_le_mul_left
        (show a*w R ≤ a*w U by omega) ha
      rw [Nat.add_mul] at hu''
      rw [Nat.add_mul, Nat.succ_mul]
      have := Nat.mul_le_mul_left m hle
      omega
  have iter (j : ℕ) (hj : j ≤ b) :
      ∃ R, good R ∧ #R ≤ j*a ∧ 2^j*w R ≤ w ∅ := by
    induction j with
    | zero => exact ⟨∅, he, by simp⟩
    | succ j ih =>
      obtain ⟨U, hu, hu', hu''⟩ := ih (by omega)
      have ht := Nat.mul_le_mul_right a hj
      rw [Nat.succ_mul] at ht
      obtain ⟨R, hr, hr', hr''⟩ := many U hu a (by omega)
      refine ⟨R, hr, by rw [Nat.succ_mul]; omega, ?_⟩
      rw [show (a+a)*w R = a*(2*w R) by ring] at hr''
      rw [pow_succ, Nat.mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left hr'' ha)) hu''
  obtain ⟨R, hr, _, h⟩ := iter b le_rfl
  refine ⟨R, hr, ?_⟩
  by_contra! hn
  have := Nat.mul_le_mul_left (2^b) (show 1 ≤ w R by omega)
  rw [Nat.mul_one] at this
  omega

theorem heavy {V B : Type} [Fintype B] [Nonempty B] [DecidableEq B]
    (S : Finset V) (f : V → B) :
    ∃ z, #S ≤ Fintype.card B * #(S.filter fun x => f x = z) := by
  let N := Fintype.card B
  have hn : 0 < N := Fintype.card_pos
  by_cases hs : #S = 0
  · exact ⟨Classical.arbitrary B, by simp [hs]⟩
  have h : #(univ : Finset B)*((#S-1)/N) < #S := by
    rw [card_univ]
    have := Nat.mul_div_le (#S-1) N
    change N * _ < _
    omega
  obtain ⟨z, _, hz⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := f) (fun _ _ => mem_univ _) h
  have h' := (Nat.div_lt_iff_lt_mul hn).mp hz
  exact ⟨z, by rw [Nat.mul_comm]; change _ ≤ _ * N; omega⟩

variable {I B : Type} [Fintype I] [Fintype B] {L : ℕ}
abbrev Test (I B : Type) (L : ℕ) := (I → Fin L) × (I → B)

def scope (e : Test I B L) := row e.1

def misses (T : Finset (Test I B L)) : Finset (I × Fin L → B) :=
  univ.filter fun g => ∀ e ∈ T, (fun i => g (i,e.1 i)) ≠ e.2

theorem shrink [Nonempty B] (T : Finset (Test I B L)) (v : I → Fin L) :
    ∃ lab : I → B, #(misses (insert (v,lab) T)) +
      Fintype.card (I → B)*#(misses (insert (v,lab) T)) ≤
      Fintype.card (I → B)*#(misses T) := by
  let f := fun g : I × Fin L → B => fun i => g (i, v i)
  obtain ⟨lab, h⟩ := heavy (misses T) f
  have eq : misses (insert (v,lab) T) =
      (misses T).filter (fun g => ¬f g = lab) := by
    ext g
    simp [misses, f, and_comm]
  refine ⟨lab, ?_⟩
  rw [eq]
  have hs := card_filter_add_card_filter_not (s := misses T) (p := fun g => f g = lab)
  have hm := congrArg (fun x => Fintype.card (I → B)*x) hs
  rw [Nat.mul_add] at hm
  exact le_trans (Nat.add_le_add_right ((card_le_card (filter_subset _ _)).trans h) _)
    (le_of_eq hm)

end PathSpan

/- ## Choosing the parameters and building the family -/

open Finset
open scoped Classical
namespace PathSpan

variable {I B : Type} [Fintype I] [Fintype B] [Nonempty B]
  {L : ℕ}

set_option maxHeartbeats 500000 in
theorem cover (I B : Type) [Fintype I] [Fintype B] [Nonempty I] [Nonempty B]
    (q : ℕ) :
    ∃ (L : ℕ) (T : Finset (Test I B L)),
      surplus scope (Fintype.card I) q T ∧
      ∀ g : I × Fin L → B, ∃ e ∈ T, ∀ i : I, g (i,e.1 i) = e.2 i := by
  let k := Fintype.card I
  let b := Fintype.card B
  let a := Fintype.card (I → B)
  let D := 2*(b*k*a)
  let M := 2*(k*(1+D*k)^(q*k)) + 1
  have hk : 1 ≤ k := Fintype.card_pos
  have ha : 0 < a := Fintype.card_pos
  have hM : 0 < M := Nat.succ_pos _
  let good := fun T : Finset (Test I B M) =>
    surplus scope k q T ∧ ∀ x, #(inc scope T x) ≤ D
  have ini : good ∅ := by
    constructor
    · intro R hR _ hn
      have := subset_empty.mp hR
      exact (hn.ne_empty this).elim
    · simp [inc]
  have size : #(misses (∅ : Finset (Test I B M))) < 2^(b*k*M) := by
    simp only [misses, notMem_empty, IsEmpty.forall_iff, implies_true,
      filter_true, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    change b^(k*M) < _
    rw [Nat.mul_assoc, pow_mul 2]
    exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by exact (Nat.mul_pos hk hM).ne')
  have step : ∀ T, good T → #T < b*k*M*a →
      ∃ R, good R ∧ #R ≤ #T+1 ∧ #(misses R)+a*#(misses R) ≤ a*#(misses T) := by
    intro T hT hm
    have hbound : 2 * #T < D * M := by
      dsimp only [D]
      rw [show 2*(b*k*a)*M = 2*(b*k*M*a) by ring]
      exact Nat.mul_lt_mul_of_pos_left hm (by decide)
    obtain ⟨v, hd, hs⟩ := choose_row (T := T) (n := q*k)
      (fun x : Test I B M => x.1) hbound hT.2 (by exact Nat.le_succ _)
    obtain ⟨f,hf⟩ := shrink T v
    refine ⟨insert (v,f) T, ⟨insert_surplus (a := (v,f)) scope hk (fun e => card_row e.1) hT.1 hs,
      ?_⟩, card_insert_le _ _, hf⟩
    intro x
    unfold inc
    rw [filter_insert]
    split
    next hx => exact le_trans (card_insert_le _ _) (hd _ hx)
    next => exact hT.2 x
  obtain ⟨T, ht, hu⟩ := greedy_cover good (fun R => #(misses R)) a _ ha ini size step
  refine ⟨M, T, ht.1, ?_⟩
  intro g
  by_contra! h
  have hh : g ∈ misses T := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro e he heq
    obtain ⟨i, hi⟩ := h e he
    exact hi (congrFun heq i)
  exact (card_pos.mpr ⟨g,hh⟩).ne' hu

end PathSpan

/- ## Hall's theorem for the marked tests -/

open Finset
open scoped Classical
namespace PathSpan

variable {I B : Type} [Fintype I] [Nonempty I] [Nonempty B] {L q : ℕ}

/-- Most requests on any small set of tests can be honored simultaneously. -/
theorem allocate {T R : Finset (Test I B L)}
    (hT : surplus scope (Fintype.card I) q T) (hR : R ⊆ T) (hr : #R ≤ q) :
    ∃ z : I × Fin L → B, ∀ e ∈ R,
      ∃ i₀ : I, ∀ i ≠ i₀, z (i, e.1 i) = e.2 i := by
  let _ : DecidableEq (I × Fin L) := fun a b => Classical.propDecidable (a = b)
  let b := Fintype.card I - 1
  let slots := fun t : R × Fin b => scope t.1.val
  have hall : ∀ S : Finset (R × Fin b), #S ≤ #(S.biUnion slots) := by
    intro S
    let W := S.image (fun t => t.1.val)
    have sub : W ⊆ R := by
      intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.mp he
      exact t.1.property
    have h1 : #S ≤ b * #W := by
      rw [show b * #W = #(W ×ˢ (univ : Finset (Fin b))) by simp [Nat.mul_comm]]
      apply card_le_card_of_injOn (fun t => (t.1.val, t.2))
      · exact fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, mem_univ _⟩
      · intro x _ y _ he
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        exact Prod.ext (Subtype.ext h1) h2
    have h2 : b * #W ≤ #(W.biUnion scope) := by
      rcases W.eq_empty_or_nonempty with h|h
      · simp [h]
      · exact Nat.le_of_succ_le (hT W (Subset.trans sub hR) ((card_le_card sub).trans hr) h)
    refine h1.trans (h2.trans (card_le_card ?_))
    intro y hy
    obtain ⟨e,he,hy⟩ := mem_biUnion.mp hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨t,ht,hy⟩
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  let val := fun t : R × Fin b => t.1.val.2 (f t).1
  let z := Function.extend f val (fun _ => Classical.arbitrary B)
  refine ⟨z, ?_⟩
  intro e he
  let v : R := ⟨e,he⟩
  let im := univ.image (fun j : Fin b => f (v,j))
  have hi : im ⊆ scope e := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact hs (v,j)
  have hc : #im = b := by
    dsimp [im]
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    exact fun x y h => congrArg Prod.snd (hf h)
  have hcard : #(scope e \ im) = 1 := by
    rw [card_sdiff_of_subset hi, hc]
    have := Fintype.card_pos (α := I)
    have heq : #(scope e) = Fintype.card I := card_row _
    dsimp [b]
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hcard
  refine ⟨x.1, ?_⟩
  intro i hix
  have zmem : (i, e.1 i) ∈ im := by
    by_contra h
    have hi' : (i,e.1 i) ∈ scope e \ im := mem_sdiff.mpr ⟨mem_row.mpr rfl,h⟩
    rw [hx, mem_singleton] at hi'
    exact hix (congrArg Prod.fst hi')
  obtain ⟨j, _, hj⟩ := mem_image.mp zmem
  change f (v,j) = _ at hj
  exact calc
    _ = z (f (v,j)) := congrArg z hj.symm
    _ = val (v,j) := hf.extend_apply _ _ _
    _ = e.2 i := congrArg e.2 (congrArg Prod.fst hj)

end PathSpan

/- ## The finite test system used in the graph construction -/

open Finset
open scoped Classical
namespace PathSpan

structure Schedule (I B P E : Type) (q : ℕ) where
  pos : E → I → P
  part : P → I
  want : E → I → B
  same : ∀ e i, part (pos e i) = i
  complete : ∀ g : P → B, ∃ e, ∀ i, g (pos e i) = want e i
  reserve : ∀ R : Finset E, #R ≤ q →
    ∃ z : P → B, ∀ e ∈ R, ∃ i₀, ∀ i ≠ i₀, z (pos e i) = want e i

theorem exist_schedule (I B : Type) [Fintype I] [Fintype B] [Nonempty I] [Nonempty B] (q : ℕ) :
    ∃ (P E : Type) (_ : Fintype P) (_ : Fintype E), Nonempty (Schedule I B P E q) := by
  obtain ⟨L,T,hT,hc⟩ := cover I B q
  refine ⟨I × Fin L, T, inferInstance, inferInstance, ⟨
    fun e i => (i,e.1.1 i), Prod.fst, fun e => e.1.2, fun _ _ => rfl, ?_, ?_⟩⟩
  · intro g
    obtain ⟨e,he,hf⟩ := hc g
    exact ⟨⟨e,he⟩,hf⟩
  · intro R hr
    let U := R.image Subtype.val
    have hu : U ⊆ T := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := mem_image.mp hx
      exact t.property
    obtain ⟨f,hf⟩ := allocate hT hu (card_image_le.trans hr)
    exact ⟨f,fun e he => hf e.val (mem_image_of_mem _ he)⟩

end PathSpan

/- ## The graph of prefix choices -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

/-- Sibling contexts, core vertices and terminal vertices. We allow extra
padding in contexts. Noncanonical sibling copies have no terminal neighbors. -/
abbrev Ctx (P V : Type) := P × (P → V)
abbrev Tree (P V E : Type) := (Ctx P V × V) ⊕ ((P → V) × E)
variable {P V E : Type} [LinearOrder P] [Inhabited V]

def key (f : P → V) (i : P) : Ctx P V :=
  (i, fun j => if j < i then f j else default)

@[simp] theorem key_level (f : P → V) (i : P) : (key f i).1 = i := rfl

theorem key_inside {i j : P} (h : i < j) (f : P → V) :
    key (key f j).2 i = key f i ∧ (key f j).2 i = f i := by
  refine ⟨Prod.ext rfl ?_, if_pos h⟩
  funext a
  by_cases ha : a < i
  · simp [key, ha, ha.trans h]
  · simp [key, ha]

variable (H : SimpleGraph V) (link : (P → V) → E → P → Prop)

def ties (c : Ctx P V) (v : V) (f : P → V) (e : E) : Prop :=
  key f c.1 = c ∧ f c.1 = v ∧ link f e c.1

def branchRel : Tree P V E → Tree P V E → Prop
  | .inl (c,v), .inl (d,w) => c = d ∧ H.Adj v w
  | .inl (c,v), .inr (f,e) => ties link c v f e
  | .inr (f,e), .inl (c,v) => ties link c v f e
  | .inr _, .inr _ => False

def branch : SimpleGraph (Tree P V E) where
  Adj := branchRel H link
  symm := by
    constructor
    rintro (⟨c,v⟩|⟨f,e⟩) (⟨d,w⟩|⟨g,t⟩) h
    · exact And.intro h.1.symm h.2.symm
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    rintro (⟨c,v⟩|⟨f,e⟩) h
    · exact H.loopless.irrefl _ h.2
    · exact h

def below (c : Ctx P V) (v : V) : Tree P V E → Prop
  | .inl (d,_) => c.1 < d.1 ∧ key d.2 c.1 = c ∧ d.2 c.1 = v
  | .inr (f,_) => key f c.1 = c ∧ f c.1 = v

theorem below_unique {c : Ctx P V} {v w : V} {x : Tree P V E}
    (hv : below c v x) (hw : below c w x) : v = w := by
  rcases x with ⟨d,u⟩|⟨f,e⟩
  · exact hv.2.2.symm.trans hw.2.2
  · exact hv.2.symm.trans hw.2

/-- A descendant can leave its region only at its owner or in the old prefix. -/
theorem exit_below {c : Ctx P V} {v : V} {x y : Tree P V E}
    (hx : below c v x) (hxy : (branch H link).Adj x y) :
    below c v y ∨ y = .inl (c,v) ∨
      ∃ i : P, y = .inl (key c.2 i, c.2 i) := by
  rcases x with ⟨d,w⟩|⟨f,e⟩ <;> rcases y with ⟨a,u⟩|⟨g,t⟩
  · have ha : d = a := hxy.1
    subst a
    exact Or.inl hx
  · have h1 := key_inside (show c.1 < d.1 from hx.1) g
    have h2 : key g d.1 = d := hxy.1
    rw [h2] at h1
    exact Or.inl ⟨h1.1.symm.trans hx.2.1, h1.2.symm.trans hx.2.2⟩
  · obtain ⟨ha, hu, _⟩ := (show ties link a u f e from hxy)
    have hca : key f c.1 = c := hx.1
    rcases lt_trichotomy c.1 a.1 with h|h|h
    · have h1 := key_inside h f
      rw [ha] at h1
      exact Or.inl ⟨h, h1.1.trans hx.1, h1.2.trans hx.2⟩
    · right; left
      rw [← h] at ha hu
      exact congrArg Sum.inl (Prod.ext (ha.symm.trans hca) (hu.symm.trans hx.2))
    · have h1 := key_inside h f
      rw [hca] at h1
      exact Or.inr (Or.inr ⟨a.1, congrArg Sum.inl
        (Prod.ext (h1.1.trans ha).symm (h1.2.trans hu).symm)⟩)
  · exact False.elim hxy

theorem neighbor_copy {c : Ctx P V} {v : V} {x : Tree P V E}
    (h : (branch H link).Adj (.inl (c,v)) x) :
    (∃ w : V, x = .inl (c,w) ∧ H.Adj v w) ∨ below c v x := by
  rcases x with ⟨d,u⟩|⟨f,e⟩
  · exact Or.inl ⟨u, by rw [show c = d from h.1], h.2⟩
  · exact Or.inr ⟨h.1,h.2.1⟩

end PathSpan

/- ## Exceptional ranks and the number of visited descendant regions -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

/-- A numbering with at most p exceptional ranks. Away from these exceptions
every vertex has neighbors with the preceding and following ranks. In particular
a union of m disjoint paths has such a numbering with p = 2m. -/
def Trace {V : Type} (G : SimpleGraph V) (p : ℕ) (X : Finset V) : Prop :=
  ∃ (r : V → ℕ) (B : Finset ℕ), Set.InjOn r ↑X ∧ #B ≤ p ∧
    ∀ x ∈ X, r x ∉ B →
      (∃ a ∈ X, G.Adj x a ∧ r a+1 = r x) ∧
      (∃ b ∈ X, G.Adj x b ∧ r x+1 = r b)

variable {P V E : Type} [LinearOrder P] [Inhabited V] [Fintype V]
  (H : SimpleGraph V) (link : (P → V) → E → P → Prop)

def slice (X : Finset (Tree P V E)) (c : Ctx P V) : Finset V :=
  univ.filter fun v => Sum.inl (c,v) ∈ X

omit [Inhabited V] in
@[simp] theorem mem_slice {X : Finset (Tree P V E)} {c : Ctx P V} {v : V} :
    v ∈ slice X c ↔ Sum.inl (c,v) ∈ X := by simp [slice]

omit [Inhabited V] in
theorem card_slice (X : Finset (Tree P V E)) (c : Ctx P V) :
    #(slice X c) ≤ #X :=
  card_le_card_of_injOn (fun v => Sum.inl (c,v)) (fun _ => mem_slice.mp)
    (fun _ _ _ _ he => (Prod.mk.inj (Sum.inl.inj he)).2)

def live (X : Finset (Tree P V E)) (c : Ctx P V) : Finset V :=
  univ.filter fun v => ∃ x ∈ X, below c v x

@[simp] theorem mem_live {X : Finset (Tree P V E)} {c : Ctx P V} {v : V} :
    v ∈ live X c ↔ ∃ x ∈ X, below c v x := by simp [live]

/-- Each visited strict descendant region uses a distinct exceptional rank
after the old prefix has been cut. Otherwise its two extreme ranks would
both have to exit through a single vertex in opposite directions. -/
theorem bounds_live [Fintype P] {p : ℕ} {X : Finset (Tree P V E)}
    (h : Trace (branch H link) p X) (c : Ctx P V) :
    #(live X c) ≤ p + Fintype.card P + Fintype.card P := by
  obtain ⟨r,B,hr,hb,ht⟩ := h
  let a := fun i : P => r (.inl (key c.2 i,c.2 i))
  let M := B ∪ univ.image (fun i => a i + 1) ∪ univ.image (fun i => a i - 1)
  have aux (v : V) (hv : v ∈ live X c) :
      ∃ x ∈ X, below c v x ∧ r x ∈ M := by
    let S := X.filter (below c v)
    obtain ⟨x,hx,hvx⟩ := mem_live.mp hv
    have hn : S.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
    obtain ⟨l,hl,hmin⟩ := exists_min_image S r hn
    obtain ⟨b,hd,hmax⟩ := exists_max_image S r hn
    obtain ⟨hlx,hlv⟩ := mem_filter.mp hl
    obtain ⟨hbx,hbv⟩ := mem_filter.mp hd
    by_cases hlo : r l ∈ M
    · exact ⟨l,hlx,hlv,hlo⟩
    by_cases hhi : r b ∈ M
    · exact ⟨b,hbx,hbv,hhi⟩
    have sub : B ⊆ M := Subset.trans subset_union_left subset_union_left
    obtain ⟨u, hu, hlu, hu'⟩ := (ht l hlx (fun e => hlo (sub e))).1
    obtain ⟨w, hw, hbw, hw'⟩ := (ht b hbx (fun e => hhi (sub e))).2
    have he : u = .inl (c,v) := by
      rcases exit_below H link hlv hlu with hd|he|⟨i,hi⟩
      · have := hmin u (mem_filter.mpr ⟨hu,hd⟩)
        omega
      · exact he
      · exact (hlo (mem_union_left _ (mem_union_right _
          (mem_image.mpr ⟨i,mem_univ _,by rw [← hu', hi]⟩)))).elim
    have hf : w = .inl (c,v) := by
      rcases exit_below H link hbv hbw with hd|he|⟨i,hi⟩
      · have := hmax w (mem_filter.mpr ⟨hw,hd⟩)
        omega
      · exact he
      · have hei : a i = r w := (congrArg r hi).symm
        exact (hhi (mem_union_right _
          (mem_image.mpr ⟨i,mem_univ _,by rw [hei]; omega⟩))).elim
    have := hmin b hd
    rw [he] at hu'
    rw [hf] at hw'
    omega
  let _ : Nonempty (Tree P V E) := ⟨.inl (c, default)⟩
  choose! f hfX hfV hfM using aux
  have hin : #(live X c) ≤ #M := by
    apply card_le_card_of_injOn (fun v => r (f v))
    · exact fun v hv => hfM v hv
    · intro v hv w hw he
      have h₁ := hfV v hv
      have h₂ := hfV w hw
      have hh := hr (hfX v hv) (hfX w hw) he
      rw [hh] at h₁
      exact below_unique h₁ h₂
  exact hin.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hb (card_image_le.trans (card_univ.le))))
    (card_image_le.trans (card_univ.le))))

end PathSpan

/- ## Restricting a path numbering to a sibling graph -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {P V E : Type} [LinearOrder P] [Inhabited V] [Fintype V]
  (H : SimpleGraph V) (link : (P → V) → E → P → Prop)

theorem trace_slice [Fintype P] {p : ℕ} {X : Finset (Tree P V E)}
    (h : Trace (branch H link) p X) (c : Ctx P V) :
    Trace H (p + (p + Fintype.card P + Fintype.card P)) (slice X c) := by
  have hbnd := bounds_live H link h c
  obtain ⟨r,B,hr,hb,ht⟩ := h
  let f := fun v : V => r (.inl (c,v))
  refine ⟨f, B ∪ (live X c).image f, ?_, ?_, ?_⟩
  · intro v hv w hw he
    exact (Prod.mk.inj (Sum.inl.inj (hr (mem_slice.mp hv) (mem_slice.mp hw) he))).2
  · exact (card_union_le _ _).trans (Nat.add_le_add hb (card_image_le.trans hbnd))
  intro v hv he
  have proj : ∀ y ∈ X, (branch H link).Adj (.inl (c,v)) y →
      ∃ w ∈ slice X c, H.Adj v w ∧ f w = r y := by
    intro y hy ha
    rcases neighbor_copy H link ha with ⟨w,rfl,had⟩|hd
    · exact ⟨w,mem_slice.mpr hy,had,rfl⟩
    · exact (he (mem_union_right _ (mem_image_of_mem _
        (mem_live.mpr ⟨y,hy,hd⟩)))).elim
  obtain ⟨⟨a,ha,had,ha'⟩, b,hb,hbd,hb'⟩ := ht _ (mem_slice.mp hv)
    (fun hh => he (mem_union_left _ hh))
  obtain ⟨u,hu,hvu,hru⟩ := proj _ ha had
  obtain ⟨w,hw,hvw,hrw⟩ := proj _ hb hbd
  exact ⟨⟨u,hu,hvu,by rw [hru]; exact ha'⟩,w,hw,hvw,by rw [hrw]; exact hb'⟩

end PathSpan

/- ## Forcing a branch that sees every color -/

open Finset SimpleGraph
open scoped Classical
namespace PathSpan

def Resists {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ c : V → ℕ, (∀ v, c v < k) → (∀ x y, G.Adj x y → c x ≠ c y) → False

variable {V B P E I : Type} {k q : ℕ}

theorem hits {H : SimpleGraph V} (hH : Resists H k)
    (c : V → ℕ) (hh : ∀ v, c v < k+1)
    (hp : ∀ x y, H.Adj x y → c x ≠ c y) (i : Fin (k+1)) :
    ∃ x, c x = i.val := by
  by_contra! hn
  apply hH (fun x => if c x < i.val then c x else c x - 1)
  · intro x
    have := hn x
    have := hh x
    split <;> omega
  · intro x y h
    have := hp x y h
    have hx := hn x
    have hy := hn y
    split <;> split <;> omega

namespace Schedule

variable (D : Schedule I B P E q) (lab : V → B)
def matchLink (f : P → V) (e : E) (i : P) : Prop :=
  (∀ j, lab (f (D.pos e j)) = D.want e j) ∧ D.pos e (D.part i) = i

def tag : Tree P V E → (I × B) ⊕ Unit
  | .inl (c,v) => .inl (D.part c.1, lab v)
  | .inr _ => .inr ()

variable [LinearOrder P] [Inhabited V]

theorem pick_branch [Fintype P]
    (c : Ctx P V → V → ℕ) (g : P → ℕ)
    (h : ∀ i : P, ∀ f : P → V, ∃ v, c (key f i) v = g i) :
    ∃ f : P → V, ∀ i, c (key f i) (f i) = g i := by
  suffices ∀ S : Finset P, ∃ f : P → V, ∀ i ∈ S, c (key f i) (f i) = g i by
    obtain ⟨f,hf⟩ := this univ
    exact ⟨f, fun i => hf i (mem_univ i)⟩
  intro S
  induction S using strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · exact ⟨default,by simp [hs]⟩
    obtain ⟨i,hi,hmax⟩ := exists_max_image S id hs
    obtain ⟨f,hf⟩ := ih _ (erase_ssubset hi)
    obtain ⟨v,hv⟩ := h i f
    refine ⟨Function.update f i v, ?_⟩
    intro j hj
    have hji : j ≤ i := hmax j hj
    have he : key (Function.update f i v) j = key f j := by
      refine Prod.ext rfl ?_
      funext t
      by_cases ht : t < j
      · simp [key, ht, (ht.trans_le hji).ne]
      · simp [key, ht]
    rw [he]
    by_cases heq : j = i
    · subst j
      rw [Function.update_self]
      exact hv
    rw [Function.update_of_ne heq]
    exact hf j (mem_erase.mpr ⟨heq,hj⟩)

theorem resists [Fintype P] (D : Schedule (Fin (k+1)) B P E q)
    (lab : V → B) {H : SimpleGraph V} (hH : Resists H k) :
    Resists (branch H (D.matchLink lab)) (k+1) := by
  intro c hc hp
  let d := fun t : Ctx P V => fun x : V => c (.inl (t,x))
  obtain ⟨f,hf⟩ := pick_branch d (fun i : P => (D.part i).val)
    (fun i g => hits hH _ (fun x => hc _) (fun x y hxy => hp _ _
      (show (branch H (D.matchLink lab)).Adj (.inl (key g i,x)) (.inl (key g i,y))
        from And.intro rfl hxy)) (D.part i))
  obtain ⟨e,he⟩ := D.complete (fun i => lab (f i))
  let j : Fin (k+1) := ⟨c (.inr (f,e)),hc _⟩
  have h := hf (D.pos e j)
  rw [D.same] at h
  exact hp (.inl (key f (D.pos e j), f (D.pos e j))) (.inr (f,e))
    (show ties (D.matchLink lab) _ _ _ _ from
      ⟨rfl,rfl,he,by rw [key_level, D.same]⟩) h

end Schedule

end PathSpan

/- ## Extending the local coloring while reserving colors -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

/-- Colors in 0..5 suffice. A small marked set avoids 5, and the
specified label on that marked set is confined to the pair 0,1. -/
def Flexible {V B : Type} (G : SimpleGraph V) (lab : V → B) (p q : ℕ) : Prop :=
  ∀ (X Y : Finset V), Trace G p X → #Y ≤ q → ∀ j : B,
    ∃ c : V → ℕ, (∀ x ∈ X, c x < 6) ∧
      (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c x ≠ c y) ∧
      (∀ x ∈ X, x ∈ Y → c x < 5 ∧ (lab x = j → c x < 2))

variable {V B P E I : Type} {p q : ℕ}

namespace Schedule

def pick (tag : (I × B) ⊕ Unit) (i : I) (b : B) :=
  match tag with
  | .inl (t,j) => if i = t then j else b
  | .inr _ => b

def perm (tag : (I × B) ⊕ Unit) (x : ℕ) :=
  match tag with
  | .inl _ => x
  | .inr _ => if x < 2 then x+2 else if x < 4 then x-2 else x

theorem perm_inj (t : (I × B) ⊕ Unit) : Function.Injective (perm t) := by
  intro x y h
  cases t with
  | inl => exact h
  | inr => simp only [perm] at h; split_ifs at h <;> omega

theorem perm_six (t : (I × B) ⊕ Unit) {x : ℕ} (h : x < 6) : perm t x < 6 := by
  cases t with
  | inl => exact h
  | inr => simp only [perm]; split_ifs <;> omega

theorem perm_five (t : (I × B) ⊕ Unit) {x : ℕ} (h : x < 5) : perm t x < 5 := by
  cases t with
  | inl => exact h
  | inr => simp only [perm]; split_ifs <;> omega

/-- For a marked terminal, one exception comes from the allocation and at
most one more from honoring the specified label. -/
theorem terminal_color (t : (I × B) ⊕ Unit) (b : I → B) (d : I → ℕ)
    (active : I → Prop) (j : I) (h : ∀ i ≠ j, active i → pick t i (b i) = b i → d i < 2) :
    ∃ m : ℕ, m < 5 ∧ (t = .inr () → m < 2) ∧ ∀ i, active i → perm t (d i) ≠ m := by
  rcases t with ⟨i₀,t⟩|⟨⟩
  · have hfree : ∃ m, 2 ≤ m ∧ m < 5 ∧ d i₀ ≠ m ∧ d j ≠ m := by
      by_cases a : d i₀ ≠ 2 ∧ d j ≠ 2
      · exact ⟨2,by omega⟩
      by_cases b : d i₀ ≠ 3 ∧ d j ≠ 3
      · exact ⟨3,by omega⟩
      exact ⟨4,by omega⟩
    obtain ⟨m,hm,hu,hi,hj⟩ := hfree
    refine ⟨m,hu, by simp, ?_⟩
    intro i hac
    change d i ≠ m
    by_cases he : i = i₀
    · simpa [he] using hi
    by_cases he' : i = j
    · simpa [he'] using hj
    have := h i he' hac (by simp [pick, he])
    omega
  · obtain ⟨m,hm,he⟩ : ∃ m, m < 2 ∧ perm (.inr () : (I × B) ⊕ Unit) (d j) ≠ m := by
      by_cases he : perm (.inr () : (I × B) ⊕ Unit) (d j) = 0
      · exact ⟨1, by omega⟩
      exact ⟨0, by omega⟩
    refine ⟨m,by omega,fun _ => hm, ?_⟩
    intro i hac
    by_cases he' : i = j
    · simpa [he'] using he
    have ha := h i he' hac rfl
    simp only [perm, if_pos ha]
    omega

def price (P : Type) [Fintype P] (p : ℕ) := p + Fintype.card P + Fintype.card P

variable [LinearOrder P] [Fintype P] [Fintype V] [Inhabited V]
    (D : Schedule I B P E q) (lab : V → B) {H : SimpleGraph V}

theorem paint_cores
    (hF : Flexible H lab (p + price P p) (q + price P p))
    (X Y : Finset (Tree P V E)) (hx : Trace (branch H (D.matchLink lab)) p X)
    (hy : #Y ≤ q) (t : (I × B) ⊕ Unit) (z : P → B) :
    ∃ d : Ctx P V → V → ℕ,
      ∀ c, (∀ x ∈ slice X c, d c x < 6) ∧
        (∀ x ∈ slice X c, ∀ y ∈ slice X c, H.Adj x y → d c x ≠ d c y) ∧
        ∀ x ∈ slice X c, (x ∈ slice Y c ∨ x ∈ live X c) →
          d c x < 5 ∧ (lab x = pick t (D.part c.1) (z c.1) → d c x < 2) := by
  choose d hd ha hm using fun c : Ctx P V => hF (slice X c) (slice Y c ∪ live X c)
    (trace_slice H _ hx c)
    ((card_union_le _ _).trans (Nat.add_le_add ((card_slice _ _).trans hy)
      (bounds_live H _ hx c))) (pick t (D.part c.1) (z c.1))
  exact ⟨d,fun c => ⟨hd c,ha c,fun x h₁ h₂ => hm c _ h₁ (mem_union.mpr h₂)⟩⟩

end Schedule

end PathSpan

/- ## Choosing colors at the terminals -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan.Schedule

variable {V B P E I : Type} {p q : ℕ} [LinearOrder P] [Fintype V] [Inhabited V]
  (D : Schedule I B P E q) (lab : V → B) {H : SimpleGraph V}

omit [LinearOrder P] [Fintype V] in
include lab in
theorem request (X : Finset (Tree P V E)) (hq : #X ≤ q) :
    ∃ z : P → B, ∀ (f : P → V) (e : E), Sum.inr (f,e) ∈ X →
      ∃ i₀, ∀ i ≠ i₀, z (D.pos e i) = D.want e i := by
  obtain ⟨e, _⟩ := D.complete (fun _ => lab default)
  let get : Tree P V E → E := Sum.elim (fun _ => e) Prod.snd
  obtain ⟨z,hz⟩ := D.reserve (X.image get) (card_image_le.trans hq)
  exact ⟨z,fun _ _ h => hz _ (mem_image_of_mem get h)⟩

theorem paint_leaf
    (X Y : Finset (Tree P V E)) (t : (I × B) ⊕ Unit) (z : P → B)
    (d : Ctx P V → V → ℕ)
    (hd : ∀ c, ∀ x ∈ slice X c, x ∈ live X c →
      d c x < 5 ∧ (lab x = pick t (D.part c.1) (z c.1) → d c x < 2))
    (f : P → V) (e : E)
    (hz : Sum.inr (f,e) ∈ Y → ∃ i₀, ∀ i ≠ i₀, z (D.pos e i) = D.want e i) :
    ∃ m : ℕ, m < 6 ∧
      (Sum.inr (f,e) ∈ Y → m < 5 ∧ (Sum.inr () = t → m < 2)) ∧
      (Sum.inr (f,e) ∈ X → ∀ c, ∀ x ∈ slice X c,
        ties (D.matchLink lab) c x f e → perm t (d c x) ≠ m) := by
  by_cases hy : Sum.inr (f,e) ∈ Y
  · obtain ⟨j,hj⟩ := hz hy
    let g := fun i : I => d (key f (D.pos e i)) (f (D.pos e i))
    let enabled := fun i : I => Sum.inr (f,e) ∈ X ∧
      f (D.pos e i) ∈ slice X (key f (D.pos e i)) ∧
      lab (f (D.pos e i)) = D.want e i
    have good : ∀ i ≠ j, enabled i →
        pick t i (D.want e i) = D.want e i → g i < 2 := by
      intro i hij ha hp
      obtain ⟨he,hx,hh⟩ := ha
      refine (hd _ _ hx (mem_live.mpr ⟨.inr (f,e), he, And.intro rfl rfl⟩)).2 ?_
      rw [key_level,D.same,hj i hij,hp,hh]
    obtain ⟨m,hm,hs,he⟩ := terminal_color t (D.want e) g enabled j good
    refine ⟨m, by omega,fun _ => ⟨hm,fun h => hs h.symm⟩, ?_⟩
    intro hx c x hc ht
    obtain ⟨ha,hb,hl,hi⟩ := ht
    have hi' : enabled (D.part c.1) := by
      refine ⟨hx,?_,hl _⟩
      rw [hi,ha,hb]
      exact hc
    have h := he _ hi'
    dsimp only [g] at h
    rw [hi,ha,hb] at h
    exact h
  · refine ⟨5,by decide,by simp [hy],?_⟩
    intro hf c x hx ht
    have hv := mem_live.mpr (show ∃ y ∈ X, below c x y from
      ⟨.inr (f,e),hf,And.intro ht.1 ht.2.1⟩)
    exact (perm_five t (hd c x hx hv).1).ne

end PathSpan.Schedule

/- ## Induction on the global chromatic requirement -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {V B P E I : Type} {p q : ℕ} [LinearOrder P] [Fintype P] [Fintype V] [Inhabited V]

theorem Schedule.flex (D : Schedule I B P E q) (lab : V → B) {H : SimpleGraph V}
    (hF : Flexible H lab (p + Schedule.price P p) (q + Schedule.price P p)) :
    Flexible (branch H (D.matchLink lab)) (D.tag lab) p q := by
  intro X Y hx hy t
  obtain ⟨z,hz⟩ := D.request lab Y hy
  obtain ⟨d,hd⟩ := D.paint_cores lab hF X Y hx hy t z
  choose m hm hmy hmx using fun f e =>
    D.paint_leaf lab X Y t z d (fun c v hv hl =>
      (hd c).2.2 v hv (Or.inr hl)) f e (hz f e)
  let color : Tree P V E → ℕ := Sum.elim (fun x => Schedule.perm t (d x.1 x.2))
    (fun y => m y.1 y.2)
  refine ⟨color,?_,?_,?_⟩
  · rintro (⟨c,v⟩|⟨f,e⟩) hv
    · exact Schedule.perm_six t ((hd c).1 _ (mem_slice.mpr hv))
    · exact hm f e
  · rintro (⟨c,v⟩|⟨f,e⟩) hv (⟨c',w⟩|⟨g,b⟩) hw he
    · have hc : c = c' := he.1
      subst c'
      exact fun heq => (hd c).2.1 v (mem_slice.mpr hv) w (mem_slice.mpr hw) he.2
        (Schedule.perm_inj t heq)
    · exact hmx g b hw c v (mem_slice.mpr hv) he
    · exact (hmx f e hv c' w (mem_slice.mpr hw) he).symm
    · exact False.elim he
  · rintro (⟨c,v⟩|⟨f,e⟩) hv hw
    · obtain ⟨ha,hb⟩ := (hd c).2.2 v (mem_slice.mpr hv) (Or.inl (mem_slice.mpr hw))
      refine ⟨Schedule.perm_five t ha,?_⟩
      intro ht
      subst t
      exact hb (by simp [Schedule.tag,Schedule.pick])
    · exact hmy f e hw

/-- There is a label set independent of both the path budget and the
mark budget. This order of the quantifiers makes the recursion finite. -/
def Stage (k : ℕ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B), ∀ p q : ℕ,
    ∃ (V : Type) (_ : Fintype V) (_ : Inhabited V) (H : SimpleGraph V)
      (lab : V → B), Resists H k ∧ Flexible H lab p q

theorem initial : Stage 0 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ =>
    ⟨Unit, inferInstance, inferInstance, ⊥, fun _ => (), ?_, ?_⟩⟩
  · exact fun _ hc _ => Nat.not_lt_zero _ (hc ())
  · intro X Y _ _ _
    exact ⟨fun _ => 0, fun _ _ => Nat.zero_lt_succ _, fun _ _ _ _ he => False.elim he,
      fun _ _ _ => ⟨Nat.zero_lt_succ _,fun _ => Nat.zero_lt_succ _⟩⟩

theorem step {k : ℕ} (h : Stage k) : Stage (k+1) := by
  obtain ⟨B,hB,hne,hi⟩ := h
  refine ⟨(Fin (k+1) × B) ⊕ Unit, inferInstance, inferInstance, ?_⟩
  intro p q
  obtain ⟨P,E,hP,hE,⟨D⟩⟩ := exist_schedule (Fin (k+1)) B q
  let _ := LinearOrder.lift' (Fintype.equivFin P) (Fintype.equivFin P).injective
  obtain ⟨W,hW,hI,H,lab,hH,hF⟩ := hi (p + Schedule.price P p) (q + Schedule.price P p)
  have hP' : Nonempty P :=
    ⟨D.pos (D.complete (fun _ => lab default)).choose 0⟩
  refine ⟨Tree P W E, inferInstance, ⟨.inl ((hP'.some, default),default)⟩,
    branch H (D.matchLink lab), D.tag lab, D.resists lab hH, ?_⟩
  exact D.flex lab hF

theorem stage (k : ℕ) : Stage k := by
  induction k with
  | zero => exact initial
  | succ k h => exact step h

end PathSpan

/- ## Passing to simple paths and cycles -/

open SimpleGraph Finset
open scoped Classical
namespace PathSpan

variable {V W B : Type} {G : SimpleGraph V} {H : SimpleGraph W}

theorem trace_path {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (f : V → W) (hf : Function.Injective f)
    (hom : ∀ a b, G.Adj a b → H.Adj (f a) (f b)) :
    Trace H 2 (p.support.toFinset.image f) := by
  let X := p.support.toFinset.image f
  let g := fun i : ℕ => f (p.getVert i)
  let g' := fun i : Fin (p.length+1) => g i
  have hg : Function.Injective g' := by
    intro i j he
    exact Fin.ext (hp.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) (hf he))
  let r := fun x : W => (Function.invFun g' x).val
  have left (i : ℕ) (hi : i ≤ p.length) : r (g i) = i :=
    congrArg Fin.val (Function.leftInverse_invFun hg (⟨i,by omega⟩ : Fin (p.length+1)))
  have inside (i : ℕ) : g i ∈ X :=
    mem_image_of_mem f (List.mem_toFinset.mpr (p.getVert_mem_support i))
  have right (x : W) (hx : x ∈ X) : g (r x) = x ∧ r x ≤ p.length := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
    change g (r (g i)) = g i ∧ r (g i) ≤ _
    rw [left i hi]
    exact ⟨rfl,hi⟩
  refine ⟨r,{0,p.length},?_,?_,?_⟩
  · intro x hx y hy he
    exact (right _ hx).1.symm.trans ((congrArg g he).trans (right _ hy).1)
  · exact (card_insert_le _ _).trans (by simp)
  intro x hx h
  obtain ⟨hx',hx''⟩ := right x hx
  simp only [mem_insert, mem_singleton, not_or] at h
  refine ⟨⟨g (r x - 1),inside _,?_,by rw [left _ (by omega)]; omega⟩,
    g (r x + 1),inside _,?_,(left _ (by omega)).symm⟩
  · have hh : H.Adj (g (r x-1)) (g (r x-1+1)) :=
      hom _ _ (p.adj_getVert_succ (by omega))
    rw [show r x-1+1 = r x by omega,hx'] at hh
    exact hh.symm
  · have hh : H.Adj (g (r x)) (g (r x+1)) :=
      hom _ _ (p.adj_getVert_succ (by omega))
    rw [hx'] at hh
    exact hh

theorem path_six [Nonempty B] {lab : W → B} (h : Flexible H lab 2 0)
    (f : V → W) (hf : Function.Injective f)
    (hom : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    (G.induce {x | x ∈ p.support}).Colorable 6 := by
  obtain ⟨c,hc,hp',_⟩ := h _ ∅ (trace_path p hp f hf hom) (by simp) (Classical.arbitrary B)
  let S := {x | x ∈ p.support}
  have hm (x : S) : f x.val ∈ p.support.toFinset.image f :=
    mem_image_of_mem _ (List.mem_toFinset.mpr x.property)
  refine ⟨Coloring.mk (fun x : S => (⟨c (f x.val),hc _ (hm x)⟩ : Fin 6)) ?_⟩
  exact fun {a b} hab heq => hp' _ (hm a) _ (hm b) (hom _ _ hab) (congrArg Fin.val heq)

theorem cycle_six {v : V} (p : G.Walk v v) (hp : p.IsCycle)
    (h : ∀ a b, ∀ w : G.Walk a b, w.IsPath → (G.induce {x | x ∈ w.support}).Colorable 6) :
    (G.induce {x | x ∈ p.support}).Colorable 6 := by
  have he : {x | x ∈ p.support} = {x | x ∈ p.tail.support} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← Walk.cons_support_tail hp.not_nil, List.mem_cons]
    exact or_iff_right_of_imp (fun h => h.symm ▸ p.tail.end_mem_support)
  rw [he]
  exact h _ _ _ hp.isPath_tail

end PathSpan

/- ## The counterexamples and the catalogue statement -/

open SimpleGraph
open scoped Classical
namespace PathSpan

theorem path_counterexamples (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (N : ℕ∞) ≤ G.chromaticNumber ∧
      ∀ u v, ∀ p : G.Walk u v, p.IsPath → (G.induce {x | x ∈ p.support}).Colorable 6 := by
  obtain ⟨B, _, _, h⟩ := stage N
  obtain ⟨V, _, _, H, lab, hN, hf⟩ := h 2 0
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, H.comap e.symm, ?_, fun _ _ p hp =>
    path_six hf e.symm e.symm.injective (fun _ _ ha => ha) p hp⟩
  rw [le_chromaticNumber_iff_coloring]
  intro m C
  by_contra! hm
  refine hN (fun x => (C (e x)).val) (fun x => (C (e x)).isLt.trans hm) ?_
  intro x y hxy he
  have hc : (H.comap e.symm).Adj (e x) (e y) := by
    simpa using hxy
  exact C.valid hc (Fin.ext he)

theorem obstruction (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (N : ℕ∞) ≤ G.chromaticNumber ∧
      ¬ Erdos640.HasHighChromaticOddCycle G 7 := by
  obtain ⟨n,G,hn,h⟩ := path_counterexamples N
  refine ⟨n,G,hn,?_⟩
  rintro ⟨v,p,hp,_,hlo⟩
  have hb : (7 : ℕ∞) ≤ (6 : ℕ∞) := hlo.trans (cycle_six p hp h).chromaticNumber_le
  exact (show ¬ (7 : ℕ∞) ≤ (6 : ℕ∞) by norm_num) hb

end PathSpan

theorem OMA.disproof : ¬ (type_of% @Erdos640.erdos_640) := by
  intro h
  obtain ⟨N,hN⟩ := h 7 (by decide)
  obtain ⟨n, G, hc, ho⟩ := PathSpan.obstruction N
  exact ho (hN n G hc)
