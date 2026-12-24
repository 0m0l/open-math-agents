import OMAStatements.S_mo_31537
open OMA.S_mo_31537

-- The OAI sections are inlined from openai/math, trimmed and adapted to this Mathlib version.

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/FiniteQuotients.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

namespace DiscreteFree.GraphProducer

variable (A : Type*) [Finite A] [DecidableEq A]

def WordBall (N : ℕ) := {g : FreeGroup A // FreeGroup.norm g ≤ N}

instance (N : ℕ) : Finite (WordBall A N) := by
  have h := List.finite_length_le (A × Bool) N
  let : Fintype {l : List (A × Bool) // l.length ≤ N} := h.fintype
  let f : WordBall A N → {l : List (A × Bool) // l.length ≤ N} :=
    fun g => ⟨g.val.toWord, g.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (FreeGroup.toWord_injective (congrArg Subtype.val hxy))
  exact Finite.of_injective f hf

instance (N : ℕ) : Fintype (WordBall A N) := Fintype.ofFinite _

def ballOne (N : ℕ) : WordBall A N := ⟨1, by simp⟩

omit [Finite A] in
@[simp] theorem ballOne_val (N : ℕ) : (ballOne A N).val = 1 := rfl

theorem exists_ball_perm (N : ℕ) (a : A) :
    ∃ σ : Equiv.Perm (WordBall A N), ∀ g : WordBall A N,
      ∀ _h : FreeGroup.norm (FreeGroup.of a * g.val) ≤ N,
        (σ g).val = FreeGroup.of a * g.val := by
  let P := {g : WordBall A N // FreeGroup.norm (FreeGroup.of a * g.val) ≤ N}
  let f : P → WordBall A N := fun g => g.val
  let t : P → WordBall A N := fun g => ⟨FreeGroup.of a * g.val.val, g.property⟩
  have hf : Function.Injective f := Subtype.val_injective
  have ht : Function.Injective t := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact mul_left_cancel (congrArg Subtype.val hxy)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f t hf ht
  refine ⟨σ, fun g h => ?_⟩
  exact congrArg Subtype.val (hσ ⟨g, h⟩)

noncomputable def ballPerm (N : ℕ) (a : A) : Equiv.Perm (WordBall A N) :=
  (exists_ball_perm A N a).choose

theorem ballPerm_apply (N : ℕ) (a : A) (g : WordBall A N)
    (h : FreeGroup.norm (FreeGroup.of a * g.val) ≤ N) :
    (ballPerm A N a g).val = FreeGroup.of a * g.val :=
  (exists_ball_perm A N a).choose_spec g h

theorem ballPerm_inv_apply (N : ℕ) (a : A) (g : WordBall A N)
    (h : FreeGroup.norm ((FreeGroup.of a)⁻¹ * g.val) ≤ N) :
    ((ballPerm A N a)⁻¹ g).val = (FreeGroup.of a)⁻¹ * g.val := by
  let y : WordBall A N := ⟨(FreeGroup.of a)⁻¹ * g.val, h⟩
  have hy : FreeGroup.norm (FreeGroup.of a * y.val) ≤ N := by
    simpa [y] using g.property
  have heq : ballPerm A N a y = g := by
    apply Subtype.ext
    simpa [y] using ballPerm_apply A N a y hy
  have hh : (ballPerm A N a)⁻¹ g = y := (ballPerm A N a).symm_apply_eq.mpr heq.symm
  exact congrArg Subtype.val hh

noncomputable def ballRep (N : ℕ) : FreeGroup A →* Equiv.Perm (WordBall A N) :=
  FreeGroup.lift (ballPerm A N)

omit [Finite A] [DecidableEq A] in
lemma mk_cons_letter (a : A) (b : Bool) (l : List (A × Bool)) :
    FreeGroup.mk ((a,b) :: l) =
      (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk l := by
  cases b <;> rfl

theorem ballRep_word (N : ℕ) (l : List (A × Bool)) (hl : l.length ≤ N) :
    (ballRep A N (FreeGroup.mk l) (ballOne A N)).val = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨a, b⟩ := c
    have hlt : l.length ≤ N := by simpa using (Nat.le_of_succ_le hl)
    have hv := ih hlt
    have hm : FreeGroup.norm (FreeGroup.mk ((a,b)::l)) ≤ N :=
      FreeGroup.norm_mk_le.trans hl
    rw [mk_cons_letter] at hm ⊢
    rw [map_mul]
    change ((ballRep A N (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹))
      (ballRep A N (FreeGroup.mk l) (ballOne A N))).val = _
    change (ballRep A N (FreeGroup.mk l) (ballOne A N)).val = FreeGroup.mk l at hv
    change (FreeGroup.lift (ballPerm A N) (FreeGroup.mk l) (ballOne A N)).val = FreeGroup.mk l at hv
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, ballRep,
        FreeGroup.lift_apply_of]
      rw [ballPerm_inv_apply]
      · rw [hv]
      · rw [hv]
        exact hm
    · simp only [↓reduceIte, ballRep, FreeGroup.lift_apply_of]
      rw [ballPerm_apply]
      · rw [hv]
      · rw [hv]
        exact hm

theorem ballRep_apply_one (N : ℕ) (g : FreeGroup A) (hg : FreeGroup.norm g ≤ N) :
    (ballRep A N g (ballOne A N)).val = g := by
  simpa only [FreeGroup.mk_toWord] using ballRep_word A N g.toWord hg

theorem ballRep_injective_on (N : ℕ) :
    Set.InjOn (ballRep A N) {g | FreeGroup.norm g ≤ N} := by
  intro g hg h hh heq
  have := congrArg (fun σ : Equiv.Perm (WordBall A N) => (σ (ballOne A N)).val) heq
  simpa [ballRep_apply_one A N g hg, ballRep_apply_one A N h hh] using this

theorem ballRep_ne_one (N : ℕ) (l : List (A × Bool))
    (hl : FreeGroup.IsReduced l) (hne : l ≠ []) (hlen : l.length ≤ N) :
    ballRep A N (FreeGroup.mk l) ≠ 1 := by
  intro heq
  have h := ballRep_injective_on A N (FreeGroup.norm_mk_le.trans hlen)
    (by simp : FreeGroup.norm (1 : FreeGroup A) ≤ N) (by simpa using heq)
  apply hne
  have ht := congrArg FreeGroup.toWord h
  simpa [FreeGroup.toWord_mk, hl.reduce_eq] using ht

theorem prefixes_injective (N : ℕ) (l : List (A × Bool))
    (hl : FreeGroup.IsReduced l) (hlen : l.length ≤ N)
    (x : Equiv.Perm (WordBall A N)) :
    Function.Injective (fun i : Fin (l.length + 1) =>
      x * ballRep A N (FreeGroup.mk (l.take i.val))) := by
  intro i j hij
  have ht (t : ℕ) : FreeGroup.norm (FreeGroup.mk (l.take t)) ≤ N :=
    FreeGroup.norm_mk_le.trans (by
      rw [List.length_take]
      exact (min_le_right _ _).trans hlen)
  have heq := ballRep_injective_on A N (ht i.val) (ht j.val) (mul_left_cancel hij)
  have hi : FreeGroup.IsReduced (l.take i.val) := hl.take _
  have hj : FreeGroup.IsReduced (l.take j.val) := hl.take _
  have he := congrArg (fun g : FreeGroup A => g.toWord.length) heq
  simp only [FreeGroup.toWord_mk, hi.reduce_eq, hj.reduce_eq, List.length_take] at he
  apply Fin.ext
  simpa [Nat.min_eq_left (Nat.le_of_lt_succ i.isLt),
    Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)] using he

end DiscreteFree.GraphProducer

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/PortGraphs.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

noncomputable section

namespace DiscreteFree
open scoped BigOperators Classical

structure PortGraph (X D : Type*) where
  reverse : D → D
  reverse_involutive : Function.Involutive reverse
  move : X → D → X
  move_reverse : ∀ x e, move (move x e) (reverse e) = x

namespace PortGraph
variable {X D : Type*} (G : PortGraph X D)

def walk (x : X) : List D → X
  | [] => x
  | e :: w => walk (G.move x e) w

@[simp] theorem walk_nil (x : X) : G.walk x [] = x := rfl
@[simp] theorem walk_cons (x : X) (e : D) (w : List D) :
    G.walk x (e::w) = G.walk (G.move x e) w := rfl

def Reduced (w : List D) : Prop := w.IsChain (fun e f => f ≠ G.reverse e)

end PortGraph

end DiscreteFree

end

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/StatePaths.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

noncomputable section

namespace DiscreteFree.StatePaths
open scoped BigOperators Classical

universe u
variable {S : Type u} (r : S → S → Prop)

def Based : S → ℕ → Type u
  | _, 0 => PUnit
  | j, n+1 => Σ k : {k : S // r j k}, Based k.val n

instance [Fintype S] (j : S) (n : ℕ) : Fintype (Based r j n) := by
  induction n generalizing j with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI (k : S) : Fintype (Based r k n) := ih k
    exact inferInstanceAs (Fintype (Σ k : {k : S // r j k}, Based r k.val n))

def vertex (j : S) : {n : ℕ} → Based r j n → Fin (n+1) → S
  | 0, _, _ => j
  | _n+1, p, i => Fin.cases j (fun i => vertex p.1.val p.2 i) i

@[simp] theorem at_zero (j : S) (n : ℕ) (p : Based r j n) : vertex r j p 0 = j := by
  cases n <;> rfl

@[simp] theorem at_succ (j : S) (n : ℕ) (p : Based r j (n+1)) (i : Fin (n+1)) :
    vertex r j p i.succ = vertex r p.1.val p.2 i := rfl

theorem at_transition (j : S) (n : ℕ) (p : Based r j n) (i : Fin n) :
    r (vertex r j p i.castSucc) (vertex r j p i.succ) := by
  induction n generalizing j with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change r j (vertex r p.1.val p.2 0)
      rw [at_zero]
      exact p.1.property
    · exact ih p.1.val p.2 i

def ofSequence : {n : ℕ} → (a : Fin (n+1) → S) →
    (∀ i : Fin n, r (a i.castSucc) (a i.succ)) → Based r (a 0) n
  | 0, _, _ => PUnit.unit
  | _n+1, a, h => ⟨⟨a 1, h 0⟩, ofSequence (fun i => a i.succ) (fun i => h i.succ)⟩

theorem at_ofSequence {n : ℕ} (a : Fin (n+1) → S)
    (h : ∀ i : Fin n, r (a i.castSucc) (a i.succ)) :
    vertex r (a 0) (ofSequence r a h) = a := by
  induction n with
  | zero =>
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi]
    rfl
  | succ n ih =>
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact congrFun (ih (fun i => a i.succ) (fun i => h i.succ)) i

theorem card_based_le [Fintype S] (Q : ℕ)
    (hQ : ∀ j, Fintype.card {k : S // r j k} ≤ Q) (j : S) (n : ℕ) :
    Fintype.card (Based r j n) ≤ Q ^ n := by
  induction n generalizing j with
  | zero =>
    change Fintype.card PUnit ≤ 1
    exact Fintype.card_unique.le
  | succ n ih =>
    change Fintype.card (Σ k : {k : S // r j k}, Based r k.val n) ≤ _
    rw [Fintype.card_sigma]
    calc
      (∑ k : {k : S // r j k}, Fintype.card (Based r k.val n)) ≤
          ∑ _k : {k : S // r j k}, Q ^ n := Finset.sum_le_sum (fun k _ => ih k.val)
      _ = Fintype.card {k : S // r j k} * Q ^ n := by simp
      _ ≤ Q * Q ^ n := Nat.mul_le_mul_right _ (hQ j)
      _ = Q ^ (n+1) := (pow_succ' _ _).symm

def Path (n : ℕ) := Σ j : S, Based r j n

instance [Fintype S] (n : ℕ) : Fintype (Path r n) := inferInstanceAs (Fintype (Σ j : S, Based r j n))

def Path.vertex {n : ℕ} (p : Path r n) : Fin (n+1) → S := StatePaths.vertex r p.1 p.2

theorem card_path_le [Fintype S] (Q : ℕ)
    (hQ : ∀ j, Fintype.card {k : S // r j k} ≤ Q) (n : ℕ) :
    Fintype.card (Path r n) ≤ Fintype.card S * Q ^ n := by
  change Fintype.card (Σ j : S, Based r j n) ≤ _
  rw [Fintype.card_sigma]
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset S))
    (fun j _ => card_based_le r Q hQ j n)

end DiscreteFree.StatePaths

end

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/SignedTests.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

namespace DiscreteFree

section Records

variable {D S : Type*}

def Exceptional (r : D → S → ℕ) (e : D) (j : S) : Prop :=
  ∀ g : D, g ≠ e → r g j < r e j

theorem exceptional_unique {r : D → S → ℕ} {e f : D} {j : S}
    (he : Exceptional r e j) (hf : Exceptional r f j) : e = f := by
  by_contra h
  exact (Nat.lt_asymm (he f (Ne.symm h)) (hf e h))

theorem exceptional_of_extensions {r t : D → S → ℕ} {e f : D} {j k : S}
    (hr : ∀ g : D, g ≠ f → 1 + t g k ≤ r e j)
    (ht : ∀ g : D, g ≠ e → 1 + r g j ≤ t f k) :
    Exceptional r e j ∨ Exceptional t f k := by
  classical
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.mp h
  simp only [Exceptional, not_forall, not_lt] at h₁ h₂
  obtain ⟨g, hge, hg⟩ := h₁
  obtain ⟨a, haf, ha⟩ := h₂
  have hrg := hr a haf
  have hta := ht g hge
  omega

end Records

end DiscreteFree

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/GraphWalks.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree.PortGraph
open scoped Classical
variable {X D S : Type*} (G : PortGraph X D)
    (compatible : X → S → Prop) (trans : S → S → Prop)

def Matched : X → S → List D → Prop
  | x, j, [] => compatible x j
  | x, j, e::w => compatible x j ∧ ∃ k, trans j k ∧ Matched (G.move x e) k w

theorem Matched.compat {x : X} {j : S} {w : List D}
    (h : G.Matched compatible trans x j w) : compatible x j := by
  cases w with
  | nil => exact h
  | cons e w => exact h.1

theorem Matched.take {x : X} {j : S} {w : List D}
    (h : G.Matched compatible trans x j w) (n : ℕ) :
    G.Matched compatible trans x j (w.take n) := by
  induction n generalizing x j w with
  | zero => exact h.compat
  | succ n ih =>
    cases w with
    | nil => exact h
    | cons e w =>
      obtain ⟨hx, k, hk, hw⟩ := h
      exact ⟨hx, k, hk, ih hw⟩

def Good (n : ℕ) (x : X) : Prop :=
  ∀ j w, w.length = n → G.Reduced w → ¬ G.Matched compatible trans x j w

theorem Good.length_lt {n : ℕ} {x : X} (hgood : G.Good compatible trans n x)
    {j : S} {w : List D} (hr : G.Reduced w) (hm : G.Matched compatible trans x j w) :
    w.length < n := by
  by_contra h
  have hn : n ≤ w.length := Nat.le_of_not_gt h
  apply hgood j (w.take n) (by simp [List.length_take, Nat.min_eq_left hn])
    (List.IsChain.take hr n)
  exact Matched.take G compatible trans hm n

def RecordLength (x : X) (e : D) (j : S) (t : ℕ) : Prop :=
  t = 0 ∨ ∃ w : List D, (e::w).length = t ∧ G.Reduced (e::w) ∧
    G.Matched compatible trans x j (e::w)

def record (n : ℕ) (x : X) (e : D) (j : S) : ℕ :=
  Nat.findGreatest (G.RecordLength compatible trans x e j) n

theorem record_spec (n : ℕ) (x : X) (e : D) (j : S) :
    G.RecordLength compatible trans x e j (G.record compatible trans n x e j) :=
  Nat.findGreatest_spec (Nat.zero_le n) (Or.inl rfl)

theorem record_le (n : ℕ) (x : X) (e : D) (j : S) :
    G.record compatible trans n x e j ≤ n := Nat.findGreatest_le _

theorem le_record {n : ℕ} {x : X} (hgood : G.Good compatible trans n x)
    {e : D} {j : S} {w : List D} (hr : G.Reduced (e::w))
    (hm : G.Matched compatible trans x j (e::w)) :
    (e::w).length ≤ G.record compatible trans n x e j :=
  Nat.le_findGreatest (Nat.le_of_lt (Good.length_lt G compatible trans hgood hr hm)) (Or.inr ⟨w, rfl, hr, hm⟩)

theorem record_extension {n : ℕ} {x : X} {e g : D} {j k : S}
    (hx : G.Good compatible trans n x)
    (hc : compatible x j) (hd : compatible (G.move x e) k) (ht : trans j k)
    (hg : g ≠ G.reverse e) :
    1 + G.record compatible trans n (G.move x e) g k ≤
      G.record compatible trans n x e j := by
  rcases G.record_spec compatible trans n (G.move x e) g k with hz | ⟨w, hw, hr, hm⟩
  · rw [hz]
    exact G.le_record compatible trans hx (List.isChain_singleton e) ⟨hc, k, ht, hd⟩
  · have hr' : G.Reduced (e::g::w) := List.isChain_cons_cons.mpr ⟨hg, hr⟩
    have hm' : G.Matched compatible trans x j (e::g::w) := ⟨hc, k, ht, hm⟩
    have hh := G.le_record compatible trans hx hr' hm'
    simpa only [List.length_cons, hw, Nat.add_comm] using hh

theorem matched_exceptional_endpoint {n : ℕ} {x : X} {e : D} {j k : S}
    (hx : G.Good compatible trans n x) (hy : G.Good compatible trans n (G.move x e))
    (hc : compatible x j) (hd : compatible (G.move x e) k)
    (ht : trans j k) (ht' : trans k j) :
    Exceptional (G.record compatible trans n x) e j ∨
      Exceptional (G.record compatible trans n (G.move x e)) (G.reverse e) k := by
  apply exceptional_of_extensions
  · intro g hg
    exact G.record_extension compatible trans hx hc hd ht hg
  · intro g hg
    have h := G.record_extension compatible trans hy hd
      (show compatible (G.move (G.move x e) (G.reverse e)) j by simpa only [G.move_reverse])
      ht' (show g ≠ G.reverse (G.reverse e) by simpa only [G.reverse_involutive e])
    simpa only [G.move_reverse] using h

end DiscreteFree.PortGraph
end

noncomputable section
namespace DiscreteFree.PortGraph
open scoped Classical
variable {X D S : Type*} (G : PortGraph X D)
    (compatible : X → S → Prop) (trans : S → S → Prop)

theorem Matched.exists_based {x : X} {j : S} {w : List D}
    (h : G.Matched compatible trans x j w) :
    ∃ p : StatePaths.Based trans j w.length, ∀ i : Fin (w.length+1),
      compatible (G.walk x (w.take i.val)) (StatePaths.vertex trans j p i) := by
  induction w generalizing x j with
  | nil =>
    refine ⟨PUnit.unit, fun i => ?_⟩
    simpa [StatePaths.vertex, PortGraph.Matched] using h
  | cons e w ih =>
    obtain ⟨hc, k, hk, hm⟩ := h
    obtain ⟨p, hp⟩ := ih hm
    refine ⟨⟨⟨k, hk⟩, p⟩, fun i => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · change compatible x j
      exact hc
    · change compatible (G.walk (G.move x e) (w.take i.val)) (StatePaths.vertex trans k p i)
      exact hp i

end DiscreteFree.PortGraph
end

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/GraphGirth.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree.GraphProducer
open scoped Classical
variable (A : Type*) [Finite A] [DecidableEq A]

abbrev Cayley (N : ℕ) := Equiv.Perm (WordBall A N)

def invertPort (e : A × Bool) : A × Bool := (e.1, !e.2)

def letter (e : A × Bool) : FreeGroup A :=
  if e.2 then FreeGroup.of e.1 else (FreeGroup.of e.1)⁻¹

omit [Finite A] [DecidableEq A] in
@[simp] theorem letter_invert (e : A × Bool) : letter A (invertPort A e) = (letter A e)⁻¹ := by
  rcases e with ⟨a, b⟩
  cases b <;> simp [letter, invertPort]

def cayleyGraph (N : ℕ) : PortGraph (Cayley A N) (A × Bool) where
  reverse := invertPort A
  reverse_involutive e := by rcases e with ⟨a,b⟩; cases b <;> rfl
  move x e := x * ballRep A N (letter A e)
  move_reverse x e := by rw [letter_invert, map_inv, mul_inv_cancel_right]

theorem cayley_walk (N : ℕ) (x : Cayley A N) (w : List (A × Bool)) :
    (cayleyGraph A N).walk x w = x * ballRep A N (FreeGroup.mk w) := by
  induction w generalizing x with
  | nil =>
    change x = x * ballRep A N 1
    rw [map_one, mul_one]
  | cons e w ih =>
    rcases e with ⟨a,b⟩
    rw [PortGraph.walk_cons, ih, mk_cons_letter, map_mul, ← mul_assoc]
    rfl

theorem cayley_reduced (N : ℕ) (w : List (A × Bool)) :
    (cayleyGraph A N).Reduced w ↔ FreeGroup.IsReduced w := by
  have he : (fun e f : A × Bool => f ≠ invertPort A e) =
      (fun e f : A × Bool => e.1 = f.1 → e.2 = f.2) := by
    funext e f
    apply propext
    rcases e with ⟨a,b⟩
    rcases f with ⟨c,d⟩
    cases b <;> cases d <;> simp [invertPort, eq_comm]
  change w.IsChain (fun e f => f ≠ invertPort A e) ↔ _
  rw [he]
  rfl

theorem cayley_prefix_injective (N : ℕ) (x : Cayley A N) (w : List (A × Bool))
    (hw : (cayleyGraph A N).Reduced w) (hN : w.length ≤ N) :
    Function.Injective (fun i : Fin (w.length+1) => (cayleyGraph A N).walk x (w.take i.val)) := by
  simp only [cayley_walk]
  exact prefixes_injective A N w ((cayley_reduced A N w).mp hw) hN x

def allColoringsGraph (C : Type*) (N : ℕ) :
    PortGraph ((Cayley A N → C) × Cayley A N) (A × Bool) where
  reverse := invertPort A
  reverse_involutive := (cayleyGraph A N).reverse_involutive
  move x e := (x.1, (cayleyGraph A N).move x.2 e)
  move_reverse x e := by
    change (x.1, (cayleyGraph A N).move ((cayleyGraph A N).move x.2 e)
      ((cayleyGraph A N).reverse e)) = x
    rw [(cayleyGraph A N).move_reverse]

def allColoringsColor (C : Type*) (N : ℕ) (x : (Cayley A N → C) × Cayley A N) : C := x.1 x.2

theorem allColorings_walk (C : Type*) (N : ℕ)
    (x : (Cayley A N → C) × Cayley A N) (w : List (A × Bool)) :
    (allColoringsGraph A C N).walk x w = (x.1, (cayleyGraph A N).walk x.2 w) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => exact ih _

theorem allColorings_reduced (C : Type*) (N : ℕ) (w : List (A × Bool)) :
    (allColoringsGraph A C N).Reduced w ↔ (cayleyGraph A N).Reduced w := Iff.rfl

end DiscreteFree.GraphProducer
end

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/ColorCounting.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

namespace DiscreteFree.ColorCounting
open scoped BigOperators Classical

variable {X I C : Type*}

noncomputable def coloringEquiv (f : I → X) (hf : Function.Injective f) :
    (X → C) ≃ (I → C) × ({x : X // x ∉ Set.range f} → C) := by
  classical
  refine
    { toFun := fun c => (c ∘ f, fun x => c x.val)
      invFun := fun ab x => if h : x ∈ Set.range f then ab.1 h.choose else ab.2 ⟨x, h⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    funext x
    dsimp
    split_ifs with h
    · exact congrArg c h.choose_spec
    · rfl
  · rintro ⟨a, b⟩
    ext i
    · simp only [Function.comp_apply, dif_pos (Set.mem_range_self i)]
      exact congrArg a (hf (Set.mem_range_self i).choose_spec)
    · simp only [dif_neg i.property]

@[simp] theorem coloringEquiv_fst (f : I → X) (hf : Function.Injective f)
    (c : X → C) (i : I) : (coloringEquiv f hf c).1 i = c (f i) := rfl

noncomputable def goodColoringEquiv (f : I → X) (hf : Function.Injective f)
    (P : I → C → Prop) :
    {c : X → C // ∀ i, P i (c (f i))} ≃
      {a : I → C // ∀ i, P i (a i)} × ({x : X // x ∉ Set.range f} → C) where
  toFun c := (⟨(coloringEquiv f hf c.val).1, c.property⟩,
    (coloringEquiv f hf c.val).2)
  invFun ab := ⟨(coloringEquiv f hf).symm (ab.1.val, ab.2), by
    intro i
    have h := congrArg (fun z : (I → C) × ({x : X // x ∉ Set.range f} → C) => z.1 i)
      ((coloringEquiv f hf).apply_symm_apply (ab.1.val, ab.2))
    change (coloringEquiv f hf).symm (ab.1.val, ab.2) (f i) = ab.1.val i at h
    rw [h]
    exact ab.1.property i⟩
  left_inv c := by
    apply Subtype.ext
    exact (coloringEquiv f hf).symm_apply_apply c.val
  right_inv ab := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((coloringEquiv f hf).apply_symm_apply (ab.1.val, ab.2))
    · change ((coloringEquiv f hf) ((coloringEquiv f hf).symm (ab.1.val, ab.2))).2 = ab.2
      exact congrArg Prod.snd ((coloringEquiv f hf).apply_symm_apply (ab.1.val, ab.2))

theorem cardinal_identity [Fintype X] [Fintype I] [Fintype C]
    (f : I → X) (hf : Function.Injective f) (P : I → Finset C) :
    Fintype.card {c : X → C // ∀ i, c (f i) ∈ P i} *
        Fintype.card C ^ Fintype.card I =
      (∏ i, (P i).card) * Fintype.card (X → C) := by
  classical
  have hg := Fintype.card_congr (goodColoringEquiv f hf (fun i c => c ∈ P i))
  have hp := Fintype.card_congr
    (Equiv.subtypePiEquivPi (p := fun i c => c ∈ P i))
  simp only [Fintype.card_pi, Fintype.card_coe] at hp
  simp only [Fintype.card_prod, hp, Fintype.card_fun] at hg
  have ht := Fintype.card_congr (coloringEquiv (C := C) f hf)
  simp only [Fintype.card_prod, Fintype.card_fun] at ht
  rw [hg, Fintype.card_fun, ht]
  ring

theorem cardinal_bound [Fintype X] [Fintype I] [Fintype C]
    (f : I → X) (hf : Function.Injective f) (P : I → Finset C)
    (H : ℕ) (hH : ∀ i, (P i).card ≤ H) :
    Fintype.card {c : X → C // ∀ i, c (f i) ∈ P i} *
        Fintype.card C ^ Fintype.card I ≤
      H ^ Fintype.card I * Fintype.card (X → C) := by
  classical
  rw [cardinal_identity f hf P]
  apply Nat.mul_le_mul_right
  simpa using Finset.prod_le_prod
    (fun _ _ => Nat.zero_le _) (fun index (_ : index ∈ (Finset.univ : Finset I)) => hH index)

end DiscreteFree.ColorCounting

noncomputable section
namespace DiscreteFree.ColorCounting
open scoped BigOperators Classical

theorem union_bound {X P : Type*} [Fintype X] [Fintype P] (r : P → X → Prop) :
    Fintype.card {x : X // ∃ p, r p x} ≤ ∑ p, Fintype.card {x : X // r p x} := by
  let f : (Σ p : P, {x : X // r p x}) → {x : X // ∃ p, r p x} :=
    fun z => ⟨z.2.val, z.1, z.2.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, p, hp⟩
    exact ⟨⟨p, x, hp⟩, rfl⟩
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_surjective f hf

theorem weighted_union_bound {X P : Type*} [Fintype X] [Fintype P]
    (r : P → X → Prop) (a b : ℕ)
    (h : ∀ p, Fintype.card {x : X // r p x} * a ≤ b) :
    Fintype.card {x : X // ∃ p, r p x} * a ≤ Fintype.card P * b := by
  calc
    _ ≤ (∑ p, Fintype.card {x : X // r p x}) * a :=
      Nat.mul_le_mul_right _ (union_bound r)
    _ = ∑ p, Fintype.card {x : X // r p x} * a := Finset.sum_mul _ _ _
    _ ≤ ∑ _p : P, b := Finset.sum_le_sum (fun p _ => h p)
    _ = _ := by simp

theorem many_walks_bound {X W I S C : Type*}
    [Fintype X] [Fintype W] [Fintype I] [Fintype S] [Fintype C]
    (f : W → I → X) (hf : ∀ w, Function.Injective (f w))
    (P : S → I → Finset C) (H : ℕ) (hH : ∀ s i, (P s i).card ≤ H) :
    Fintype.card {c : X → C // ∃ w s, ∀ i, c (f w i) ∈ P s i} *
        Fintype.card C ^ Fintype.card I ≤
      Fintype.card W * Fintype.card S * H ^ Fintype.card I * Fintype.card (X → C) := by
  have h := weighted_union_bound
    (fun ws : W × S => fun c : X → C => ∀ i, c (f ws.1 i) ∈ P ws.2 i)
    (Fintype.card C ^ Fintype.card I) (H ^ Fintype.card I * Fintype.card (X → C))
    (fun ws => by
      convert cardinal_bound (f ws.1) (hf ws.1) (P ws.2) H (hH ws.2) using 1
      simp only [← Nat.card_eq_fintype_card])
  simp only [Prod.exists, Fintype.card_prod] at h
  exact h.trans_eq (by ring)

theorem colored_roots_bound {X W I S C : Type*}
    [Fintype X] [Fintype W] [Fintype I] [Fintype S] [Fintype C]
    (f : X → W → I → X) (hf : ∀ x w, Function.Injective (f x w))
    (P : S → I → Finset C) (H : ℕ) (hH : ∀ s i, (P s i).card ≤ H) :
    Fintype.card {z : (X → C) × X // ∃ w s, ∀ i, z.1 (f z.2 w i) ∈ P s i} *
        Fintype.card C ^ Fintype.card I ≤
      Fintype.card W * Fintype.card S * H ^ Fintype.card I * Fintype.card ((X → C) × X) := by
  let e : {z : (X → C) × X // ∃ w s, ∀ i, z.1 (f z.2 w i) ∈ P s i} ≃
      Σ x : X, {c : X → C // ∃ w s, ∀ i, c (f x w i) ∈ P s i} :=
    { toFun := fun z => ⟨z.val.2, z.val.1, z.property⟩
      invFun := fun z => ⟨(z.2.val, z.1), z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.sum_mul]
  calc
    _ ≤ ∑ _x : X, Fintype.card W * Fintype.card S * H ^ Fintype.card I *
        Fintype.card (X → C) :=
      Finset.sum_le_sum (fun x _ => many_walks_bound (f x) (hf x) P H hH)
    _ = _ := by simp; ring

end DiscreteFree.ColorCounting
end

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/Words.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree
open scoped Classical

def Words (D : Type*) (n : ℕ) := {w : List D // w.length = n}

namespace Words
variable {D : Type*} {n : ℕ}

def equivFun : Words D n ≃ (Fin n → D) where
  toFun w i := w.val.get ⟨i.val, by rw [w.property]; exact i.isLt⟩
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := by
    rcases w with ⟨w, rfl⟩
    apply Subtype.ext
    simp
  right_inv f := by funext i; simp

instance [Fintype D] : Fintype (Words D n) := Fintype.ofEquiv _ equivFun.symm

@[simp] theorem card [Fintype D] : Fintype.card (Words D n) = Fintype.card D ^ n := by
  rw [Fintype.card_congr equivFun, Fintype.card_fun, Fintype.card_fin]

end Words
end DiscreteFree
end

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/GraphColoring.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree.GraphProducer
open scoped Classical
variable (A : Type*) [Fintype A] [DecidableEq A]
    (C S : Type*) [Fintype C] [Fintype S]

theorem rare_matched_bound (n N Q H : ℕ) (hnN : n ≤ N)
    (compatible : ((Cayley A N → C) × Cayley A N) → S → Prop)
    (trans : S → S → Prop) (P : S → Finset C)
    (hP : ∀ j, (P j).card ≤ H)
    (hcolor : ∀ z j, compatible z j → z.1 z.2 ∈ P j)
    (hQ : ∀ j, Fintype.card {k : S // trans j k} ≤ Q) :
    Nat.card {z : (Cayley A N → C) × Cayley A N //
        ¬ (allColoringsGraph A C N).Good compatible trans n z} * Nat.card C ^ (n+1) ≤
      Nat.card (A × Bool) ^ n * (Nat.card S * Q ^ n) * H ^ (n+1) *
        Nat.card ((Cayley A N → C) × Cayley A N) := by
  let W := {w : Words (A × Bool) n // (cayleyGraph A N).Reduced w.val}
  let f : Cayley A N → W → Fin (n+1) → Cayley A N :=
    fun x w i => (cayleyGraph A N).walk x (w.val.val.take i.val)
  have hf : ∀ x w, Function.Injective (f x w) := by
    intro x w i j h
    have hi : i.val < w.val.val.length+1 := by rw [w.val.property]; exact i.isLt
    have hj : j.val < w.val.val.length+1 := by rw [w.val.property]; exact j.isLt
    have hw : w.val.val.length ≤ N := by rw [w.val.property]; exact hnN
    have hh := cayley_prefix_injective A N x w.val.val w.property hw
      (show (cayleyGraph A N).walk x (w.val.val.take (⟨i.val, hi⟩ : Fin (w.val.val.length+1)).val) =
        (cayleyGraph A N).walk x (w.val.val.take (⟨j.val, hj⟩ : Fin (w.val.val.length+1)).val) from h)
    exact Fin.ext (congrArg (fun t : Fin (w.val.val.length+1) => t.val) hh)
  let PC : StatePaths.Path trans n → Fin (n+1) → Finset C :=
    fun p i => P (StatePaths.Path.vertex trans p i)
  let B := {z : (Cayley A N → C) × Cayley A N //
    ¬ (allColoringsGraph A C N).Good compatible trans n z}
  let E := {z : (Cayley A N → C) × Cayley A N //
    ∃ w p, ∀ i, z.1 (f z.2 w i) ∈ PC p i}
  have hBE : Nat.card B ≤ Nat.card E := by
    let emb : B → E := fun z => ⟨z.val, by
      have hz := z.property
      simp only [PortGraph.Good, not_forall, not_not] at hz
      obtain ⟨j, w, hw, hr, hm⟩ := hz
      obtain ⟨p, hp⟩ := PortGraph.Matched.exists_based (allColoringsGraph A C N)
        compatible trans hm
      subst n
      refine ⟨⟨⟨w, rfl⟩, hr⟩, ⟨j, p⟩, fun i => ?_⟩
      have hpi := hp i
      rw [allColorings_walk] at hpi
      exact hcolor _ _ hpi⟩
    exact Nat.card_le_card_of_injective emb (by
      intro x y h
      exact Subtype.ext (congrArg (fun z : E => z.val) h))
  have hcount := ColorCounting.colored_roots_bound f hf PC H (fun p i => hP (StatePaths.Path.vertex trans p i))
  simp only [← Nat.card_eq_fintype_card, Nat.card_fin] at hcount
  have hW : Nat.card W ≤ Nat.card (A × Bool) ^ n := by
    have hh := Fintype.card_le_of_injective (fun w : W => w.val) Subtype.val_injective
    rw [Words.card] at hh
    simpa only [← Nat.card_eq_fintype_card] using hh
  have hS := StatePaths.card_path_le trans Q hQ n
  simp only [← Nat.card_eq_fintype_card] at hS
  calc
    _ ≤ Nat.card E * Nat.card C ^ (n+1) := Nat.mul_le_mul_right _ hBE
    _ ≤ Nat.card W * Nat.card (StatePaths.Path trans n) * H ^ (n+1) *
        Nat.card ((Cayley A N → C) × Cayley A N) := hcount
    _ ≤ _ := by gcongr

end DiscreteFree.GraphProducer
end

noncomputable section
namespace DiscreteFree.GraphProducer
open scoped Classical
variable (A C : Type*) [Fintype A] [DecidableEq A] [Fintype C]

def Vertex := Σ N : ℕ, (Cayley A N → C) × Cayley A N

instance : Countable (Vertex A C) := inferInstanceAs
  (Countable (Σ N : ℕ, (Cayley A N → C) × Cayley A N))

instance [Nonempty C] : Nonempty (Vertex A C) := ⟨⟨0, (fun _ => Classical.arbitrary C), 1⟩⟩

def sequenceGraph : PortGraph (Vertex A C) (A × Bool) where
  reverse := invertPort A
  reverse_involutive := (cayleyGraph A 0).reverse_involutive
  move z e := ⟨z.1, (allColoringsGraph A C z.1).move z.2 e⟩
  move_reverse z e := by
    rcases z with ⟨N,z⟩
    exact congrArg (Sigma.mk N) ((allColoringsGraph A C N).move_reverse z e)

def sequenceColor (z : Vertex A C) : C := z.2.1 z.2.2

def intoSequence (N : ℕ) (z : (Cayley A N → C) × Cayley A N) : Vertex A C := ⟨N,z⟩

omit [Fintype C] in
@[simp] theorem sequence_move (N : ℕ) (z : (Cayley A N → C) × Cayley A N) (e : A × Bool) :
    (sequenceGraph A C).move (intoSequence A C N z) e =
      intoSequence A C N ((allColoringsGraph A C N).move z e) := rfl

omit [Fintype C] in
@[simp] theorem sequence_walk (N : ℕ) (z : (Cayley A N → C) × Cayley A N) (w : List (A × Bool)) :
    (sequenceGraph A C).walk (intoSequence A C N z) w =
      intoSequence A C N ((allColoringsGraph A C N).walk z w) := by
  induction w generalizing z with
  | nil => rfl
  | cons e w ih => exact ih _

variable {S : Type*}

omit [Fintype C] in

theorem sequence_matched (compatible : Vertex A C → S → Prop) (trans : S → S → Prop)
    (N : ℕ) (z : (Cayley A N → C) × Cayley A N) (j : S) (w : List (A × Bool)) :
    (sequenceGraph A C).Matched compatible trans (intoSequence A C N z) j w ↔
      (allColoringsGraph A C N).Matched (fun z => compatible (intoSequence A C N z)) trans z j w := by
  induction w generalizing z j with
  | nil => rfl
  | cons e w ih =>
    simp only [PortGraph.Matched, sequence_move, ih]

omit [Fintype C] in
theorem sequence_good (compatible : Vertex A C → S → Prop) (trans : S → S → Prop)
    (n N : ℕ) (z : (Cayley A N → C) × Cayley A N) :
    (sequenceGraph A C).Good compatible trans n (intoSequence A C N z) ↔
      (allColoringsGraph A C N).Good (fun z => compatible (intoSequence A C N z)) trans n z := by
  simp only [PortGraph.Good, sequence_matched]
  rfl

end DiscreteFree.GraphProducer
end

end

end OAI

-- Source: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/LipschitzFree/GraphSequence.lean (Apache-2.0)
namespace OAI

noncomputable section
open scoped BigOperators ENNReal

noncomputable section
namespace DiscreteFree.GraphProducer
open scoped Classical
variable (A C S : Type*) [Fintype A] [DecidableEq A] [Fintype C] [Nonempty C] [Fintype S]

theorem exists_rare_component (n₀ Q H V : ℕ) (hQpos : 0 < Q) (hHpos : 0 < H)
    (hDpos : 0 < Nat.card (A × Bool))
    (hk : 2 * Nat.card (A × Bool) * Q * H < Nat.card C)
    (compatible : Vertex A C → S → Prop) (trans : S → S → Prop) (P : S → Finset C)
    (hP : ∀ j, (P j).card ≤ H)
    (hcolor : ∀ z j, compatible z j → sequenceColor A C z ∈ P j)
    (hQ : ∀ j, Fintype.card {k : S // trans j k} ≤ Q) :
    ∃ n : ℕ, n₀ ≤ n ∧ 2 ≤ n ∧
      20 * V * Nat.card {z : (Cayley A n → C) × Cayley A n //
        ¬ (sequenceGraph A C).Good compatible trans n (intoSequence A C n z)} <
      Nat.card ((Cayley A n → C) × Cayley A n) := by
  let d := Nat.card (A × Bool)
  let k := Nat.card C
  let s := Nat.card S
  let q := d*Q*H
  have hq : 0 < q := Nat.mul_pos (Nat.mul_pos hDpos hQpos) hHpos
  have hk' : 2*q < k := by simpa only [q, d, k, Nat.mul_assoc] using hk
  have hkp : 0 < k := lt_trans (by omega) hk'
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (20*V*s*H) (by norm_num : 1 < (2 : ℕ))
  let n := m+2+n₀
  have hn : 20*V*s*H < 2^n := hm.trans_le (Nat.pow_le_pow_right (by omega) (by dsimp [n]; omega))
  have hcoeff : 20*V*(d^n*(s*Q^n)*H^(n+1)) < k^(n+1) := by
    calc
      _ = (20*V*s*H) * q^n := by dsimp [q]; simp only [mul_pow, pow_succ]; ring
      _ < 2^n * q^n := Nat.mul_lt_mul_of_pos_right hn (pow_pos hq n)
      _ = (2*q)^n := (mul_pow ..).symm
      _ ≤ k^n := Nat.pow_le_pow_left hk'.le n
      _ ≤ k^(n+1) := Nat.pow_le_pow_right hkp (Nat.le_succ _)
  have hcount := rare_matched_bound A C S n n Q H le_rfl
    (fun z => compatible (intoSequence A C n z)) trans P hP
    (fun z j hj => hcolor _ _ hj) hQ
  have heq : {z : (Cayley A n → C) × Cayley A n //
      ¬ (allColoringsGraph A C n).Good (fun z => compatible (intoSequence A C n z)) trans n z} =
      {z : (Cayley A n → C) × Cayley A n //
      ¬ (sequenceGraph A C).Good compatible trans n (intoSequence A C n z)} := by
    congr 1
    funext z
    exact propext (not_congr (sequence_good A C compatible trans n n z).symm)
  rw [heq] at hcount
  change _ * k^(n+1) ≤ d^n*(s*Q^n)*H^(n+1)*_ at hcount
  have hroot : 0 < Nat.card ((Cayley A n → C) × Cayley A n) := Nat.card_pos
  refine ⟨n, by dsimp [n]; omega, by dsimp [n]; omega, ?_⟩
  by_contra h
  have hh := Nat.mul_le_mul_right (k^(n+1)) (Nat.le_of_not_gt h)
  have hc := Nat.mul_le_mul_left (20*V) hcount
  have hf := Nat.mul_lt_mul_of_pos_right hcoeff hroot
  nlinarith

end DiscreteFree.GraphProducer
end

end

end OAI

namespace BL

/-- Coloured graph blocks. `mv` is a partial move along a port. -/
structure GraphData where
  V : Type
  Q : Type
  D : Type
  finQ : Finite Q
  finD : Finite D
  rev : D → D
  rev_rev : ∀ e, rev (rev e) = e
  mv : V → D → Option V
  mv_rev : ∀ p e q, mv p e = some q → mv q (rev e) = some p
  col : V → Q
  col_ne : ∀ p e q, mv p e = some q → col p ≠ col q
  block : V → ℕ
  block_mv : ∀ p e q, mv p e = some q → block q = block p
  block_fin : ∀ i, {p | block p = i}.Finite
  block_ne : ∀ i, ∃ p, block p = i
  dense : ∀ i, 7 * Nat.card {p : V // block p = i} ≤
    2 * Nat.card {d : V × D // block d.1 = i ∧ (mv d.1 d.2).isSome}
  exc : V → V → D → Prop
  exc_unique : ∀ v x, block v ≠ block x → ∀ e e', exc v x e → exc v x e' → e = e'
  exc_edge : ∀ v e w x e' y, block v ≠ block x → mv v e = some w → mv x e' = some y →
    col x = col v → col y = col w → exc v x e ∨ exc w y (rev e)

open OAI.DiscreteFree

section Build

variable {Om P C R : Type} (Gr : PortGraph Om P) (colr : Om → C)

/-- The colours agree along the walk of the word from both points. -/
def MW : Om → Om → List P → Prop
  | z, z', [] => colr z = colr z'
  | z, z', e :: w => colr z = colr z' ∧ MW (Gr.move z e) (Gr.move z' e) w

theorem MW.symm : ∀ (w : List P) (z z' : Om), MW Gr colr z z' w → MW Gr colr z' z w
  | [], _, _, h => Eq.symm h
  | _ :: w, _, _, h => ⟨h.1.symm, MW.symm w _ _ h.2⟩

/-- Lengths of matched reduced words with first letter `e`. -/
def Len (z z' : Om) (e : P) : Set ℕ :=
  {t | ∃ w, Gr.Reduced (e :: w) ∧ MW Gr colr z z' (e :: w) ∧ w.length + 1 = t}

noncomputable def recd (z z' : Om) (e : P) : ℕ := sSup (Len Gr colr z z' e)

def Bdd (z z' : Om) : Prop :=
  ∃ n, ∀ w, Gr.Reduced w → MW Gr colr z z' w → w.length < n

theorem Bdd.above {z z' : Om} (h : Bdd Gr colr z z') (e : P) :
    BddAbove (Len Gr colr z z' e) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rintro t ⟨w, hr, hm, rfl⟩
  exact (hn _ hr hm).le

theorem recd_ext {z z' : Om} {e g : P} (h : Bdd Gr colr z z')
    (h' : Bdd Gr colr (Gr.move z e) (Gr.move z' e)) (hc : colr z = colr z')
    (hc' : colr (Gr.move z e) = colr (Gr.move z' e)) (hg : g ≠ Gr.reverse e) :
    recd Gr colr (Gr.move z e) (Gr.move z' e) g + 1 ≤ recd Gr colr z z' e := by
  rcases Set.eq_empty_or_nonempty (Len Gr colr (Gr.move z e) (Gr.move z' e) g) with h0 | h0
  · have h1 : recd Gr colr (Gr.move z e) (Gr.move z' e) g = 0 := by
      unfold recd
      rw [h0]
      exact csSup_empty
    rw [h1]
    exact le_csSup (h.above Gr colr e) ⟨[], List.isChain_singleton e, ⟨hc, hc'⟩, rfl⟩
  · obtain ⟨w, hr, hm, hw⟩ := Nat.sSup_mem h0 (h'.above Gr colr g)
    refine le_csSup (h.above Gr colr e) ⟨g :: w, List.isChain_cons_cons.mpr ⟨hg, hr⟩, ⟨hc, hm⟩, ?_⟩
    exact congrArg Nat.succ hw

variable (s : P → R) (G : ℕ → Om → Prop)

abbrev VV (R : Type) (G : ℕ → Om → Prop) := {p : ℕ × Om × R // G p.1 p.2.1}

open Classical in
noncomputable def mvD [Add R] (p : VV R G) (e : P) : Option (VV R G) :=
  if h : G p.1.1 (Gr.move p.1.2.1 e) then
    some ⟨(p.1.1, Gr.move p.1.2.1 e, p.1.2.2 + s e), h⟩ else none

theorem mvD_iff [Add R] (p : VV R G) (e : P) (q : VV R G) :
    mvD Gr s G p e = some q ↔ q.1 = (p.1.1, Gr.move p.1.2.1 e, p.1.2.2 + s e) := by
  unfold mvD
  constructor
  · intro h
    split_ifs at h with h1
    exact (congrArg Subtype.val (Option.some.inj h)).symm
  · intro h
    have h1 : G p.1.1 (Gr.move p.1.2.1 e) := by
      have h2 := q.2
      rw [h] at h2
      exact h2
    rw [dif_pos h1]
    exact congrArg some (Subtype.ext h.symm)

theorem mvD_isSome [Add R] (p : VV R G) (e : P) :
    (mvD Gr s G p e).isSome ↔ G p.1.1 (Gr.move p.1.2.1 e) := by
  unfold mvD
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 Bool.false_ne_true, fun h1 => absurd h1 h⟩

def blockEquiv (R : Type) (i : ℕ) : {p : VV R G // p.1.1 = i} ≃ {z // G i z} × R where
  toFun p := (⟨p.1.1.2.1, by have h := p.1.2; rw [p.2] at h; exact h⟩, p.1.1.2.2)
  invFun q := ⟨⟨(i, q.1.1, q.2), q.1.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨j, z, t⟩, h⟩, rfl⟩
    rfl
  right_inv := by
    rintro ⟨⟨z, h⟩, t⟩
    rfl

def dartEquiv [Add R] (i : ℕ) :
    {d : VV R G × P // d.1.1.1 = i ∧ (mvD Gr s G d.1 d.2).isSome} ≃
      {d : Om × P // G i d.1 ∧ G i (Gr.move d.1 d.2)} × R where
  toFun p := (⟨(p.1.1.1.2.1, p.1.2), by
    have h := p.1.1.2
    have h2 := (mvD_isSome Gr s G p.1.1 p.1.2).mp p.2.2
    rw [p.2.1] at h h2
    exact ⟨h, h2⟩⟩, p.1.1.1.2.2)
  invFun q := ⟨(⟨(i, q.1.1.1, q.2), q.1.2.1⟩, q.1.1.2), rfl,
    (mvD_isSome Gr s G ⟨(i, q.1.1.1, q.2), q.1.2.1⟩ q.1.1.2).mpr q.1.2.2⟩
  left_inv := by
    rintro ⟨⟨⟨⟨j, z, t⟩, h⟩, e⟩, rfl, h2⟩
    rfl
  right_inv := by
    rintro ⟨⟨⟨z, e⟩, h⟩, t⟩
    rfl

theorem build [Finite P] [Finite C] [AddCommGroup R] [Finite R]
    (hs0 : ∀ e, s e ≠ 0) (hsi : Function.Injective s) (hsr : ∀ e, s (Gr.reverse e) = -s e)
    (hfin : ∀ i, Finite {z // G i z}) (hne : ∀ i, ∃ z, G i z)
    (hm : ∀ i j z z', i ≠ j → G i z → G j z' → Bdd Gr colr z z')
    (hd : ∀ i, 7 * Nat.card {z // G i z} ≤
      2 * Nat.card {d : Om × P // G i d.1 ∧ G i (Gr.move d.1 d.2)}) :
    Nonempty GraphData := by
  refine ⟨{
    V := VV R G
    Q := C × R
    D := P
    finQ := inferInstance
    finD := inferInstance
    rev := Gr.reverse
    rev_rev := Gr.reverse_involutive
    mv := mvD Gr s G
    mv_rev := ?_
    col := fun p => (colr p.1.2.1, p.1.2.2)
    col_ne := ?_
    block := fun p => p.1.1
    block_mv := ?_
    block_fin := ?_
    block_ne := ?_
    dense := ?_
    exc := fun v x e => ∀ g, g ≠ e →
      recd Gr colr v.1.2.1 x.1.2.1 g < recd Gr colr v.1.2.1 x.1.2.1 e
    exc_unique := ?_
    exc_edge := ?_ }⟩
  · intro p e q h
    rw [mvD_iff] at h ⊢
    rw [h]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (Gr.move_reverse _ _).symm
    · change p.1.2.2 = p.1.2.2 + s e + s (Gr.reverse e)
      rw [hsr, add_neg_cancel_right]
  · intro p e q h h1
    rw [mvD_iff] at h
    have h2 : p.1.2.2 = q.1.2.2 := (Prod.mk.inj h1).2
    rw [h] at h2
    exact hs0 e (left_eq_add.mp h2)
  · intro p e q h
    rw [mvD_iff] at h
    rw [h]
  · intro i
    have := hfin i
    exact @Set.toFinite _ _ (Finite.of_equiv _ (blockEquiv G R i).symm)
  · intro i
    obtain ⟨z, hz⟩ := hne i
    exact ⟨⟨(i, z, 0), hz⟩, rfl⟩
  · intro i
    have h1 := Nat.card_congr (blockEquiv G R i)
    have h2 := Nat.card_congr (dartEquiv Gr s G i)
    rw [Nat.card_prod] at h1 h2
    change 7 * Nat.card {p : VV R G // p.1.1 = i} ≤
      2 * Nat.card {d : VV R G × P // d.1.1.1 = i ∧ (mvD Gr s G d.1 d.2).isSome}
    rw [h1, h2, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hd i)
  · intro v x _ e e' h h'
    by_contra hee
    exact lt_asymm (h e' (Ne.symm hee)) (h' e hee)
  · intro v e w x e' y hb hv hx hc hc'
    rw [mvD_iff] at hv hx
    have c1 : colr x.1.2.1 = colr v.1.2.1 := (Prod.mk.inj hc).1
    have c2 : x.1.2.2 = v.1.2.2 := (Prod.mk.inj hc).2
    have c3 : colr y.1.2.1 = colr w.1.2.1 := (Prod.mk.inj hc').1
    have c4 : y.1.2.2 = w.1.2.2 := (Prod.mk.inj hc').2
    have hee : e' = e := by
      rw [hv, hx, c2] at c4
      exact hsi (add_left_cancel c4)
    subst hee
    have w1 : w.1.2.1 = Gr.move v.1.2.1 e' := by rw [hv]
    have y1 : y.1.2.1 = Gr.move x.1.2.1 e' := by rw [hx]
    have w2 : w.1.1 = v.1.1 := by rw [hv]
    have y2 : y.1.1 = x.1.1 := by rw [hx]
    have b1 : Bdd Gr colr v.1.2.1 x.1.2.1 := hm _ _ _ _ hb v.2 x.2
    have b2 : Bdd Gr colr w.1.2.1 y.1.2.1 :=
      hm _ _ _ _ (by rw [w2, y2]; exact hb) w.2 y.2
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨g, hg, hg'⟩, ⟨h, hh, hh'⟩⟩ := hcon
    rw [w1, y1] at c3 b2 hh'
    have e1 := recd_ext Gr colr b1 b2 c1.symm c3.symm hh
    have v3 := Gr.move_reverse v.1.2.1 e'
    have x3 := Gr.move_reverse x.1.2.1 e'
    have e2 := recd_ext Gr colr (z := Gr.move v.1.2.1 e') (z' := Gr.move x.1.2.1 e')
      (e := Gr.reverse e') (g := g) b2 (by rw [v3, x3]; exact b1) c3.symm
      (by rw [v3, x3]; exact c1.symm) (by rw [Gr.reverse_involutive e']; exact hg)
    rw [v3, x3] at e2
    omega

end Build

theorem dens {X P : Type} [Finite X] [Finite P] (Gr : PortGraph X P) (hP : Nat.card P = 4)
    (g : X → Prop) (h : 20 * Nat.card {x // ¬ g x} < Nat.card X) :
    0 < Nat.card {x // g x} ∧ 7 * Nat.card {x // g x} ≤
      2 * Nat.card {d : X × P // g d.1 ∧ g (Gr.move d.1 d.2)} := by
  classical
  have h1 := Nat.card_congr (Equiv.sumCompl g)
  rw [Nat.card_sum] at h1
  let f : {x // g x} × P → {d : X × P // g d.1 ∧ g (Gr.move d.1 d.2)} ⊕ {x // ¬ g x} × P :=
    fun d => if hd : g (Gr.move d.1.1 d.2) then Sum.inl ⟨(d.1.1, d.2), d.1.2, hd⟩
      else Sum.inr (⟨Gr.move d.1.1 d.2, hd⟩, Gr.reverse d.2)
  have hp : ∀ d (hd : g (Gr.move d.1.1 d.2)), f d = Sum.inl ⟨(d.1.1, d.2), d.1.2, hd⟩ :=
    fun d hd => dif_pos hd
  have hn : ∀ d (hd : ¬ g (Gr.move d.1.1 d.2)),
      f d = Sum.inr (⟨Gr.move d.1.1 d.2, hd⟩, Gr.reverse d.2) := fun d hd => dif_neg hd
  have hf : Function.Injective f := by
    rintro ⟨⟨x, hx⟩, e⟩ ⟨⟨y, hy⟩, e'⟩ hxy
    by_cases a : g (Gr.move x e) <;> by_cases b : g (Gr.move y e')
    · rw [hp _ a, hp _ b] at hxy
      have h3 := congrArg Subtype.val (Sum.inl.inj hxy)
      have h4 : x = y := congrArg Prod.fst h3
      have h5 : e = e' := congrArg Prod.snd h3
      subst h4 h5
      rfl
    · rw [hp _ a, hn _ b] at hxy
      cases hxy
    · rw [hn _ a, hp _ b] at hxy
      cases hxy
    · rw [hn _ a, hn _ b] at hxy
      have h3 := Sum.inr.inj hxy
      have h4 : Gr.move x e = Gr.move y e' := congrArg Subtype.val (congrArg Prod.fst h3)
      have h5 : e = e' := Gr.reverse_involutive.injective (congrArg Prod.snd h3)
      subst h5
      have h6 : x = y := by rw [← Gr.move_reverse x e, h4, Gr.move_reverse]
      subst h6
      rfl
  have h2 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, hP] at h2
  omega

open OAI.DiscreteFree.GraphProducer

abbrev Om33 : Type := Vertex (Fin 2) (Fin 33)

noncomputable abbrev Gr33 : PortGraph Om33 (Fin 2 × Bool) := sequenceGraph (Fin 2) (Fin 33)

noncomputable abbrev col33 : Om33 → Fin 33 := sequenceColor (Fin 2) (Fin 33)

/-- The finitely many vertices in the layers below `n₀`. -/
def Small (n₀ : ℕ) : Type := {z : Om33 // z.1 < n₀}

theorem small_finite (n₀ : ℕ) : Finite (Small n₀) := by
  let f : Small n₀ → Σ k : Fin n₀, (Cayley (Fin 2) k.1 → Fin 33) × Cayley (Fin 2) k.1 :=
    fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
  let g : (Σ k : Fin n₀, (Cayley (Fin 2) k.1 → Fin 33) × Cayley (Fin 2) k.1) → Om33 :=
    fun p => ⟨p.1.1, p.2⟩
  have hf : Function.Injective f := by
    intro z z' h
    have h1 : g (f z) = g (f z') := congrArg g h
    exact Subtype.ext h1
  exact Finite.of_injective f hf

def cmp (n₀ : ℕ) (z : Om33) (j : Small n₀) : Prop := col33 z = col33 j.1

def trn (n₀ : ℕ) (j k : Small n₀) : Prop := ∃ e, Gr33.move j.1 e = k.1

theorem matched_of_MW (n₀ : ℕ) : ∀ (w : List (Fin 2 × Bool)) (z z' : Om33) (h : z'.1 < n₀),
    MW Gr33 col33 z z' w → Gr33.Matched (cmp n₀) (trn n₀) z ⟨z', h⟩ w
  | [], _, _, _, hm => hm
  | e :: w, z, z', h, hm =>
    ⟨hm.1, ⟨Gr33.move z' e, h⟩, ⟨e, rfl⟩, matched_of_MW n₀ w (Gr33.move z e) (Gr33.move z' e) h hm.2⟩

def Gd (n₀ n : ℕ) (z : Om33) : Prop := z.1 = n ∧ Gr33.Good (cmp n₀) (trn n₀) n z

def layerEquiv (n : ℕ) :
    ((Cayley (Fin 2) n → Fin 33) × Cayley (Fin 2) n) ≃ {z : Om33 // z.1 = n} where
  toFun z := ⟨⟨n, z⟩, rfl⟩
  invFun x := x.2 ▸ x.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_, z⟩, rfl⟩
    rfl

theorem trn_card (n₀ : ℕ) (j : Small n₀) : Nat.card {k : Small n₀ // trn n₀ j k} ≤ 4 := by
  let f : {k : Small n₀ // trn n₀ j k} → Fin 2 × Bool := fun k => k.2.choose
  have h := Nat.card_le_card_of_injective f (by
    intro k k' h
    have a := k.2.choose_spec
    have b := k'.2.choose_spec
    change k.2.choose = k'.2.choose at h
    rw [h] at a
    exact Subtype.ext (Subtype.ext (a.symm.trans b)))
  simpa using h

theorem rare (n₀ : ℕ) : ∃ n, n₀ ≤ n ∧
    20 * Nat.card {x : {z : Om33 // z.1 = n} // ¬ Gr33.Good (cmp n₀) (trn n₀) n x.1} <
      Nat.card {z : Om33 // z.1 = n} := by
  classical
  have := small_finite n₀
  let : Fintype (Small n₀) := Fintype.ofFinite _
  obtain ⟨n, h1, _, h3⟩ := exists_rare_component (Fin 2) (Fin 33) (Small n₀) n₀ 4 1 1
    (by norm_num) (by norm_num) Nat.card_pos (by simp) (cmp n₀) (trn n₀)
    (fun j => {col33 j.1}) (fun j => (Finset.card_singleton _).le)
    (fun z j h => Finset.mem_singleton.mpr h)
    (fun j => by rw [← Nat.card_eq_fintype_card]; exact trn_card n₀ j)
  have c1 := Nat.card_congr (layerEquiv n)
  have c2 : Nat.card {z : (Cayley (Fin 2) n → Fin 33) × Cayley (Fin 2) n //
      ¬ Gr33.Good (cmp n₀) (trn n₀) n (intoSequence (Fin 2) (Fin 33) n z)} =
      Nat.card {x : {z : Om33 // z.1 = n} // ¬ Gr33.Good (cmp n₀) (trn n₀) n x.1} :=
    Nat.card_congr ((layerEquiv n).subtypeEquiv fun _ => Iff.rfl)
  refine ⟨n, h1, ?_⟩
  rw [← c1, ← c2]
  rw [mul_one] at h3
  exact h3

theorem seqs : ∃ N cut : ℕ → ℕ, (∀ i j, i < j → N i < cut j) ∧ ∀ i,
    20 * Nat.card {x : {z : Om33 // z.1 = N i} //
      ¬ Gr33.Good (cmp (cut i)) (trn (cut i)) (N i) x.1} <
      Nat.card {z : Om33 // z.1 = N i} := by
  choose nu h1 h2 using rare
  let cut : ℕ → ℕ := fun i => Nat.rec (motive := fun _ => ℕ) 0 (fun _ c => nu c + 1) i
  have hs : ∀ i, cut (i + 1) = nu (cut i) + 1 := fun _ => rfl
  have hmono : Monotone cut := monotone_nat_of_le_succ fun i => by
    rw [hs]
    exact (h1 _).trans (Nat.le_succ _)
  refine ⟨fun i => nu (cut i), cut, ?_, fun i => h2 _⟩
  intro i j hij
  have h4 : cut (i + 1) ≤ cut j := hmono hij
  rw [hs] at h4
  exact h4

noncomputable def layer (n : ℕ) : PortGraph {z : Om33 // z.1 = n} (Fin 2 × Bool) where
  reverse := Gr33.reverse
  reverse_involutive := Gr33.reverse_involutive
  move x e := ⟨Gr33.move x.1 e, x.2⟩
  move_reverse x e := Subtype.ext (Gr33.move_reverse x.1 e)

def goodDartEquiv (n₀ n : ℕ) :
    {d : {z : Om33 // z.1 = n} × (Fin 2 × Bool) // Gr33.Good (cmp n₀) (trn n₀) n d.1.1 ∧
      Gr33.Good (cmp n₀) (trn n₀) n ((layer n).move d.1 d.2).1} ≃
      {d : Om33 × (Fin 2 × Bool) // Gd n₀ n d.1 ∧ Gd n₀ n (Gr33.move d.1 d.2)} where
  toFun d := ⟨(d.1.1.1, d.1.2), ⟨d.1.1.2, d.2.1⟩, ⟨d.1.1.2, d.2.2⟩⟩
  invFun d := ⟨(⟨d.1.1, d.2.1.1⟩, d.1.2), d.2.1.2, d.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sg (e : Fin 2 × Bool) : ZMod 5 :=
  if e.1 = 0 then (if e.2 then 1 else 4) else (if e.2 then 2 else 3)

theorem sg_ne : ∀ e, sg e ≠ 0 := by decide

theorem sg_inj : ∀ a b, sg a = sg b → a = b := by decide

theorem sg_neg : ∀ e : Fin 2 × Bool, sg (e.1, !e.2) = -sg e := by decide

theorem exists_graphData : Nonempty GraphData := by
  obtain ⟨N, cut, h1, h3⟩ := seqs
  have fin : ∀ n, Finite {z : Om33 // z.1 = n} := fun n => Finite.of_equiv _ (layerEquiv n)
  have hd := fun i => dens (layer (N i)) (by simp)
    (fun x => Gr33.Good (cmp (cut i)) (trn (cut i)) (N i) x.1) (h3 i)
  have e1 : ∀ i, Nat.card {x : {z : Om33 // z.1 = N i} //
      Gr33.Good (cmp (cut i)) (trn (cut i)) (N i) x.1} =
      Nat.card {z : Om33 // Gd (cut i) (N i) z} := fun i =>
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun z : Om33 => z.1 = N i)
      (fun z => Gr33.Good (cmp (cut i)) (trn (cut i)) (N i) z))
  have e2 := fun i => Nat.card_congr (goodDartEquiv (cut i) (N i))
  have key : ∀ i j z z', i < j → Gd (cut i) (N i) z → Gd (cut j) (N j) z' →
      Bdd Gr33 col33 z' z := by
    intro i j z z' hij hz hz'
    refine ⟨N j, fun w hr hm => ?_⟩
    have hlt : z.1 < cut j := by
      rw [hz.1]
      exact h1 i j hij
    exact PortGraph.Good.length_lt Gr33 _ _ hz'.2 hr (matched_of_MW (cut j) w z' z hlt hm)
  refine build Gr33 col33 sg (fun i => Gd (cut i) (N i)) sg_ne (fun a b h => sg_inj a b h)
    (fun e => sg_neg e) ?_ ?_ ?_ ?_
  · intro i
    have := fin (N i)
    exact Finite.of_injective
      (fun x : {z : Om33 // Gd (cut i) (N i) z} => (⟨x.1, x.2.1⟩ : {z : Om33 // z.1 = N i}))
      (fun a b h => Subtype.ext (congrArg (fun y : {z : Om33 // z.1 = N i} => y.1) h))
  · intro i
    have h := (hd i).1
    rw [e1 i] at h
    obtain ⟨⟨z⟩, _⟩ := Nat.card_pos_iff.mp h
    exact ⟨z.1, z.2⟩
  · intro i j z z' hij hz hz'
    rcases lt_or_gt_of_ne hij with h | h
    · obtain ⟨n, hn⟩ := key i j z z' h hz hz'
      exact ⟨n, fun w hr hm => hn w hr (MW.symm Gr33 col33 w _ _ hm)⟩
    · exact key j i z' z h hz' hz
  · intro i
    have h := (hd i).2
    rw [e1 i] at h
    exact h.trans_eq (congrArg (2 * ·) (e2 i))

end BL

/-! ## The renormed space of bounded functions -/
namespace BL

/-- What the space must satisfy: `ev` reads a vector as a bounded function on `V`, and the norm is
`max (sup |f|) (2/3 * sup over edges of |f p| + |f q|)`. -/
structure Model (V : Type) (Adj : V → V → Prop) (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  ev : X →ₗ[ℝ] (V → ℝ)
  ev_inj : Function.Injective ev
  ev_surj : ∀ f : V → ℝ, (∃ C, ∀ p, |f p| ≤ C) → ∃ x, ev x = f
  norm_le : ∀ (x : X) (c : ℝ), 0 ≤ c →
    (‖x‖ ≤ c ↔ (∀ p, |ev x p| ≤ c) ∧ ∀ p q, Adj p q → |ev x p| + |ev x q| ≤ 3 / 2 * c)

namespace SpaceAux

/-- `c` bounds the function `f` in the edge norm. -/
def Good {V : Type} (Adj : V → V → Prop) (f : V → ℝ) (c : ℝ) : Prop :=
  (∀ p, |f p| ≤ c) ∧ ∀ p q, Adj p q → |f p| + |f q| ≤ 3 / 2 * c

/-- The edge norm. -/
noncomputable def nrm {V : Type} (Adj : V → V → Prop) (f : V → ℝ) : ℝ :=
  sInf {c | 0 ≤ c ∧ Good Adj f c}

theorem nrm_nonneg {V : Type} (Adj : V → V → Prop) (f : V → ℝ) : 0 ≤ nrm Adj f :=
  Real.sInf_nonneg fun _ h => h.1

theorem nrm_le {V : Type} {Adj : V → V → Prop} {f : V → ℝ} (hf : ∃ C, ∀ p, |f p| ≤ C) {c : ℝ}
    (hc : 0 ≤ c) : nrm Adj f ≤ c ↔ Good Adj f c := by
  constructor
  · intro h
    have key : ∀ ε : ℝ, 0 < ε → Good Adj f (c + ε) := by
      intro ε hε
      have hne : {c | 0 ≤ c ∧ Good Adj f c}.Nonempty := by
        obtain ⟨C, hC⟩ := hf
        have h1 := le_max_left C 0
        have h2 := le_max_right C 0
        refine ⟨2 * max C 0, by linarith, fun p => ?_, fun p q _ => ?_⟩
        · have := hC p
          linarith
        · have := hC p
          have := hC q
          linarith
      have hlt : nrm Adj f < c + ε := by linarith
      obtain ⟨d, ⟨_, hd⟩, hdc⟩ := exists_lt_of_csInf_lt hne hlt
      refine ⟨fun p => (hd.1 p).trans hdc.le, fun p q hpq => ?_⟩
      have := hd.2 p q hpq
      linarith
    refine ⟨fun p => le_of_forall_pos_le_add fun ε hε => (key ε hε).1 p,
      fun p q hpq => le_of_forall_pos_le_add fun ε hε => ?_⟩
    have := (key (2 / 3 * ε) (by positivity)).2 p q hpq
    linarith
  · intro h
    exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc, h⟩

/-- Bounded functions on `V`. -/
def bdd (V : Type) : Submodule ℝ (V → ℝ) where
  carrier := {f | ∃ C, ∀ p, |f p| ≤ C}
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun p => (abs_add_le _ _).trans (add_le_add (hC p) (hD p))⟩
  zero_mem' := ⟨0, fun p => by simp⟩
  smul_mem' := by
    rintro r f ⟨C, hC⟩
    refine ⟨|r| * C, fun p => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC p) (abs_nonneg r)

/-- Bounded functions on `V`, to carry the edge norm. -/
def Sp (V : Type) (_ : V → V → Prop) : Type := bdd V

section
variable {V : Type} {Adj : V → V → Prop}

noncomputable instance : AddCommGroup (Sp V Adj) := inferInstanceAs (AddCommGroup (bdd V))
noncomputable instance : Module ℝ (Sp V Adj) := inferInstanceAs (Module ℝ (bdd V))

/-- Evaluation. -/
noncomputable def ev : Sp V Adj →ₗ[ℝ] (V → ℝ) := (bdd V).subtype

/-- A bounded function as a vector. -/
def mk (f : V → ℝ) (h : ∃ C, ∀ p, |f p| ≤ C) : Sp V Adj := ⟨f, h⟩

theorem ev_mk (f : V → ℝ) (h : ∃ C, ∀ p, |f p| ≤ C) : ev (mk f h : Sp V Adj) = f := rfl

theorem ev_bdd (x : Sp V Adj) : ∃ C, ∀ p, |ev x p| ≤ C := x.2

theorem ev_inj : Function.Injective (ev : Sp V Adj →ₗ[ℝ] (V → ℝ)) := Subtype.val_injective

theorem ev_add (x y : Sp V Adj) (p : V) : ev (x + y) p = ev x p + ev y p := rfl
theorem ev_neg (x : Sp V Adj) (p : V) : ev (-x) p = -ev x p := rfl
theorem ev_sub (x y : Sp V Adj) (p : V) : ev (x - y) p = ev x p - ev y p := rfl
theorem ev_smul (r : ℝ) (x : Sp V Adj) (p : V) : ev (r • x) p = r * ev x p := rfl
theorem ev_zero (p : V) : ev (0 : Sp V Adj) p = 0 := rfl

theorem good_nrm (x : Sp V Adj) : Good Adj (ev x) (nrm Adj (ev x)) :=
  (nrm_le (ev_bdd x) (nrm_nonneg _ _)).1 le_rfl

noncomputable instance : NormedAddCommGroup (Sp V Adj) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x => nrm Adj (ev x)
      map_zero' := by
        refine le_antisymm ((nrm_le (ev_bdd 0) le_rfl).2
          ⟨fun p => ?_, fun p q _ => ?_⟩) (nrm_nonneg _ _)
        · simp
        · simp
      add_le' := fun x y => by
        have hx := good_nrm x
        have hy := good_nrm y
        refine (nrm_le (ev_bdd _) (add_nonneg (nrm_nonneg _ _) (nrm_nonneg _ _))).2
          ⟨fun p => ?_, fun p q hpq => ?_⟩
        · rw [ev_add]
          exact (abs_add_le _ _).trans (add_le_add (hx.1 p) (hy.1 p))
        · rw [ev_add, ev_add]
          have h1 := abs_add_le (ev x p) (ev y p)
          have h2 := abs_add_le (ev x q) (ev y q)
          have h3 := hx.2 p q hpq
          have h4 := hy.2 p q hpq
          linarith
      neg' := fun x => by
        simp only [nrm, Good, ev_neg, abs_neg]
      eq_zero_of_map_eq_zero' := fun x hx => by
        have h := good_nrm x
        refine ev_inj (funext fun p => ?_)
        have h1 := h.1 p
        have h2 : nrm Adj (ev x) = 0 := hx
        rw [h2] at h1
        rw [ev_zero]
        exact abs_nonpos_iff.1 h1 }

theorem norm_le_iff (x : Sp V Adj) {c : ℝ} (hc : 0 ≤ c) : ‖x‖ ≤ c ↔ Good Adj (ev x) c :=
  nrm_le (ev_bdd x) hc

theorem good_norm (x : Sp V Adj) : Good Adj (ev x) ‖x‖ := good_nrm x

noncomputable instance : NormedSpace ℝ (Sp V Adj) where
  norm_smul_le r x := by
    have hx := good_norm x
    rw [Real.norm_eq_abs]
    refine (norm_le_iff _ (mul_nonneg (abs_nonneg r) (norm_nonneg x))).2
      ⟨fun p => ?_, fun p q hpq => ?_⟩
    · rw [ev_smul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hx.1 p) (abs_nonneg r)
    · rw [ev_smul, ev_smul, abs_mul, abs_mul]
      have h := mul_le_mul_of_nonneg_left (hx.2 p q hpq) (abs_nonneg r)
      linarith

instance : CompleteSpace (Sp V Adj) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : ∀ p, ∃ a, Filter.Tendsto (fun n => ev (u n) p) Filter.atTop (nhds a) := by
    intro p
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm] at h
    rw [Real.dist_eq, ← ev_sub]
    exact ((good_norm _).1 p).trans_lt h
  choose f hf using hc
  obtain ⟨C, hC⟩ := hu.norm_bddAbove
  have hfb : ∃ C, ∀ p, |f p| ≤ C := by
    refine ⟨C, fun p => le_of_tendsto' (hf p).abs fun n => ?_⟩
    exact ((good_norm (u n)).1 p).trans (hC ⟨n, rfl⟩)
  refine ⟨mk f hfb, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hle : ‖u n - mk f hfb‖ ≤ ε / 2 := by
    have hg : ∀ m, N ≤ m → Good Adj (ev (u n - u m)) (ε / 2) := by
      intro m hm
      have h := hN n hn m hm
      rw [dist_eq_norm] at h
      exact (norm_le_iff _ (by positivity)).1 h.le
    have ht : ∀ p, Filter.Tendsto (fun m => |ev (u n - u m) p|) Filter.atTop
        (nhds |ev (u n - mk f hfb) p|) := fun p => (tendsto_const_nhds.sub (hf p)).abs
    refine (norm_le_iff _ (by positivity)).2 ⟨fun p => ?_, fun p q hpq => ?_⟩
    · exact le_of_tendsto (ht p) (Filter.eventually_atTop.2 ⟨N, fun m hm => (hg m hm).1 p⟩)
    · exact le_of_tendsto ((ht p).add (ht q))
        (Filter.eventually_atTop.2 ⟨N, fun m hm => (hg m hm).2 p q hpq⟩)
  rw [dist_eq_norm]
  linarith

noncomputable instance : Lattice (Sp V Adj) where
  le x y := ∀ p, ev x p ≤ ev y p
  le_refl x p := le_rfl
  le_trans x y z h1 h2 p := (h1 p).trans (h2 p)
  le_antisymm x y h1 h2 := ev_inj (funext fun p => le_antisymm (h1 p) (h2 p))
  sup x y := mk (fun p => max (ev x p) (ev y p)) (by
    obtain ⟨C, hC⟩ := ev_bdd x
    obtain ⟨D, hD⟩ := ev_bdd y
    exact ⟨max C D, fun p => abs_max_le_max_abs_abs.trans (max_le_max (hC p) (hD p))⟩)
  inf x y := mk (fun p => min (ev x p) (ev y p)) (by
    obtain ⟨C, hC⟩ := ev_bdd x
    obtain ⟨D, hD⟩ := ev_bdd y
    exact ⟨max C D, fun p => abs_min_le_max_abs_abs.trans (max_le_max (hC p) (hD p))⟩)
  le_sup_left x y p := le_max_left _ _
  le_sup_right x y p := le_max_right _ _
  sup_le x y z h1 h2 p := max_le (h1 p) (h2 p)
  inf_le_left x y p := min_le_left _ _
  inf_le_right x y p := min_le_right _ _
  le_inf x y z h1 h2 p := le_min (h1 p) (h2 p)

theorem banachLattice : IsBanachLattice (Sp V Adj) := by
  refine ⟨fun x y z h p => ?_, fun c x hc hx p => ?_, fun x y h => ?_⟩
  · rw [ev_add, ev_add]
    exact add_le_add_left (h p) _
  · rw [ev_smul]
    exact mul_nonneg hc (hx p)
  · have h' : ∀ p, |ev x p| ≤ |ev y p| := h
    have hy := good_norm y
    refine (norm_le_iff _ (norm_nonneg y)).2 ⟨fun p => (h' p).trans (hy.1 p), fun p q hpq => ?_⟩
    exact (add_le_add (h' p) (h' q)).trans (hy.2 p q hpq)

/-- Finitely many bounded functions are almost constant on the cells of a finite partition. -/
theorem exists_cells (t : Set (Sp V Adj)) (ht : t.Finite) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (R : Type) (_ : Finite R) (l : V → R) (g : R → V),
      ∀ f ∈ t, ∀ p, |ev f (g (l p)) - ev f p| ≤ δ := by
  have : Finite t := ht
  let L : V → t → ℤ := fun p f => ⌊ev f.1 p / δ⌋
  have hL : (Set.range L).Finite := by
    refine (Set.Finite.pi' fun f : t => Set.finite_Icc ⌊-‖f.1‖ / δ⌋ ⌊‖f.1‖ / δ⌋).subset ?_
    rintro _ ⟨p, rfl⟩ f
    have h := abs_le.1 ((good_norm f.1).1 p)
    exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right h.1 hδ.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right h.2 hδ.le)⟩
  refine ⟨Set.range L, hL, fun p => ⟨L p, p, rfl⟩, fun a => a.2.choose, fun f hf p => ?_⟩
  have h1 : L (Exists.choose (⟨p, rfl⟩ : ∃ q, L q = L p)) = L p :=
    Exists.choose_spec (⟨p, rfl⟩ : ∃ q, L q = L p)
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun h1 ⟨f, hf⟩)
  rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h2
  exact h2.le

theorem approx : HasApproxProperty (Sp V Adj) := by
  intro K hK ε hε
  obtain ⟨t, ht, hKt⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 8) (by positivity)
  obtain ⟨R, _, l, g, hlg⟩ := exists_cells t ht (ε / 8) (by positivity)
  have := Fintype.ofFinite R
  let A : (R → ℝ) →ₗ[ℝ] Sp V Adj :=
    { toFun := fun h => mk (fun p => h (l p)) ⟨‖h‖, fun p => norm_le_pi_norm h (l p)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let B : Sp V Adj →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun x r => ev x (g r)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hAB : ∀ x p, ev (A (B x)) p = ev x (g (l p)) := fun _ _ => rfl
  have hbound : ∀ x, ‖(A.comp B) x‖ ≤ 2 * ‖x‖ := by
    intro x
    have h0 := norm_nonneg x
    have hx := (good_norm x).1
    refine (norm_le_iff _ (by positivity)).2 ⟨fun p => ?_, fun p q _ => ?_⟩
    · rw [LinearMap.comp_apply, hAB]
      have := hx (g (l p))
      linarith
    · rw [LinearMap.comp_apply, hAB, hAB]
      have := hx (g (l p))
      have := hx (g (l q))
      linarith
  refine ⟨(A.comp B).mkContinuous 2 hbound, ?_, fun x hx => ?_⟩
  · exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range B A)
  · obtain ⟨f, hf, hxf⟩ := Set.mem_iUnion₂.1 (hKt hx)
    rw [Metric.mem_ball, dist_eq_norm] at hxf
    have hd : ∀ p, |ev ((A.comp B).mkContinuous 2 hbound x - x) p| ≤ 3 * (ε / 8) := by
      intro p
      have h1 := abs_le.1 (((good_norm (x - f)).1 p).trans hxf.le)
      have h2 := abs_le.1 (((good_norm (x - f)).1 (g (l p))).trans hxf.le)
      have h3 := abs_le.1 (hlg f hf p)
      rw [ev_sub] at h1 h2
      have e : ev ((A.comp B).mkContinuous 2 hbound x - x) p = ev x (g (l p)) - ev x p := rfl
      rw [e, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    have hle : ‖(A.comp B).mkContinuous 2 hbound x - x‖ ≤ ε / 2 := by
      refine (norm_le_iff _ (by positivity)).2 ⟨fun p => ?_, fun p q _ => ?_⟩
      · have := hd p
        linarith
      · have := hd p
        have := hd q
        linarith
    linarith

end

end SpaceAux

theorem exists_space (V : Type) (Adj : V → V → Prop) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : Lattice X), IsBanachLattice X ∧ HasApproxProperty X ∧ Nonempty (Model V Adj X) :=
  ⟨SpaceAux.Sp V Adj, inferInstance, inferInstance, inferInstance, inferInstance,
    SpaceAux.banachLattice, SpaceAux.approx,
    ⟨{ ev := SpaceAux.ev
       ev_inj := SpaceAux.ev_inj
       ev_surj := fun f hf => ⟨SpaceAux.mk f hf, rfl⟩
       norm_le := fun x _ hc => SpaceAux.norm_le_iff x hc }⟩⟩

theorem functional_vanish {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (φ : X →L[ℝ] ℝ)
    (u : ℕ → X) (C : ℝ)
    (hu : ∀ (I : Finset ℕ) (s : ℕ → ℝ), (∀ i, |s i| ≤ 1) → ‖∑ i ∈ I, s i • u i‖ ≤ C) :
    Filter.Tendsto (fun i => φ (u i)) Filter.atTop (nhds 0) := by
  have hs : Summable fun i => |φ (u i)| := by
    refine summable_of_sum_le (c := ‖φ‖ * C) (fun _ => abs_nonneg _) fun I => ?_
    have h := hu I (fun i => if 0 ≤ φ (u i) then 1 else -1) (fun i => by
      split_ifs <;> simp)
    have e : ∑ i ∈ I, |φ (u i)| =
        φ (∑ i ∈ I, (if 0 ≤ φ (u i) then (1 : ℝ) else -1) • u i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · rw [abs_of_neg (not_le.1 h0), neg_one_mul]
    rw [e]
    exact (le_abs_self _).trans ((φ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg φ)))
  exact (Summable.of_abs hs).tendsto_atTop_zero

theorem finrank_vanish {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : X →L[ℝ] X)
    (hT : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) (u : ℕ → X) (C : ℝ)
    (hu : ∀ (I : Finset ℕ) (s : ℕ → ℝ), (∀ i, |s i| ≤ 1) → ‖∑ i ∈ I, s i • u i‖ ≤ C) :
    Filter.Tendsto (fun i => ‖T (u i)‖) Filter.atTop (nhds 0) := by
  let R := LinearMap.range T.toLinearMap
  let S : X →L[ℝ] R := T.codRestrict R (fun x => ⟨x, rfl⟩)
  let e : R ≃L[ℝ] (Fin (Module.finrank ℝ R) → ℝ) :=
    (Module.finBasis ℝ R).equivFun.toContinuousLinearEquiv
  have h1 : Filter.Tendsto (fun i => e (S (u i))) Filter.atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro j
    exact functional_vanish
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ R) => ℝ) j).comp
        ((e : R →L[ℝ] (Fin (Module.finrank ℝ R) → ℝ)).comp S)) u C hu
  have h2 : Filter.Tendsto (fun i => S (u i)) Filter.atTop (nhds 0) := by
    have h := (e.symm.continuous.tendsto 0).comp h1
    rw [map_zero] at h
    refine h.congr fun i => ?_
    exact e.symm_apply_apply _
  have h3 := h2.norm
  rw [norm_zero] at h3
  exact h3

end BL

/-! ## Failure of the metric approximation property -/
namespace BL.NM

def _root_.BL.GraphData.Adj (G : GraphData) (p q : G.V) : Prop := ∃ e, G.mv p e = some q

section NotMap

variable {V : Type} {Adj : V → V → Prop} {G : GraphData}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Classical in
/-- The vector with prescribed bounded coordinates. -/
noncomputable def mk (M : Model V Adj X) (f : V → ℝ) : X :=
  if h : ∃ C, ∀ p, |f p| ≤ C then (M.ev_surj f h).choose else 0

theorem ev_mk (M : Model V Adj X) (f : V → ℝ) (C : ℝ) (h : ∀ p, |f p| ≤ C) :
    M.ev (mk M f) = f := by
  have h' : ∃ C, ∀ p, |f p| ≤ C := ⟨C, h⟩
  rw [mk, dif_pos h']
  exact (M.ev_surj f h').choose_spec

/-- Step (0). -/
theorem contr (M : Model V Adj X) (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1) (x : X)
    (h1 : ∀ p, |M.ev x p| ≤ 1) (h2 : ∀ p q, Adj p q → |M.ev x p| + |M.ev x q| ≤ 3 / 2) :
    (∀ p, |M.ev (T x) p| ≤ 1) ∧
      ∀ p q, Adj p q → |M.ev (T x) p| + |M.ev (T x) q| ≤ 3 / 2 := by
  have hx : ‖x‖ ≤ 1 := (M.norm_le x 1 zero_le_one).2 ⟨h1, fun p q h => by linarith [h2 p q h]⟩
  have hTx : ‖T x‖ ≤ 1 := by
    calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ 1 * 1 := mul_le_mul hT hx (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨a, b⟩ := (M.norm_le _ 1 zero_le_one).1 hTx
  exact ⟨a, fun p q h => by linarith [b p q h]⟩

open Classical in
/-- Step (0) for functions that are at most one on one colour and at most a half elsewhere. -/
theorem contr_colour (M : Model G.V G.Adj X) (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1) (x : X) (a : G.Q)
    (h : ∀ p, |M.ev x p| ≤ if G.col p = a then 1 else 1 / 2) (v : G.V) :
    |M.ev (T x) v| ≤ 1 := by
  refine (contr M T hT x (fun p => (h p).trans ?_) ?_).1 v
  · split_ifs <;> norm_num
  · rintro p q ⟨e, he⟩
    have hc := G.col_ne p e q he
    have hp := h p
    have hq := h q
    split_ifs at hp hq with h3 h4
    · exact absurd (h3.trans h4.symm) hc
    all_goals linarith

open Classical in
/-- Step (1). -/
theorem off_colour (M : Model G.V G.Adj X) (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1) {ε : ℝ} (v : G.V)
    (one h : X) (h1 : ∀ x, M.ev one x = if G.col x = G.col v then 1 else 0)
    (h1v : |M.ev (T one) v - 1| ≤ ε) (hh : ∀ x, |M.ev h x| ≤ 1)
    (h0 : ∀ x, G.col x = G.col v → M.ev h x = 0) : |M.ev (T h) v| ≤ 2 * ε := by
  have key : ∀ s : ℝ, |s| = 1 / 2 → |M.ev (T one) v + s * M.ev (T h) v| ≤ 1 := by
    intro s hs
    have := contr_colour M T hT (one + s • h) (G.col v) (fun p => ?_) v
    · simpa only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
      by_cases hc : G.col p = G.col v
      · simp [hc, h0 p hc]
      · simp only [hc, if_false, zero_add, abs_mul, hs]
        linarith [hh p]
  have k1 := abs_le.1 (key (1 / 2) (by norm_num [abs_of_pos]))
  have k2 := abs_le.1 (key (-(1 / 2)) (by rw [abs_neg]; norm_num [abs_of_pos]))
  have k3 := abs_le.1 h1v
  exact abs_le.2 ⟨by linarith, by linarith⟩

open Classical in
/-- Step (2). -/
theorem half (M : Model G.V G.Adj X) (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1) (v : G.V)
    (one U : X) (h1 : ∀ x, M.ev one x = if G.col x = G.col v then 1 else 0)
    (h0 : ∀ x, 0 ≤ M.ev U x) (hU : ∀ x, M.ev U x ≤ if G.col x = G.col v then 1 / 2 else 0) :
    M.ev (T U) v ≤ 1 / 2 := by
  have k1 := contr_colour M T hT one (G.col v) (fun p => by
    rw [h1]; split_ifs <;> norm_num) v
  have k2 := contr_colour M T hT ((4 : ℝ) • U - one) (G.col v) (fun p => by
    have a := h0 p
    have b := hU p
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1]
    split_ifs at b ⊢ <;> exact abs_le.2 ⟨by linarith, by linarith⟩) v
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at k2
  linarith [(abs_le.1 k1).2, (abs_le.1 k2).2]

open Classical in
/-- Step (3). -/
theorem rare (M : Model G.V G.Adj X) (T : X →L[ℝ] X)
    (hT : FiniteDimensional ℝ (LinearMap.range T.toLinearMap)) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ a : G.Q, ∃ y : X,
      (∀ x, M.ev y x = if G.block x = i ∧ G.col x = a then 1 else 0) ∧
        ∀ v, |M.ev (T y) v| ≤ ε := by
  have := G.finQ
  let g : G.Q → ℕ → G.V → ℝ := fun a i x => if G.block x = i ∧ G.col x = a then 1 else 0
  have hg : ∀ a i, M.ev (mk M (g a i)) = g a i := fun a i => ev_mk M _ 1 fun p => by
    simp only [g]; split_ifs <;> norm_num
  have hb : ∀ (a : G.Q) (I : Finset ℕ) (s : ℕ → ℝ), (∀ i, |s i| ≤ 1) →
      ∀ p, |M.ev (∑ i ∈ I, s i • mk M (g a i)) p| ≤ 1 := by
    intro a I s hs p
    have h : M.ev (∑ i ∈ I, s i • mk M (g a i)) p =
        ∑ i ∈ I, if G.block p = i then (if G.col p = a then s i else 0) else 0 := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hg]
      simp only [g, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : G.block p = i <;> by_cases h2 : G.col p = a <;> simp [h1, h2]
    rw [h, Finset.sum_ite_eq]
    split_ifs
    · exact hs _
    · simp
    · simp
  have key : ∀ a, ∀ᶠ i in Filter.atTop, ‖T (mk M (g a i))‖ < ε := fun a =>
    (finrank_vanish T hT (fun i => mk M (g a i)) (4 / 3) fun I s hs =>
      (M.norm_le _ _ (by norm_num)).2 ⟨fun p => (hb a I s hs p).trans (by norm_num),
        fun p q _ => by linarith [hb a I s hs p, hb a I s hs q]⟩).eventually_lt_const hε
  obtain ⟨i, hi⟩ := (Filter.eventually_all.2 key).exists
  exact ⟨i, fun a => ⟨mk M (g a i), fun x => by rw [hg],
    ((M.norm_le _ ε hε.le).1 (hi a).le).1⟩⟩

open Classical in
/-- The test function of step (4) for the dart `e` from `v` to `w`. -/
noncomputable def F (G : GraphData) (v w : G.V) (e : G.D) (x : G.V) : ℝ :=
  if G.block x = G.block v then 0 else
  if G.col x = G.col v then (if G.exc v x e then 1 / 2 else 1) else
  if G.col x = G.col w then (if G.exc w x (G.rev e) then 1 / 2 else 1) else 0

theorem F_nonneg (v w : G.V) (e : G.D) (x : G.V) : 0 ≤ F G v w e x := by
  unfold F; split_ifs <;> norm_num

theorem F_le_one (v w : G.V) (e : G.D) (x : G.V) : F G v w e x ≤ 1 := by
  unfold F; split_ifs <;> norm_num

theorem F_abs (v w : G.V) (e : G.D) (x : G.V) : |F G v w e x| ≤ 1 := by
  rw [abs_of_nonneg (F_nonneg v w e x)]; exact F_le_one v w e x

theorem F_symm (v w : G.V) (e : G.D) (h : G.mv v e = some w) :
    F G w v (G.rev e) = F G v w e := by
  have hc := G.col_ne v e w h
  funext x
  unfold F
  rw [G.rev_rev, G.block_mv v e w h]
  by_cases h1 : G.col x = G.col v
  · have h2 : G.col x ≠ G.col w := fun h2 => hc (h1.symm.trans h2)
    simp only [h1, hc, if_true, if_false]
  · simp only [h1, if_false]

/-- One direction of the edge estimate of step (4). -/
theorem F_edge_aux (v w : G.V) (e : G.D) (h : G.mv v e = some w) (x y : G.V) (e' : G.D)
    (h' : G.mv x e' = some y) (hx : G.col x = G.col v) :
    F G v w e x + F G v w e y ≤ 3 / 2 := by
  have hb := G.block_mv x e' y h'
  have hc := G.col_ne x e' y h'
  have hy : G.col y ≠ G.col v := fun h1 => hc (hx.trans h1.symm)
  by_cases hB : G.block x = G.block v
  · simp only [F, hb, hB, if_true]; norm_num
  by_cases hw : G.col y = G.col w
  · rcases G.exc_edge v e w x e' y (fun h1 => hB h1.symm) h h' hx hw with h1 | h1
    · have : F G v w e x = 1 / 2 := by simp only [F, hB, hx, h1, if_true, if_false]
      linarith [F_le_one v w e y]
    · have : F G v w e y = 1 / 2 := by
        unfold F; rw [if_neg (by rwa [hb]), if_neg hy, if_pos hw, if_pos h1]
      linarith [F_le_one v w e x]
  · have : F G v w e y = 0 := by
      unfold F; rw [if_neg (by rwa [hb]), if_neg hy, if_neg hw]
    linarith [F_le_one v w e x]

theorem F_edge (v w : G.V) (e : G.D) (h : G.mv v e = some w) (x y : G.V) (hxy : G.Adj x y) :
    |F G v w e x| + |F G v w e y| ≤ 3 / 2 := by
  obtain ⟨e', h'⟩ := hxy
  rw [abs_of_nonneg (F_nonneg v w e x), abs_of_nonneg (F_nonneg v w e y)]
  by_cases hx : G.col x = G.col v
  · exact F_edge_aux v w e h x y e' h' hx
  by_cases hy : G.col y = G.col v
  · linarith [F_edge_aux v w e h y x (G.rev e') (G.mv_rev x e' y h') hy]
  have hc := G.col_ne x e' y h'
  by_cases hw : G.col x = G.col w
  · have hy' : G.col y ≠ G.col w := fun h1 => hc (hw.trans h1.symm)
    have : F G v w e y = 0 := by
      unfold F; rw [if_neg hy, if_neg hy', ite_self]
    linarith [F_le_one v w e x]
  · have : F G v w e x = 0 := by
      unfold F; rw [if_neg hx, if_neg hw, ite_self]
    linarith [F_le_one v w e y]

open Classical in
/-- Step (5), summed over a set of darts at `v`. -/
theorem vertex (M : Model G.V G.Adj X) (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1) {ε : ℝ} (v : G.V)
    (one loc : X) (h1 : ∀ x, M.ev one x = if G.col x = G.col v then 1 else 0)
    (h1v : |M.ev (T one) v - 1| ≤ ε)
    (h2 : ∀ x, M.ev loc x = if G.block x = G.block v ∧ G.col x = G.col v then 1 else 0)
    (h2v : |M.ev (T loc) v| ≤ ε) (s : Finset G.D) (t : G.D → G.V) :
    (s.card : ℝ) * (1 - 4 * ε) - 1 / 2 ≤ ∑ e ∈ s, M.ev (T (mk M (F G v (t e) e))) v := by
  let g : G.D → G.V → ℝ := fun e x =>
    if G.block x ≠ G.block v ∧ G.col x = G.col v ∧ G.exc v x e then 1 / 2 else 0
  have hg : ∀ e, M.ev (mk M (g e)) = g e := fun e => ev_mk M _ 1 fun p => by
    simp only [g]; split_ifs <;> norm_num
  have hF : ∀ e, M.ev (mk M (F G v (t e) e)) = F G v (t e) e := fun e =>
    ev_mk M _ 1 (F_abs v (t e) e)
  have hg0 : ∀ e x, 0 ≤ g e x := fun e x => by simp only [g]; split_ifs <;> norm_num
  have hU : M.ev (T (∑ e ∈ s, mk M (g e))) v ≤ 1 / 2 := by
    refine half M T hT v one _ h1 (fun x => ?_) (fun x => ?_)
    · rw [map_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun e _ => by rw [hg]; exact hg0 e x
    · rw [map_sum, Finset.sum_apply]
      simp only [hg]
      by_cases hc : G.col x = G.col v
      · rw [if_pos hc]
        by_cases hex : ∃ e ∈ s, G.block x ≠ G.block v ∧ G.exc v x e
        · obtain ⟨e, hes, hB, he⟩ := hex
          rw [Finset.sum_eq_single_of_mem e hes fun e' _ hne => ?_]
          · simp only [g]; split_ifs <;> norm_num
          · exact if_neg fun h3 => hne (G.exc_unique v x (Ne.symm hB) e' e h3.2.2 he)
        · rw [Finset.sum_eq_zero fun e hes => if_neg fun h3 => hex ⟨e, hes, h3.1, h3.2.2⟩]
          norm_num
      · rw [if_neg hc, Finset.sum_eq_zero fun e _ => if_neg fun h3 => hc h3.2.1]
  have he : ∀ e ∈ s, (1 - 4 * ε) - M.ev (T (mk M (g e))) v ≤
      M.ev (T (mk M (F G v (t e) e))) v := by
    intro e _
    have ho := off_colour M T hT v one (mk M (F G v (t e) e) - one + loc + mk M (g e)) h1 h1v
      (fun x => ?_) (fun x hc => ?_)
    · simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply] at ho
      linarith [(abs_le.1 ho).1, (abs_le.1 h1v).1, (abs_le.1 h2v).2]
    · simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, hF, hg, h1, h2, g]
      by_cases hc : G.col x = G.col v
      · by_cases hB : G.block x = G.block v
        · simp [F, hB, hc]
        · by_cases hx : G.exc v x e <;> norm_num [F, hB, hc, hx]
      · simpa [hc] using F_abs v (t e) e x
    · simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, hF, hg, h1, h2, g]
      by_cases hB : G.block x = G.block v
      · simp [F, hB, hc]
      · by_cases hx : G.exc v x e <;> norm_num [F, hB, hc, hx]
  have hs := Finset.sum_le_sum he
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  rw [map_sum, map_sum, Finset.sum_apply] at hU
  linarith

end NotMap

theorem not_map (G : GraphData) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (M : Model G.V G.Adj X) : ¬ HasMetricApproxProperty X := by
  classical
  intro hM
  have := G.finQ
  have := G.finD
  let _ := Fintype.ofFinite G.D
  let one : G.Q → X := fun a => mk M fun x => if G.col x = a then 1 else 0
  have hone : ∀ a x, M.ev (one a) x = if G.col x = a then 1 else 0 := fun a x => by
    simp only [one]
    rw [ev_mk M _ 1 fun p => by split_ifs <;> norm_num]
  obtain ⟨T, hfin, hT, hK⟩ := hM (Set.range one) (Set.finite_range one).isCompact (1 / 100)
    (by norm_num)
  have honev : ∀ v, |M.ev (T (one (G.col v))) v - 1| ≤ 1 / 100 := fun v => by
    have h := ((M.norm_le _ _ (by norm_num)).1 (hK _ ⟨G.col v, rfl⟩).le).1 v
    rwa [map_sub, Pi.sub_apply, hone, if_pos rfl] at h
  obtain ⟨i, hi⟩ := rare M T hfin (ε := 1 / 100) (by norm_num)
  choose loc hloc hlocv using hi
  let W : Finset G.V := (G.block_fin i).toFinset
  have hW : ∀ v, v ∈ W ↔ G.block v = i := fun v => by simp [W]
  let tgt : G.V → G.D → G.V := fun v e => (G.mv v e).getD v
  have htgt : ∀ v e w, G.mv v e = some w → tgt v e = w := fun v e w h => by simp [tgt, h]
  let t : G.V × G.D → ℝ := fun d => M.ev (T (mk M (F G d.1 (tgt d.1 d.2) d.2))) d.1
  let S : G.V → Finset G.D := fun v => Finset.univ.filter fun e => (G.mv v e).isSome
  let E : Finset (G.V × G.D) := (W ×ˢ Finset.univ).filter fun d => (G.mv d.1 d.2).isSome
  have hE : ∀ d, d ∈ E ↔ G.block d.1 = i ∧ (G.mv d.1 d.2).isSome := fun d => by simp [E, hW]
  have hsum : ∀ g : G.V × G.D → ℝ, ∑ d ∈ E, g d = ∑ v ∈ W, ∑ e ∈ S v, g (v, e) := fun g => by
    simp only [E, S, Finset.sum_filter, Finset.sum_product]
  have hcard : (E.card : ℝ) = ∑ v ∈ W, ((S v).card : ℝ) := by
    have := hsum fun _ => 1
    simpa using this
  -- lower bound
  have hlow : (E.card : ℝ) * (1 - 4 * (1 / 100)) - W.card * (1 / 2) ≤ ∑ d ∈ E, t d := by
    rw [hsum, hcard, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    refine vertex M T hT v (one (G.col v)) (loc (G.col v)) (hone _) (honev v) ?_
      (hlocv _ v) (S v) (tgt v)
    rw [(hW v).1 hv]
    exact hloc _
  -- reversal
  let R : G.V × G.D → G.V × G.D := fun d => (tgt d.1 d.2, G.rev d.2)
  have hR : ∀ d ∈ E, R d ∈ E ∧ R (R d) = d ∧ t d + t (R d) ≤ 3 / 2 := by
    rintro ⟨v, e⟩ hd
    obtain ⟨hv, hs⟩ := (hE _).1 hd
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    have hw : G.mv v e = some w := hw
    have hr := G.mv_rev v e w hw
    have h1 : R (v, e) = (w, G.rev e) := by simp only [R, htgt v e w hw]
    have h2 : R (w, G.rev e) = (v, e) := by simp only [R, htgt _ _ _ hr, G.rev_rev]
    refine ⟨?_, by rw [h1, h2], ?_⟩
    · rw [h1, hE]
      exact ⟨(G.block_mv v e w hw).trans hv, by simp [hr]⟩
    · rw [h1]
      simp only [t, htgt v e w hw, htgt _ _ _ hr]
      rw [F_symm v w e hw]
      have hF := ev_mk M _ 1 (F_abs v w e)
      have h := (contr M T hT (mk M (F G v w e)) (by rw [hF]; exact F_abs v w e)
        (by rw [hF]; exact F_edge v w e hw)).2 v w ⟨e, hw⟩
      exact (add_le_add (le_abs_self _) (le_abs_self _)).trans h
  have hrev : ∑ d ∈ E, t (R d) = ∑ d ∈ E, t d :=
    Finset.sum_nbij' R R (fun d hd => (hR d hd).1) (fun d hd => (hR d hd).1)
      (fun d hd => (hR d hd).2.1) (fun d hd => (hR d hd).2.1) fun d _ => rfl
  have hup : ∑ d ∈ E, t d + ∑ d ∈ E, t d ≤ E.card * (3 / 2) := by
    nth_rewrite 2 [← hrev]
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun d hd => (hR d hd).2.2
  have hdense := G.dense i
  rw [Nat.subtype_card W hW, Nat.subtype_card E hE] at hdense
  have hdense' : 7 * (W.card : ℝ) ≤ 2 * E.card := by exact_mod_cast hdense
  obtain ⟨p, hp⟩ := G.block_ne i
  have hpos : 0 < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨p, (hW p).2 hp⟩
  linarith


end BL.NM

theorem OMA.solution : type_of% @OMA.S_mo_31537.main := by
  obtain ⟨G⟩ := BL.exists_graphData
  obtain ⟨X, i1, i2, i3, i4, hL, hA, ⟨M⟩⟩ := BL.exists_space G.V G.Adj
  exact ⟨X, i1, i2, i3, i4, hL, hA, BL.NM.not_map G X M⟩
