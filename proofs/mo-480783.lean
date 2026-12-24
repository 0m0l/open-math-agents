import OMAStatements.S_mo_480783
import Mathlib

-- Problem: mo-480783
-- Upstream: https://mathoverflow.net/questions/480783
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_480783
open OMA.S_mo_480783
universe u v
variable {X : Type u} {D : Type v}

def pref (a : ℕ → X) (n : ℕ) := List.ofFn fun i : Fin n => a i.val

lemma succPref (a : ℕ → X) (n : ℕ) :
    pref a (n+1) = pref a n ++ [a n] := by
  unfold pref
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

def left (p : ℕ → X) (n : ℕ) := p (2*n)
def right (p : ℕ → X) (n : ℕ) := p (2*n+1)
def mix (a b : ℕ → X) (n : ℕ) := if n % 2 = 0 then a (n/2) else b (n/2)

lemma oddMix (a b : ℕ → X) : right (mix a b) = b := by
  funext n
  unfold right mix
  rw [if_neg (by omega), show (2*n+1)/2 = n by omega]

lemma evenMix (a b : ℕ → X) : left (mix a b) = a := by
  funext n
  unfold left mix
  rw [if_pos (by omega), show (2*n)/2 = n by omega]

def F (s : List X → X) (a b : ℕ → X) := ∀ n, a n = s (pref b n)
def G (t : List X → X) (a b : ℕ → X) := ∀ n : ℕ, b n = t (pref a (n+1))

lemma first (s : P1WeakQuasistrategy X D) :
    ∃ f : List X → X, ∀ p, F f (left p) (right p) → P1WQConsistent s p := by
  choose q hq using s.ask_nonempty
  let m := fun h => s.move h (q h)
  let H := fun l : List X => l.foldl (fun h y => h ++ [(q h, m h, y)]) []
  refine ⟨fun l => m (H l), fun p hp => ?_⟩
  let r := fun n => q (H (pref (right p) n))
  have e (n) : p1Hist r p n = H (pref (right p) n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [succPref]
      change pref (fun k => (r k, left p k, right p k)) (n+1) = _
      rw [succPref]
      change p1Hist r p n ++ [(r n, left p n, right p n)] = _
      rw [ih, hp n]
      unfold H
      rw [List.foldl_append]
      rfl
  refine ⟨r, fun n => ?_⟩
  rw [e]
  exact ⟨hq _, hp n⟩

lemma second (t : P2WeakQuasistrategy X D) (x₀ : X) :
    ∃ g : List X → X, ∀ p, G g (left p) (right p) → P2WQConsistent t p := by
  choose q hq using t.ask_nonempty
  let m := fun h x => t.move h x (q h x)
  let H := fun l : List X => l.foldl (fun h x => h ++ [(x, q h x, m h x)]) []
  let g : List X → X := List.reverseRec (motive := fun _ => X) x₀ (fun l x _ => m (H l) x)
  refine ⟨g, fun p hp => ?_⟩
  have hm (n) : right p n = m (H (pref (left p) n)) (left p n) := by
    rw [hp n, succPref]
    unfold g
    rw [List.reverseRec_concat]
  let r := fun n => q (H (pref (left p) n)) (left p n)
  have e (n) : p2Hist r p n = H (pref (left p) n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [succPref]
      change pref (fun k => (left p k, r k, right p k)) (n+1) = _
      rw [succPref]
      change p2Hist r p n ++ [(left p n, r n, right p n)] = _
      rw [ih, hm n]
      unfold H
      rw [List.foldl_append]
      rfl
  refine ⟨r, fun n => ?_⟩
  rw [e]
  exact ⟨hq _ _, hm n⟩

lemma clash {E : Type v} {W : (ℕ → X) → Prop}
    {s : P1WeakQuasistrategy X D} {t : P2WeakQuasistrategy X E}
    (hs : P1WQWinning W s) (ht : P2WQWinning W t) : False := by
  obtain ⟨f,hf⟩ := first s
  obtain ⟨g,hg⟩ := second t (f [])
  let step := fun h : List X × List X =>
    let l := h.1 ++ [f h.2]
    (l, h.2 ++ [g l])
  let H : ℕ → List X × List X := Nat.rec ([],[]) (fun _ h => step h)
  let a := fun n => f (H n).2
  let b := fun n => g ((H n).1 ++ [a n])
  have e (n) : pref a n = (H n).1 ∧ pref b n = (H n).2 := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [succPref, succPref, ih.1, ih.2]
      exact ⟨rfl,rfl⟩
  apply ht (mix a b) (hg _ ?_) (hs _ (hf _ ?_))
  · rw [evenMix, oddMix]
    intro n
    rw [succPref, (e n).1]
  · rw [evenMix, oddMix]
    intro n
    rw [(e n).2]

abbrev Strat := List Bool → Bool
abbrev Stream := ℕ → Bool

lemma uniquePlay {s t : Strat} {a b c d : Stream}
    (fa : F s a b) (gb : G t a b) (fc : F s c d) (gd : G t c d) :
    a = c ∧ b = d := by
  have e (n) : pref a n = pref c n ∧ pref b n = pref d n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      have h : pref a (n+1) = pref c (n+1) := by
        rw [succPref, succPref, ih.1, fa n, fc n, ih.2]
      refine ⟨h, ?_⟩
      rw [succPref, succPref, ih.2, gb n, gd n, h]
  constructor
  · funext n
    rw [fa n, fc n, (e n).2]
  · funext n
    rw [gb n, gd n, (e (n+1)).1]

open Cardinal in
lemma ordering : ∃ r : Strat → Strat → Prop, IsWellOrder Strat r ∧
    ∀ s : Strat, ∀ R : Strat → Stream → Prop,
      (∀ t a b, R t a → R t b → a = b) →
      ∃ a, ∀ t, R t a → r s t := by
  obtain ⟨r, hr, ho⟩ := Cardinal.exists_ord_eq Strat
  refine ⟨r, hr, fun s R hu => ?_⟩
  have bound : #Strat ≤ #Stream := by
    let enc : Strat → Stream := fun f => Function.extend Encodable.encode f (fun _ => false)
    apply Cardinal.mk_le_of_injective (f := enc)
    intro f g h
    funext l
    have e := congrFun h (Encodable.encode l)
    simpa only [enc, Encodable.encode_injective.extend_apply] using e
  have small := Cardinal.card_typein_lt s ho
  rw [Ordinal.card_typein] at small
  let A : Set Strat := insert s {t | r t s}
  have lt : #A < #Stream :=
    Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_one_lt_of_lt (Cardinal.aleph0_le_mk Stream) (small.trans_le bound))
  by_contra! h
  have ex (a : Stream) : ∃ t : A, R t a := by
    obtain ⟨t, ht, hn⟩ := h a
    refine ⟨⟨t, ?_⟩, ht⟩
    rcases trichotomous_of r s t with e|e|e
    · exact (hn e).elim
    · exact Or.inl e.symm
    · exact Or.inr e
  choose f hf using ex
  apply lt.not_ge
  apply Cardinal.mk_le_of_injective (f := f)
  intro a b hab
  exact hu _ _ _ (hf a) (hab.symm ▸ hf b : R (f a) b)

lemma diagonal : ∃ W : Stream → Stream → Prop,
    (∀ s : Strat, ∃ b : Stream, ¬ W (fun n => s (pref b n)) b) ∧
    (∀ t : Strat, ∃ a : Stream, W a (fun n => t (pref a (n+1)))) := by
  obtain ⟨r, hr, avoid⟩ := ordering
  refine ⟨fun a b => ∃ t, G t a b ∧ ∀ s, F s a b → r t s, ?_, ?_⟩
  · intro s
    obtain ⟨b,hb⟩ := avoid s (fun t b => G t (fun n => s (pref b n)) b)
      (fun _ _ _ h k => (uniquePlay (s := s) (fun _ => rfl) h (fun _ => rfl) k).2)
    refine ⟨b, ?_⟩
    rintro ⟨t, ht, h⟩
    exact asymm (hb t ht) (h s (fun _ => rfl))
  · intro t
    obtain ⟨a,ha⟩ := avoid t (fun s a => F s a (fun n => t (pref a (n+1))))
      (fun _ _ _ h k => (uniquePlay (t := t) h (fun _ => rfl) k (fun _ => rfl)).1)
    exact ⟨a, t, fun _ => rfl, ha⟩

lemma impossible (i : Bool → X) (j : X → Bool) (ji : Function.LeftInverse j i)
    (det : WeakQuasidetOn.{u,v} X) : False := by
  obtain ⟨W, h₁, h₂⟩ := diagonal
  have proj (a : Stream) : j ∘ (i ∘ a) = a := funext fun n => ji (a n)
  have map (a : Stream) (n) : (pref a n).map i = pref (i ∘ a) n := by
    unfold pref
    rw [List.map_ofFn]
    rfl
  rcases det (fun p => W (j ∘ left p) (j ∘ right p)) with ⟨D,s,hs⟩|⟨D,t,ht⟩
  · obtain ⟨f,hf⟩ := first s
    obtain ⟨b,hb⟩ := h₁ (fun l => j (f (l.map i)))
    let a := fun n => f (pref (i ∘ b) n)
    have h := hs (mix a (i ∘ b)) (hf _ (by rw [evenMix, oddMix]; exact fun _ => rfl))
    simp only [evenMix, oddMix, proj] at h
    apply hb
    simp only [map]
    exact h
  · obtain ⟨g,hg⟩ := second t (i false)
    obtain ⟨a,ha⟩ := h₂ (fun l => j (g (l.map i)))
    let b := fun n => g (pref (i ∘ a) (n+1))
    have h := ht (mix (i ∘ a) b) (hg _ (by rw [evenMix, oddMix]; exact fun _ => rfl))
    simp only [evenMix, oddMix, proj] at h
    apply h
    simp only [map] at ha
    exact ha

lemma emptyMoves (det : WeakQuasidetOn.{u,v} (CountableEnum X)) : IsEmpty X := by
  refine ⟨fun x => ?_⟩
  exact impossible (fun b _ => if b then some x else none)
    (fun c => (c 0).isSome) (by intro b; cases b <;> rfl) det

lemma principal [IsEmpty X] (S : (X → Prop) → Prop) :
    WQUltrafilter.{u,v} X S ↔ S (fun _ => False) := by
  have e (p : ℕ → CountableEnum X) : playUnion p = fun _ => False := by
    funext x
    exact isEmptyElim x
  constructor
  · rintro ⟨D,s,hs⟩
    obtain ⟨f,hf⟩ := first s
    let b : ℕ → CountableEnum X := fun _ _ => none
    let a := fun n => f (pref b n)
    have h := hs (mix a b) (hf _ (by rw [evenMix, oddMix]; exact fun _ => rfl))
    exact (e (mix a b)) ▸ (show S (playUnion (mix a b)) from h)
  · intro h
    refine ⟨PUnit, ⟨fun _ _ => True, fun _ => ⟨PUnit.unit, trivial⟩,
      fun _ _ _ => none⟩, fun p _ => ?_⟩
    unfold UnionPayoff
    rw [e]
    exact h

end OMA.Aux_mo_480783

open OMA.S_mo_480783 OMA.Aux_mo_480783

theorem OMA.solution : type_of% @OMA.S_mo_480783.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    constructor
    · intro ac I X W
      by_cases h : ∀ i, ∃ x, W i x
      · exact Or.inr (ac I X W h)
      · push Not at h
        exact Or.inl h
    · intro det I X W h
      rcases det I X W with ⟨i,hi⟩|f
      · obtain ⟨x,hx⟩ := h i
        exact (hi x hx).elim
      · exact f
  · intro _ X W D E s t hs ht
    exact clash hs ht
  · intro _ det W
    rcases det W with ⟨D,s,hs⟩|⟨D,t,ht⟩
    · obtain ⟨f,hf⟩ := first s
      exact Or.inl ⟨f, fun p hp => hs p (hf p hp)⟩
    · obtain ⟨g,hg⟩ := second t 0
      exact Or.inr ⟨g, fun p hp => ht p (hg p hp)⟩
  · intro X _ det
    have := emptyMoves det
    dsimp only
    simp only [principal]
    refine ⟨⟨id, trivial⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro S T h
      exact h _ ⟨fun _ => none, fun x => isEmptyElim x⟩
    · intro S
      exact ⟨Classical.em _, fun h => h.2 h.1⟩
    · intro x
      exact isEmptyElim x
    · intro S h
      exact h
    · intro S _ x
      exact isEmptyElim x
