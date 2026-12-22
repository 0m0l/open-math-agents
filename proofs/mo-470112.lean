import OMAStatements.S_mo_470112
import Mathlib

-- Problem: mo-470112
-- Upstream: https://mathoverflow.net/questions/470112
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_470112
namespace OMA.Aux_mo_470112

variable {P : IndexedPreorder} {x y z : ℕ}

lemma tr (h : P.lt x y) (k : P.lt y z) : P.lt x z :=
  ⟨P.le_trans _ _ _ h.1 k.1, fun l => h.2 (P.le_trans _ _ _ k.1 l)⟩

lemma rise {R : ℕ → ℕ → Prop} (t : ∀ {i j k}, R i j → R j k → R i k)
    (s : ∀ i, R i (i+1)) (i j : ℕ) (h : i < j) : R i j := by
  induction j, h using Nat.le_induction with
  | base => exact s i
  | succ n _ ih => exact t ih (s n)

lemma facts (P : IndexedPreorder) (c d : ℕ → ℕ) (g : IsGap P c d) :
        ((∀ i j, i < j → P.lt (c i) (c j)) ∧
         (∀ i j, i < j → P.lt (d j) (d i)) ∧
         (∀ i j, P.lt (c i) (d j))) ∧
        (∀ a b, P.lt a (c 0) → P.lt (d 0) b → IsIntervalGap P a b c d) ∧
        (∀ a b (f : Nat → Nat),
          IsIntervalGap P a b c d →
          (∀ i, f i < f (i + 1)) →
          IsIntervalGap P a b (fun i => c (f i)) (fun i => d (f i))) ∧
        (¬ ∃ e, ∀ n, ∃ i, n ≤ i ∧ P.lt (c i) e ∧ P.lt e (d i)) := by
  have u := rise (R := fun i j => P.lt (c i) (c j))
    (fun h k => tr h k) (fun i => (g.1 i).1)
  have v := rise (R := fun i j => P.lt (d j) (d i))
    (fun h k => tr k h) (fun i => (g.1 i).2.2)
  have w (i j : ℕ) : P.lt (c i) (d j) := by
    let n := max i j
    exact tr (u i (n+1) (by unfold n; omega))
      (tr (g.1 n).2.1 (v j (n+1) (by unfold n; omega)))
  have co : ¬ ∃ e, ∀ n, ∃ i, n ≤ i ∧ P.lt (c i) e ∧ P.lt e (d i) := by
    rintro ⟨e, h⟩
    apply g.2
    refine ⟨e, fun n => ?_⟩
    obtain ⟨i, hi, l, r⟩ := h (n+1)
    exact ⟨tr (u n i hi) l, tr r (v n i hi)⟩
  refine ⟨⟨u,v,w⟩, ?_, ?_, co⟩
  · intro a b l r
    refine ⟨g, ?_⟩
    rintro (_|i)
    · exact ⟨l,r⟩
    · exact ⟨tr l (u _ _ (Nat.zero_lt_succ i)), tr (v _ _ (Nat.zero_lt_succ i)) r⟩
  · intro a b f h s
    refine ⟨⟨fun i => ⟨u _ _ (s i), w _ _, v _ _ (s i)⟩, ?_⟩, fun i => h.2 (f i)⟩
    rintro ⟨e, he⟩
    exact co ⟨e, fun n => ⟨f n, (strictMono_nat_of_lt_succ s).id_le n, he n⟩⟩

lemma gaps (Q : EffectiveDensePreorder) (a b : ℕ) (h : Q.lt a b) :
    ∃ c d, IsIntervalGap Q.toIndexedPreorder a b c d := by
  classical
  let I := {p : ℕ × ℕ // Q.lt p.1 p.2}
  have step (p : I) (e : ℕ) : ∃ q : I,
      Q.lt p.val.1 q.val.1 ∧ Q.lt q.val.2 p.val.2 ∧
      ¬ (Q.lt q.val.1 e ∧ Q.lt e q.val.2) := by
    obtain ⟨l,r⟩ := Q.mid_spec _ _ p.property
    by_cases t : Q.lt (Q.mid p.val.1 p.val.2) e
    · obtain ⟨i,j⟩ := Q.mid_spec _ _ l
      exact ⟨⟨(_, _), j⟩, i, r, fun k => t.2 k.2.1⟩
    · obtain ⟨i,j⟩ := Q.mid_spec _ _ r
      exact ⟨⟨(_, _), i⟩, l, j, fun k => t k.1⟩
  choose F hf using step
  let s : ℕ → I := Nat.rec ⟨(a,b), h⟩ (fun n p => F p n)
  have inc (i : ℕ) : Q.lt (s i).val.1 (s (i+1)).val.1 := (hf (s i) i).1
  have dec (i : ℕ) : Q.lt (s (i+1)).val.2 (s i).val.2 := (hf (s i) i).2.1
  refine ⟨fun i => (s (i+1)).val.1, fun i => (s (i+1)).val.2,
    ⟨fun i => ⟨inc (i+1), (s (i+2)).property, dec (i+1)⟩, ?_⟩, ?_⟩
  · rintro ⟨e, he⟩
    exact (hf (s e) e).2.2 (he e)
  · intro i
    induction i with
    | zero => exact ⟨inc 0, dec 0⟩
    | succ i ih => exact ⟨tr ih.1 (inc (i+1)), tr (dec (i+1)) ih.2⟩

lemma finiteChain (P : IndexedPreorder) (D : IsDense P) (a b : ℕ) (h : P.lt a b) :
    ¬ ∃ L : List Nat, IsMaximalIntervalChain P a b (fun x => x ∈ L) := by
  have bound (L : List ℕ) (c : IsIntervalChain P a b (fun x => x ∈ L)) :
      ∃ m, (m = a ∨ m ∈ L) ∧ P.lt m b ∧ ∀ x ∈ L, P.le x m := by
    induction L with
    | nil => exact ⟨a, Or.inl rfl, h, by simp⟩
    | cons x L ih =>
      have ix : x ∈ x :: L := List.mem_cons_self
      have sub : ∀ y ∈ L, y ∈ x :: L := fun _ hy => List.mem_cons_of_mem _ hy
      obtain ⟨m, hm, mb, top⟩ := ih
        ⟨fun y hy => c.1 y (sub y hy), fun y z hy hz => c.2 y z (sub y hy) (sub z hz)⟩
      have cmp : P.comp m x := by
        rcases hm with rfl | hm
        · exact Or.inl (c.1 x ix).1.1
        · exact c.2 m x (sub m hm) ix
      rcases cmp with l | r
      · refine ⟨x, Or.inr ix, (c.1 x ix).2, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact P.le_refl _
        · exact P.le_trans _ _ _ (top y hy) l
      · refine ⟨m, hm.imp_right (sub m), mb, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact r
        · exact top y hy
  rintro ⟨L, c, maximal⟩
  obtain ⟨m, hm, mb, top⟩ := bound L c
  obtain ⟨e, me, eb⟩ := D _ _ mb
  have ae : P.lt a e := hm.elim (fun t => t ▸ me) (fun t => tr (c.1 m t).1 me)
  obtain ⟨x, hx, eq⟩ := maximal e ae eb (fun y hy => Or.inl (P.le_trans _ _ _ (top y hy) me.1))
  exact me.2 (P.le_trans _ _ _ eq.2 (top x hx))

lemma maxFamily (R : ℕ → ℕ → Prop) (re : ∀ x, R x x)
    (sy : ∀ x y, R x y → R y x) (a : ℕ) :
    ∃ B : ℕ → Bool, B a = true ∧
      (∀ x y, B x = true → B y = true → R x y) ∧
      ∀ e, (∀ x, B x = true → R x e) → B e = true := by
  classical
  let T : Set (Set ℕ) := {s | ∀ x y, x ∈ s → y ∈ s → R x y}
  have start : {a} ∈ T := by
    intro x y hx hy
    change x = a at hx
    change y = a at hy
    rw [hx, hy]
    exact re a
  have closed : ∀ c ⊆ T, _root_.IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ u ∈ T, ∀ s ∈ c, s ⊆ u := by
    intro c sub chain _
    refine ⟨⋃₀ c, ?_, fun _ hs => Set.subset_sUnion_of_mem hs⟩
    intro x y hx hy
    obtain ⟨s, hs, xs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨t, ht, yt⟩ := Set.mem_sUnion.mp hy
    rcases chain.total hs ht with l | r
    · exact sub ht x y (l xs) yt
    · exact sub hs x y xs (r yt)
  obtain ⟨s, ha, hs, mx⟩ := zorn_subset_nonempty T closed _ start
  refine ⟨fun x => decide (x ∈ s), ?_⟩
  simp only [decide_eq_true_eq]
  refine ⟨ha (Set.mem_singleton a), hs, fun e he => ?_⟩
  have add : insert e s ∈ T := by
    intro x y hx hy
    rcases Set.mem_insert_iff.mp hx with rfl | hxs <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hys
    · exact re _
    · exact sy _ _ (he _ hys)
    · exact he _ hxs
    · exact hs _ _ hxs hys
  exact mx add (Set.subset_insert _ _) (Set.mem_insert _ _)

lemma families (Q : EffectiveDensePreorder) (a : ℕ) :
    (∃ C : ℕ → Bool, C a = true ∧ IsMaximalChain Q.toIndexedPreorder (fun x => C x = true)) ∧
    (∃ A : ℕ → Bool, A a = true ∧ IsMaximalAntichain Q.toIndexedPreorder (fun x => A x = true)) := by
  constructor
  · obtain ⟨C, ha, hc, hm⟩ := maxFamily Q.comp (fun x => Or.inl (Q.le_refl x))
      (fun _ _ h => Or.symm h) a
    exact ⟨C, ha, hc, fun e he => ⟨e, hm e he, Q.le_refl _, Q.le_refl _⟩⟩
  · obtain ⟨A, ha, hc, hm⟩ := maxFamily (fun x y => x = y ∨ ¬ Q.comp x y)
      (fun _ => Or.inl rfl) (fun _ _ h => h.imp Eq.symm (fun n k => n (Or.symm k))) a
    refine ⟨A, ha, ?_, ?_⟩
    · intro x y hx hy h
      obtain rfl := (hc x y hx hy).resolve_right (fun n => n h)
      exact ⟨Q.le_refl _, Q.le_refl _⟩
    · intro e
      by_contra h
      have he := hm e (fun x hx => Or.inr (fun k => h ⟨x,hx,k⟩))
      exact h ⟨e,he,Or.inl (Q.le_refl _)⟩

lemma other (P : IndexedPreorder) (S : ℕ → Prop) (a b : ℕ)
    (h : IsMaximalAntichain P S) (ha : S a) (n : ¬ P.comp a b) :
    ∃ y, S y ∧ ¬ P.equiv a y ∧ ¬ P.comp a y := by
  obtain ⟨y, hy, k⟩ := h.2 b
  have ne : ¬ P.equiv a y := by
    intro eq
    exact n (Or.imp (P.le_trans _ _ _ eq.1) (fun t => P.le_trans _ _ _ t eq.2) k)
  exact ⟨y, hy, ne, fun t => ne (h.1 _ _ ha hy t)⟩

end OMA.Aux_mo_470112
open OMA.Aux_mo_470112

theorem OMA.solution : type_of% @OMA.S_mo_470112.main := by
  classical
  refine ⟨facts, gaps, finiteChain, families, other, ?_⟩
  obtain ⟨f, sur⟩ := exists_surjective_nat (Bool × ℚ × Bool)
  let R := fun i j => (f i).1 = (f j).1 ∧ (f i).2.1 ≤ (f j).2.1
  let P : IndexedPreorder := ⟨R, fun _ => ⟨rfl, le_rfl⟩,
    fun _ _ _ l r => ⟨l.1.trans r.1, le_trans l.2 r.2⟩⟩
  have strict (i j : ℕ) : P.lt i j ↔ (f i).1 = (f j).1 ∧ (f i).2.1 < (f j).2.1 := by
    change R i j ∧ ¬ R j i ↔ _
    unfold R
    constructor
    · rintro ⟨⟨e,l⟩,n⟩
      exact ⟨e,lt_of_not_ge (fun k => n ⟨e.symm,k⟩)⟩
    · rintro ⟨e,l⟩
      exact ⟨⟨e,l.le⟩,fun k => l.not_ge k.2⟩
  let mid := fun i j => Function.surjInv sur ((f i).1, ((f i).2.1 + (f j).2.1)/2, false)
  have spec (i j : ℕ) (h : P.lt i j) : P.lt i (mid i j) ∧ P.lt (mid i j) j := by
    obtain ⟨e,l⟩ := (strict i j).mp h
    rw [strict, strict]
    simp only [mid, Function.surjInv_eq]
    exact ⟨⟨trivial, by linarith⟩, e, by linarith⟩
  let Q : EffectiveDensePreorder := ⟨P, fun i j => decide (R i j),
    fun _ _ => decide_eq_true_iff, mid, spec⟩
  obtain ⟨a, ha⟩ := sur (false,0,false)
  obtain ⟨b, hb⟩ := sur (true,0,false)
  obtain ⟨c, hc⟩ := sur (false,0,true)
  obtain ⟨d, hd⟩ := sur (false,1,false)
  have n : ¬ P.comp a b := by
    change ¬ (R a b ∨ R b a)
    simp [R, ha, hb]
  have l : P.lt a d := by simp [strict, ha, hd]
  obtain ⟨A, hA, m⟩ := (families Q a).2
  obtain ⟨y, hy, _, ny⟩ := other P _ a b m hA n
  refine ⟨Q, ⟨a,b,n⟩, ⟨a,c,?_,?_⟩, ⟨a,d,l,gaps Q a d l⟩, A,m,a,y,hA,hy,ny⟩
  · intro eq
    rw [eq, hc] at ha
    contradiction
  · change R a c ∧ R c a
    simp [R, ha, hc]
