import OMAStatements.S_mo_361562
import Mathlib


namespace OMA.S_mo_361562

theorem minimal (C : Set U) (hC : KalmarClosure C) {X : Type} {V : Set (X → ℕ)} {f : X → ℕ}
    (h : E V f) : ∀ (Z : Type) (k : Z → X) (c : Z → ℕ),
      (∀ v ∈ V, ∃ g ∈ C, v ∘ k = g ∘ c) → ∃ g ∈ C, f ∘ k = g ∘ c := by
  obtain ⟨h0, hid, hsucc, hfst, hsnd, hcomp, hadd, hsub, hpair, hsum, hprod⟩ := hC
  induction h with
  | @var X V f hf =>
    intro Z k c hV; exact hV _ hf
  | @zero X V =>
    intro Z k c hV; exact ⟨_, h0, rfl⟩
  | @succ X V f _ ih =>
    intro Z k c hV
    obtain ⟨g, hg, he⟩ := ih Z k c hV
    refine ⟨Nat.succ ∘ g, hcomp _ hsucc _ hg, ?_⟩
    funext z
    have := congrFun he z
    simp only [Function.comp_apply] at this ⊢
    rw [this]
  | @add X V f g _ _ ih1 ih2 =>
    intro Z k c hV
    obtain ⟨g1, hg1, he1⟩ := ih1 Z k c hV
    obtain ⟨g2, hg2, he2⟩ := ih2 Z k c hV
    refine ⟨_, hadd _ hg1 _ hg2, ?_⟩
    funext z
    have e1 := congrFun he1 z
    have e2 := congrFun he2 z
    simp only [Function.comp_apply] at e1 e2 ⊢
    rw [e1, e2]
  | @sub X V f g _ _ ih1 ih2 =>
    intro Z k c hV
    obtain ⟨g1, hg1, he1⟩ := ih1 Z k c hV
    obtain ⟨g2, hg2, he2⟩ := ih2 Z k c hV
    refine ⟨_, hsub _ hg1 _ hg2, ?_⟩
    funext z
    have e1 := congrFun he1 z
    have e2 := congrFun he2 z
    simp only [Function.comp_apply] at e1 e2 ⊢
    rw [e1, e2]
  | @pair X V f g _ _ ih1 ih2 =>
    intro Z k c hV
    obtain ⟨g1, hg1, he1⟩ := ih1 Z k c hV
    obtain ⟨g2, hg2, he2⟩ := ih2 Z k c hV
    refine ⟨_, hpair _ hg1 _ hg2, ?_⟩
    funext z
    have e1 := congrFun he1 z
    have e2 := congrFun he2 z
    simp only [Function.comp_apply] at e1 e2 ⊢
    rw [e1, e2]
  | @fst X V f _ ih =>
    intro Z k c hV
    obtain ⟨g, hg, he⟩ := ih Z k c hV
    refine ⟨(fun x => x.unpair.1) ∘ g, hcomp _ hfst _ hg, ?_⟩
    funext z
    have := congrFun he z
    simp only [Function.comp_apply] at this ⊢
    rw [this]
  | @snd X V f _ ih =>
    intro Z k c hV
    obtain ⟨g, hg, he⟩ := ih Z k c hV
    refine ⟨(fun x => x.unpair.2) ∘ g, hcomp _ hsnd _ hg, ?_⟩
    funext z
    have := congrFun he z
    simp only [Function.comp_apply] at this ⊢
    rw [this]
  | @subst X Y V W f k0 _ _ ihf ihv =>
    intro Z k c hV
    exact ihf Z (k0 ∘ k) c (fun v hv => ihv v hv Z k c hV)
  | @sum X V b f _ _ ihb ihf =>
    intro Z k c hV
    obtain ⟨gb, hgb, heb⟩ := ihb Z k c hV
    have hV' : ∀ v ∈ ext V, ∃ g ∈ C, v ∘ (fun p : Z × ℕ => (k p.1, p.2)) =
        g ∘ (fun p : Z × ℕ => Nat.pair (c p.1) p.2) := by
      intro v hv
      rcases hv with rfl | ⟨w, hw, rfl⟩
      · exact ⟨_, hsnd, by funext p; simp⟩
      · obtain ⟨g, hg, he⟩ := hV w hw
        refine ⟨g ∘ (fun x => x.unpair.1), hcomp _ hg _ hfst, ?_⟩
        funext p
        simpa using congrFun he p.1
    obtain ⟨gf, hgf, hef⟩ := ihf (Z × ℕ) _ _ hV'
    refine ⟨(fun x => ∑ i ∈ Finset.range x.unpair.2, gf (Nat.pair x.unpair.1 i)) ∘
      (fun y => Nat.pair (id y) (gb y)), hcomp _ (hsum gf hgf) _ (hpair _ hid _ hgb), ?_⟩
    funext z
    have h1 := congrFun heb z
    simp only [Function.comp_apply, id, Nat.unpair_pair] at h1 ⊢
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using congrFun hef (z, i)
  | @prod X V b f _ _ ihb ihf =>
    intro Z k c hV
    obtain ⟨gb, hgb, heb⟩ := ihb Z k c hV
    have hV' : ∀ v ∈ ext V, ∃ g ∈ C, v ∘ (fun p : Z × ℕ => (k p.1, p.2)) =
        g ∘ (fun p : Z × ℕ => Nat.pair (c p.1) p.2) := by
      intro v hv
      rcases hv with rfl | ⟨w, hw, rfl⟩
      · exact ⟨_, hsnd, by funext p; simp⟩
      · obtain ⟨g, hg, he⟩ := hV w hw
        refine ⟨g ∘ (fun x => x.unpair.1), hcomp _ hg _ hfst, ?_⟩
        funext p
        simpa using congrFun he p.1
    obtain ⟨gf, hgf, hef⟩ := ihf (Z × ℕ) _ _ hV'
    refine ⟨(fun x => ∏ i ∈ Finset.range x.unpair.2, gf (Nat.pair x.unpair.1 i)) ∘
      (fun y => Nat.pair (id y) (gb y)), hcomp _ (hprod gf hgf) _ (hpair _ hid _ hgb), ?_⟩
    funext z
    have h1 := congrFun heb z
    simp only [Function.comp_apply, id, Nat.unpair_pair] at h1 ⊢
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa using congrFun hef (z, i)

theorem closure_ke : KalmarClosure {f : U | KalmarElementary f} := by
  have hv : E ({id} : Set U) id := E.var rfl
  have hcomp : ∀ f, KalmarElementary f → ∀ g, KalmarElementary g → KalmarElementary (f ∘ g) := by
    intro f hf g hg
    exact E.subst g hf (fun v hv' => by rw [Set.mem_singleton_iff.1 hv']; exact hg)
  have hin : ∀ f, KalmarElementary f →
      E (ext ({id} : Set U)) (fun p : ℕ × ℕ => f (Nat.pair p.1.unpair.1 p.2)) := by
    intro f hf
    have h1 : (fun p : ℕ × ℕ => id p.1) ∈ ext ({id} : Set U) := Or.inr ⟨id, rfl, rfl⟩
    have h2 : (Prod.snd : ℕ × ℕ → ℕ) ∈ ext ({id} : Set U) := Or.inl rfl
    have hk : E (ext ({id} : Set U)) (fun p : ℕ × ℕ => Nat.pair p.1.unpair.1 p.2) :=
      E.pair (E.fst (E.var h1)) (E.var h2)
    exact E.subst (fun p : ℕ × ℕ => Nat.pair p.1.unpair.1 p.2) hf
      (fun v hv' => by rw [Set.mem_singleton_iff.1 hv']; exact hk)
  refine ⟨E.zero, hv, ?_, E.fst hv, E.snd hv, hcomp, fun f hf g hg => E.add hf hg,
    fun f hf g hg => E.sub hf hg, fun f hf g hg => E.pair hf hg, ?_, ?_⟩
  · have := E.succ hv
    exact this
  · intro f hf
    exact @E.sum ℕ {id} (fun x => x.unpair.2) (fun p => f (Nat.pair p.1.unpair.1 p.2))
      (E.snd hv) (hin f hf)
  · intro f hf
    exact @E.prod ℕ {id} (fun x => x.unpair.2) (fun p => f (Nat.pair p.1.unpair.1 p.2))
      (E.snd hv) (hin f hf)


end OMA.S_mo_361562

open OMA.S_mo_361562

theorem OMA.solution : type_of% @OMA.S_mo_361562.main := by
  refine ⟨closure_ke, ?_⟩
  intro C hC f hf
  obtain ⟨g, hg, he⟩ := minimal C hC hf ℕ id id (fun v hv => ⟨id, hC.2.1, by
    rw [Set.mem_singleton_iff.1 hv]⟩)
  have : f = g := he
  rw [this]; exact hg
