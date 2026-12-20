-- Credit: @zhibuzhibu
import OMAStatements.S_mo_361562

namespace OMA.Work

open OMA.S_mo_361562

theorem pullback_mem
    {C : Set U} (hC : KalmarClosure C)
    {X : Type} {V : Set (X → ℕ)} {f : X → ℕ}
    (hf : E V f) :
    ∀ k : ℕ → X, (∀ v ∈ V, v ∘ k ∈ C) → f ∘ k ∈ C := by
  rcases hC with ⟨hzero, hid, hsucc, hfst, hsnd,
    hcomp, hadd, hsub, hpair, hsum, hprod⟩
  induction hf with
  | var hv =>
      intro k hk
      exact hk _ hv
  | zero =>
      intro k hk
      exact hzero
  | succ hf ih =>
      intro k hk
      exact hcomp _ hsucc _ (ih k hk)
  | add hf hg ihf ihg =>
      intro k hk
      exact hadd _ (ihf k hk) _ (ihg k hk)
  | sub hf hg ihf ihg =>
      intro k hk
      exact hsub _ (ihf k hk) _ (ihg k hk)
  | pair hf hg ihf ihg =>
      intro k hk
      exact hpair _ (ihf k hk) _ (ihg k hk)
  | fst hf ih =>
      intro k hk
      exact hcomp _ hfst _ (ih k hk)
  | snd hf ih =>
      intro k hk
      exact hcomp _ hsnd _ (ih k hk)
  | subst l hf hv ihf ihv =>
      intro k hk
      apply ihf (l ∘ k)
      intro v hv'
      exact ihv v hv' k hk
  | @sum X V b f hb hf ihb ihf =>
      intro k hk
      let q : ℕ → X × ℕ :=
        fun n => (k n.unpair.1, n.unpair.2)
      have hq : ∀ v ∈ ext V, v ∘ q ∈ C := by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with hv | hv
        · rcases hv with rfl
          exact hsnd
        · rcases hv with ⟨w, hw, rfl⟩
          exact hcomp _ (hk w hw) _ hfst
      have hs := hsum _ (ihf q hq)
      have hp := hpair _ hid _ (ihb k hk)
      have hh := hcomp _ hs _ hp
      simpa only [Function.comp_def, q, Nat.unpair_pair, id] using hh
  | @prod X V b f hb hf ihb ihf =>
      intro k hk
      let q : ℕ → X × ℕ :=
        fun n => (k n.unpair.1, n.unpair.2)
      have hq : ∀ v ∈ ext V, v ∘ q ∈ C := by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with hv | hv
        · rcases hv with rfl
          exact hsnd
        · rcases hv with ⟨w, hw, rfl⟩
          exact hcomp _ (hk w hw) _ hfst
      have hs := hprod _ (ihf q hq)
      have hp := hpair _ hid _ (ihb k hk)
      have hh := hcomp _ hs _ hp
      simpa only [Function.comp_def, q, Nat.unpair_pair, id] using hh

theorem elementary_subst
    {X : Type} {V : Set (X → ℕ)} {f : U} {g : X → ℕ}
    (hf : KalmarElementary f) (hg : E V g) :
    E V (f ∘ g) := by
  refine E.subst g hf ?_
  intro v hv
  rcases Set.mem_singleton_iff.mp hv with rfl
  exact hg

theorem elementary_paired_body
    {f : U} (hf : KalmarElementary f) :
    E (ext ({id} : Set U))
      (fun p : ℕ × ℕ => f (Nat.pair p.1.unpair.1 p.2)) := by
  have hleft :
      E (ext ({id} : Set U)) (fun p : ℕ × ℕ => p.1) :=
    E.var (Or.inr ⟨id, by simp, rfl⟩)
  have hright :
      E (ext ({id} : Set U)) (fun p : ℕ × ℕ => p.2) :=
    E.var (Or.inl rfl)
  exact elementary_subst hf (E.pair (E.fst hleft) hright)

theorem elementary_closure :
    KalmarClosure {f : U | KalmarElementary f} := by
  have hi : E ({id} : Set U) id := E.var (by simp)
  refine ⟨E.zero, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact E.succ hi
  · exact E.fst hi
  · exact E.snd hi
  · intro f hf g hg
    exact elementary_subst hf hg
  · intro f hf g hg
    exact E.add hf hg
  · intro f hf g hg
    exact E.sub hf hg
  · intro f hf g hg
    exact E.pair hf hg
  · intro f hf
    exact E.sum (E.snd hi) (elementary_paired_body hf)
  · intro f hf
    exact E.prod (E.snd hi) (elementary_paired_body hf)

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_361562.main := by
  refine ⟨OMA.Work.elementary_closure, ?_⟩
  intro C hC f hf
  exact OMA.Work.pullback_mem hC hf id (by
    intro v hv
    rcases Set.mem_singleton_iff.mp hv with rfl
    exact hC.2.1)
