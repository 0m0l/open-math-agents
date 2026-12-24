import OMAStatements.S_mo_163258
import Mathlib

-- Problem: mo-163258
-- Upstream: https://mathoverflow.net/questions/163258
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_163258
open OMA.S_mo_163258

variable {P : ForcingPoset} {κ I : Type} {U : OMA.S_mo_163258.Ultrafilter κ}

lemma hit {A : κ → Prop} (h : U.sets A) : ∃ a, A a := by
  by_contra hn
  exact U.empty_not_mem (U.upward h fun a ha => hn ⟨a, ha⟩)

lemma compatRep (f g : κ → P.P) :
    Compat (ultPoset P U) (Quot.mk (UltEq P U) f) (Quot.mk (UltEq P U) g) ↔
    U.sets (fun a => Compat P (f a) (g a)) := by
  classical
  constructor
  · rintro ⟨r, hr, hs⟩
    obtain ⟨t, rfl⟩ := Quot.exists_rep (r := UltEq P U) r
    change U.sets (fun a => P.le (t a) (f a)) at hr
    change U.sets (fun a => P.le (t a) (g a)) at hs
    exact U.upward (U.inter_mem hr hs) fun a h => ⟨t a, h⟩
  · intro h
    have ex : ∀ a, ∃ t, Compat P (f a) (g a) → P.le t (f a) ∧ P.le t (g a) := by
      intro a
      by_cases ha : Compat P (f a) (g a)
      · obtain ⟨r, hr⟩ := ha
        exact ⟨r, fun _ => hr⟩
      exact ⟨f a, fun hc => (ha hc).elim⟩
    choose t ht using ex
    exact ⟨Quot.mk (UltEq P U) t, U.upward h fun a ha => (ht a ha).1,
      U.upward h fun a ha => (ht a ha).2⟩

lemma transfer (hc : CompleteFor U (I × I)) (hp : HasCC P I) :
    HasCC (ultPoset P U) I := by
  rintro ⟨f, hf⟩
  choose g hg using fun i => Quot.exists_rep (r := UltEq P U) (f i)
  have h := hc (fun ij a => ij.1 ≠ ij.2 → Incompat P (g ij.1 a) (g ij.2 a)) (by
    rintro ⟨i,j⟩
    by_cases he : i = j
    · exact U.upward U.univ_mem fun _ _ hn => (hn he).elim
    rcases U.ultra (fun a => Compat P (g i a) (g j a)) with h | h
    · have hh := (compatRep (U := U) (g i) (g j)).2 h
      rw [hg, hg] at hh
      exact (hf i j he hh).elim
    exact U.upward h fun _ ha _ => ha)
  obtain ⟨a, ha⟩ := hit h
  exact hp ⟨fun i => g i a, fun i j => ha (i,j)⟩

lemma small (hp : HasCCC P) (f : I → P.P) (hf : IsAntichain P f) :
    Countable I := by
  have inj : Function.Injective f := by
    intro i j h
    by_contra hn
    apply hf i j hn
    rw [h]
    exact ⟨_, P.le_refl _, P.le_refl _⟩
  obtain ⟨e, he⟩ := hp (Set.range f) (by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ hn
    exact hf i j (fun h => hn (congrArg f h)))
  choose k hk using fun i => he (f i) ⟨i,rfl⟩
  have hi : Function.Injective k := by
    intro i j h
    exact inj (Option.some.inj ((hk i).symm.trans ((congrArg e h).trans (hk j))))
  exact hi.countable

lemma preserve {β : Type} (p : P.P) (hu : IsUncountable β)
    (hs : ∀ s : Set β, ∀ f : s → P.P, IsAntichain P f → Countable s)
    (N : ForcingFunName P β) : ¬ ForcesSurj N := by
  intro h
  have ex : ∀ b, ∃ q n, N.forces q n b := by
    intro b
    obtain ⟨q, _, hq⟩ := h b p
    exact ⟨q, hq⟩
  choose q n hn using ex
  have hc : ∀ k, ({b | n b = k} : Set β).Countable := by
    intro k
    apply hs _ (fun b => q b.val)
    intro i j hij hc
    have hi := hn i.val
    rw [show n i.val = n j.val from i.property.trans j.property.symm] at hi
    exact hij (Subtype.ext (N.forces_unique hi (hn j.val) hc))
  have hall := Set.countable_iUnion hc
  rw [show (⋃ k, {b | n b = k}) = Set.univ by ext; simp] at hall
  have : Countable β := Set.countable_univ_iff.mp hall
  obtain ⟨e, he⟩ := exists_surjective_nat (Option β)
  exact hu ⟨e, fun b => he (some b)⟩

lemma atomsCCC : HasCCC cantorAtomPoset := by
  intro A _
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (Sigma fun n : Nat => Fin (2 ^ n)))
  exact ⟨fun n => some (e n), fun x _ => by
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n, rfl⟩⟩

noncomputable def code (n : Nat) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def atoms (x : Nat → Bool) (n : Nat) : cantorAtomPoset.P :=
  some (Sigma.mk (β := fun k => Fin (2 ^ k)) n (code n (fun i => x i.val)))

lemma sharp (V : OMA.S_mo_163258.Ultrafilter Nat) (hv : IsCofiniteFilter V) :
    ¬ HasCC (ultPoset cantorAtomPoset V) (Nat → Bool) := by
  intro h
  apply h
  refine ⟨fun x => Quot.mk (UltEq cantorAtomPoset V) (atoms x), ?_⟩
  intro x y hxy hc
  have hh := (compatRep (U := V) (P := cantorAtomPoset) (atoms x) (atoms y)).1 hc
  apply hxy
  funext k
  obtain ⟨n, hn, r, hr, hs⟩ := hit (V.inter_mem (hv (k+1)) hh)
  change atoms x n = none ∨ r = atoms x n at hr
  change atoms y n = none ∨ r = atoms y n at hs
  have eq := (hr.resolve_left (by simp [atoms])).symm.trans (hs.resolve_left (by simp [atoms]))
  unfold atoms at eq
  have he := eq_of_heq (Sigma.mk.inj (Option.some.inj eq)).2
  exact congrFun ((code n).injective he) ⟨k, hn⟩

end OMA.Aux_mo_163258

open OMA.S_mo_163258 OMA.Aux_mo_163258

theorem OMA.solution : type_of% @OMA.S_mo_163258.main := by
  refine ⟨?_, fun _ _ _ _ => transfer, ⟨?_, ?_⟩, ⟨⟨atomsCCC, ?_⟩, sharp⟩⟩
  · intro P κ U p q
    constructor
    · change U.sets (fun _ => P.le p q) ↔ _
      exact ⟨fun h => (hit h).elim fun _ ha => ha, fun h => U.upward U.univ_mem fun _ _ => h⟩
    · unfold diagEmbed
      rw [compatRep]
      exact ⟨fun h => (hit h).elim fun _ ha => ha, fun h => U.upward U.univ_mem fun _ _ => h⟩
  · rintro P β ⟨p⟩ hp hu
    exact preserve p hu fun _ => small hp
  · rintro P κ β U ⟨p⟩ hp hu hc
    apply preserve (diagEmbed P U p) hu
    intro s f hf
    by_contra hn
    have ns : Nonempty s := by
      by_contra he
      have : IsEmpty s := not_nonempty_iff.mp he
      exact hn inferInstance
    let g : β → s := Function.invFun (Subtype.val : s → β)
    have hg : Function.LeftInverse g (Subtype.val : s → β) :=
      Function.leftInverse_invFun Subtype.val_injective
    have hs : CompleteFor U (s × s) := by
      intro A ha
      apply U.upward (hc (fun b => A (g b.1, g b.2)) (fun _ => ha _))
      rintro a h ⟨i,j⟩
      simpa only [hg i, hg j] using h (i.val,j.val)
    exact transfer hs (fun ⟨t, ht⟩ => hn (small hp t ht)) ⟨f,hf⟩
  · rintro ⟨f, hf⟩
    have := small atomsCCC f hf
    obtain ⟨e, he⟩ := exists_surjective_nat (Nat → Bool)
    obtain ⟨n, hn⟩ := he (fun k => !(e k k))
    have h := congrFun hn n
    simp at h
