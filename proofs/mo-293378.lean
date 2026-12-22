import OMAStatements.S_mo_293378
import Mathlib

-- Problem: mo-293378
-- Upstream: https://mathoverflow.net/questions/293378
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open SimpleGraph Cardinal OMA.S_mo_293378

namespace OMA.Aux_mo_293378

theorem triangles (I : Type) [LinearOrder I] : (shiftGraph I).CliqueFree 3 := by
  intro s hs
  obtain ⟨⟨⟨a,b⟩,hab⟩, ⟨⟨c,d⟩,hcd⟩, ⟨⟨e,f⟩,hef⟩, h, k, l, _⟩ := is3Clique_iff.mp hs
  change a < b at hab
  change c < d at hcd
  change e < f at hef
  change b = c ∨ d = a at h
  change b = e ∨ f = a at k
  change d = e ∨ f = c at l
  rcases h with h|h <;> rcases k with k|k <;> rcases l with l|l <;> order

theorem colors (I : Type) [LinearOrder I] :
    Nonempty ((shiftGraph I).Coloring ℕ) ↔ #I ≤ 𝔠 := by
  classical
  rw [← mk_set_nat]
  constructor
  · rintro ⟨C⟩
    let F : I → Set ℕ := fun a => {n | ∃ b, ∃ h : a < b, C ⟨(a,b),h⟩ = n}
    have sep : ∀ a b, a < b → F a ≠ F b := by
      intro a b h eq
      have hm : C ⟨(a,b),h⟩ ∈ F b := eq ▸ (show C ⟨(a,b),h⟩ ∈ F a from ⟨b,h,rfl⟩)
      obtain ⟨d,k,he⟩ := hm
      exact C.valid (v := ⟨(a,b),h⟩) (w := ⟨(b,d),k⟩) (Or.inl rfl) he.symm
    apply mk_le_of_injective (f := F)
    intro a b eq
    exact le_antisymm (le_of_not_gt fun h => sep b a h eq.symm)
      (le_of_not_gt fun h => sep a b h eq)
  · intro h
    obtain ⟨F⟩ : Nonempty (I ↪ Set ℕ) := h
    have diff : ∀ x : {p : I × I // p.1 < p.2}, ∃ n : ℕ,
        decide (n ∈ F x.val.1) ≠ decide (n ∈ F x.val.2) := by
      intro x
      by_contra! hsame
      apply x.property.ne
      apply F.injective
      ext n
      simpa using congrArg (fun b : Bool => b = true) (hsame n)
    choose n hn using diff
    let c := fun x => (n x, decide (n x ∈ F x.val.1))
    have step : ∀ x y, x.val.2 = y.val.1 → c x ≠ c y := by
      intro x y he eq
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
      apply hn x
      simpa only [he, h₁] using h₂
    refine ⟨Coloring.mk (fun x => Encodable.encode (c x)) ?_⟩
    intro x y adj eq
    have hc := Encodable.encode_injective eq
    rcases adj with hxy|hyx
    · exact step x y hxy hc
    · exact step y x hyx hc.symm

end OMA.Aux_mo_293378

open OMA.Aux_mo_293378

theorem OMA.solution : type_of% @OMA.S_mo_293378.main := by
  classical
  refine ⟨?_, ?_, fun I _ => ⟨triangles I, colors I⟩, ?_⟩
  · intro V G κ ι hk hadj
    constructor
    · constructor
      intro C
      apply hk.not_ge
      rw [← mk_nat]
      apply mk_le_of_injective (f := fun a => C (ι a))
      exact fun {a b} eq => by_contra fun h => C.valid (hadj a b h) eq
    · let p : κ → finitePartialColorings G := fun a =>
        ⟨fun v => if v = ι a then some 0 else none, by
          constructor
          · apply (Set.finite_singleton (ι a)).subset
            intro v hv
            by_contra h
            simp [show v ≠ ι a from h] at hv
          · intro u v n huv hu hv
            have hne := huv.ne
            grind⟩
      refine ⟨p, ?_⟩
      rintro a b hab ⟨r,ha,hb⟩
      exact r.property.2 _ _ 0 (hadj a b hab) (ha _ _ (by simp [p])) (hb _ _ (by simp [p]))
  · intro V G
    constructor
    · intro p v
      by_cases hv : (p.val v).isSome
      · exact ⟨p, fun _ _ h => h, hv⟩
      obtain ⟨m,hm⟩ := (p.property.1.image (fun u => (p.val u).getD 0)).exists_notMem
      have fresh : ∀ u, p.val u ≠ some m := by
        intro u hu
        exact hm ⟨u, by simp [hu], by simp [hu]⟩
      let f := fun u => if u = v then some m else p.val u
      have good : ∀ a b n, G.Adj a b → f a = some n → f b ≠ some n := by
        intro a b n hab ha hb
        have hne := hab.ne
        have hp := p.property.2 a b n hab
        unfold f at ha hb
        split at ha <;> split at hb <;> grind
      refine ⟨⟨f, ?_, good⟩, ?_, by simp [f]⟩
      · apply (p.property.1.insert v).subset
        intro u hu
        by_cases h : u = v
        · exact Or.inl h
        · exact Or.inr (by simpa [f,h] using hu)
      · intro u n h
        have hne : u ≠ v := by
          rintro rfl
          exact hv (by simp [h])
        simp [f,hne,h]
    · intro H compat cover
      choose p hp hsome using cover
      choose c hc using fun v => Option.isSome_iff_exists.mp (hsome v)
      refine ⟨Coloring.mk c ?_⟩
      intro a b hab eq
      obtain ⟨r,_,ha,hb⟩ := compat _ (hp a) _ (hp b)
      exact r.property.2 a b (c a) hab (ha _ _ (hc a)) (eq.symm ▸ hb b (c b) (hc b))
  · let I := Set (Set ℕ)
    let inst : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
    refine ⟨I, inferInstance, triangles I, ⟨fun C => ?_⟩⟩
    have h := (colors I).mp ⟨C⟩
    change #(Set (Set ℕ)) ≤ 𝔠 at h
    rw [mk_set, mk_set_nat] at h
    exact (Cardinal.cantor _).not_ge h
