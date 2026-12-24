import OMAStatements.S_mo_272746
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_272746

theorem w3_noSurj : ¬ Surj Nat Cantor := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := hf (fun m => !(f m m))
  have := congrFun hn n
  cases h : f n n <;> simp [h] at this

theorem w3_fin (A : Cantor → Prop) (hA : ∃ x, A x) (h : ¬ Inj Nat {x : Cantor // A x}) :
    Surj Nat {x : Cantor // A x} := by
  obtain ⟨x, hx⟩ := hA
  have : Nonempty {x : Cantor // A x} := ⟨⟨x, hx⟩⟩
  have : Finite {x : Cantor // A x} := by
    by_contra hc
    rw [not_finite_iff_infinite] at hc
    exact h ⟨_, (Infinite.natEmbedding _).injective⟩
  exact exists_surjective_nat _

theorem w3_r1 : NoIntermSurjCH → RathjenCH := by
  intro H A hA
  by_cases h : Inj Nat {x : Cantor // A x}
  · exact H A h
  · exact Or.inl (w3_fin A hA h)

theorem w3_r2 : EquivCH → RathjenCH := by
  intro H A hA
  by_cases h : Inj Nat {x : Cantor // A x}
  · rcases H A h with h' | h'
    · obtain ⟨e⟩ := h'
      exact Or.inl ⟨e.symm, e.symm.surjective⟩
    · obtain ⟨e⟩ := h'
      exact Or.inr ⟨e, e.surjective⟩
  · exact Or.inl (w3_fin A hA h)

theorem w3_r3 : PartitionPrincipleCantor → RathjenCH → CardCH_Inj := by
  intro PP R A hA
  have hne : ∃ x, A x := by
    obtain ⟨f, _⟩ := hA
    exact ⟨(f 0).1, (f 0).2⟩
  rcases R A hne with h | h
  · exact Or.inl ((PP A).1 h)
  · exact Or.inr ((PP A).2 h)

theorem w3_z4a : Z4Inj z4Nat z4Triv ∧ Z4Inj z4Triv z4Nat ∧ Z4Surj z4Nat z4Triv := by
  refine ⟨⟨⟨fun n => ⟨Sum.inl (Sum.inl n), trivial⟩, fun _ _ => rfl⟩, ?_⟩,
    ⟨⟨fun x => match x with
      | ⟨Sum.inl (Sum.inl n), _⟩ => n
      | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
      | ⟨Sum.inr _, h⟩ => False.elim h, ?_⟩, ?_⟩,
    ⟨⟨fun n => ⟨Sum.inl (Sum.inl n), trivial⟩, fun _ _ => rfl⟩, ?_⟩⟩
  · intro a b h
    have h1 := congrArg Subtype.val h
    injection h1 with h2
    injection h2
  · rintro g ⟨x, hx⟩
    rcases x with (n | b) | p
    · rfl
    · exact False.elim hx
    · exact False.elim hx
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    rcases x with (n | b) | p
    · rcases y with (m | c) | q
      · change n = m at h
        subst h; rfl
      · exact False.elim hy
      · exact False.elim hy
    · exact False.elim hx
    · exact False.elim hx
  · rintro ⟨x, hx⟩
    rcases x with (n | b) | p
    · exact ⟨n, rfl⟩
    · exact False.elim hx
    · exact False.elim hx

end OMA.S_mo_272746

theorem OMA.solution : type_of% @OMA.S_mo_272746.main := by
  open OMA.S_mo_272746 in
  refine ⟨⟨⟨fun n m => decide (m = n), ?_⟩, w3_noSurj,
      fun ⟨e⟩ => w3_noSurj ⟨e.symm, e.symm.surjective⟩, ?_⟩,
    ⟨w3_r1, w3_r2⟩, ⟨w3_r3, ?_, ?_⟩, w3_z4a, ?_⟩
  · intro a b h
    have := congrFun h a
    simpa using this
  · exact ⟨(Equiv.arrowCongr Equiv.natSumNatEquivNat.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)⟩
  · rintro PP R ⟨A, h1, h2, h3⟩
    rcases w3_r3 PP R A h1 with h | h
    · exact h2 h
    · exact h3 h
  · intro PP CB
    refine ⟨fun R A hA => ?_, w3_r2⟩
    rcases w3_r3 PP R A hA with h | h
    · exact Or.inl ((CB A).1 hA h)
    · exact Or.inr ((CB A).2 h)
  · refine ⟨⟨⟨fun n => ⟨Sum.inl (Sum.inl n), trivial⟩, fun _ _ => rfl⟩, ?_⟩, ?_, ?_, ?_⟩
    · intro a b h
      have h1 := congrArg Subtype.val h
      injection h1 with h2
      injection h2
    · rintro ⟨f, hf⟩
      have e := f.map_act 1 ⟨Sum.inr (0, 0), trivial⟩
      have : f.toFun (z4Interm.act 1 ⟨Sum.inr (0, 0), trivial⟩) = f.toFun ⟨Sum.inr (0, 0), trivial⟩ := e
      have h3 := congrArg Subtype.val (hf this)
      injection h3 with h4
      have h5 := congrArg (fun q => q.2.val) h4
      simp at h5
    · refine ⟨⟨fun x => match x with
        | ⟨Sum.inl (Sum.inl n), _⟩ => Sum.inl (Sum.inl n)
        | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim h
        | ⟨Sum.inr (0, k), _⟩ => Sum.inl (Sum.inr ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)
        | ⟨Sum.inr (n + 1, k), _⟩ => Sum.inr (n, k), ?_⟩, ?_⟩
      · rintro g ⟨x, hx⟩
        rcases x with (n | b) | ⟨(_ | n), k⟩
        · rfl
        · exact False.elim hx
        · apply congrArg (fun t => Sum.inl (Sum.inr t))
          apply Fin.ext
          change (g.val + k.val) % 4 % 2 = (g.val + k.val % 2) % 2
          omega
        · rfl
      · intro y
        rcases y with (n | b) | ⟨n, k⟩
        · exact ⟨⟨Sum.inl (Sum.inl n), trivial⟩, rfl⟩
        · refine ⟨⟨Sum.inr (0, ⟨b.val, by omega⟩), trivial⟩, ?_⟩
          apply congrArg (fun t => Sum.inl (Sum.inr t))
          apply Fin.ext
          change b.val % 2 = b.val
          omega
        · exact ⟨⟨Sum.inr (n + 1, k), trivial⟩, rfl⟩
    · rintro ⟨f, hf⟩
      have key : ∀ x : z4Space.carrier, z4IntermPred x → z4Space.act 2 x = x →
          z4Space.act 1 x = x := by
        intro x hx h2
        rcases x with (n | b) | ⟨n, k⟩
        · rfl
        · exact False.elim hx
        · exfalso
          injection h2 with h3
          have h5 := congrArg (fun q => q.2.val) h3
          simp at h5
          omega
      have e2 := f.map_act 2 (Sum.inl (Sum.inr 0))
      have e1 := f.map_act 1 (Sum.inl (Sum.inr 0))
      have hfix : z4Space.act 2 (Sum.inl (Sum.inr 0)) = Sum.inl (Sum.inr 0) := rfl
      rw [hfix] at e2
      have k2 := key (f.toFun (Sum.inl (Sum.inr 0))).1 (f.toFun (Sum.inl (Sum.inr 0))).2
        (congrArg Subtype.val e2).symm
      have : f.toFun (z4Space.act 1 (Sum.inl (Sum.inr 0))) = f.toFun (Sum.inl (Sum.inr 0)) := by
        rw [e1]; exact Subtype.ext k2
      have h6 := hf this
      injection h6 with h7
      injection h7 with h8
      have h9 := congrArg Fin.val h8
      simp at h9
