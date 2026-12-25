import OMAStatements.S_mo_436897
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_436897

lemma affAct_mul {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L} (g h : Waff W L hL) (x : V) :
    affAct (g * h) x = affAct g (affAct h x) := by
  change g.right.1 (h.right.1 x) + ((Multiplicative.toAdd g.left).1 +
    g.right.1 (Multiplicative.toAdd h.left).1) =
    g.right.1 (h.right.1 x + (Multiplicative.toAdd h.left).1) + (Multiplicative.toAdd g.left).1
  rw [map_add]; abel

lemma affAct_one {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L} (x : V) :
    affAct (1 : Waff W L hL) x = x := by
  change x + 0 = x
  rw [add_zero]

lemma inj {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L} (S : Set (Waff W L hL)) (x : V)
    (hS : ∀ g ∈ S, affAct g x = x) :
    Function.Injective ((SemidirectProduct.rightHom : Waff W L hL →* W).comp
      (Subgroup.closure S).subtype) ∧
    Nonempty (Subgroup.closure S ≃* (Subgroup.closure S).map
      (SemidirectProduct.rightHom : Waff W L hL →* W)) := by
  have key : ∀ g ∈ Subgroup.closure S, affAct g x = x := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hS g hg
    | one => exact affAct_one x
    | mul a b _ _ ha hb => rw [affAct_mul, hb, ha]
    | inv a _ ha =>
      have h := affAct_mul a⁻¹ a x
      rw [inv_mul_cancel, affAct_one, ha] at h
      exact h.symm
  have hinj : Function.Injective ((SemidirectProduct.rightHom : Waff W L hL →* W).comp
      (Subgroup.closure S).subtype) := by
    rw [injective_iff_map_eq_one]
    rintro ⟨g, hg⟩ h1
    have h1 : g.right = 1 := h1
    have h2 := key g hg
    unfold affAct at h2
    rw [h1] at h2
    have h3 : x + (Multiplicative.toAdd g.left).1 = x := h2
    have h4 : (Multiplicative.toAdd g.left).1 = 0 := by simpa using h3
    apply Subtype.ext
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      exact Subtype.ext h4
    · exact h1
  refine ⟨hinj, ⟨MulEquiv.ofBijective
    ((SemidirectProduct.rightHom : Waff W L hL →* W).subgroupMap (Subgroup.closure S))
    ⟨?_, MonoidHom.subgroupMap_surjective _ _⟩⟩⟩
  intro a b hab
  exact hinj (congrArg Subtype.val hab)

lemma exists_pt {V ι : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (α : ι → Module.Dual ℝ V) (c : ι → ℝ) (h : LinearIndependent ℝ α) :
    ∃ x : V, ∀ i, α i x = c i := by
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℝ c).comp h.repr)
  obtain ⟨x, rfl⟩ := (Module.evalEquiv ℝ V).surjective f
  refine ⟨x, fun i => ?_⟩
  have h1 := LinearMap.congr_fun hf ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
  have h2 := h.repr_eq_single i ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩ rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h2] at h1
  simpa using h1

def lift (n : ℕ) : Equiv.Perm (Fin n) →* WaffA n :=
  SemidirectProduct.inr.comp (permToLinA n).rangeRestrict

lemma refl_succ (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (hk : k.1 ≠ 0) :
    reflA n hn k = lift n (Equiv.swap ⟨k.1 - 1, by omega⟩ k) := by
  unfold reflA
  rw [dif_neg hk]
  rfl

lemma act_lift (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : hyperplaneSub n) (j : Fin n) :
    (affAct (lift n σ) x).1 j = x.1 (σ⁻¹ j) := by
  change x.1 (σ⁻¹ j) + 0 = _
  rw [add_zero]

lemma act_zero (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (hk : k.1 = 0) (x : hyperplaneSub n)
    (j : Fin n) : (affAct (reflA n hn k) x).1 j =
      x.1 (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ j) +
      ((if j = ⟨0, by omega⟩ then (1 : ℝ) else 0) - (if j = ⟨n - 1, by omega⟩ then 1 else 0)) := by
  unfold reflA
  rw [dif_pos hk]
  rfl

lemma fixed (n : ℕ) (hn : 2 ≤ n) (m : Fin n) :
    ∃ x : hyperplaneSub n, ∀ k, k ≠ m → affAct (reflA n hn k) x = x := by
  let y : Fin n → ℝ := fun j => if j.1 < m.1 then 1 else 0
  let a : ℝ := (∑ j, y j) / n
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨⟨fun j => y j - a, ?_⟩, ?_⟩
  · change ∑ j, (y j - a) = 0
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a]
    field_simp
    simp
  · intro k hkm
    have hkm' : k.1 ≠ m.1 := fun h => hkm (Fin.ext h)
    have hm := m.2
    apply Subtype.ext
    funext j
    by_cases hk : k.1 = 0
    · rw [act_zero n hn k hk]
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have e0 : y ⟨0, by omega⟩ = 1 := if_pos (by dsimp; omega)
      have e1 : y ⟨n - 1, by omega⟩ = 0 := if_neg (by dsimp; omega)
      change y _ - a + _ = y j - a
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0
        rw [Equiv.swap_apply_left, e0, e1, if_pos rfl, if_neg h01]; ring
      · by_cases h1 : j = ⟨n - 1, by omega⟩
        · subst h1
          rw [Equiv.swap_apply_right, e0, e1, if_pos rfl, if_neg h01.symm]; ring
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, if_neg h0, if_neg h1]; ring
    · rw [refl_succ n hn k hk, act_lift, Equiv.swap_inv]
      have e : y ⟨k.1 - 1, by omega⟩ = y k := by
        have : (k.1 - 1 < m.1) ↔ (k.1 < m.1) := by omega
        simp only [y, this]
      change y _ - a = y j - a
      congr 1
      by_cases h0 : j = ⟨k.1 - 1, by omega⟩
      · subst h0
        rw [Equiv.swap_apply_left, e]
      · by_cases h1 : j = k
        · subst h1
          rw [Equiv.swap_apply_right, e]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

lemma lift_mem (n : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    lift n σ ∈ Subgroup.closure (reflA n hn '' Set.univ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h : σ ∈ Submonoid.closure
      (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction h using Submonoid.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    apply Subgroup.subset_closure
    exact ⟨i.succ, trivial, refl_succ (m + 1) hn i.succ (by simp)⟩
  | one => rw [map_one]; exact one_mem _
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

lemma bad (n : ℕ) (hn : 2 ≤ n) :
    ∃ g ∈ Subgroup.closure (reflA n hn '' Set.univ), g ≠ 1 ∧ g.right = 1 := by
  let z : Fin n := ⟨0, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have h01 : z ≠ l := by
    intro h; have := congrArg Fin.val h; dsimp [z, l] at this; omega
  refine ⟨reflA n hn z * lift n (Equiv.swap z l),
    mul_mem (Subgroup.subset_closure ⟨z, trivial, rfl⟩) (lift_mem n hn _), ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun g => (affAct g (0 : hyperplaneSub n)).1 z) h
    simp only [affAct_mul, affAct_one] at h1
    rw [act_zero n hn z rfl, act_lift, if_pos rfl, if_neg h01] at h1
    change (0 : ℝ) + (1 - 0) = 0 at h1
    norm_num at h1
  · have h2 : (reflA n hn z).right = (permToLinA n).rangeRestrict (Equiv.swap z l) := by
      unfold reflA
      rw [dif_pos rfl]
      rfl
    rw [SemidirectProduct.mul_right, h2]
    change (permToLinA n).rangeRestrict _ * (permToLinA n).rangeRestrict _ = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]

end OMA_Helpers

open OMA.S_mo_436897 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_436897.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ _ W L hL ι α v c s _ hs I hI
    obtain ⟨x, hx⟩ := exists_pt (fun i : I => α i) (fun i => c i) hI
    have hfix : ∀ i ∈ I, affAct (s i) x = x := by
      intro i hi
      have : α i x = c i := hx ⟨i, hi⟩
      rw [hs, this, sub_self, zero_smul, sub_zero]
    refine ⟨⟨x, hfix⟩, inj _ x ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    exact hfix i hi
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro I hI
      obtain ⟨m, hm⟩ : ∃ m, m ∉ I := by
        by_contra h
        push_neg at h
        exact hI (Finset.eq_univ_iff_forall.2 h)
      obtain ⟨x, hx⟩ := fixed n hn m
      refine inj _ x ?_
      rintro _ ⟨i, hi, rfl⟩
      exact hx i (fun h => hm (h ▸ hi))
    · intro h
      obtain ⟨g, hg, h1, h2⟩ := bad n hn
      have := (injective_iff_map_eq_one _).1 h ⟨g, hg⟩ h2
      exact h1 (congrArg Subtype.val this)
  · refine ⟨?_, ?_⟩
    · intro h
      have : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ∈ Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 2) := by
        rw [h]; trivial
      simp at this
    · intro h
      obtain ⟨g, hg, h1, h2⟩ := bad 2 (by decide)
      have hg' : ((g, 1) : WaffA 2 × WaffA 2) ∈
          Subgroup.closure (reflA1Prod '' Set.range Sum.inl) := by
        have h3 : Subgroup.closure (reflA 2 (by decide) '' Set.univ) ≤
            (Subgroup.closure (reflA1Prod '' Set.range Sum.inl)).comap
              (MonoidHom.inl (WaffA 2) (WaffA 2)) := by
          rw [Subgroup.closure_le]
          rintro _ ⟨k, _, rfl⟩
          exact Subgroup.subset_closure ⟨Sum.inl k, ⟨k, rfl⟩, rfl⟩
        exact h3 hg
      have := (injective_iff_map_eq_one _).1 h ⟨(g, 1), hg'⟩ (Prod.ext h2 rfl)
      exact h1 (congrArg (fun p => p.1.1) this)
