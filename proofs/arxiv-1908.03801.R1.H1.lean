import OMAReductions.R_arxiv_1908_03801_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-1908.03801.R1.H1` (Residual Finiteness of Finitely Generated Free Groups)

We prove `OMA.R_arxiv_1908_03801_R1.H1`: for every `r : ℕ` and every nontrivial word
`w : FreeGroup (Fin r)` with `w ≠ 1`, there exist a finite group `G` and a generator assignment
`x : Fin r → G` such that `FreeGroup.lift x w ≠ 1`.

The proof uses the prefix-permutation extension construction:
1. Write `w = FreeGroup.mk L` where `L = FreeGroup.toWord w` is nonempty and reduced (`n = L.length ≥ 1`).
2. For each generator `a : Fin r`, define a partial map on `Fin (n + 1)` sending `t ↦ t + 1`
   whenever `L[t] = (a, true)` and `t + 1 ↦ t` whenever `L[t] = (a, false)`.
3. Because `L` is reduced, these partial transitions never collide in domain or codomain, so each
   partial map is injective and extends to a permutation `σ a : Equiv.Perm (Fin (n + 1))`.
4. Passing to the finite group `(Equiv.Perm (Fin (n + 1)))ᵐᵒᵖ` so products compose left to right,
   evaluating `L` sends `0 ↦ n ≠ 0`, proving `FreeGroup.lift x w ≠ 1`.
-/

namespace OMAProof.FreeGroupResiduallyFinite

private lemma isReduced_no_cancel {r : ℕ} {L : List (Fin r × Bool)}
    (hred : FreeGroup.IsReduced L) {i : ℕ} {a : Fin r} {b : Bool}
    (h1 : L[i]? = some (a, b)) (h2 : L[i + 1]? = some (a, !b)) : False := by
  rcases List.getElem?_eq_some_iff.mp h1 with ⟨_, heq1⟩
  rcases List.getElem?_eq_some_iff.mp h2 with ⟨hi2, heq2⟩
  have hchain := (List.isChain_iff_getElem.mp hred) i hi2
  rw [heq1, heq2] at hchain
  have hb : b = !b := hchain rfl
  cases b <;> cases hb

private def partialStep {r : ℕ} (L : List (Fin r × Bool)) (a : Fin r)
    (k : Fin (L.length + 1)) : Option (Fin (L.length + 1)) :=
  if h1 : L[k.val]? = some (a, true) then
    some ⟨k.val + 1, by
      have hlt : k.val < L.length := (List.getElem?_eq_some_iff.mp h1).1
      omega⟩
  else if _h2 : 0 < k.val ∧ L[k.val - 1]? = some (a, false) then
    some ⟨k.val - 1, by omega⟩
  else
    none

private lemma partialStep_true {r : ℕ} {L : List (Fin r × Bool)} {a : Fin r}
    {t : ℕ} (ht : t < L.length) (hL : L[t] = (a, true)) :
    partialStep L a ⟨t, Nat.lt_succ_of_lt ht⟩ = some ⟨t + 1, Nat.succ_lt_succ ht⟩ := by
  unfold partialStep
  rw [dif_pos (List.getElem?_eq_some_iff.mpr ⟨ht, hL⟩)]

private lemma partialStep_false {r : ℕ} {L : List (Fin r × Bool)} (hred : FreeGroup.IsReduced L)
    {a : Fin r} {t : ℕ} (ht : t < L.length) (hL : L[t] = (a, false)) :
    partialStep L a ⟨t + 1, Nat.succ_lt_succ ht⟩ = some ⟨t, Nat.lt_succ_of_lt ht⟩ := by
  unfold partialStep
  have h1 : ¬ (L[t + 1]? = some (a, true)) := fun h =>
    isReduced_no_cancel hred (b := false) (List.getElem?_eq_some_iff.mpr ⟨ht, hL⟩) h
  have h2 : 0 < t + 1 ∧ L[t + 1 - 1]? = some (a, false) :=
    ⟨Nat.succ_pos t, by simpa using List.getElem?_eq_some_iff.mpr ⟨ht, hL⟩⟩
  rw [dif_neg h1, dif_pos h2]
  simp

private lemma partialStep_eq_some {r : ℕ} {L : List (Fin r × Bool)} {a : Fin r}
    {k y : Fin (L.length + 1)} (h : partialStep L a k = some y) :
    (L[k.val]? = some (a, true) ∧ y.val = k.val + 1) ∨
    (0 < k.val ∧ L[k.val - 1]? = some (a, false) ∧ y.val = k.val - 1) := by
  unfold partialStep at h
  split_ifs at h with h1 h2
  · left
    exact ⟨h1, (congr_arg Fin.val (Option.some.inj h)).symm⟩
  · right
    exact ⟨h2.1, h2.2, (congr_arg Fin.val (Option.some.inj h)).symm⟩

private lemma partialStep_inj {r : ℕ} {L : List (Fin r × Bool)} (hred : FreeGroup.IsReduced L)
    (a : Fin r) (k₁ k₂ y : Fin (L.length + 1))
    (h₁ : partialStep L a k₁ = some y) (h₂ : partialStep L a k₂ = some y) : k₁ = k₂ := by
  rcases partialStep_eq_some h₁ with ⟨ha₁, hy₁⟩ | ⟨hpos₁, hb₁, hy₁⟩
  · rcases partialStep_eq_some h₂ with ⟨_, hy₂⟩ | ⟨hpos₂, hb₂, hy₂⟩
    · exact Fin.ext (by omega)
    · have hidx : k₂.val - 1 = k₁.val + 1 := by omega
      have hnext : L[k₁.val + 1]? = some (a, false) := hidx ▸ hb₂
      exact False.elim (isReduced_no_cancel hred (b := true) ha₁ hnext)
  · rcases partialStep_eq_some h₂ with ⟨ha₂, hy₂⟩ | ⟨hpos₂, _, hy₂⟩
    · have hidx : k₁.val - 1 = k₂.val + 1 := by omega
      have hnext : L[k₂.val + 1]? = some (a, false) := hidx ▸ hb₁
      exact False.elim (isReduced_no_cancel hred (b := true) ha₂ hnext)
    · exact Fin.ext (by omega)

private lemma exists_perm_extending {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Option α)
    (hf : ∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂) :
    ∃ σ : Equiv.Perm α, ∀ x y, f x = some y → σ x = y := by
  classical
  let P : α → Prop := fun x => (f x).isSome
  let Q : α → Prop := fun y => ∃ x, f x = some y
  let g : {x : α // P x} → {y : α // Q y} :=
    fun ⟨x, hx⟩ => ⟨(f x).get hx, ⟨x, (Option.some_get hx).symm⟩⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
      have hval : (f x₁).get hx₁ = (f x₂).get hx₂ := congr_arg Subtype.val hEq
      apply Subtype.ext
      exact hf x₁ x₂ ((f x₂).get hx₂)
        ((Option.some_get hx₁).symm.trans (congr_arg some hval))
        (Option.some_get hx₂).symm
    · rintro ⟨y, ⟨x, hxy⟩⟩
      have hx : P x := by simp [P, hxy]
      refine ⟨⟨x, hx⟩, ?_⟩
      apply Subtype.ext
      change (f x).get hx = y
      exact Option.some.inj ((Option.some_get hx).trans hxy)
  let eDom : {x : α // P x} ≃ {y : α // Q y} := Equiv.ofBijective g hg_bij
  have hcard_dom : Fintype.card {x : α // P x} = Fintype.card {y : α // Q y} :=
    Fintype.card_congr eDom
  have hcard_compl : Fintype.card {x : α // ¬ P x} = Fintype.card {y : α // ¬ Q y} := by
    have h1 := Fintype.card_subtype_compl P
    have h2 := Fintype.card_subtype_compl Q
    omega
  let eRest : {x : α // ¬ P x} ≃ {y : α // ¬ Q y} := Fintype.equivOfCardEq hcard_compl
  let σ : Equiv.Perm α :=
    (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr eDom eRest).trans (Equiv.sumCompl Q))
  refine ⟨σ, fun x y hxy => ?_⟩
  have hx : P x := by simp [P, hxy]
  have hsymm : (Equiv.sumCompl P).symm x = Sum.inl ⟨x, hx⟩ := by
    apply (Equiv.sumCompl P).injective
    simp
  change Equiv.sumCompl Q (Equiv.sumCongr eDom eRest ((Equiv.sumCompl P).symm x)) = y
  rw [hsymm]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  change (f x).get hx = y
  exact Option.some.inj ((Option.some_get hx).trans hxy)

theorem residual_finiteness (r : ℕ) (w : FreeGroup (Fin r)) (hw : w ≠ 1) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (x : Fin r → G),
      FreeGroup.lift x w ≠ 1 := by
  let L : List (Fin r × Bool) := FreeGroup.toWord w
  have hred : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
  have hmk : FreeGroup.mk L = w := FreeGroup.mk_toWord
  have hne : L ≠ [] := fun h => hw (FreeGroup.toWord_eq_nil_iff.mp h)
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hex : ∀ a : Fin r, ∃ σ : Equiv.Perm (Fin (L.length + 1)),
      ∀ k y, partialStep L a k = some y → σ k = y := fun a =>
    exists_perm_extending (partialStep L a) (partialStep_inj hred a)
  choose σ hσ using hex
  let x : Fin r → (Equiv.Perm (Fin (L.length + 1)))ᵐᵒᵖ := fun a => MulOpposite.op (σ a)
  have hfin : Finite (Equiv.Perm (Fin (L.length + 1)))ᵐᵒᵖ :=
    Finite.of_equiv (Equiv.Perm (Fin (L.length + 1))) MulOpposite.opEquiv
  refine ⟨(Equiv.Perm (Fin (L.length + 1)))ᵐᵒᵖ, inferInstance, hfin, x, ?_⟩
  have htrace : ∀ (k : ℕ) (hk : k ≤ L.length),
      (FreeGroup.lift x (FreeGroup.mk (L.take k))).unop ⟨0, Nat.zero_lt_succ L.length⟩ =
        ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [← FreeGroup.one_eq_mk]
    | succ k ih =>
      intro hk
      have hk_lt : k < L.length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hk_lt, ← FreeGroup.mul_mk, map_mul,
        MulOpposite.unop_mul, Equiv.Perm.mul_apply, ih (Nat.le_of_lt hk_lt)]
      rcases hL : L[k] with ⟨a, b⟩
      cases b with
      | true =>
        have hstep : FreeGroup.lift x (FreeGroup.mk [(a, true)]) = MulOpposite.op (σ a) := by
          simp [x]
        rw [hstep, MulOpposite.unop_op]
        exact hσ a ⟨k, Nat.lt_succ_of_lt hk_lt⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩
          (partialStep_true hk_lt hL)
      | false =>
        have hstep : FreeGroup.lift x (FreeGroup.mk [(a, false)]) =
            MulOpposite.op (σ a)⁻¹ := by
          simp [x]
        rw [hstep, MulOpposite.unop_op]
        apply (σ a).injective
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        exact (hσ a ⟨k + 1, Nat.lt_succ_of_le hk⟩ ⟨k, Nat.lt_succ_of_lt hk_lt⟩
          (partialStep_false hred hk_lt hL)).symm
  intro h1
  have hfinal := htrace L.length le_rfl
  rw [List.take_length, hmk, h1, MulOpposite.unop_one, Equiv.Perm.one_apply] at hfinal
  have h0 : (0 : ℕ) = L.length := congr_arg Fin.val hfinal
  omega

end OMAProof.FreeGroupResiduallyFinite

theorem OMA.solution : OMA.R_arxiv_1908_03801_R1.H1 :=
  OMAProof.FreeGroupResiduallyFinite.residual_finiteness
