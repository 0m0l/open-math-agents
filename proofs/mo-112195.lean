import OMAStatements.S_mo_112195

/-! The letter-content integer program is due to Robert Young's MathOverflow
answer at https://mathoverflow.net/a/112219. We verify its multinomial
capacities by labeling all copies of each letter. -/
open scoped BigOperators in
open OMA.S_mo_112195 in
open Finset in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_112195.main := by
  intro α _ _ L k inventory
  have b (w : Fin L → α) (a : α) :
      Fintype.card {j : Fin L // w j = a} = (content w a : ℕ) := by
    rw [Fintype.card_subtype]
    rfl
  have c (w : Fin L → α) : content w ∈ profiles α L := by
    rw [profiles, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h := card_eq_sum_card_fiberwise (f := w) (s := univ) (t := univ)
      (fun j _ => mem_univ (w j))
    rw [card_univ, Fintype.card_fin] at h
    exact h.symm
  let d (p : α → Fin (L + 1)) := Σ a : α, Fin (p a : ℕ)
  let g (p : α → Fin (L + 1)) (a : α) :
      {x : d p // x.1 = a} ≃ Fin (p a : ℕ) := Equiv.sigmaSubtype a
  let i {p : α → Fin (L + 1)} (e : Fin L ≃ d p) : Fin L → α :=
    fun j => (e j).1
  let l {p : α → Fin (L + 1)} {w : Fin L → α}
      (e : Fin L ≃ d p) (he : i e = w) (a : α) :
      {j : Fin L // w j = a} ≃ {x : d p // x.1 = a} :=
    e.subtypeEquiv (fun j => by rw [← congrFun he j])
  have m (p : α → Fin (L + 1)) (e : Fin L ≃ d p) :
      content (i e) = p := by
    funext a
    apply Fin.ext
    rw [← b]
    exact (Fintype.card_congr ((l e rfl a).trans (g p a))).trans
      (Fintype.card_fin _)
  let n {p : α → Fin (L + 1)} (w : Fin L → α) :
      {e : Fin L ≃ d p // i e = w} ≃
        ((a : α) → {j : Fin L // w j = a} ≃ Fin (p a : ℕ)) := {
    toFun e a := (l e.val e.property a).trans (g p a)
    invFun f := ⟨Equiv.ofFiberEquiv (fun a => (f a).trans (g p a).symm), by
      funext j
      exact Equiv.ofFiberEquiv_map (fun a => (f a).trans (g p a).symm) j⟩
    left_inv := by
      intro e
      apply Subtype.ext
      apply Equiv.ext
      intro j
      change ((g p (w j)).symm
        ((g p (w j)) ((l e.val e.property (w j)) ⟨j, rfl⟩))).val = e.val j
      rw [Equiv.symm_apply_apply]
      rfl
    right_inv := by
      intro f
      funext a
      apply Equiv.ext
      intro j
      obtain ⟨j, hj⟩ := j
      subst a
      change (g p (w j)) ((g p (w j)).symm ((f (w j)) ⟨j, rfl⟩)) = _
      rw [Equiv.apply_symm_apply] }
  have o {p : α → Fin (L + 1)} {w : Fin L → α}
      (hw : content w = p) :
      Fintype.card {e : Fin L ≃ d p // i e = w} = ∏ a, (p a : ℕ).factorial := by
    classical
    rw [Fintype.card_congr (n w), Fintype.card_pi]
    apply prod_congr rfl
    intro a _
    have h := b w a
    rw [hw] at h
    have e : {j : Fin L // w j = a} ≃ Fin (p a : ℕ) :=
      Fintype.equivOfCardEq (h.trans (Fintype.card_fin _).symm)
    rw [Fintype.card_equiv e, h]
  have r (p : α → Fin (L + 1)) (hp : p ∈ profiles α L) :
      (univ.filter (fun w : Fin L → α => content w = p)).card =
        Nat.multinomial univ (fun a => (p a : ℕ)) := by
    classical
    have hsum : (∑ a, (p a : ℕ)) = L := (mem_filter.mp hp).2
    let W := {w : Fin L → α // content w = p}
    let π : (Fin L ≃ d p) → W := fun e => ⟨i e, m p e⟩
    have hcopy : Fintype.card (d p) = L := by
      rw [Fintype.card_sigma]
      simpa only [Fintype.card_fin] using hsum
    have hsize : Fintype.card (Fin L ≃ d p) = L.factorial := by
      have e : Fin L ≃ d p :=
        Fintype.equivOfCardEq ((Fintype.card_fin _).trans hcopy.symm)
      rw [Fintype.card_equiv e, Fintype.card_fin]
    have hcount := Fintype.card_congr (Equiv.sigmaFiberEquiv π)
    rw [Fintype.card_sigma, hsize] at hcount
    have hsplit : (∑ w : W, Fintype.card {e // π e = w}) =
        (Fintype.card W) * ∏ a, (p a : ℕ).factorial := by
      apply sum_const_nat
      intro w _
      have e : {e // π e = w} ≃ {e : Fin L ≃ d p // i e = w.val} :=
        Equiv.subtypeEquivRight (fun f => ⟨fun h => congrArg Subtype.val h,
          fun h => Subtype.ext (show (π f).val = w.val from h)⟩)
      exact (Fintype.card_congr e).trans (o w.property)
    rw [hsplit, Nat.mul_comm] at hcount
    have hformula := Nat.multinomial_spec univ (fun a => (p a : ℕ))
    rw [hsum] at hformula
    have hpos : 0 < ∏ a, (p a : ℕ).factorial := prod_pos (fun a _ => Nat.factorial_pos _)
    have hr : Fintype.card W = _ := Nat.eq_of_mul_eq_mul_left hpos (hcount.trans hformula.symm)
    rw [Fintype.card_subtype] at hr
    exact hr
  have u (W : Finset (Fin L → α)) (a : α) :
      (∑ w ∈ W, (content w a : ℕ)) =
        ∑ p ∈ profiles α L, (W.filter (fun w => content w = p)).card * (p a : ℕ) := by
    rw [← sum_fiberwise_of_maps_to (fun w _ => c w) (fun w => (content w a : ℕ))]
    apply sum_congr rfl
    intro p _
    apply sum_const_nat
    intro w hw
    rw [(mem_filter.mp hw).2]

  classical
  constructor
  · rintro ⟨W, hcard, hstock⟩
    let x (p : α → Fin (L + 1)) := (W.filter (fun w => content w = p)).card
    refine ⟨x, ?_, ?_, ?_⟩
    · intro p hp
      rw [← r p hp]
      exact card_le_card fun w hw =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
    · rw [← card_eq_sum_card_fiberwise (fun w _ => c w)]
      exact hcard
    · intro a
      rw [← u]
      exact hstock a
  · rintro ⟨x, hbound, hcard, hstock⟩
    have hex (p : α → Fin (L + 1)) :
        ∃ S : Finset (Fin L → α),
          S ⊆ univ.filter (fun w => content w = p) ∧
          (p ∈ profiles α L → S.card = x p) := by
      by_cases hp : p ∈ profiles α L
      · have h := hbound p hp
        rw [← r p hp] at h
        obtain ⟨S, hsub, hsize⟩ := exists_subset_card_eq h
        exact ⟨S, hsub, fun _ => hsize⟩
      · exact ⟨∅, empty_subset _, fun hm => (hp hm).elim⟩
    choose S hsub hsize using hex
    let W := (profiles α L).biUnion S
    have hfiber (p : α → Fin (L + 1)) (hp : p ∈ profiles α L) :
        W.filter (fun w => content w = p) = S p := by
      ext w
      change w ∈ ((profiles α L).biUnion S).filter (fun w => content w = p) ↔ w ∈ S p
      simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨q, _, hw⟩, h⟩
        have hwq := (mem_filter.mp (hsub q hw)).2
        rwa [hwq.symm.trans h] at hw
      · exact fun hw => ⟨⟨p, hp, hw⟩, (mem_filter.mp (hsub p hw)).2⟩
    refine ⟨W, ?_, ?_⟩
    · rw [card_eq_sum_card_fiberwise (fun w _ => c w), ← hcard]
      exact sum_congr rfl (fun p hp => by rw [hfiber p hp, hsize p hp])
    · intro a
      rw [u]
      calc
        _ = ∑ p ∈ profiles α L, x p * (p a : ℕ) :=
          sum_congr rfl (fun p hp => by rw [hfiber p hp, hsize p hp])
        _ ≤ _ := hstock a
