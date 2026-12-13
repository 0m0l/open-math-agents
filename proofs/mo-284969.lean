import OMAStatements.S_mo_284969

-- Shortens the proof from PR 178821 using Equiv.subtypeSum and the cardinal sum formula.

open OMA.S_mo_284969 Cardinal Ordinal
open scoped Cardinal Ordinal

namespace StructuralTower

variable {S : Type*} {El : S → Type}

lemma stage (power : ∀ x, ∃ y, Nonempty (El y ≃ Set (El x)))
    (plus : ∀ x y, ∃ z, Nonempty (El z ≃ El x ⊕ El y)) (a : S) (n : ℕ) :
    ∃ x, Tower El a n x := by
  induction n with
  | zero =>
      let e : {b : El a // (0 : ℕ) = 0} ≃ El a := Equiv.subtypeUnivEquiv fun _ => rfl
      exact ⟨a, a, fun _ => 0, fun _ => le_rfl, ⟨e⟩, ⟨e⟩, by omega⟩
  | succ n ih =>
      obtain ⟨x, B, p, hp, ⟨e0⟩, ⟨en⟩, hs⟩ := ih
      obtain ⟨y, ⟨ey⟩⟩ := power x
      obtain ⟨C, ⟨ec⟩⟩ := plus B y
      let q := Sum.elim p (fun _ : El y => n+1)
      let p' := q ∘ ec
      have split (k : ℕ) : {c // p' c = k} ≃ ({b // p b = k} ⊕ {b : El y // n+1 = k}) :=
        (ec.subtypeEquiv (q := fun v => q v = k) fun _ => Iff.rfl).trans Equiv.subtypeSum
      have old (k : ℕ) (hk : k ≤ n) : {c // p' c = k} ≃ {b // p b = k} := by
        letI : IsEmpty {b : El y // n+1 = k} := ⟨fun b => by have := b.2; omega⟩
        exact (split k).trans (Equiv.sumEmpty _ _)
      have last : {c // p' c = n+1} ≃ El y := by
        letI : IsEmpty {b // p b = n+1} := ⟨fun b => (Nat.lt_succ_of_le (hp b.1)).ne b.2⟩
        exact ((split _).trans (Equiv.emptySum _ _)).trans (Equiv.subtypeUnivEquiv fun _ => rfl)
      refine ⟨y, C, p', ?_, ⟨(old 0 (Nat.zero_le n)).trans e0⟩, ⟨last⟩, ?_⟩
      · intro c
        change q (ec c) ≤ n+1
        cases ec c with
        | inl b => exact Nat.le_succ_of_le (hp b)
        | inr b => exact le_rfl
      · intro k hk
        by_cases h : k < n
        · exact ⟨(old (k+1) h).trans ((hs k h).some.trans (Equiv.Set.congr (old k h.le).symm))⟩
        · have hk' : k = n := by omega
          subst k
          exact ⟨last.trans (ey.trans (Equiv.Set.congr ((old n le_rfl).trans en).symm))⟩

lemma fiberCard {a x : S} {o : Ordinal} (ha : #(El a) = preBeth o) {n} (h : Tower El a n x) :
    #(El x) = preBeth (o+n) := by
  obtain ⟨B, p, _, ⟨e0⟩, ⟨en⟩, hs⟩ := h
  have levels (k : ℕ) (hk : k ≤ n) : #({b // p b = k}) = preBeth (o+k) := by
    induction k with
    | zero => simpa using (mk_congr e0).trans ha
    | succ k ih =>
        rw [mk_congr (hs k hk).some, mk_set, ih (by omega), Nat.cast_succ, ← add_assoc, preBeth_add_one]
  exact (mk_congr en.symm).trans (levels n le_rfl)

lemma collectedCard {a N B : S} (num : El N ≃ ℕ) {o : Ordinal} (ha : #(El a) = preBeth o)
    (h : Collected El N (fun i => Tower El a (num i)) B) : #(El B) = preBeth (o+ω) := by
  obtain ⟨J, e, p, hj⟩ := h
  let f := fun j => #({b // p b = j})
  have hf (j) : f j = preBeth (o + num (e j)) := by
    obtain ⟨x, hx, ⟨ex⟩⟩ := hj j
    exact (mk_congr ex).trans (fiberCard ha hx)
  have lim : iSup f = preBeth (o+ω) := by
    rw [funext hf]
    change (⨆ j, preBeth (o + (e.trans num) j)) = _
    rw [(e.trans num).surjective.iSup_comp (fun n : ℕ => preBeth (o+n)),
      ← isNormal_preBeth.map_iSup Ordinal.bddAbove_of_small,
      ← (isNormal_add_right o).map_iSup Ordinal.bddAbove_of_small, iSup_natCast]
  have hjc : #(El J) = ℵ₀ := (mk_congr (e.trans num)).trans mk_nat
  rw [← mk_congr (Equiv.sigmaFiberEquiv p), mk_sigma, ← lim]
  refine sum_eq_iSup_of_mk_le_iSup hjc.ge ?_
  rw [hjc, lim, ← preBeth_omega]
  exact preBeth_mono le_add_self

end StructuralTower

theorem OMA.solution : type_of% @OMA.S_mo_284969.main := by
  intro S El N E num hEmpty hPower hSum hCollect
  have collect (a : S) := hCollect a fun i => StructuralTower.stage hPower hSum a (num i)
  obtain ⟨W, hW⟩ := collect E
  obtain ⟨D, hD⟩ := collect W
  obtain ⟨T, hT⟩ := collect N
  have hw : #(El W) = preBeth ω := by
    simpa using StructuralTower.collectedCard num (o := 0) (by simp) hW
  have hn : #(El N) = preBeth ω := by rw [mk_congr num]; simp
  simp only [ZFSet.card_vonNeumann]
  exact ⟨W, D, T, hW, hD, hT, hw, StructuralTower.collectedCard num hw hD,
    StructuralTower.collectedCard num hn hT⟩
