import OMAReductions.R_mo_199861_R1_H1_R1

namespace OMA.R_mo_199861_R1_H1_R1_H2_R1

open OMA.S_mo_199861

private def blackSet (t : ℕ) : Set (ZMod 0 × ZMod 6) :=
  {q | (st 0 (0, 1) t).black q = true}

private lemma blackSet_finite_and_parity (t : ℕ) :
    (blackSet t).Finite ∧ (blackSet t).ncard % 2 = t % 2 := by
  induction t with
  | zero =>
    have h0 : blackSet 0 = ∅ := by
      ext q
      simp [blackSet, st]
    rw [h0]
    exact ⟨Set.finite_empty, by simp⟩
  | succ t ih =>
    rcases ih with ⟨hfin, hpar⟩
    have hst : st 0 (0, 1) (t + 1) = step (st 0 (0, 1) t) := by
      simp [st, Function.iterate_succ_apply']
    set p := (st 0 (0, 1) t).pos with hp_def
    by_cases hp : (st 0 (0, 1) t).black p = true
    · have hEq : blackSet (t + 1) = blackSet t \ {p} := by
        ext q
        simp only [blackSet, hst, step, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, ← hp_def]
        by_cases hqp : q = p
        · subst hqp
          simp [Function.update_self, hp]
        · simp [hqp]
      have hpm : p ∈ blackSet t := hp
      rw [hEq]
      refine ⟨hfin.sdiff, ?_⟩
      have hnc : (blackSet t \ {p}).ncard + 1 = (blackSet t).ncard := by
        rw [Set.ncard_sdiff_singleton_of_mem hpm]
        have hpos : 0 < (blackSet t).ncard := Set.ncard_pos hfin |>.mpr ⟨p, hpm⟩
        omega
      omega
    · have hpf : (st 0 (0, 1) t).black p = false := by
        cases h : (st 0 (0, 1) t).black p <;> simp_all
      have hEq : blackSet (t + 1) = insert p (blackSet t) := by
        ext q
        simp only [blackSet, hst, step, Set.mem_ofPred_eq, Set.mem_insert_iff, ← hp_def]
        by_cases hqp : q = p
        · subst hqp
          simp [Function.update_self, hpf]
        · simp [hqp]
      have hpm : p ∉ blackSet t := by
        simp [blackSet, hpf]
      rw [hEq]
      refine ⟨hfin.insert p, ?_⟩
      rw [Set.ncard_insert_of_notMem hpm hfin]
      omega

private lemma even_ncard_of_free_involution {α : Type*} (S : Set α) (hfin : S.Finite)
    (τ : α → α) (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x)
    (hsym : ∀ x ∈ S, τ x ∈ S) : Even S.ncard := by
  classical
  have haux : ∀ n : ℕ, ∀ T : Finset α, T.card = n → (∀ x ∈ T, τ x ∈ T) → Even T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hcard hT
      by_cases hne : T.Nonempty
      · rcases hne with ⟨x, hx⟩
        have htx : τ x ∈ T := hT x hx
        let T' := (T.erase x).erase (τ x)
        have hmem_erase : τ x ∈ T.erase x := Finset.mem_erase.mpr ⟨hfree x, htx⟩
        have hcard' : T'.card + 2 = T.card := by
          have h1 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hmem_erase
          have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
          omega
        have hT' : ∀ y ∈ T', τ y ∈ T' := by
          intro y hy
          have hy1 : y ≠ τ x := (Finset.mem_erase.mp hy).1
          have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyT : y ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hT y hyT⟩⟩
          · intro hEq
            have := congrArg τ hEq
            rw [hinv y, hinv x] at this
            exact hy2 this
          · intro hEq
            have := congrArg τ hEq
            rw [hinv y] at this
            exact hy1 this
        have hev : Even T'.card := ih T'.card (by omega) T' rfl hT'
        rcases hev with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact ⟨0, rfl⟩
  have hnc : S.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
  rw [hnc]
  refine haux hfin.toFinset.card hfin.toFinset rfl ?_
  intro x hx
  exact hfin.mem_toFinset.mpr (hsym x (hfin.mem_toFinset.mp hx))

/-- Case `t % 4 = 0` of `mo-199861.R1.H1.R1.H2`: no board at time `t ≡ 0 (mod 4)` is nonwhite and symmetric under `q ↦ (0, -1) - q`. -/
def H1 : Prop :=
  ∀ t : ℕ, t % 4 = 0 → (∀ q, (st 0 (0, 1) t).black ((0, -1) - q) = (st 0 (0, 1) t).black q) →
    ∀ q, (st 0 (0, 1) t).black q = false

/-- Case `t % 4 = 2` of `mo-199861.R1.H1.R1.H2`: no board at time `t ≡ 2 (mod 4)` is nonwhite and symmetric under `q ↦ (0, -1) - q`. -/
def H2 : Prop :=
  ∀ t : ℕ, t % 4 = 2 → (∀ q, (st 0 (0, 1) t).black ((0, -1) - q) = (st 0 (0, 1) t).black q) →
    ∀ q, (st 0 (0, 1) t).black q = false

theorem main : H1 → H2 → OMA.R_mo_199861_R1_H1_R1.H2 := by
  intro h1 h2 t hsym
  rcases Nat.even_or_odd t with he | ho
  · by_cases h4 : t % 4 = 0
    · exact h1 t h4 hsym
    · exact h2 t (by rcases he with ⟨m, hm⟩; omega) hsym
  · rcases blackSet_finite_and_parity t with ⟨hfin, hpar⟩
    have hfree : ∀ q : ZMod 0 × ZMod 6, ((0, -1) : ZMod 0 × ZMod 6) - q ≠ q := by
      intro ⟨x, y⟩ h
      have hy : (-1 : ZMod 6) - y = y := congrArg Prod.snd h
      have h2 : (2 : ZMod 6) * y = -1 := by
        calc (2 : ZMod 6) * y = y + y := by ring
          _ = (-1 : ZMod 6) - y + y := by rw [hy]
          _ = -1 := by ring
      have hv : ((2 : ZMod 6) * y).val = (-1 : ZMod 6).val := congrArg ZMod.val h2
      rw [ZMod.val_mul] at hv
      change (2 * y.val) % 6 = 5 at hv
      omega
    have hev : Even (blackSet t).ncard :=
      even_ncard_of_free_involution (blackSet t) hfin (fun q => (0, -1) - q)
        (fun q => by abel)
        hfree
        (fun q hq => by
          change (st 0 (0, 1) t).black ((0, -1) - q) = true
          rw [hsym q]
          exact hq)
    rcases hev with ⟨k, hk⟩
    rcases ho with ⟨m, hm⟩
    omega

end OMA.R_mo_199861_R1_H1_R1_H2_R1
