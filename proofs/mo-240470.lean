import OMAStatements.S_mo_240470
import Mathlib

open MulAction

private lemma encode_bound {m n : ℕ} (a : Fin m ↪ Fin n) (G : Subgroup (Equiv.Perm (Fin n)))
    (H : Subgroup G) [Fintype H] (fixes : ∀ g : H, ∀ i, g.1.1 (a i) = a i)
    (comm : ∀ g h : H, g * h = h * g) : Fintype.card H ≤ 2 ^ (n-m) := by
  classical
  let s := orbitRel H (Fin n)
  let r (x : Fin n) := (Quotient.mk s x).out
  have hr (x : Fin n) : ∃ u : H, u • r x = x := by
    have e : Quotient.mk s (r x) = Quotient.mk s x := Quotient.out_eq _
    obtain ⟨u, hu⟩ := Quotient.exact e
    exact ⟨u⁻¹, by rw [← hu]; simp⟩
  have same (x : Fin n) (u : H) : r (u • x) = r x := by
    apply congrArg Quotient.out
    apply Quotient.sound
    exact ⟨u, rfl⟩
  have rid (x : Fin n) : r (r x) = r x := by
    obtain ⟨u, hu⟩ := hr x
    have hh := same (r x) u
    rw [hu] at hh
    exact hh.symm
  let D := (Set.range a)ᶜ
  let f (g : H) (x : D) : Prop := g • r x = x.val
  have inj : Function.Injective f := by
    intro g h e
    have test (x : Fin n) : (g • r x = x) ↔ (h • r x = x) := by
      by_cases hx : x ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨u, hu⟩ := hr (a i)
        have he : r (a i) = a i := by
          apply (MulAction.injective u)
          exact hu.trans (fixes u i).symm
        rw [he]; exact iff_of_true (fixes g i) (fixes h i)
      · exact Iff.of_eq (congrFun e (⟨x,hx⟩ : D))
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change g • x = h • x
    obtain ⟨u, hu⟩ := hr x
    have eqr : g • r x = h • r x := by
      have t := test (g • r x)
      rw [same, rid] at t
      exact (t.mp rfl).symm
    calc
      g • x = (g*u) • r x := by rw [mul_smul,hu]
      _ = u • (g • r x) := by rw [comm g u,mul_smul]
      _ = u • (h • r x) := by rw [eqr]
      _ = (h*u) • r x := by rw [comm h u,mul_smul]
      _ = h • x := by rw [mul_smul,hu]
  have hb := Fintype.card_le_of_injective f inj
  have hD : Fintype.card D = n - m := by
    rw [Fintype.card_compl_set]
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_range_of_injective a.injective]
    simp only [Nat.card_fin] 
  simpa [Fintype.card_fun, hD] using hb

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  classical
  intro m n hmn G hG
  let a := Fin.castLEEmb hmn.le
  let b : Fin m → Fin n := a
  let H := stabilizer G b
  have fixes (g : H) (i : Fin m) : g.1.1 (a i) = a i := congrFun (mem_stabilizer_iff.mp g.2) i
  have hb := encode_bound a G H fixes (fun g h => Subtype.ext (hG a g.1 h.1 (fixes g) (fixes h)))
  have hc : Fintype.card (orbit G b) ≤ Fintype.card (Fin m → Fin n) := Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun x => x ∈ orbit G b))
  have ho : Fintype.card (orbit G b) ≤ n ^ m := by simpa using hc
  rw [Nat.card_eq_fintype_card, ← card_orbit_mul_card_stabilizer_eq_card_group G b]
  exact Nat.mul_le_mul ho hb
