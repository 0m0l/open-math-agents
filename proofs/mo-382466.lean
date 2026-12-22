import OMAStatements.S_mo_382466

universe u

namespace P382466

open Cardinal

theorem main' : type_of% @OMA.S_mo_382466.main.{u} := by
  intro bound
  let f : ℕ → Cardinal.{u} := fun n => Nat.rec (max bound ℵ₀) (fun _ x => 2 ^ x) n
  have hf : ∀ n, f (n + 1) = 2 ^ f n := fun n => rfl
  let g : ULift.{u} ℕ → Cardinal.{u} := fun n => f n.down
  have hbdd : BddAbove (Set.range g) := Cardinal.bddAbove_range g
  have hle : ∀ n, f n ≤ iSup g := fun n => le_ciSup hbdd ⟨n⟩
  have hlt : ∀ n, f n < iSup g := fun n =>
    lt_of_lt_of_le (by rw [hf]; exact Cardinal.cantor _) (hle (n + 1))
  have hstrong : ∀ x < iSup g, 2 ^ x < iSup g := by
    intro x hx
    obtain ⟨⟨n⟩, hn⟩ := (lt_ciSup_iff' hbdd).mp hx
    calc (2 : Cardinal.{u}) ^ x ≤ 2 ^ f n := Cardinal.power_le_power_left two_ne_zero hn.le
      _ = f (n + 1) := (hf n).symm
      _ < iSup g := hlt (n + 1)
  have hA : ℵ₀ < iSup g := lt_of_le_of_lt (le_max_right _ _) (hlt 0)
  have hB : bound < iSup g := lt_of_le_of_lt (le_max_left _ _) (hlt 0)
  have hsing : ¬ Cardinal.IsRegular (iSup g) := by
    intro hreg
    have hι : #(ULift.{u} ℕ) < iSup g := by simpa using hA
    exact lt_irrefl _ (Cardinal.iSup_lt_of_isRegular hreg hι (fun i => hlt i.down))
  refine ⟨Order.succ (iSup g), lt_trans hB (Order.lt_succ _), Cardinal.isRegular_succ hA.le, ?_⟩
  intro μ hμ
  have hμL : μ ≤ iSup g := Order.lt_succ_iff.mp hμ
  rcases hμL.lt_or_eq with h | h
  · have hν : max μ ℵ₀ < iSup g := max_lt h hA
    have h2ν : ℵ₀ ≤ 2 ^ max μ ℵ₀ := (le_max_right μ ℵ₀).trans (Cardinal.cantor _).le
    have hμ2 : μ ≤ 2 ^ max μ ℵ₀ := (le_max_left μ ℵ₀).trans (Cardinal.cantor _).le
    refine ⟨Order.succ (2 ^ max μ ℵ₀),
      Order.lt_succ_of_le (Order.succ_le_of_lt (hstrong _ hν)),
      h2ν.trans (Order.le_succ _), hμ2.trans (Order.le_succ _),
      fun _ => ⟨lt_of_le_of_lt hμ2 (Order.lt_succ _), Cardinal.isRegular_succ h2ν⟩, ?_⟩
    intro a ha b hb
    have hb' : b ≤ 2 ^ max μ ℵ₀ := Order.lt_succ_iff.mp hb
    have ha' : a ≤ max μ ℵ₀ := ha.le.trans (le_max_left _ _)
    have hνν : max μ ℵ₀ * max μ ℵ₀ = max μ ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)
    calc b ^ a ≤ (2 ^ max μ ℵ₀) ^ a := Cardinal.power_le_power_right hb'
      _ = 2 ^ (max μ ℵ₀ * a) := Cardinal.power_mul.symm
      _ ≤ 2 ^ (max μ ℵ₀ * max μ ℵ₀) :=
          Cardinal.power_le_power_left two_ne_zero (by gcongr)
      _ = 2 ^ max μ ℵ₀ := by rw [hνν]
      _ < Order.succ (2 ^ max μ ℵ₀) := Order.lt_succ _
  · subst h
    refine ⟨iSup g, Order.lt_succ _, hA.le, le_rfl, fun hr => absurd hr hsing, ?_⟩
    intro a ha b hb
    calc b ^ a ≤ (2 ^ b) ^ a := Cardinal.power_le_power_right (Cardinal.cantor b).le
      _ = 2 ^ (b * a) := Cardinal.power_mul.symm
      _ < iSup g := hstrong _ (Cardinal.mul_lt_of_lt hA.le hb ha)

end P382466

theorem OMA.solution : type_of% @OMA.S_mo_382466.main := P382466.main'
