import OMAStatements.S_mo_240470
import Mathlib

namespace OMA.P_mo_240470
open MulAction

theorem orbit_stab {n : ℕ} {β : Type*} [MulAction (Equiv.Perm (Fin n)) β]
    (H : Subgroup (Equiv.Perm (Fin n))) (x : β) :
    Nat.card H = Nat.card ((stabilizer H x).map H.subtype) * (orbit H x).ncard := by
  rw [Subgroup.card_map_of_injective H.subtype_injective, ← MulAction.index_stabilizer,
    Subgroup.card_mul_index]

theorem mem_map_stab {n : ℕ} {β : Type*} [MulAction (Equiv.Perm (Fin n)) β]
    (H : Subgroup (Equiv.Perm (Fin n))) (x : β) (g : Equiv.Perm (Fin n)) :
    g ∈ (stabilizer H x).map H.subtype ↔ g ∈ H ∧ g • x = x := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h.2, hh⟩
  · rintro ⟨hg, hx⟩
    exact ⟨⟨g, hg⟩, hx, rfl⟩

theorem bot_of_fix {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (h : ∀ g ∈ H, ∀ z, g z = z) :
    H = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  ext z
  simp [h g hg z]

theorem lemA (n : ℕ) : ∀ k : ℕ, ∀ (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (Fin n)),
    n - S.card ≤ k → (∀ g ∈ H, ∀ s ∈ S, g s = s) → (∀ g ∈ H, ∀ h ∈ H, g * h = h * g) →
    Nat.card H ≤ 2 ^ (n - S.card) := by
  classical
  intro k
  induction k with
  | zero =>
    intro H S hk hS _
    have hS' : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := S.card_le_univ
      simp only [Fintype.card_fin] at this ⊢
      omega
    rw [bot_of_fix H (fun g hg z => hS g hg z (by simp [hS'])), Subgroup.card_bot]
    exact Nat.one_le_two_pow
  | succ k ih =>
    intro H S hk hS hc
    by_cases hfix : ∀ g ∈ H, ∀ z, g z = z
    · rw [bot_of_fix H hfix, Subgroup.card_bot]
      exact Nat.one_le_two_pow
    push Not at hfix
    obtain ⟨g0, hg0, y, hy⟩ := hfix
    have hyS : y ∉ S := fun h => hy (hS g0 hg0 y h)
    set K := (stabilizer H y).map H.subtype with hKdef
    set O := (orbit H y).toFinset with hOdef
    have hcard : Nat.card H = Nat.card K * O.card := by
      rw [orbit_stab H y, hOdef, Set.ncard_eq_toFinset_card']
    have hO : ∀ z, z ∈ O ↔ ∃ h ∈ H, h y = z := by
      intro z
      simp only [hOdef, Set.mem_toFinset, mem_orbit_iff]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨h, h.2, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨⟨h, hh⟩, rfl⟩
    have hK : ∀ g, g ∈ K ↔ g ∈ H ∧ g y = y := by
      intro g
      rw [hKdef, mem_map_stab]
      rfl
    have hdisj : Disjoint S O := by
      rw [Finset.disjoint_left]
      intro z hzS hzO
      obtain ⟨h, hh, rfl⟩ := (hO z).mp hzO
      have h1 := hS h⁻¹ (H.inv_mem hh) (h y) hzS
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h1
      exact hyS (h1 ▸ hzS)
    have hKfix : ∀ g ∈ K, ∀ s ∈ S ∪ O, g s = s := by
      intro g hg s hs
      obtain ⟨hgH, hgy⟩ := (hK g).mp hg
      rcases Finset.mem_union.mp hs with hs | hs
      · exact hS g hgH s hs
      · obtain ⟨h, hh, rfl⟩ := (hO s).mp hs
        rw [← Equiv.Perm.mul_apply, hc g hgH h hh, Equiv.Perm.mul_apply, hgy]
    have hKc : ∀ g ∈ K, ∀ h ∈ K, g * h = h * g := fun g hg h hh =>
      hc g ((hK g).mp hg).1 h ((hK h).mp hh).1
    have hyO : y ∈ O := (hO y).mpr ⟨1, H.one_mem, rfl⟩
    have hU : (S ∪ O).card = S.card + O.card := Finset.card_union_of_disjoint hdisj
    have hle : (S ∪ O).card ≤ n := by
      have := (S ∪ O).card_le_univ
      simpa using this
    have hOpos : 0 < O.card := Finset.card_pos.mpr ⟨y, hyO⟩
    have hKb := ih K (S ∪ O) (by omega) hKfix hKc
    rw [hU] at hKb hle
    rw [hcard]
    calc Nat.card K * O.card ≤ 2 ^ (n - (S.card + O.card)) * 2 ^ O.card :=
          Nat.mul_le_mul hKb (Nat.lt_two_pow_self).le
      _ = 2 ^ (n - S.card) := by
          rw [← pow_add]
          congr 1
          omega

end OMA.P_mo_240470

open OMA.P_mo_240470 MulAction in
theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  intro m n hmn G hG
  let a : Fin m ↪ Fin n := Fin.castLEEmb hmn.le
  let f0 : Fin m → Fin n := a
  set K := (stabilizer G f0).map G.subtype with hKdef
  have hcard : Nat.card G = Nat.card K * (orbit G f0).ncard := orbit_stab G f0
  have horb : (orbit G f0).ncard ≤ n ^ m := by
    calc (orbit G f0).ncard ≤ Nat.card (Fin m → Fin n) := Set.ncard_le_card _
      _ = n ^ m := by simp [Nat.card_eq_fintype_card, Fintype.card_fun]
  have hK : ∀ g, g ∈ K → g ∈ G ∧ ∀ i, g (a i) = a i := by
    intro g hg
    rw [hKdef, mem_map_stab] at hg
    refine ⟨hg.1, fun i => ?_⟩
    have := congrFun hg.2 i
    simpa [f0, Pi.smul_apply, Equiv.Perm.smul_def] using this
  have hKfix : ∀ g ∈ K, ∀ s ∈ Finset.univ.map a, g s = s := by
    intro g hg s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hs
    exact (hK g hg).2 i
  have hKc : ∀ g ∈ K, ∀ h ∈ K, g * h = h * g := by
    intro g hg h hh
    obtain ⟨hgG, hga⟩ := hK g hg
    obtain ⟨hhG, hha⟩ := hK h hh
    have := hG a ⟨g, hgG⟩ ⟨h, hhG⟩ hga hha
    exact congrArg Subtype.val this
  have hKb := lemA n _ K (Finset.univ.map a) le_rfl hKfix hKc
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hKb
  rw [hcard, mul_comm]
  exact Nat.mul_le_mul horb hKb
