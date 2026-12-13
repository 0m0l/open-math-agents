import OMAStatements.S_mo_165316
import Mathlib

namespace OMA.W79

abbrev F := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def c : F := ⟨!![2, 2; 0, 2], by decide⟩

lemma key : ∀ g x : F, (∀ i : Fin 6, g ≠ c ^ (i:ℕ)) →
    (∃ i : Fin 6, x = c ^ (i:ℕ)) ∨ ∃ i j : Fin 6, x = c ^ (i:ℕ) * g * c ^ (j:ℕ) := by
  decide

lemma orderOf_c : orderOf c = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide

lemma mem_zp (x : F) : x ∈ Subgroup.zpowers c ↔ ∃ i : Fin 6, x = c ^ (i:ℕ) := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨(k % 6).toNat, by omega⟩, ?_⟩
    simp only
    rw [← zpow_mod_orderOf, orderOf_c, ← zpow_natCast]
    congr 1
    omega
  · rintro ⟨i, rfl⟩
    exact pow_mem (Subgroup.mem_zpowers c) _

universe u

abbrev G : Type u := ULift.{u} (F × Multiplicative ℤ)

lemma hne : ∀ i : Fin 6, (⟨!![0, 1; 2, 0], by decide⟩ : F) ≠ c ^ (i:ℕ) := by decide

lemma notbot : derivedSeries G.{u} 2 ≠ ⊥ := by
  intro h2
  let a : G.{u} := ⟨(⟨!![0, 1; 2, 0], by decide⟩, 1)⟩
  let b : G.{u} := ⟨(⟨!![0, 1; 2, 1], by decide⟩, 1)⟩
  let d : G.{u} := ⟨(⟨!![0, 1; 2, 2], by decide⟩, 1)⟩
  let x := a * b * a⁻¹ * b⁻¹
  let y := a * d * a⁻¹ * d⁻¹
  have hmem : x * y * x⁻¹ * y⁻¹ ∈ derivedSeries G.{u} 2 := by
    rw [derivedSeries_succ, derivedSeries_succ, derivedSeries_zero]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  rw [h2, Subgroup.mem_bot] at hmem
  have := congrArg (fun x : G.{u} => x.down.1) hmem
  revert this
  decide

end OMA.W79

open OMA.W79 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) := by
  intro h
  let p : G →* F := (MonoidHom.fst F (Multiplicative ℤ)).comp MulEquiv.ulift.toMonoidHom
  let M : Subgroup G := (Subgroup.zpowers c).comap p
  have hp : ∀ x : G, p x = x.down.1 := fun x => rfl
  have hM : ∀ x : G, x ∈ M ↔ ∃ i : Fin 6, x.down.1 = c ^ (i:ℕ) := by
    intro x
    rw [Subgroup.mem_comap, hp, mem_zp]
  have hcomm : IsMulCommutative M := by
    rw [isMulCommutative_iff]
    rintro ⟨⟨a, za⟩, ha⟩ ⟨⟨b, zb⟩, hb⟩
    obtain ⟨i, hi⟩ := (hM _).1 ha
    obtain ⟨j, hj⟩ := (hM _).1 hb
    simp only at hi hj
    apply Subtype.ext
    apply ULift.ext
    show (a * b, za * zb) = (b * a, zb * za)
    rw [hi, hj, ← pow_add, ← pow_add, add_comm, mul_comm za]
  have hcoat : IsCoatom M := by
    constructor
    · intro htop
      have : (⟨(⟨!![0, 1; 2, 0], by decide⟩, 1)⟩ : G) ∈ M := htop ▸ Subgroup.mem_top _
      obtain ⟨i, hi⟩ := (hM _).1 this
      exact hne i hi
    · intro N hN
      obtain ⟨hMN, y, hyN, hyM⟩ := SetLike.lt_iff_le_and_exists.1 hN
      have hg : ∀ i : Fin 6, y.down.1 ≠ c ^ (i:ℕ) := by
        intro i hi
        exact hyM ((hM y).2 ⟨i, hi⟩)
      rw [eq_top_iff]
      intro x _
      rcases key y.down.1 x.down.1 hg with ⟨i, hi⟩ | ⟨i, j, hij⟩
      · exact hMN ((hM x).2 ⟨i, hi⟩)
      · have h1 : (⟨(c ^ (i:ℕ), x.down.2 * y.down.2⁻¹)⟩ : G) ∈ N :=
          hMN ((hM _).2 ⟨i, rfl⟩)
        have h2 : (⟨(c ^ (j:ℕ), 1)⟩ : G) ∈ N := hMN ((hM _).2 ⟨j, rfl⟩)
        have : x = (⟨(c ^ (i:ℕ), x.down.2 * y.down.2⁻¹)⟩ : G) * y * ⟨(c ^ (j:ℕ), 1)⟩ := by
          apply ULift.ext
          show x.down = (c ^ (i:ℕ) * y.down.1 * c ^ (j:ℕ), x.down.2 * y.down.2⁻¹ * y.down.2 * 1)
          rw [← hij, inv_mul_cancel_right, mul_one]
        rw [this]
        exact N.mul_mem (N.mul_mem h1 hyN) h2
  have hinf : Infinite G := inferInstance
  obtain ⟨_, h2⟩ := h G ⟨M, hcoat, hcomm⟩
  exact notbot h2
