import OMAStatements.S_mo_386754
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace X211w2A
open OMA.S_mo_386754

theorem kerCard (p n : Nat) [Fact p.Prime] (y : Fin n → ZMod p) (hy : y ≠ 0) :
    ((Finset.univ : Finset (Fin n → ZMod p)).filter (fun a => ∑ i, a i * y i = 0)).card
      = p ^ (n - 1) := by
  classical
  let f : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun a => ∑ i, a i * y i
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.mul_sum, mul_assoc] }
  have hsurj : Function.Surjective f := by
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h; push Not at h; exact hy (funext h)
    intro c
    refine ⟨Pi.single i (c / y i), ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simp [div_mul_cancel₀ _ hi]
    · intro j _ hj; simp [hj]
    · simp
  have hr : Module.finrank (ZMod p) (LinearMap.range f) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hk := LinearMap.finrank_range_add_finrank_ker f
  rw [hr, Module.finrank_fin_fun] at hk
  have hk' : Module.finrank (ZMod p) (LinearMap.ker f) = n - 1 := by omega
  have hc := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker f)
  rw [hk', ZMod.card] at hc
  rw [← hc, Fintype.card_subtype]
  congr 1
  ext a
  simp [f]

theorem incid (p n : Nat) [Fact p.Prime] (x : Fin n → Int) (hx : ∃ i : Fin n, (x i : ZMod p) ≠ 0) :
    (((Finset.univ : Finset (Fin n → ZMod p)).erase 0).filter (fun a => modLattice a x)).card
      = p ^ (n - 1) - 1 := by
  rw [Finset.filter_erase, Finset.card_erase_of_mem]
  · congr 1
    apply kerCard
    obtain ⟨i, hi⟩ := hx
    intro h; exact hi (congrFun h i)
  · simp [modLattice]

theorem part1 (p n : Nat) [Fact p.Prime] (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0) :
    ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
      (S.filter (fun x => modLattice a x)).card = S.card * (p ^ (n - 1) - 1) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.card_filter, incid p n x (hS x hx), one_mul]

theorem part3 (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (x : Fin n → Int) (k : Int)
    (hk : ¬ ((p : Int) ∣ k)) : (modLattice a (fun i => k * x i) ↔ modLattice a x) := by
  have hk' : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold modLattice
  have : ∑ i : Fin n, a i * ((k * x i : Int) : ZMod p) = (k : ZMod p) * ∑ i, a i * (x i : ZMod p) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [this, mul_eq_zero]
  simp [hk']

theorem part2a (p n : Nat) [Fact p.Prime] (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0)
    (hlt : S.card * (p ^ (n - 1) - 1) < p ^ n - 1) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  by_contra h
  push Not at h
  have h1 := part1 p n S hS
  have h2 : ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0, 1 ≤
      ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
      (S.filter (fun x => modLattice a x)).card := by
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨x, hx, hm⟩ := h a (Finset.ne_of_mem_erase ha)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hm⟩⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

theorem part2b (p n : Nat) [Fact p.Prime] (hn : 2 ≤ n) (S : Finset (Fin n → Int))
    (hS : ∀ x ∈ S, ∃ i : Fin n, (x i : ZMod p) ≠ 0)
    (hneg : ∀ x ∈ S, -x ∈ S) (h0 : (0 : Fin n → Int) ∉ S) (hc : S.card ≤ 2 * p) :
    ∃ a : Fin n → ZMod p, a ≠ 0 ∧ ∀ x ∈ S, ¬ modLattice a x := by
  by_contra h
  push Not at h
  have hp := (Fact.out : p.Prime).two_le
  have h1 := part1 p n S hS
  have h2 : ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0, 2 ≤
      ∑ a ∈ (Finset.univ : Finset (Fin n → ZMod p)).erase 0,
      (S.filter (fun x => modLattice a x)).card := by
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨x, hx, hm⟩ := h a (Finset.ne_of_mem_erase ha)
    have hm' : modLattice a (-x) := by
      have := (part3 p n a x (-1) (by
        rw [Int.dvd_neg]; intro hd
        have := Int.le_of_dvd one_pos hd; omega)).mpr hm
      convert this using 2; simp
    have hne : x ≠ -x := by
      intro he; apply h0
      have : x = 0 := by
        funext i; have := congrFun he i; simp at this; simp; omega
      rw [← this]; exact hx
    exact Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hm⟩, -x,
      Finset.mem_filter.mpr ⟨hneg x hx, hm'⟩, hne⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul] at h2
  rw [h1] at h2
  have hpn : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : p ^ n = p * p ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have : S.card * (p ^ (n - 1) - 1) ≤ 2 * p * (p ^ (n - 1) - 1) := Nat.mul_le_mul_right _ hc
  rw [hpow] at h2
  generalize p ^ (n - 1) = q at *
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  generalize S.card * r = c at *
  have : 2 * p * r + 2 * p ≤ 2 * (p * (r + 1)) := by ring_nf; omega
  omega


theorem genDet (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (k₀ : Fin n) :
    (genMatrix a k₀).det = (p : Int) := by
  let v : Fin n → Int := fun j => if j = k₀ then (p : Int) - 1 else -(((a k₀)⁻¹ * a j).val : Int)
  have hM : genMatrix a k₀ = (1 : Matrix (Fin n) (Fin n) Int) +
      replicateCol Unit (Pi.single k₀ (1 : Int)) * replicateRow Unit v := by
    ext i j
    simp only [genMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      replicateCol_apply, replicateRow_apply, Finset.univ_unique, Finset.sum_singleton,
      Pi.single_apply, v]
    split_ifs <;> subst_vars <;> first | omega
  rw [hM, det_one_add_replicateCol_mul_replicateRow]
  simp [v, dotProduct, Pi.single_apply]

noncomputable def cR {p n : Nat} (a : Fin n → ZMod p) (k₀ : Fin n) (z : Fin n → Int) : Int :=
  ∑ j, if j = k₀ then 0 else (((a k₀)⁻¹ * a j).val : Int) * z j

theorem mulVecGen (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (k₀ : Fin n)
    (z : Fin n → Int) (i : Fin n) :
    (genMatrix a k₀ *ᵥ z) i = if i = k₀ then (p : Int) * z k₀ - cR a k₀ z else z i := by
  simp only [Matrix.mulVec, dotProduct, genMatrix, cR]
  by_cases hi : i = k₀
  · subst hi
    simp only [if_true]
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj, Ne.symm hj]
    · simp
  · simp only [hi, if_false]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      by_cases hjk : j = k₀
      · simp [hjk, hi]
      · simp [hjk, Ne.symm hj, hi]
    · simp

theorem modIff (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (k₀ : Fin n) (hk : a k₀ ≠ 0)
    (x : Fin n → Int) : modLattice a x ↔ (p : Int) ∣ x k₀ + cR a k₀ x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold modLattice
  have : (((x k₀ + cR a k₀ x : Int)) : ZMod p) = (a k₀)⁻¹ * ∑ i, a i * (x i : ZMod p) := by
    rw [Finset.mul_sum, cR]
    push_cast
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₀)]
    rw [← Finset.sum_erase_add (Finset.univ) _ (Finset.mem_univ k₀)]
    rw [if_pos rfl, add_zero, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [if_neg (Finset.ne_of_mem_erase hj)]
      simp [mul_assoc]
    · rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [this]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (inv_eq_zero.mp h) hk
    · exact h

theorem cR_congr {p n : Nat} (a : Fin n → ZMod p) (k₀ : Fin n) (z w : Fin n → Int)
    (h : ∀ j, j ≠ k₀ → z j = w j) : cR a k₀ z = cR a k₀ w := by
  unfold cR
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = k₀
  · simp [hj]
  · simp [hj, h j hj]

theorem part4 (p n : Nat) [Fact p.Prime] (a : Fin n → ZMod p) (k₀ : Fin n) (hk : a k₀ ≠ 0) :
    (genMatrix a k₀).det = (p : Int) ∧
    (∀ x : Fin n → Int, modLattice a x ↔ ∃ z : Fin n → Int, genMatrix a k₀ *ᵥ z = x) := by
  refine ⟨genDet p n a k₀, fun x => ?_⟩
  rw [modIff p n a k₀ hk]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Function.update x k₀ t, ?_⟩
    funext i
    rw [mulVecGen]
    have hc : cR a k₀ (Function.update x k₀ t) = cR a k₀ x :=
      cR_congr a k₀ _ _ (fun j hj => by simp [hj])
    by_cases hi : i = k₀
    · subst hi; simp only [if_true, Function.update_self, hc]; rw [← ht]; ring
    · simp [hi]
  · rintro ⟨z, rfl⟩
    refine ⟨z k₀, ?_⟩
    rw [mulVecGen, if_pos rfl]
    have hc : cR a k₀ (genMatrix a k₀ *ᵥ z) = cR a k₀ z :=
      cR_congr a k₀ _ _ (fun j hj => by rw [mulVecGen, if_neg hj])
    rw [hc]; ring

theorem part5 :
    (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
     let a : Fin 2 → ZMod 5 := fun i => if i.1 = 0 then 1 else 2
     (genMatrix a 0).det = 5 ∧
     ∀ x : Fin 2 → Int, modLattice a x → x ≠ 0 → 5 ≤ x 0 ^ 2 + x 1 ^ 2) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · exact genDet 5 2 _ 0
  · intro x hx hne
    simp only [modLattice, Fin.sum_univ_two] at hx
    have hx' : (((x 0 + 2 * x 1 : Int)) : ZMod 5) = 0 := by
      push_cast; simpa using hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx'
    by_contra hlt
    push Not at hlt
    have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hne; funext i; fin_cases i <;> simp [h.1, h.2]
    have b0 : -2 ≤ x 0 ∧ x 0 ≤ 2 := by constructor <;> nlinarith [sq_nonneg (x 1)]
    have b1 : -2 ≤ x 1 ∧ x 1 ≤ 2 := by constructor <;> nlinarith [sq_nonneg (x 0)]
    obtain ⟨b0a, b0b⟩ := b0
    obtain ⟨b1a, b1b⟩ := b1
    generalize x 0 = u at *
    generalize x 1 = w at *
    interval_cases u <;> interval_cases w <;> omega

end X211w2A

theorem OMA.solution : type_of% @OMA.S_mo_386754.main :=
  ⟨X211w2A.part1, X211w2A.part2a, fun p n _ hn S hS hneg h0 hc => X211w2A.part2b p n hn S hS hneg h0 hc,
    X211w2A.part3, X211w2A.part4, X211w2A.part5⟩
