import OMAStatements.S_mo_250234
import Mathlib

-- Problem: mo-250234
-- Upstream: https://mathoverflow.net/questions/250234
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_250234
namespace OMA.Aux_mo_250234
variable {G : Type*} [Group G] [Finite G] {K : Type*} [Field K] [CharZero K]
variable (H : Subgroup G) (χ : H →* Kˣ)

noncomputable def extC (g : G) : K := by
  classical
  exact if h : g ∈ H then χ ⟨g,h⟩ else 0

omit [CharZero K] in
lemma formula [Fintype G] (g : G) :
    indChar H χ g = (Nat.card H : K)⁻¹ * ∑ x : G, extC H χ (x*g*x⁻¹) := by
  classical
  unfold indChar
  congr 1
  refine @Fintype.sum_equiv G G K (Fintype.ofFinite G) _ _ (Equiv.refl G) _ _ ?_
  intro x
  rfl

omit [CharZero K] in
lemma invC : IsClassFunction (indChar H χ) := by
  let _ := Fintype.ofFinite G
  intro t g
  rw [formula, formula]
  congr 1
  apply Fintype.sum_equiv (Equiv.mulRight t)
  intro x
  simp [mul_assoc]

lemma deg (g : G) (hg : ∀ x : G, x*g*x⁻¹ = g) :
    indChar H χ g = (H.index : K) * extC H χ g := by
  let _ := Fintype.ofFinite G
  have hn : (Nat.card H : K) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [formula]
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← H.index_mul_card, Nat.cast_mul]
  field_simp

lemma degree : indChar H χ 1 = (H.index : K) := by
  rw [deg H χ 1 (by simp)]
  simp [extC]
  change _ * (χ 1 : K) = _
  simp

lemma recip (ψ : G → K) (hp : IsClassFunction ψ) :
    charInner (indChar H χ) ψ =
      charInner (fun h : H => ((χ h : Kˣ) : K)) (fun h : H => ψ h) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have aux (x : G) : (∑ g : G, extC H χ (x*g*x⁻¹) * ψ g⁻¹) =
      ∑ h : H, (χ h : K) * ψ (↑h⁻¹ : G) := by
    trans ∑ g : G, extC H χ g * ψ g⁻¹
    · apply Fintype.sum_equiv (MulAut.conj x).toEquiv
      intro g
      change _ = extC H χ (x*g*x⁻¹) * ψ (x*g*x⁻¹)⁻¹
      rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc, hp]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun g => g ∈ H)]
    have z : (∑ g : {g : G // g ∉ H}, extC H χ g * ψ (g.val)⁻¹) = 0 :=
      Finset.sum_eq_zero fun g _ => by simp [extC, g.property]
    rw [z, add_zero]
    refine @Fintype.sum_equiv H H K (Subtype.fintype (fun g => g ∈ H)) _ _ (Equiv.refl H) _ _ ?_
    intro h
    simp [extC, h.property]
  have hn : (Nat.card G : K) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold charInner
  dsimp only
  simp_rw [formula H χ, mul_assoc (Nat.card H : K)⁻¹, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [aux]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  field_simp

lemma separate (f g : G → K) (hf : IsClassFunction f) (hg : IsClassFunction g)
    (h : ∀ ψ, IsClassFunction ψ → charInner f ψ = charInner g ψ) : f = g := by
  classical
  let _ := Fintype.ofFinite G
  funext a
  let s := Finset.univ.filter fun x => f x = f a ∧ g x = g a
  have hs : (s.card : K) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show s.Nonempty from ⟨a, by simp [s]⟩)).ne'
  specialize h (fun x => if f x⁻¹ = f a ∧ g x⁻¹ = g a then 1 else 0) (by
    intro t x
    simp only [mul_inv_rev, inv_inv, ← mul_assoc, hf t x⁻¹, hg t x⁻¹])
  unfold charInner at h
  dsimp only at h
  have hn : (Nat.card G : K) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  replace h := mul_left_cancel₀ (inv_ne_zero hn) h
  simp only [inv_inv, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
  change ∑ x ∈ s, f x = ∑ x ∈ s, g x at h
  rw [Finset.sum_congr rfl (show ∀ x ∈ s, f x = f a from
    fun _ hx => (Finset.mem_filter.mp hx).2.1),
    Finset.sum_congr rfl (show ∀ x ∈ s, g x = g a from
    fun _ hx => (Finset.mem_filter.mp hx).2.2)] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  exact mul_left_cancel₀ hs h

open DihedralGroup
abbrev D := DihedralGroup 4

def code (j : Fin 3) : D → ℕ
  | r a => if j = 0 ∨ a.val % 2 = 0 then a.val else 4
  | sr a => if j.val = a.val % 2 + 1 then a.val / 2 * 2 else 4

def flipD (j : Fin 3) : D := if j = 0 then sr 0 else r 1

lemma cmul : ∀ (j : Fin 3) (a b : D), code j a < 4 → code j b < 4 →
    code j (a*b) = (code j a + code j b) % 4 := by
  decide +kernel

lemma ci : ∀ (j : Fin 3) (a : D), code j a < 4 → code j a⁻¹ < 4 := by
  decide +kernel

lemma cf : ∀ (j : Fin 3) (a : D), code j (a * flipD j) < 4 ↔ ¬ code j a < 4 := by
  decide +kernel

lemma pairD : ∀ (j : Fin 3) (a : D),
    let b := flipD j * a * (flipD j)⁻¹
    if a = 1 then code j a = 0 ∧ code j b = 0
    else if a = r 2 then code j a = 2 ∧ code j b = 2
    else (code j a = 4 ∧ code j b = 4) ∨
      (code j a < 4 ∧ code j b < 4 ∧ (code j a + 2 = code j b ∨ code j b + 2 = code j a)) := by
  decide +kernel

variable (p : G →* D) (j : Fin 3)
def subD : Subgroup G where
  carrier := {a | code j (p a) < 4}
  one_mem' := by
    change code j (p 1) < 4
    rw [map_one]
    exact (by decide : ∀ i, code i 1 < 4) j
  mul_mem' {a b} ha hb := by
    change code j (p (a*b)) < 4
    rw [map_mul, cmul j _ _ ha hb]
    exact Nat.mod_lt _ (by decide)
  inv_mem' {a} ha := by
    change code j (p a⁻¹) < 4
    rw [map_inv]
    exact ci j _ ha

variable (sur : Function.Surjective p)
include sur in
omit [Finite G] in
lemma idx : (subD p j).index = 2 := by
  obtain ⟨t,ht⟩ := sur (flipD j)
  refine Subgroup.index_eq_two_iff.mpr ⟨t, fun b => ?_⟩
  change Xor (code j (p (b*t)) < 4) (code j (p b) < 4)
  rw [map_mul, ht, cf]
  unfold Xor
  tauto

variable (u : Kˣ) (hu : (u : K)^2 = -1)
include hu in
omit [CharZero K] in
lemma fourth : u ^ 4 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu]
  simp

noncomputable def chiD (hu : (u : K)^2 = -1) : subD p j →* Kˣ where
  toFun a := u ^ code j (p a)
  map_one' := by
    simp only [OneMemClass.coe_one, map_one, (by decide : ∀ i, code i 1 = 0) j, pow_zero]
  map_mul' a b := by
    rw [Subgroup.coe_mul, map_mul, cmul j _ _ a.property b.property, ← pow_add]
    generalize code j (p ↑a) + code j (p ↑b) = n
    conv => rhs; rw [← Nat.mod_add_div n 4, pow_add, pow_mul, fourth u hu, one_pow, mul_one]

def trD (K : Type*) [Field K] (a : D) : K :=
  if a = 1 then 2 else if a = r 2 then -2 else 0

omit [CharZero K] in
lemma trConj (a b : D) : trD K (b*a*b⁻¹) = trD K a := by
  have hh : ∀ x y : D, (y*x*y⁻¹ = 1 ↔ x = 1) ∧ (y*x*y⁻¹ = r 2 ↔ x = r 2) := by
    decide +kernel
  simp only [trD, (hh a b).1, (hh a b).2]

def valD (a : D) : K := if code j a < 4 then (u : K) ^ code j a else 0

include hu in
omit [CharZero K] in
lemma pairVal (a : D) :
    valD j u a + valD j u (flipD j * a * (flipD j)⁻¹) = trD K a := by
  have h := pairD j a
  dsimp only at h
  unfold trD valD
  split_ifs at h <;> rename_i ha
  · simp [ha, (show code j 1 = 0 from ha ▸ h.1)]
    ring
  · rename_i hn
    simp only [if_neg hn, if_pos ha, h.1, h.2]
    norm_num [hu]
  · rename_i hn
    rw [if_neg hn, if_neg ha]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
    · simp [h₁,h₂]
    rw [if_pos h₁, if_pos h₂]
    rcases h₃ with e | e <;> rw [← e, pow_add, hu] <;> ring

omit [Finite G] [CharZero K] in
lemma evalD (a : G) : extC (subD p j) (chiD p j u hu) a = valD j u (p a) := by
  classical
  by_cases h : a ∈ subD p j
  · rw [extC, dif_pos h, valD, if_pos (show code j (p a) < 4 from h)]
    exact Units.val_pow_eq_pow_val _ _
  rw [extC, dif_neg h, valD, if_neg (show ¬ code j (p a) < 4 from h)]

include sur in
lemma induced : indChar (subD p j) (chiD p j u hu) = fun g => trD K (p g) := by
  let _ := Fintype.ofFinite G
  funext g
  obtain ⟨t,ht⟩ := sur (flipD j)
  let f := fun x : G => extC (subD p j) (chiD p j u hu) (x*g*x⁻¹)
  have he : ∑ x : G, f (t*x) = ∑ x : G, f x :=
    Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun _ => rfl
  have hh : (∑ x : G, f x) + ∑ x : G, f (t*x) = ∑ _x : G, trD K (p g) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold f
    rw [show t*x*g*(t*x)⁻¹ = t*(x*g*x⁻¹)*t⁻¹ by group, evalD, evalD,
      map_mul p (t*_ ) t⁻¹, map_mul p t, map_inv p t, ht, pairVal j u hu, map_mul, map_mul, map_inv, trConj]
  rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← (subD p j).index_mul_card, idx p j sur, Nat.cast_mul, Nat.cast_ofNat] at hh
  rw [formula, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.card_pos.ne')]
  change ∑ x : G, f x = _
  linear_combination hh / 2

def weight (a : D) : ℕ := if a = 1 ∨ a = r 2 then 4 else 0

omit [CharZero K] in
lemma trProd (a : D) : trD K a * trD K a⁻¹ = (weight a : K) := by
  have hh : ∀ x : D, x⁻¹ = r 2 ↔ x = r 2 := by decide +kernel
  unfold trD weight
  simp only [inv_eq_one, hh]
  split_ifs <;> norm_num
  all_goals tauto

include sur in
lemma normD : charInner (fun g => trD K (p g)) (fun g => trD K (p g)) = 1 := by
  let _ := Fintype.ofFinite G
  let f := fun g => (weight (p g) : K)
  have shift (a : D) : (∑ x : G, (weight (a*p x) : K)) = ∑ x : G, f x := by
    obtain ⟨t,rfl⟩ := sur a
    apply Fintype.sum_equiv (Equiv.mulLeft t)
    intro x
    simp [f]
  have hw : ∀ x : D, weight x + weight (r 1*x) + weight (sr 0*x) + weight (sr 1*x) = 4 := by
    decide +kernel
  have sum : (∑ x : G, ((weight (p x) : K) + (weight (r 1*p x) : K) +
      (weight (sr 0*p x) : K) + (weight (sr 1*p x) : K))) = ∑ _x : G, (4 : K) := by
    apply Finset.sum_congr rfl
    intro x _
    exact_mod_cast hw (p x)
  simp only [Finset.sum_add_distrib, shift, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card] at sum
  unfold f at sum
  unfold charInner
  dsimp only
  simp only [map_inv, trProd]
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.card_pos.ne')]
  linear_combination sum / 4

def projD (m : ℕ) : DihedralGroup (4*m+4) →* D :=
  let q := ZMod.castHom (show 4 ∣ 4*m+4 by omega) (ZMod 4)
  { toFun := fun x => match x with
      | r a => r (q a)
      | sr a => sr (q a)
    map_one' := by simp only [one_def, map_zero]
    map_mul' := by rintro (a|a) (b|b) <;> simp }

lemma onto (m : ℕ) : Function.Surjective (projD m) := by
  rintro (a|a)
  · refine ⟨r (a.val : ZMod (4*m+4)), ?_⟩
    change r (ZMod.castHom (show 4 ∣ 4*m+4 by omega) (ZMod 4) (a.val : ZMod (4*m+4))) = r a
    rw [map_natCast, ZMod.natCast_zmod_val]
  · refine ⟨sr (a.val : ZMod (4*m+4)), ?_⟩
    change sr (ZMod.castHom (show 4 ∣ 4*m+4 by omega) (ZMod 4) (a.val : ZMod (4*m+4))) = sr a
    rw [map_natCast, ZMod.natCast_zmod_val]

include sur in
omit [Finite G] in
lemma distinct (k : Fin 3) (hne : j ≠ k) : subD p j ≠ subD p k := by
  have hh : ∀ i l : Fin 3, i ≠ l → ∃ x : D, code i x < 4 ∧ ¬ code l x < 4 := by
    decide +kernel
  obtain ⟨x,hx,hy⟩ := hh j k hne
  obtain ⟨a,rfl⟩ := sur x
  intro e
  have ha : a ∈ subD p j := hx
  rw [e] at ha
  exact hy ha

include sur in
omit [Finite G] in
lemma quad (hj : j ≠ 0) : (∀ h, chiD p j u hu h ^ 2 = 1) ∧ ∃ h, chiD p j u hu h ≠ 1 := by
  constructor
  · intro h
    have hh : ∀ i : Fin 3, i ≠ 0 → ∀ x : D, code i x < 4 → code i x = 0 ∨ code i x = 2 := by
      decide +kernel
    change (u ^ code j (p h)) ^ 2 = 1
    rcases hh j hj _ h.property with e|e
    · simp [e]
    rw [e, ← pow_mul]
    exact fourth u hu
  obtain ⟨a,ha⟩ := sur (r 2)
  have he : code j (p a) = 2 := by rw [ha]; exact (by decide : ∀ i, code i (r 2) = 2) j
  refine ⟨⟨a, show code j (p a) < 4 by omega⟩, ?_⟩
  change u ^ code j (p a) ≠ 1
  rw [he]
  intro e
  have h := congrArg Units.val e
  rw [Units.val_pow_eq_pow_val, hu] at h
  norm_num at h

end OMA.Aux_mo_250234
open OMA.Aux_mo_250234 DihedralGroup

theorem OMA.solution : type_of% @OMA.S_mo_250234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ K _ _
    refine ⟨fun H χ => ⟨invC H χ, degree H χ, recip H χ⟩, ?_⟩
    intro A B c d
    constructor
    · constructor
      · intro e ψ hp
        rw [← recip A c ψ hp, ← recip B d ψ hp, e]
      intro h
      apply separate _ _ (invC A c) (invC B d)
      intro ψ hp
      rw [recip A c ψ hp, recip B d ψ hp, h ψ hp]
    intro e
    refine ⟨?_, fun g k => congrFun e _⟩
    have h := congrFun e 1
    rw [degree, degree] at h
    exact_mod_cast h
  · intro m K _ _ i hi
    have hn : i ≠ 0 := by
      intro e
      rw [e] at hi
      norm_num at hi
    let u := Units.mk0 i hn
    have hu : (u : K)^2 = -1 := hi
    let p := projD m
    have s := onto m
    refine ⟨subD p 0, subD p 1, subD p 2, chiD p 0 u hu, chiD p 1 u hu,
      chiD p 2 u hu, distinct p 0 s 1 (by decide), distinct p 0 s 2 (by decide),
      distinct p 1 s 2 (by decide), idx p 0 s, idx p 1 s, idx p 2 s, ?_,
      quad p 1 s u hu (by decide), quad p 2 s u hu (by decide),
      (induced p 0 s u hu).trans (induced p 1 s u hu).symm,
      (induced p 1 s u hu).trans (induced p 2 s u hu).symm, ?_⟩
    · obtain ⟨a,ha⟩ := s (r 1)
      have he : code 0 (p a) = 1 := by rw [show p a = r 1 from ha]; rfl
      refine ⟨⟨a, show code 0 (p a) < 4 by omega⟩, ?_⟩
      change ((u ^ code 0 (p a) : Kˣ) : K)^2 = -1
      rw [he, pow_one, hu]
    rw [induced p 0 s u hu]
    exact normD p s
  intro G _ _ K _ _ A B c d e
  have he (g : G) : extC A c g = extC B d g := by
    have hi := congrFun e 1
    rw [degree, degree] at hi
    have hg : ∀ x : G, x*g*x⁻¹ = g := by intro x; rw [mul_comm x, mul_inv_cancel_right]
    have h := congrFun e g
    rw [deg A c g hg, deg B d g hg, hi] at h
    have hn : B.index ≠ 0 := by
      intro hz
      have hp : 0 < Nat.card G := Nat.card_pos
      rw [← B.index_mul_card, hz, zero_mul] at hp
      exact lt_irrefl _ hp
    exact mul_left_cancel₀ (by exact_mod_cast hn) h
  constructor
  · ext g
    have h := he g
    by_cases ha : g ∈ A <;> by_cases hb : g ∈ B <;> simp [extC, ha, hb] at h ⊢
    exact (d ⟨g,hb⟩).ne_zero h.symm
  intro g ha hb
  apply Units.ext
  simpa [extC, ha, hb] using he g
