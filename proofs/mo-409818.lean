import OMAStatements.S_mo_409818
import Mathlib
-- Credit: @pankajarm

namespace OMA.X409818

open OMA.S_mo_409818

instance zeroI (k : FieldData) : Zero k.Carrier := ⟨k.zero⟩
instance oneI (k : FieldData) : One k.Carrier := ⟨k.one⟩
instance addI (k : FieldData) : Add k.Carrier := ⟨k.add⟩
instance negI (k : FieldData) : Neg k.Carrier := ⟨k.neg⟩
instance mulI (k : FieldData) : Mul k.Carrier := ⟨k.mul⟩

abbrev addG (k : FieldData) : AddCommGroup k.Carrier where
  sub := fun a b => k.add a (k.neg b)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := k.add_assoc
  zero_add := k.zero_add
  add_zero := fun a => by
    show k.add a k.zero = a
    rw [k.add_comm]; exact k.zero_add a
  add_comm := k.add_comm
  neg_add_cancel := k.neg_add

theorem mul_zero' (k : FieldData) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h : k.mul a k.zero = k.add (k.mul a k.zero) (k.mul a k.zero) := by
    rw [← k.left_distrib, k.zero_add]
  calc k.mul a k.zero = k.add k.zero (k.mul a k.zero) := (k.zero_add _).symm
    _ = k.add (k.add (k.neg (k.mul a k.zero)) (k.mul a k.zero)) (k.mul a k.zero) := by
        rw [k.neg_add]
    _ = k.add (k.neg (k.mul a k.zero)) (k.mul a k.zero) := by
        rw [k.add_assoc, ← h]
    _ = k.zero := k.neg_add _

abbrev ringOf (k : FieldData) : CommRing k.Carrier :=
  { addG k with
    npow := npowRec
    mul_assoc := k.mul_assoc
    one_mul := k.one_mul
    mul_one := fun a => by
      show k.mul a k.one = a
      rw [k.mul_comm]; exact k.one_mul a
    mul_comm := k.mul_comm
    left_distrib := k.left_distrib
    right_distrib := fun a b c => by
      show k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c)
      rw [k.mul_comm, k.left_distrib, k.mul_comm c, k.mul_comm c]
    zero_mul := fun a => by
      show k.mul k.zero a = k.zero
      rw [k.mul_comm]; exact mul_zero' k a
    mul_zero := mul_zero' k }

open Classical in
noncomputable abbrev fieldOf (k : FieldData) : Field k.Carrier :=
  { ringOf k with
    inv := fun a => if a = k.zero then k.zero else k.inv a
    exists_pair_ne := ⟨k.zero, k.one, k.one_ne_zero.symm⟩
    mul_inv_cancel := fun a ha => by
      show k.mul a (if a = k.zero then k.zero else k.inv a) = k.one
      rw [if_neg (show ¬ (a = k.zero) from ha)]; exact k.mul_inv a ha
    inv_zero := by
      show (if k.zero = k.zero then k.zero else k.inv k.zero) = k.zero
      rw [if_pos rfl]
    nnqsmul := _
    qsmul := _ }

theorem part1 (k : FieldData) (s : k.Carrier) (v : Vec6 k) :
    pluckerPoly k (scaleVec6 k s v) = k.mul (k.mul s s) (pluckerPoly k v) := by
  letI := fieldOf k
  show (s * v.x0) * (s * v.x5) + -((s * v.x1) * (s * v.x4)) + (s * v.x2) * (s * v.x3)
    = (s * s) * (v.x0 * v.x5 + -(v.x1 * v.x4) + v.x2 * v.x3)
  ring

theorem part2 (k : FieldData) (v : Vec6 k) :
    pluckerGrad k v = zeroVec6 k ↔ v = zeroVec6 k := by
  letI := fieldOf k
  have hn : ∀ a : k.Carrier, k.neg a = k.zero ↔ a = k.zero := fun a => neg_eq_zero (a := a)
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := v
  simp only [pluckerGrad, zeroVec6, Vec6.mk.injEq, hn]
  tauto


section count
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem linc (a c : K) :
    (Finset.univ.filter (fun x => a * x + c = 0)).card =
      if a = 0 then (if c = 0 then Fintype.card K else 0) else 1 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hc : c = 0
    · simp [hc]
    · simp [hc]
  · rw [if_neg ha, Finset.card_eq_one]
    refine ⟨-c / a, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; subst h; field_simp; ring

theorem sumsplit (g : K → ℕ) (B : ℕ) (h : ∀ x, x ≠ 0 → g x = B) :
    ∑ x, g x = g 0 + (Fintype.card K - 1) * B := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  rw [Finset.sum_congr rfl (fun x hx => h x (Finset.ne_of_mem_erase hx))]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    smul_eq_mul]

theorem sumite (p : K → Prop) [DecidablePred p] (m : ℕ) :
    ∑ x, (if p x then m else 0) = m * (Finset.univ.filter p).card := by
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> simp

theorem count4 :
    ∑ x1 : K, ∑ x2 : K, ∑ x3 : K,
      (Finset.univ.filter (fun x4 : K => -x1 * x4 + x2 * x3 = 0)).card =
      Fintype.card K * (2 * Fintype.card K - 1) + (Fintype.card K - 1) * Fintype.card K ^ 2 := by
  simp only [linc]
  rw [sumsplit _ (Fintype.card K ^ 2)]
  · simp only [neg_zero, if_true]
    rw [Finset.sum_congr rfl (fun x2 _ => sumite (fun x3 : K => x2 * x3 = 0) _)]
    rw [← Finset.mul_sum]
    have : ∀ x2 : K, (Finset.univ.filter (fun x3 : K => x2 * x3 = 0)).card =
        (Finset.univ.filter (fun x3 : K => x2 * x3 + 0 = 0)).card := by
      intro x2; simp
    simp only [this, linc]
    rw [sumsplit _ 1]
    · simp only [if_true]
      congr 1
      have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
      congr 1
      omega
    · intro x hx; simp [hx]
  · intro x hx
    simp [hx]
    ring

theorem count6 :
    ∑ x0 : K, ∑ x1 : K, ∑ x2 : K, ∑ x3 : K, ∑ x4 : K,
      (Finset.univ.filter (fun x5 : K => x0 * x5 + (-x1 * x4 + x2 * x3) = 0)).card =
      Fintype.card K * (Fintype.card K * (2 * Fintype.card K - 1)
        + (Fintype.card K - 1) * Fintype.card K ^ 2)
      + (Fintype.card K - 1) * Fintype.card K ^ 4 := by
  simp only [linc]
  rw [sumsplit _ (Fintype.card K ^ 4)]
  · simp only [if_true]
    simp only [sumite]
    rw [← count4]
    simp only [Finset.mul_sum]
  · intro x hx
    simp [hx]
    ring

end count

noncomputable instance fieldI (k : FieldData) : Field k.Carrier := fieldOf k

instance decI (F : FiniteFieldData) : DecidableEq F.field.Carrier :=
  fun x y => decidable_of_iff _ (F.beq_iff x y)

instance ftyI (F : FiniteFieldData) : Fintype F.field.Carrier :=
  ⟨F.elems.toFinset, fun x => List.mem_toFinset.2 (F.elems_complete x)⟩

theorem card_eq (F : FiniteFieldData) : Fintype.card F.field.Carrier = F.elems.length := by
  rw [← List.toFinset_card_of_nodup F.elems_nodup]; rfl

theorem sum_elems (F : FiniteFieldData) (g : F.field.Carrier → ℕ) :
    (F.elems.map g).sum = ∑ x, g x := by
  rw [← List.sum_toFinset g F.elems_nodup]; rfl

theorem filter_len (F : FiniteFieldData) (p : F.field.Carrier → Bool) :
    (F.elems.filter p).length = (Finset.univ.filter (fun x => p x = true)).card := by
  rw [← List.toFinset_card_of_nodup (F.elems_nodup.filter _), List.toFinset_filter]
  rfl

theorem count_eq (F : FiniteFieldData) :
    pluckerAffineCount F =
      ∑ x0 : F.field.Carrier, ∑ x1 : F.field.Carrier, ∑ x2 : F.field.Carrier,
      ∑ x3 : F.field.Carrier, ∑ x4 : F.field.Carrier,
      (Finset.univ.filter (fun x5 : F.field.Carrier =>
        x0 * x5 + (-x1 * x4 + x2 * x3) = 0)).card := by
  unfold pluckerAffineCount
  simp only [List.length_flatMap, sum_elems, filter_len]
  refine Finset.sum_congr rfl (fun x0 _ => Finset.sum_congr rfl (fun x1 _ =>
    Finset.sum_congr rfl (fun x2 _ => Finset.sum_congr rfl (fun x3 _ =>
    Finset.sum_congr rfl (fun x4 _ => ?_)))))
  congr 1
  apply Finset.filter_congr
  intro x5 _
  rw [F.beq_iff]
  show x0 * x5 + -(x1 * x4) + x2 * x3 = 0 ↔ _
  constructor <;> intro h <;> linear_combination h

theorem two_le (F : FiniteFieldData) : 2 ≤ F.elems.length := by
  rw [← card_eq]
  exact Fintype.one_lt_card

theorem part3 (F : FiniteFieldData) :
      2 ≤ F.elems.length ∧
      pluckerAffineCount F =
        F.elems.length ^ 3 + (F.elems.length ^ 3 - 1) * F.elems.length ^ 2 ∧
      pluckerAffineCount F - 1 =
        (F.elems.length - 1) * pluckerProjPoly F.elems.length := by
  have h2 := two_le F
  have hc : pluckerAffineCount F = F.elems.length ^ 3 + (F.elems.length ^ 3 - 1) * F.elems.length ^ 2 := by
    rw [count_eq, count6, card_eq]
    obtain ⟨n, hn⟩ : ∃ n, F.elems.length = n + 2 := ⟨F.elems.length - 2, by omega⟩
    rw [hn]
    have e1 : (n + 2) ^ 3 - 1 = n ^ 3 + 6 * n ^ 2 + 12 * n + 7 := by
      have : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 7 + 1 := by ring
      omega
    have e2 : 2 * (n + 2) - 1 = 2 * n + 3 := by omega
    have e3 : n + 2 - 1 = n + 1 := by omega
    rw [e1, e2, e3]; ring
  refine ⟨h2, hc, ?_⟩
  rw [hc]
  obtain ⟨n, hn⟩ : ∃ n, F.elems.length = n + 2 := ⟨F.elems.length - 2, by omega⟩
  rw [hn]
  unfold pluckerProjPoly
  have e1 : (n + 2) ^ 3 - 1 = n ^ 3 + 6 * n ^ 2 + 12 * n + 7 := by
    have : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 7 + 1 := by ring
    omega
  have e3 : n + 2 - 1 = n + 1 := by omega
  rw [e1, e3]
  have : (n + 2) ^ 3 + (n ^ 3 + 6 * n ^ 2 + 12 * n + 7) * (n + 2) ^ 2 =
    (n + 1) * ((n + 2) ^ 4 + (n + 2) ^ 3 + 2 * (n + 2) ^ 2 + (n + 2) + 1) + 1 := by ring
  rw [this]; simp

theorem part4 (fan : SmoothCompleteFan4) : 2 * fan.cones2.length ≤ fan.f1 * (fan.f1 - 1) := by
  have hle : fan.cones2.length ≤ fan.f1.choose 2 := by
    rw [← List.toFinset_card_of_nodup fan.cones2_nodup]
    have hc : ((Finset.univ : Finset (Fin fan.f1)).powersetCard 2).card = fan.f1.choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← hc]
    refine Finset.card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset (Fin fan.f1))) ?_ ?_
    · intro p hp
      have hs := fan.cones2_strict p (List.mem_toFinset.1 hp)
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, Finset.card_pair ?_⟩
      intro h; rw [h] at hs; exact lt_irrefl _ hs
    · intro p hp p' hp' he
      have hs := fan.cones2_strict p (List.mem_toFinset.1 hp)
      have hs' := fan.cones2_strict p' (List.mem_toFinset.1 hp')
      simp only at he
      have m1 : p.1 ∈ ({p'.1, p'.2} : Finset (Fin fan.f1)) := he ▸ by simp
      have m2 : p.2 ∈ ({p'.1, p'.2} : Finset (Fin fan.f1)) := he ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := p'
      simp only at hs hs' m1 m2
      rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;> subst h1 <;> subst h2
      · omega
      · rfl
      · omega
      · omega
  have hev : 2 * fan.f1.choose 2 = fan.f1 * (fan.f1 - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self fan.f1).two_dvd
  omega

theorem part5 (fan : SmoothCompleteFan4) :
      ¬ (toricPointCount fan 2 = pluckerProjPoly 2 ∧
         toricPointCount fan 3 = pluckerProjPoly 3 ∧
         toricPointCount fan 4 = pluckerProjPoly 4 ∧
         toricPointCount fan 5 = pluckerProjPoly 5 ∧
         toricPointCount fan 7 = pluckerProjPoly 7) := by
  rintro ⟨h2, h3, h4, h5, h7⟩
  have hb := part4 fan
  unfold toricPointCount pluckerProjPoly at h2 h3 h4 h5 h7
  norm_num at h2 h3 h4 h5 h7
  have hf : fan.f1 = 5 := by omega
  have h20 : fan.f1 * (fan.f1 - 1) = 20 := by simp [hf]
  omega

theorem solution' : type_of% @OMA.S_mo_409818.main :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.X409818

theorem OMA.solution : type_of% @OMA.S_mo_409818.main := OMA.X409818.solution'
