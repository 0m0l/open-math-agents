import OMAStatements.S_mo_434864
import Mathlib

open OMA.S_mo_434864

namespace OMA.P_mo_434864

instance instCR (F : OrdField) : CommRing F.carrier where
  add := F.add
  zero := F.zero
  neg := F.neg
  mul := F.mul
  one := F.one
  add_assoc := F.add_assoc
  zero_add := F.zero_add
  add_zero := fun a => by
    show F.add a F.zero = a
    rw [F.add_comm]; exact F.zero_add a
  add_comm := F.add_comm
  neg_add_cancel := fun a => by
    show F.add (F.neg a) a = F.zero
    rw [F.add_comm]; exact F.add_neg a
  mul_assoc := F.mul_assoc
  one_mul := F.one_mul
  mul_one := fun a => by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => by
    have h := F.left_distrib a F.zero F.zero
    rw [F.zero_add] at h
    have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
    simp only [F.add_neg, F.add_assoc] at h2
    rw [F.add_comm (F.mul a F.zero) F.zero, F.zero_add] at h2
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact h2.symm
  mul_zero := fun a => by
    have h := F.left_distrib a F.zero F.zero
    rw [F.zero_add] at h
    have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
    simp only [F.add_neg, F.add_assoc] at h2
    rw [F.add_comm (F.mul a F.zero) F.zero, F.zero_add] at h2
    exact h2.symm
  mul_comm := F.mul_comm
  nsmul := fun n a => @nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩ n a
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun n a => @zsmulRec _ ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec _ ⟨F.zero⟩ ⟨F.add⟩) n a
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub := fun a b => F.add a (F.neg b)
  sub_eq_add_neg := fun _ _ => rfl

noncomputable instance instField (F : OrdField) : Field F.carrier where
  __ := instCR F
  inv := fun a => @ite _ (a = 0) (Classical.dec _) 0 (F.inv a)
  exists_pair_ne := ⟨F.zero, F.one, F.zero_ne_one⟩
  mul_inv_cancel := fun a ha => by
    show a * (@ite _ (a = 0) (Classical.dec _) 0 (F.inv a)) = 1
    rw [@if_neg _ (Classical.dec _) ha]
    exact F.mul_inv_cancel a ha
  inv_zero := by
    show (@ite _ ((0 : F.carrier) = 0) (Classical.dec _) 0 (F.inv 0)) = 0
    rw [@if_pos _ (Classical.dec _) rfl]
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

noncomputable instance instLO (F : OrdField) : LinearOrder F.carrier where
  le := F.le
  le_refl := F.le_refl
  le_trans := F.le_trans
  le_antisymm := F.le_antisymm
  le_total := F.le_total
  toDecidableLE := Classical.decRel _

instance instOAM (F : OrdField) : IsOrderedAddMonoid F.carrier where
  add_le_add_left := fun a b h c => by
    have := F.add_le_add_left a b c h
    show F.le (F.add a c) (F.add b c)
    rw [F.add_comm a c, F.add_comm b c]; exact this

instance instZLO (F : OrdField) : ZeroLEOneClass F.carrier where
  zero_le_one := by
    rcases F.le_total 0 1 with h | h
    · exact h
    · have h1 : (0 : F.carrier) ≤ -1 := by
        have := add_le_add_right (show (1 : F.carrier) ≤ 0 from h) (-1)
        simpa using this
      have := F.mul_nonneg _ _ h1 h1
      have e : (-1 : F.carrier) * -1 = 1 := by ring
      show (0 : F.carrier) ≤ 1
      rw [← e]; exact this

instance instOR (F : OrdField) : IsOrderedRing F.carrier :=
  IsOrderedRing.of_mul_nonneg (fun a b => F.mul_nonneg a b)

instance instSOR (F : OrdField) : IsStrictOrderedRing F.carrier :=
  IsOrderedRing.toIsStrictOrderedRing _

variable (F : OrdField)

@[simp] lemma add_eq (a b : F.carrier) : F.add a b = a + b := rfl
@[simp] lemma mul_eq (a b : F.carrier) : F.mul a b = a * b := rfl
@[simp] lemma neg_eq (a : F.carrier) : F.neg a = -a := rfl
@[simp] lemma zero_eq : F.zero = 0 := rfl
@[simp] lemma one_eq : F.one = 1 := rfl
@[simp] lemma sub_eq (a b : F.carrier) : F.sub a b = a - b := rfl
@[simp] lemma le_eq (a b : F.carrier) : F.le a b ↔ a ≤ b := Iff.rfl
@[simp] lemma lt_eq (a b : F.carrier) : F.lt a b ↔ a < b := by
  show (a ≤ b ∧ a ≠ b) ↔ a < b
  exact lt_iff_le_and_ne.symm
@[simp] lemma ofNat_eq (n : Nat) : F.ofNat n = (n : F.carrier) := by
  induction n with
  | zero => simp [OrdField.ofNat]
  | succ n ih => simp [OrdField.ofNat, ih]
@[simp] lemma ofInt_eq (z : Int) : F.ofInt z = (z : F.carrier) := by
  cases z with
  | ofNat n => simp [OrdField.ofInt]
  | negSucc n => simp [OrdField.ofInt, Int.cast_negSucc]
lemma inv_eq (a : F.carrier) (h : a ≠ 0) : F.inv a = a⁻¹ := by
  show F.inv a = @ite _ (a = 0) (Classical.dec _) 0 (F.inv a)
  rw [@if_neg _ (Classical.dec _) h]

lemma ef (p : Nat) (e : Int) (hp : 2 ≤ p) (he : IsQuadCharVal e) :
    eulerFactor F p e = (p : F.carrier) * ((p : F.carrier) - e)⁻¹ := by
  have hp' : (2 : F.carrier) ≤ p := by exact_mod_cast hp
  have hne : (p : F.carrier) - e ≠ 0 := by
    rcases he with rfl | rfl | rfl <;> push_cast <;> intro h <;> linarith
  simp [eulerFactor, inv_eq F _ hne]

lemma ef_pos (p : Nat) (e : Int) (hp : 2 ≤ p) (he : IsQuadCharVal e) :
    0 < eulerFactor F p e ∧ eulerFactor F p e ≤ eulerFactor F p 1 := by
  have hp' : (2 : F.carrier) ≤ p := by exact_mod_cast hp
  rw [ef F p e hp he, ef F p 1 hp (Or.inr (Or.inr rfl))]
  rcases he with rfl | rfl | rfl <;> push_cast
  · refine ⟨by apply mul_pos <;> [linarith; (apply inv_pos.mpr; linarith)], ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [sub_neg_eq_add]
    apply inv_anti₀ <;> linarith
  · refine ⟨by apply mul_pos <;> [linarith; (apply inv_pos.mpr; linarith)], ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply inv_anti₀ <;> linarith
  · refine ⟨by apply mul_pos <;> [linarith; (apply inv_pos.mpr; linarith)], le_rfl⟩

lemma prod_bound (S : List Nat) (chi : Nat → Int) (h2 : ∀ p, p ∈ S → 2 ≤ p)
    (hq : ∀ p, p ∈ S → IsQuadCharVal (chi p)) :
    0 < eulerProd F chi S ∧ eulerProd F chi S ≤ eulerProd F (fun _ => 1) S := by
  induction S with
  | nil => simp [eulerProd]
  | cons p ps ih =>
    obtain ⟨h1, h1'⟩ := ih (fun q hq' => h2 q (List.mem_cons_of_mem _ hq'))
      (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))
    obtain ⟨e1, e2⟩ := ef_pos F p (chi p) (h2 p (List.mem_cons_self ..)) (hq p (List.mem_cons_self ..))
    simp only [eulerProd, mul_eq]
    refine ⟨mul_pos e1 h1, ?_⟩
    exact mul_le_mul e2 h1' h1.le (by linarith)

lemma prod_eq (S : List Nat) (c1 c2 : Nat → Int) (h : ∀ p, p ∈ S → c1 p = c2 p) :
    eulerProd F c1 S = eulerProd F c2 S := by
  induction S with
  | nil => rfl
  | cons p ps ih =>
    simp only [eulerProd]
    rw [h p (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

lemma ds_succ (chi : Nat → Int) (n : Nat) : dirichletSum F chi (n + 1) =
    dirichletSum F chi n + (chi (n+1) : F.carrier) * ((n + 1 : Nat) : F.carrier)⁻¹ := by
  have : ((n + 1 : Nat) : F.carrier) ≠ 0 := by positivity
  simp only [dirichletSum, add_eq, mul_eq, ofInt_eq, ofNat_eq, inv_eq F _ this]

lemma ods_succ (chi : Nat → Int) (n : Nat) : oddDirichletSum F chi (n + 1) =
    if (n + 1) % 2 = 1 then
    oddDirichletSum F chi n + (chi (n+1) : F.carrier) * ((n + 1 : Nat) : F.carrier)⁻¹
    else oddDirichletSum F chi n := by
  have : ((n + 1 : Nat) : F.carrier) ≠ 0 := by positivity
  simp only [oddDirichletSum, add_eq, mul_eq, ofInt_eq, ofNat_eq, inv_eq F _ this, beq_iff_eq]

lemma part3a (chi : Nat → Int) (hc : IsCompMult chi) (h2 : chi 2 = 0) (N : Nat) :
    dirichletSum F chi N = oddDirichletSum F chi N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [ds_succ, ods_succ, ih]
    split_ifs with h
    · rfl
    · obtain ⟨m, hm⟩ : ∃ m, n + 1 = 2 * m := ⟨(n+1)/2, by omega⟩
      rw [hm, hc.2, h2]; simp

lemma part3b (chi : Nat → Int) (hc : IsCompMult chi) (h2 : chi 2 = 1) (K : Nat) :
    dirichletSum F chi (2 * K) =
      oddDirichletSum F chi (2 * K) + (2 : F.carrier)⁻¹ * dirichletSum F chi K := by
  induction K with
  | zero => simp [dirichletSum, oddDirichletSum]
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by ring, ds_succ, ds_succ, ods_succ, ods_succ, ds_succ,
      if_neg (by omega), if_pos (by omega), ih,
      show 2 * K + 1 + 1 = 2 * (K + 1) by ring, hc.2, h2]
    have : ((K + 1 : Nat) : F.carrier) ≠ 0 := by positivity
    push_cast
    have h3 : (2 * ((K : F.carrier) + 1)) ≠ 0 := by positivity
    field_simp
    ring

lemma geom (r : Nat) : geomTwoSum F r * (2 : F.carrier) ^ r = 2 * 2 ^ r - 1 := by
  induction r with
  | zero => simp [geomTwoSum]; norm_num
  | succ r ih =>
    have : ((2 ^ (r + 1) : Nat) : F.carrier) ≠ 0 := by positivity
    simp only [geomTwoSum, add_eq, ofNat_eq, inv_eq F _ this]
    push_cast
    rw [add_mul, inv_mul_cancel₀ (by positivity), pow_succ, ← mul_assoc, ih]
    ring

lemma lp_odd (S : List Nat) (h : ∀ p, p ∈ S → p % 2 = 1 ∧ 3 ≤ p) : listProd S % 2 = 1 := by
  induction S with
  | nil => rfl
  | cons p ps ih =>
    simp only [listProd]
    rw [Nat.mul_mod, (h p (List.mem_cons_self ..)).1,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

lemma lp_dvd (S : List Nat) (p : Nat) (hp : p ∈ S) : p ∣ listProd S := by
  induction S with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [listProd]
    rcases List.mem_cons.mp hp with rfl | h
    · exact Dvd.intro _ rfl
    · exact Dvd.dvd.mul_left (ih h) _

end OMA.P_mo_434864

open OMA.P_mo_434864 in
theorem OMA.solution : type_of% @OMA.S_mo_434864.main := by
  intro F
  have q1 : IsQuadCharVal 1 := Or.inr (Or.inr rfl)
  have q0 : IsQuadCharVal 0 := Or.inr (Or.inl rfl)
  have qm : IsQuadCharVal (-1) := Or.inl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p e hp he
    have hp' : (2 : F.carrier) ≤ p := by exact_mod_cast hp
    have hpn : (p : F.carrier) ≠ 0 := by intro h; linarith
    have hne : (p : F.carrier) - e ≠ 0 := by
      rcases he with rfl | rfl | rfl <;> push_cast <;> intro h <;> linarith
    rw [ef F p e hp he]
    simp only [sub_eq, mul_eq, one_eq, ofInt_eq, ofNat_eq, inv_eq F _ hpn]
    field_simp
  · intro p hp
    have hp' : (2 : F.carrier) ≤ p := by exact_mod_cast hp
    rw [ef F p _ hp qm, ef F p _ hp q0, ef F p _ hp q1]
    simp only [lt_eq]
    push_cast
    have hpn : (p : F.carrier) ≠ 0 := by intro h; linarith
    refine ⟨by apply mul_pos <;> [linarith; (apply inv_pos.mpr; linarith)], ?_, ?_, ?_⟩
    · rw [sub_zero, mul_inv_cancel₀ hpn, sub_neg_eq_add, ← div_eq_mul_inv,
        div_lt_one (by linarith)]
      linarith
    · simp [hpn]
    · rw [sub_zero, mul_inv_cancel₀ hpn, ← div_eq_mul_inv, one_lt_div (by linarith)]
      linarith
  · intro d
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hk : kroneckerAt2 d = 0 := by simp [kroneckerAt2, h]
      refine ⟨hk, ?_⟩
      rw [hk, ef F 2 0 le_rfl q0]; simp
    · have hk : kroneckerAt2 d = 1 := by
        have : d % 2 = 1 := by omega
        rcases h with h | h <;> simp [kroneckerAt2, h, this]
      refine ⟨hk, ?_⟩
      rw [hk, ef F 2 1 le_rfl q1]; simp; norm_num
    · have hk : kroneckerAt2 d = -1 := by
        have : d % 2 = 1 := by omega
        rcases h with h | h <;> simp [kroneckerAt2, h, this]
      refine ⟨hk, ?_⟩
      rw [hk, ef F 2 (-1) le_rfl qm]; simp; norm_num
  · intro S ce co he ho hm
    simp only [eulerProd]
    rw [he, ho, prod_eq F S co ce (fun p hp => (hm p hp).symm), ef F 2 1 le_rfl q1,
      ef F 2 0 le_rfl q0]
    simp; norm_num
  · intro S ce h2 he hq
    obtain ⟨h1, h1'⟩ := prod_bound F S ce h2 hq
    simp only [eulerProd]
    rw [he, ef F 2 1 le_rfl q1, ef F 2 0 le_rfl q0]
    simp only [mul_eq, le_eq]
    norm_num
    linarith
  · intro chi hc
    refine ⟨fun h2 N => part3a F chi hc h2 N, fun h2 K => ?_⟩
    have : ((2 : Nat) : F.carrier) ≠ 0 := by positivity
    rw [part3b F chi hc h2 K]
    simp only [add_eq, mul_eq, ofNat_eq, inv_eq F _ this]
    push_cast; rfl
  · intro r
    simp only [mul_eq, sub_eq, ofNat_eq, one_eq]
    push_cast
    exact geom F r
  · intro S hS k
    have hodd := lp_odd S hS
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [Nat.add_mod, Nat.mul_mod, hodd]; omega
    · have : (1 + (2 * k + 1) * listProd S) % 2 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod, hodd]; omega
      simp [kroneckerAt2, this]
    · intro p hp
      obtain ⟨c, hc⟩ := lp_dvd S p hp
      have h3 := (hS p hp).2
      rw [hc, show 1 + (2 * k + 1) * (p * c) = 1 + p * ((2 * k + 1) * c) by ring,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show 1 + 8 * k * listProd S = 1 + 8 * (k * listProd S) by ring,
        Nat.add_mul_mod_self_left]
    · have : (1 + 8 * k * listProd S) % 8 = 1 := by
        rw [show 1 + 8 * k * listProd S = 1 + 8 * (k * listProd S) by ring,
          Nat.add_mul_mod_self_left]
      have h2 : (1 + 8 * k * listProd S) % 2 = 1 := by omega
      simp [kroneckerAt2, this, h2]
    · intro p hp
      obtain ⟨c, hc⟩ := lp_dvd S p hp
      have h3 := (hS p hp).2
      rw [hc, show 1 + 8 * k * (p * c) = 1 + p * (8 * k * c) by ring,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
