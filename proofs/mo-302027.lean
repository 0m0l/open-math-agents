import OMAStatements.S_mo_302027
namespace OMA.mo_302027_proof
open OMA.S_mo_302027
section
variable (O : OrderedField)
def Zc7 : Nat → O.R
 | 0 => O.zero
 | 1 => O.one
 | n+2 => O.add (Zc7 (n+1)) O.one
def Zdv (a : O.R) : Nat → O.R
 | 0 => O.one
 | n+1 => O.mul (Zdv a n) a
noncomputable def Zdj (a : O.R) : O.R := open Classical in if a = O.zero then O.zero else O.inv a
def Zc9 : Int → O.R
 | .ofNat n => Zc7 O n
 | .negSucc n => O.neg (Zc7 O (n+1))
noncomputable def Zd0 (a : O.R) : Int → O.R
 | .ofNat n => Zdv O a n
 | .negSucc n => Zdj O (Zdv O a (n+1))
instance : Add O.R := ⟨O.add⟩
instance : Mul O.R := ⟨O.mul⟩
instance : Neg O.R := ⟨O.neg⟩
instance : Sub O.R := ⟨fun a b => O.add a (O.neg b)⟩
noncomputable instance : Inv O.R := ⟨Zdj O⟩
noncomputable instance : Div O.R := ⟨fun a b => O.mul a (Zdj O b)⟩
instance : NatCast O.R := ⟨Zc7 O⟩
instance : IntCast O.R := ⟨Zc9 O⟩
instance (n : Nat) : OfNat O.R n := ⟨Zc7 O n⟩
instance : SMul Nat O.R := ⟨fun n a => O.mul (Zc7 O n) a⟩
instance : SMul Int O.R := ⟨fun n a => O.mul (Zc9 O n) a⟩
instance : HPow O.R Nat O.R := ⟨Zdv O⟩
noncomputable instance : HPow O.R Int O.R := ⟨Zd0 O⟩
instance : LE O.R := ⟨O.le⟩
instance : LT O.R := ⟨fun a b => O.le a b ∧ ¬ O.le b a⟩
theorem Zdf (a : O.R) : O.add a O.zero = a := by rw [O.add_comm]; exact O.zero_add a
theorem Zc3 (a : O.R) : O.add a (O.neg a) = O.zero := by rw [O.add_comm]; exact O.add_left_neg a
theorem Zcy {a b c : O.R} (h : O.add a b = O.add a c) : b = c := by
 have := congrArg (O.add (O.neg a)) h
 rwa [← O.add_assoc, ← O.add_assoc, O.add_left_neg, O.zero_add, O.zero_add] at this
theorem Zc5 (a : O.R) : O.mul a O.zero = O.zero := Zcy O (a := O.mul a O.zero) (by rw [← O.left_distrib, O.zero_add, Zdf])
theorem Zdk (x y : O.R) : O.mul (O.neg x) y = O.neg (O.mul x y) :=
 Zcy O (a := O.mul x y) (by rw [O.mul_comm (O.neg x), O.mul_comm x, ← O.left_distrib, Zc3, Zc5, Zc3])
theorem Zdl (a : O.R) : O.neg (O.neg a) = a := Zcy O (a := O.neg a) (by rw [O.add_left_neg, Zc3])
theorem Zcw (i : Int) : Zc9 O (-i) = O.neg (Zc9 O i) := by
 match i with
 | .ofNat 0 => show O.zero = O.neg O.zero; have := O.add_left_neg O.zero; rw [Zdf] at this; exact this.symm
 | .ofNat (n+1) => rfl
 | .negSucc n => exact (Zdl O _).symm
instance cr : Lean.Grind.CommRing O.R where
 add_zero := Zdf O
 add_comm := O.add_comm
 add_assoc := O.add_assoc
 mul_assoc := O.mul_assoc
 mul_one a := by show O.mul a O.one = a; rw [O.mul_comm]; exact O.one_mul a
 one_mul := O.one_mul
 mul_zero := Zc5 O
 right_distrib a b c := by show O.mul (O.add a b) c = _; rw [O.mul_comm, O.left_distrib, O.mul_comm c, O.mul_comm c]; rfl
 left_distrib := O.left_distrib
 zero_mul a := by show O.mul O.zero a = O.zero; rw [O.mul_comm]; exact Zc5 O a
 pow_zero _ := rfl
 pow_succ _ _ := rfl
 ofNat_succ
  | 0 => (O.zero_add O.one).symm
  | _+1 => rfl
 neg_add_cancel := O.add_left_neg
 sub_eq_add_neg _ _ := rfl
 neg_zsmul i a := by show O.mul (Zc9 O (-i)) a = _; rw [Zcw, Zdk]; rfl
 intCast_neg := Zcw O
 mul_comm := O.mul_comm
theorem Zdr {a : O.R} (h : a ≠ 0) : a * a⁻¹ = 1 := by
 show O.mul a (Zdj O a) = O.one; rw [Zdj, if_neg (show ¬ a = O.zero from h)]; exact O.mul_inv_cancel a h
theorem Zdd : (0 : O.R) ≠ 1 := O.zero_ne_one
theorem Zdq (a : O.R) : (a⁻¹)⁻¹ = a := by
 by_cases h : a = 0
 · have e : Zdj O O.zero = O.zero := by rw [Zdj, if_pos rfl]
   show Zdj O (Zdj O a) = a; rw [h]; show Zdj O (Zdj O O.zero) = O.zero; rw [e, e]
 · have h1 := Zdr O h
   have h2 : a⁻¹ ≠ 0 := fun h3 => by rw [h3] at h1; have := Zdd O; grind
   have := Zdr O h2; grind
noncomputable instance : Lean.Grind.Field O.R where
 toCommRing := cr O
 div_eq_mul_inv _ _ := rfl
 zero_ne_one := Zdd O
 inv_zero := by show Zdj O O.zero = O.zero; rw [Zdj, if_pos rfl]
 mul_inv_cancel h := Zdr O h
 zpow_zero _ := rfl
 zpow_succ _ _ := rfl
 zpow_neg a
  | .ofNat 0 => by have := Zdr O (Zdd O).symm; have := Zdd O; show (1 : O.R) = 1⁻¹; grind
  | .ofNat (_+1) => rfl
  | .negSucc k => (Zdq O _).symm
instance : Std.IsLinearOrder O.R where
 le_refl := O.le_refl
 le_trans := O.le_trans
 le_antisymm := O.le_antisymm
 le_total := O.le_total
instance : Std.LawfulOrderLT O.R := ⟨fun _ _ => Iff.rfl⟩
theorem Zcx {a b : O.R} (c : O.R) (h : a ≤ b) : c + a ≤ c + b := O.add_le_add_left a b c h
theorem Zc0 {a b : O.R} : a ≤ b ↔ 0 ≤ b - a := ⟨fun h => by
 have := Zcx O (-a) h; rwa [show -a + a = (0 : O.R) by grind, show -a + b = b - a by grind] at this,
 fun h => by have := Zcx O a h; rwa [show a + (b - a) = b by grind, show a + 0 = a by grind] at this⟩
theorem Zds {a b : O.R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := O.mul_nonneg _ _ ha hb
theorem Zct {a b c : O.R} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
 have := Zds O hc ((Zc0 O).1 h); rw [show c * (b - a) = c * b - c * a by grind] at this; exact (Zc0 O).2 this
theorem Zdm : (0 : O.R) ≤ 1 := by
 rcases O.le_total 0 1 with h | h
 · exact h
 · have h2 : (0 : O.R) ≤ -1 := by have := Zcx O (-1) h; rwa [show -1 + 1 = (0 : O.R) by grind, show -1 + 0 = (-1 : O.R) by grind] at this
   have := Zds O h2 h2; rwa [show (-1) * (-1) = (1 : O.R) by grind] at this
theorem Zcv {a b c : O.R} (h1 : a < b) (h2 : 0 < c) : c * a < c * b := by
 refine ⟨Zct O h2.1 h1.1, fun h3 => ?_⟩
 have e : c * a = c * b := O.le_antisymm _ _ (Zct O h2.1 h1.1) h3
 have := Zdr O (a := c) (fun h => h2.2 (by rw [h]; exact O.le_refl _))
 have : b = a := by grind
 exact h1.2 (by rw [this]; exact O.le_refl _)
instance : Lean.Grind.OrderedRing O.R where
 add_le_left_iff {a b} c := ⟨fun h => by have := Zcx O c h; rwa [show c + a = a + c by grind, show c + b = b + c by grind] at this,
  fun h => by have := Zcx O (-c) h; rwa [show -c + (a + c) = a by grind, show -c + (b + c) = b by grind] at this⟩
 zero_lt_one := ⟨Zdm O, fun h => Zdd O (O.le_antisymm _ _ (Zdm O) h)⟩
 mul_lt_mul_of_pos_left h1 h2 := Zcv O h1 h2
 mul_lt_mul_of_pos_right {a b c} h1 h2 := by have := Zcv O h1 h2; rwa [show c * a = a * c by grind, show c * b = b * c by grind] at this
theorem Zdu {a a' b b' : O.R} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ a') (h2 : b ≤ b') : a * b ≤ a' * b' := by
 have := Zct O ha h2; have := Zct O (by grind : (0 : O.R) ≤ b') h1; grind
theorem Zdi {a b : O.R} (h : ofLt O a b) : a < b := ⟨h.1, fun h2 => h.2 (O.le_antisymm _ _ h.1 h2)⟩
theorem Zcm {a b c : O.R} (h1 : a ≤ b) (h2 : b < c) : a < c := by grind
theorem Zdo {e : O.R} (h : ofLt O O.zero e) : 0 < e := Zdi O h
theorem Zc1 {e : O.R} (h : 0 < e) : ofLt O O.zero e := ⟨h.1, fun h2 => by rw [← h2] at h; exact h.2 (O.le_refl _)⟩
theorem Zc8 {a b : O.R} (h : a < b) : ofLt O a b := ⟨h.1, fun h2 => by subst h2; exact h.2 (O.le_refl _)⟩
theorem Zde {e c : O.R} (he : 0 < e) (hc : 0 < c) : 0 < e / c := by
 have h1 := Zdr O (a := c) (by grind)
 have hi : 0 < c⁻¹ := by
  rcases O.le_total c⁻¹ 0 with h | h
  · have := Zct O hc.1 h; grind
  · exact ⟨h, fun h' => by have := O.le_antisymm _ _ h' h; grind⟩
 have := Zcv O hi he; grind
theorem Zc2 {e c : O.R} (hc : 0 < c) : e / c * c = e := by have := Zdr O (a := c) (by grind); grind
theorem Zdg (a b : O.R) : a ≤ b ∨ b ≤ a := O.le_total a b
end
section
variable {F : StarField} (D : NormedStarAlg F)
instance : Std.Associative D.add := ⟨D.add_assoc⟩
instance : Std.Commutative D.add := ⟨D.add_comm⟩
theorem Zcn (x : D.V) : 0 ≤ D.norm x := D.norm_nonneg x
theorem Zal (x : D.V) : D.add x D.zero = x := by rw [D.add_comm]; exact D.zero_add x
theorem Za9 (x : D.V) : D.add x (D.neg x) = D.zero := by rw [D.add_comm]; exact D.add_left_neg x
theorem Zbj {a b c : D.V} (h : D.add a b = D.add a c) : b = c := by
 have := congrArg (D.add (D.neg a)) h
 rwa [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at this
theorem Zaj : D.neg D.zero = D.zero := by have := D.add_left_neg D.zero; rwa [Zal] at this
theorem Zab (x y z : D.V) : D.add (nsaSub D x y) (nsaSub D y z) = nsaSub D x z := by
 unfold nsaSub
 calc _ = D.add (D.add x (D.neg z)) (D.add y (D.neg y)) := by ac_rfl
  _ = _ := by rw [Za9, Zal]
theorem Zac (x y x' y' : D.V) :
 nsaSub D (D.add x y) (D.add x' y') = D.add (nsaSub D x x') (nsaSub D y y') := by
 unfold nsaSub
 have : D.neg (D.add x' y') = D.add (D.neg x') (D.neg y') := Zbj D (a := D.add x' y') (by
  rw [Za9]
  calc D.zero = D.add (D.add x' (D.neg x')) (D.add y' (D.neg y')) := by rw [Za9, Za9, D.zero_add]
   _ = _ := by ac_rfl)
 rw [this]; ac_rfl
theorem Zan (x : D.V) : nsaSub D x x = D.zero := Za9 D x
theorem Zaq (x : D.V) : nsaSub D x D.zero = x := by unfold nsaSub; rw [Zaj, Zal]
theorem Zak (x : D.V) : D.mul x D.zero = D.zero :=
 Zbj D (a := D.mul x D.zero) (by rw [← D.left_distrib, D.zero_add, Zal])
theorem Zat (x : D.V) : D.mul D.zero x = D.zero :=
 Zbj D (a := D.mul D.zero x) (by rw [← D.right_distrib, D.zero_add, Zal])
theorem Zbb (x y : D.V) : D.mul x (D.neg y) = D.neg (D.mul x y) :=
 Zbj D (a := D.mul x y) (by rw [← D.left_distrib, Za9, Za9, Zak])
theorem Zax (x y : D.V) : D.mul (D.neg x) y = D.neg (D.mul x y) :=
 Zbj D (a := D.mul x y) (by rw [← D.right_distrib, Za9, Za9, Zat])
theorem Za0 (x y z : D.V) : D.mul x (nsaSub D y z) = nsaSub D (D.mul x y) (D.mul x z) := by
 unfold nsaSub; rw [D.left_distrib, Zbb]
theorem Zay (x y z : D.V) : D.mul (nsaSub D x y) z = nsaSub D (D.mul x z) (D.mul y z) := by
 unfold nsaSub; rw [D.right_distrib, Zax]
theorem Zah : D.star D.zero = D.zero := Zbj D (a := D.star D.zero) (by rw [← D.star_add, D.zero_add, Zal])
theorem Zb6 (x y z : D.V) : D.norm (nsaSub D x z) ≤ D.norm (nsaSub D x y) + D.norm (nsaSub D y z) := by
 rw [← Zab D x y z]; exact D.norm_add_le _ _
theorem Zbf (x y x' y' : D.V) :
 D.norm (nsaSub D (D.add x y) (D.add x' y')) ≤ D.norm (nsaSub D x x') + D.norm (nsaSub D y y') := by
 rw [Zac]; exact D.norm_add_le _ _
theorem Zap (x y : D.V) : D.norm (nsaSub D x y) = D.norm (nsaSub D y x) := by
 rw [← D.norm_neg, Zbj D (a := nsaSub D x y) (b := D.neg (nsaSub D x y)) (c := nsaSub D y x) (by rw [Za9, Zab, Zan])]
theorem Zbg {x y : D.V} {a b : F.O.R} (ha : D.norm x ≤ a) (hb : D.norm y ≤ b) : D.norm (D.mul x y) ≤ a * b := by
 have := Zdu F.O (Zcn D x) (Zcn D y) ha hb; have : D.norm (D.mul x y) ≤ D.norm x * D.norm y := D.norm_mul_le x y; grind
theorem Zcr {x y : D.V} (ha : D.norm x ≤ 1) : D.norm (D.mul x y) ≤ D.norm y := by
 have := Zbg D ha (F.O.le_refl (D.norm y)); grind
theorem Zco {x y : D.V} (hb : D.norm y ≤ 1) : D.norm (D.mul x y) ≤ D.norm x := by
 have := Zbg D (F.O.le_refl (D.norm x)) hb; grind
theorem Zae {r r' Y Z : D.V} {M δ : F.O.R} (hr : D.norm r ≤ M) (hr' : D.norm r' ≤ M)
 (h : D.norm (nsaSub D Y Z) ≤ δ) :
 D.norm (nsaSub D (D.mul (D.star r) (D.mul Y r')) (D.mul (D.star r) (D.mul Z r'))) ≤ M * (δ * M) := by
 rw [← Za0, ← Zay]; exact Zbg D (by rwa [D.norm_star]) (Zbg D h hr')
theorem Zbs {r r' Y : D.V} {M δ : F.O.R} (hr : D.norm r ≤ M) (hr' : D.norm r' ≤ M)
 (h : D.norm Y ≤ δ) : D.norm (D.mul (D.star r) (D.mul Y r')) ≤ M * (δ * M) :=
 Zbg D (by rwa [D.norm_star]) (Zbg D h hr')
theorem Zbx (x y z w x' y' z' w' : D.V) : D.norm (nsaSub D (D.add (D.add x y) (D.add z w)) (D.add (D.add x' y') (D.add z' w')))
 ≤ D.norm (nsaSub D x x') + D.norm (nsaSub D y y') + (D.norm (nsaSub D z z') + D.norm (nsaSub D w w')) := by
 have := Zbf D (D.add x y) (D.add z w) (D.add x' y') (D.add z' w'); have := Zbf D x y x' y'; have := Zbf D z w z' w'; grind
theorem Zcp {r r' Y Z : D.V} {M δ : F.O.R} (hr : D.norm r ≤ M) (hr' : D.norm r' ≤ M) (h : D.norm (nsaSub D Y Z) ≤ δ) (a : D.V) :
 D.norm (nsaSub D (D.mul (D.star r) (D.mul Y r')) a) ≤ M * (δ * M) + D.norm (nsaSub D (D.mul (D.star r) (D.mul Z r')) a) := by
 have := Zae D hr hr' h; have := Zb6 D (D.mul (D.star r) (D.mul Y r')) (D.mul (D.star r) (D.mul Z r')) a; grind
theorem Zbe (x y z : D.V) (hxy : CuntzSub D x y) (hyz : CuntzSub D y z) : CuntzSub D x z := by
 intro e he; have he := Zdo F.O he
 obtain ⟨r, hr⟩ := hxy (e / 2) (Zc1 F.O (by grind)); have hr := Zdi F.O hr
 have hM : 0 < 1 + D.norm r * D.norm r := by have := Zds F.O (Zcn D r) (Zcn D r); grind
 have hδ := Zde F.O (e := e / 2) (by grind) hM
 obtain ⟨s, hs⟩ := hyz _ (Zc8 F.O hδ); have hs := Zdi F.O hs
 refine ⟨D.mul s r, Zc8 F.O ?_⟩
 rw [show D.mul (D.star (D.mul s r)) (D.mul z (D.mul s r)) = D.mul (D.star r) (D.mul (D.mul (D.star s) (D.mul z s)) r)
  by simp only [D.star_mul, D.mul_assoc]]
 have := Zae D (F.O.le_refl (D.norm r)) (F.O.le_refl _) hs.1
 have := Zc2 F.O (e := e / 2) hM
 refine Zcm F.O (Zb6 D _ (D.mul (D.star r) (D.mul y r)) x) ?_; grind
theorem Zb1 (b a a' : D.V) (hb : ProperlyInfiniteN D b 2) (ha : CuntzSub D a b)
 (ha' : CuntzSub D a' b) : CuntzSub D (D.add a a') b := by
 intro e he; have he := Zdo F.O he
 obtain ⟨r, hr⟩ := ha (e / 4) (Zc1 F.O (by grind)); have hr := Zdi F.O hr
 obtain ⟨r', hr'⟩ := ha' (e / 4) (Zc1 F.O (by grind)); have hr' := Zdi F.O hr'
 have := Zcn D r; have := Zcn D r'
 have m1 : D.norm r ≤ D.norm r + D.norm r' := by grind
 have m2 : D.norm r' ≤ D.norm r + D.norm r' := by grind
 have := Zds F.O (a := D.norm r + D.norm r') (b := D.norm r + D.norm r') (by grind) (by grind)
 have hK : 0 < 1 + 4 * ((D.norm r + D.norm r') * (D.norm r + D.norm r')) := by grind
 have hδ := Zde F.O (e := e / 2) (by grind) hK; have := Zc2 F.O (e := e / 2) hK
 obtain ⟨ρ, h1, h2⟩ := hb _ (Zc8 F.O hδ)
 refine ⟨D.add (D.mul (ρ 0) r) (D.mul (ρ 1) r'), Zc8 F.O ?_⟩
 rw [show D.add a a' = D.add (D.add a D.zero) (D.add D.zero a') by rw [Zal, D.zero_add]]
 simp only [D.star_add, D.left_distrib, D.right_distrib]
 refine Zcm F.O (Zbx D _ _ _ _ _ _ _ _) ?_
 have := Zcp D m1 m1 (Zdi F.O (h1 0)).1 a; have := Zcp D m2 m2 (Zdi F.O (h1 1)).1 a'
 have := Zbs D m1 m2 (Zdi F.O (h2 0 1 (by decide))).1; have := Zbs D m2 m1 (Zdi F.O (h2 1 0 (by decide))).1
 simp only [D.star_mul, D.mul_assoc, Zaq] at *; grind
theorem Zbh (a b : D.V) (hb : ProperlyInfiniteN D b 2) (h : InPosIdeal D a b) : CuntzSub D a b := by
 have hs : ∀ ws : List D.V, CuntzSub D (sumConj D b ws) b := fun ws => by
  induction ws with
  | nil =>
   intro e he; refine ⟨D.zero, ?_⟩; show ofLt F.O (D.norm (nsaSub D (D.mul (D.star D.zero) (D.mul b D.zero)) D.zero)) e
   rw [Zak, Zak, Zan, D.norm_zero]; exact he
  | cons w ws ih => exact Zb1 D b _ _ hb (fun e he => ⟨w, by rw [Zan, D.norm_zero]; exact he⟩) ih
 intro e he; have he := Zdo F.O he
 obtain ⟨ws, hw⟩ := h (e / 2) (Zc1 F.O (by grind))
 obtain ⟨r, hr⟩ := hs ws (e / 2) (Zc1 F.O (by grind))
 have := Zdi F.O hw; have := Zdi F.O hr
 refine ⟨r, Zc8 F.O ?_⟩
 have := Zb6 D (D.mul (D.star r) (D.mul b r)) (sumConj D b ws) a
 rw [Zap D (sumConj D b ws) a] at this; grind
end
section
variable {F : StarField} {A : UnitalNormedStarAlg F} {B : NormedStarAlg F} (T : TensorProductAlg A B)
theorem Zag (a : A.V) : T.lmul a T.D.zero = T.D.zero :=
 Zbj T.D (a := T.lmul a T.D.zero) (by rw [← T.lmul_add, T.D.zero_add, Zal])
theorem Zaf (a : A.V) : T.rmul a T.D.zero = T.D.zero :=
 Zbj T.D (a := T.rmul a T.D.zero) (by rw [← T.rmul_add, T.D.zero_add, Zal])
theorem Zas (a : A.V) (x y : T.D.V) : T.lmul a (nsaSub T.D x y) = nsaSub T.D (T.lmul a x) (T.lmul a y) := by
 unfold nsaSub; rw [T.lmul_add, T.lmul_neg]
theorem Zai (a : A.V) (x y : T.D.V) : T.rmul a (nsaSub T.D x y) = nsaSub T.D (T.rmul a x) (T.rmul a y) := by
 unfold nsaSub; rw [T.rmul_add, T.rmul_neg]
def Zdz (s : A.V) (x : T.D.V) : T.D.V := nsaSub T.D (T.lmul s x) (T.rmul s x)
def Zck (A : UnitalNormedStarAlg F) (s a : A.V) : A.V := nsaSub A.toNormedStarAlg (A.mul s a) (A.mul a s)
def Zbq (B : NormedStarAlg F) (l : List (A.V × B.V)) : F.O.R := l.foldr (fun p acc => B.norm p.2 + acc) 0
theorem Zcq : ∀ l : List (A.V × B.V), 0 ≤ Zbq B l
 | [] => F.O.le_refl _
 | p :: l => by have := Zcq l; have := Zcn B p.2; show 0 ≤ B.norm p.2 + Zbq B l; grind
theorem Zam (s : A.V) (c : F.O.R) : ∀ l : List (A.V × B.V), (∀ p, p ∈ l → A.norm (Zck A s p.1) ≤ c) →
 T.D.norm (Zdz T s (sumPure T.pure l)) ≤ c * Zbq B l
 | [], _ => by
  show T.D.norm (nsaSub T.D (T.lmul s T.D.zero) (T.rmul s T.D.zero)) ≤ c * 0
  rw [Zag, Zaf, Zan]; have : T.D.norm T.D.zero = 0 := T.D.norm_zero; grind
 | p :: l, h => by
  have h1 := Zam s c l (fun q hq => h q (List.mem_cons_of_mem _ hq))
  have h2 := h p (List.mem_cons_self ..)
  show T.D.norm (nsaSub T.D (T.lmul s (T.D.add (T.pure p.1 p.2) (sumPure T.pure l)))
   (T.rmul s (T.D.add (T.pure p.1 p.2) (sumPure T.pure l)))) ≤ c * (B.norm p.2 + Zbq B l)
  rw [T.lmul_add, T.rmul_add, T.lmul_pure, T.rmul_pure]
  have := Zbf T.D (T.pure (A.mul s p.1) p.2) (T.lmul s (sumPure T.pure l)) (T.pure (A.mul p.1 s) p.2) (T.rmul s (sumPure T.pure l))
  have : T.D.norm (T.pure (Zck A s p.1) p.2) ≤ A.norm (Zck A s p.1) * B.norm p.2 := T.pure_norm_le _ _
  have := Zdu F.O (Zcn _ _) (Zcn B p.2) h2 (F.O.le_refl (B.norm p.2))
  have := Zcn B p.2
  rw [T.pure_sub_left] at *; unfold Zdz Zck at *; grind
theorem Zba {s : A.V} (hs : A.norm s ≤ 1) (x : T.D.V) : T.D.norm (T.lmul s x) ≤ T.D.norm x := by
 have : T.D.norm (T.lmul s x) ≤ A.norm s * T.D.norm x := T.lmul_norm_le s x
 have := Zdu F.O (Zcn _ s) (Zcn T.D x) hs (F.O.le_refl (T.D.norm x)); grind
theorem Za7 {s : A.V} (hs : A.norm s ≤ 1) (x : T.D.V) : T.D.norm (T.rmul s x) ≤ T.D.norm x := by
 have : T.D.norm (T.rmul s x) ≤ A.norm s * T.D.norm x := T.rmul_norm_le s x
 have := Zdu F.O (Zcn _ s) (Zcn T.D x) hs (F.O.le_refl (T.D.norm x)); grind
theorem Zdn (δ : F.O.R) (hδ : 0 < δ) : ∀ xs : List T.D.V,
 ∃ (L : List A.V) (δ' : F.O.R), 0 < δ' ∧ ∀ s : A.V, A.norm s ≤ 1 →
  (∀ a, a ∈ L → A.norm (Zck A s a) < δ') → ∀ x, x ∈ xs → T.D.norm (Zdz T s x) < δ
 | [] => ⟨[], 1, by grind, fun _ _ _ x hx => nomatch hx⟩
 | x :: xs => by
  obtain ⟨L2, d2, hd2, ih⟩ := Zdn δ hδ xs
  obtain ⟨l, hl⟩ := T.dense_tensors x (δ / 4) (Zc1 F.O (by grind)); have hl := Zdi F.O hl
  have hS := Zcq (B := B) l
  have h1S : 0 < 1 + Zbq B l := by grind
  have hp := Zde F.O (e := δ / 4) (by grind) h1S; have := Zc2 F.O (e := δ / 4) h1S
  obtain ⟨d0, hd0, hd01, hd02⟩ : ∃ d0 : F.O.R, 0 < d0 ∧ d0 ≤ δ / 4 / (1 + Zbq B l) ∧ d0 ≤ d2 := by
   rcases Zdg F.O (δ / 4 / (1 + Zbq B l)) d2 with h | h
   · exact ⟨_, hp, F.O.le_refl _, h⟩
   · exact ⟨d2, hd2, h, F.O.le_refl _⟩
  refine ⟨l.map Prod.fst ++ L2, d0, hd0, fun s hs hL y hy => ?_⟩
  rcases List.mem_cons.mp hy with hy | hy
  · subst hy
    have hb := Zam T s _ l (fun p hp => (hL p.1 (List.mem_append_left _ (List.mem_map_of_mem hp))).1)
    have h1 := Zb6 T.D (T.lmul s y) (T.lmul s (sumPure T.pure l)) (T.rmul s y)
    have h2 := Zb6 T.D (T.lmul s (sumPure T.pure l)) (T.rmul s (sumPure T.pure l)) (T.rmul s y)
    rw [← Zas] at h1; rw [← Zai] at h2
    have := Zba T hs (nsaSub T.D y (sumPure T.pure l)); have := Za7 T hs (nsaSub T.D (sumPure T.pure l) y)
    have := Zap T.D (sumPure T.pure l) y; have := Zdu F.O hd0.1 hS hd01 (F.O.le_refl _)
    clear ih hL hy; unfold Zdz at *; grind
  · exact ih s hs (fun a ha => by have := hL a (List.mem_append_right _ ha); grind) y hy
theorem Zbz (hA : HasAsympCentralIsometries A) (xs : List T.D.V) (δ : F.O.R) (hδ : 0 < δ) :
 ∃ s1 s2 : A.V, A.mul (A.star s1) s1 = A.one ∧ A.mul (A.star s2) s2 = A.one ∧
  A.mul (A.star s1) s2 = A.zero ∧ A.norm s1 ≤ 1 ∧ A.norm s2 ≤ 1 ∧
  ∀ x, x ∈ xs → T.D.norm (Zdz T s1 x) < δ ∧ T.D.norm (Zdz T s2 x) < δ := by
 obtain ⟨L, d, hd, h⟩ := Zdn T δ hδ xs
 obtain ⟨s1, s2, e1, e2, e3, n1, n2, hc⟩ := hA L d (Zc8 F.O hd)
 exact ⟨s1, s2, e1, e2, e3, n1, n2, fun x hx => ⟨h s1 n1 (fun a ha => Zdi F.O (hc a ha).1) x hx, h s2 n2 (fun a ha => Zdi F.O (hc a ha).2) x hx⟩⟩
theorem Zbv (s1 s2 : A.V) (e1 : A.mul (A.star s1) s1 = A.one) (e2 : A.mul (A.star s2) s2 = A.one)
 (e3 : A.mul (A.star s1) s2 = A.zero) (chi : T.D.V → F.K) : ¬ IsCharacter T.D chi := by
 intro h
 obtain ⟨x, hx⟩ := h.nontrivial
 have kc : ∀ {a b c : F.K}, F.add a b = F.add a c → b = c := fun {a b c} h => by
  have := congrArg (F.add (F.neg a)) h; rwa [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at this
 have kz : ∀ a : F.K, F.add a F.zero = a := fun a => by rw [F.add_comm]; exact F.zero_add a
 have km : ∀ a : F.K, F.mul a F.zero = F.zero := fun a => kc (a := F.mul a F.zero) (by rw [← F.left_distrib, F.zero_add, kz])
 have kn : ∀ {a b : F.K}, a ≠ F.zero → b ≠ F.zero → F.mul (F.conj a) b ≠ F.zero := fun {a b} ha hb h3 => by
  rcases F.mul_eq_zero _ _ h3 with h | h
  · exact ha (by rw [← F.conj_conj a, h, F.conj_zero])
  · exact hb h
 have key : ∀ a b : A.V, chi (T.D.mul (T.D.star (T.lmul a x)) (T.lmul b x)) =
  chi (T.D.mul (T.D.star x) (T.lmul (A.mul (A.star a) b) x)) := fun a b => by rw [T.lmul_star_mul, ← T.lmul_mul]
 have hu : ∀ a : A.V, A.mul (A.star a) a = A.one → chi (T.lmul a x) ≠ F.zero := fun a ha h0 => by
  have := key a a
  rw [ha, T.lmul_one, h.map_mul, h.map_star, h.map_mul, h.map_star, h0, km] at this
  exact kn hx hx this.symm
 have := key s1 s2
 have c0 : chi T.D.zero = F.zero := by have e := h.map_add T.D.zero T.D.zero; rw [T.D.zero_add] at e; exact (kc (by rw [kz]; exact e)).symm
 rw [e3, T.lmul_zero, Zak, c0, h.map_mul, h.map_star] at this
 exact kn (hu s1 e1) (hu s2 e2) this
def Zch (A : UnitalNormedStarAlg F) (s1 s2 : A.V) : Nat → A.V
 | 0 => s1
 | n+1 => A.mul s2 (Zch A s1 s2 n)
theorem Zav (s1 s2 : A.V) (e1 : A.mul (A.star s1) s1 = A.one) (e2 : A.mul (A.star s2) s2 = A.one)
 (e3 : A.mul (A.star s1) s2 = A.zero) : ∀ i j : Nat,
 A.mul (A.star (Zch A s1 s2 i)) (Zch A s1 s2 j) = if i = j then A.one else A.zero
 | 0, 0 => e1
 | 0, j+1 => by show A.mul (A.star s1) (A.mul s2 _) = _; rw [← A.mul_assoc, e3, Zat]; simp
 | i+1, 0 => by
  show A.mul (A.star (A.mul s2 _)) s1 = _
  rw [A.star_mul, A.mul_assoc, show A.mul (A.star s2) s1 = A.zero by rw [← A.star_star s1, ← A.star_mul, e3, Zah], Zak]; simp
 | i+1, j+1 => by
  show A.mul (A.star (A.mul s2 _)) (A.mul s2 _) = _
  rw [A.star_mul, A.mul_assoc, ← A.mul_assoc (A.star s2), e2, A.one_mul, Zav s1 s2 e1 e2 e3 i j]; simp
theorem Za2 (s1 s2 : A.V) (n1 : A.norm s1 ≤ 1) (n2 : A.norm s2 ≤ 1) : ∀ i, A.norm (Zch A s1 s2 i) ≤ 1
 | 0 => n1
 | i+1 => F.O.le_trans _ _ _ (Zcr A.toNormedStarAlg n2) (Za2 s1 s2 n1 n2 i)
def Zcf (d : F.O.R) : Nat → F.O.R
 | 0 => 0
 | n+1 => Zcf d n + d
theorem Zbp (d : F.O.R) : ∀ n, Zcf d n = Zcf (1 : F.O.R) n * d ∧ 0 ≤ Zcf (1 : F.O.R) n
 | 0 => by show (0 : F.O.R) = 0 * d ∧ (0 : F.O.R) ≤ 0; grind
 | n+1 => by have := Zbp d n; show Zcf d n + d = (Zcf 1 n + 1) * d ∧ 0 ≤ Zcf 1 n + 1; grind
theorem Za8 (d : F.O.R) (hd : 0 ≤ d) (n : Nat) : ∀ k, Zcf d n ≤ Zcf d (n + k)
 | 0 => F.O.le_refl _
 | k+1 => by have := Za8 d hd n k; show Zcf d n ≤ Zcf d (n + k) + d; grind
theorem Zbk (s1 s2 : A.V) (n1 : A.norm s1 ≤ 1) (n2 : A.norm s2 ≤ 1) (x : T.D.V) (d : F.O.R)
 (h1 : T.D.norm (Zdz T s1 x) ≤ d) (h2 : T.D.norm (Zdz T s2 x) ≤ d) : ∀ i, T.D.norm (Zdz T (Zch A s1 s2 i) x) ≤ Zcf d (i + 1)
 | 0 => by show T.D.norm (Zdz T s1 x) ≤ 0 + d; grind
 | i+1 => by
  have ih := Zbk s1 s2 n1 n2 x d h1 h2 i
  show T.D.norm (nsaSub T.D (T.lmul (A.mul s2 (Zch A s1 s2 i)) x) (T.rmul (A.mul s2 (Zch A s1 s2 i)) x)) ≤ Zcf d (i + 1) + d
  rw [T.lmul_mul, T.rmul_mul]
  have := Zb6 T.D (T.lmul s2 (T.lmul (Zch A s1 s2 i) x)) (T.lmul s2 (T.rmul (Zch A s1 s2 i) x)) (T.rmul (Zch A s1 s2 i) (T.rmul s2 x))
  rw [← Zas, T.lmul_rmul_comm, ← Zai] at this
  have := Zba T n2 (Zdz T (Zch A s1 s2 i) x); have := Za7 T (Za2 s1 s2 n1 n2 i) (Zdz T s2 x)
  unfold Zdz at *; grind
theorem Zci (hA : HasAsympCentralIsometries A) (x : T.D.V) (m : Nat) : ProperlyInfiniteN T.D x m := by
 intro ε he; have he := Zdo F.O he
 obtain ⟨e, hes, hen, h1, h2⟩ := T.hasApproxUnit x (ε / 4) (Zc1 F.O (by grind))
 have h1 := Zdi F.O h1; have h2 := Zdi F.O h2; have hen : T.D.norm e ≤ 1 := hen
 have hk : 0 < Zcf (F := F) 1 (m + 1) := by have := Zbp (F := F) 1 m; show 0 < Zcf 1 m + 1; grind
 have hδ := Zde F.O (e := ε / 4) (by grind) hk
 obtain ⟨s1, s2, e1, e2, e3, n1, n2, hc⟩ := Zbz T hA [x] _ hδ
 have hb : ∀ i : Nat, i < m → T.D.norm (Zdz T (Zch A s1 s2 i) x) ≤ ε / 4 := fun i hi => by
  have := Zbk T s1 s2 n1 n2 x _ (hc x (List.mem_cons_self ..)).1.1 (hc x (List.mem_cons_self ..)).2.1 i
  have hm := Za8 _ hδ.1 (i + 1) (m - i)
  rw [show i + 1 + (m - i) = m + 1 by omega] at hm
  have := Zbp (ε / 4 / Zcf 1 (m + 1)) (m + 1); have := Zc2 F.O (e := ε / 4) hk; grind
 have key : ∀ i j : Fin m, T.D.norm (nsaSub T.D (T.D.mul (T.D.star (T.lmul (Zch A s1 s2 i) e)) (T.D.mul x (T.lmul (Zch A s1 s2 j) e)))
  (T.D.mul e (T.D.mul (T.lmul (A.mul (A.star (Zch A s1 s2 i)) (Zch A s1 s2 j)) x) e))) ≤ ε / 4 := fun i j => by
  rw [T.lmul_star_mul, T.mul_lmul _ x e, ← T.lmul_mul_left, hes, ← Za0, ← Zay, T.lmul_mul, ← Zas]
  have := Zcr T.D (y := T.D.mul (T.lmul (A.star (Zch A s1 s2 i)) (nsaSub T.D (T.rmul (Zch A s1 s2 j) x) (T.lmul (Zch A s1 s2 j) x))) e) hen
  have := Zco T.D (x := T.lmul (A.star (Zch A s1 s2 i)) (nsaSub T.D (T.rmul (Zch A s1 s2 j) x) (T.lmul (Zch A s1 s2 j) x))) hen
  have := Zba T (by rw [A.norm_star]; exact Za2 s1 s2 n1 n2 i) (nsaSub T.D (T.rmul (Zch A s1 s2 j) x) (T.lmul (Zch A s1 s2 j) x))
  have := hb j j.2; have := Zap T.D (T.rmul (Zch A s1 s2 j) x) (T.lmul (Zch A s1 s2 j) x); unfold Zdz at *; grind
 refine ⟨fun i => T.lmul (Zch A s1 s2 i) e, fun i => Zc8 F.O ?_, fun i j hij => Zc8 F.O ?_⟩
 · have k := key i i
   rw [Zav s1 s2 e1 e2 e3, if_pos rfl, T.lmul_one] at k
   have := Zb6 T.D (T.D.mul e (T.D.mul x e)) (T.D.mul e x) x
   rw [← Za0] at this
   have := Zcr T.D (y := nsaSub T.D (T.D.mul x e) x) hen
   have := Zb6 T.D (T.D.mul (T.D.star (T.lmul (Zch A s1 s2 i) e)) (T.D.mul x (T.lmul (Zch A s1 s2 i) e))) (T.D.mul e (T.D.mul x e)) x
   grind
 · have k := key i j
   rw [Zav s1 s2 e1 e2 e3, if_neg (fun h => hij (Fin.ext h)), T.lmul_zero, Zat, Zak, Zaq] at k
   grind
theorem Zbm (hA : HasAsympCentralIsometries A) : IsPurelyInfinite T.D := by
 refine ⟨fun chi => ?_, fun x ε he => ?_, fun a b h => Zbh T.D a b (Zci T hA b 2) h⟩
 · obtain ⟨s1, s2, e1, e2, e3, -⟩ := Zbz T hA [] 1 (by grind); exact Zbv T s1 s2 e1 e2 e3 chi
 · obtain ⟨rs, h1, h2⟩ := Zci T hA x 2 ε he; exact ⟨rs 0, rs 1, h1 0, h1 1, h2 0 1 (by decide)⟩
theorem Zbu (x : T.D.V) : CuntzSub T.D x x := by
 intro ε he; have he := Zdo F.O he
 obtain ⟨e, hes, hen, h1, h2⟩ := T.hasApproxUnit x (ε / 4) (Zc1 F.O (by grind))
 have h1 := Zdi F.O h1; have h2 := Zdi F.O h2
 refine ⟨e, Zc8 F.O ?_⟩
 rw [hes]
 have := Zb6 T.D (T.D.mul e (T.D.mul x e)) (T.D.mul e x) x
 rw [← Za0] at this
 have := Zcr T.D (y := nsaSub T.D (T.D.mul x e) x) hen; grind
end
section
variable {F : StarField}
theorem Zau (A : UnitalNormedStarAlg F) (U : DirectedUnionSubalg A)
 (h : ∀ i : U.Idx, HasAsympCentralIsometries (U.sub i)) : HasAsympCentralIsometries A := by
 intro l ε he
 obtain ⟨i, l0, hl0⟩ := U.directed l
 obtain ⟨s1, s2, e1, e2, e3, n1, n2, hc⟩ := h i l0 ε he
 let E := U.emb i
 have m : ∀ s t, A.mul (A.star (E.fn s)) (E.fn t) = E.fn ((U.sub i).mul ((U.sub i).star s) t) := fun s t => by rw [E.map_mul, E.map_star]
 refine ⟨E.fn s1, E.fn s2, by rw [m, e1, E.map_one], by rw [m, e2, E.map_one], by rw [m, e3, E.map_zero],
  F.O.le_trans _ _ _ (E.norm_le s1) n1, F.O.le_trans _ _ _ (E.norm_le s2) n2, fun a ha => ?_⟩
 obtain ⟨a0, ha0, rfl⟩ := hl0 a ha
 have k : ∀ s, ofLt F.O ((U.sub i).norm (Zck (U.sub i) s a0)) ε → ofLt F.O (A.norm (Zck A (E.fn s) (E.fn a0))) ε := fun s h => by
  have : A.norm (Zck A (E.fn s) (E.fn a0)) ≤ (U.sub i).norm (Zck (U.sub i) s a0) := by
   unfold Zck nsaSub; rw [← E.map_mul, ← E.map_mul, ← E.map_neg, ← E.map_add]; exact E.norm_le _
  have := Zdi F.O h; exact Zc8 F.O (by grind)
 exact ⟨k s1 (hc a0 ha0).1, k s2 (hc a0 ha0).2⟩
theorem Zaz (O A0 : UnitalNormedStarAlg F) (T0 : TensorProductAlg O A0.toNormedStarAlg)
 (hO : HasAsympCentralIsometries O) (A : UnitalNormedStarAlg F) (hD : T0.D = A.toNormedStarAlg) : HasAsympCentralIsometries A := by
 obtain ⟨A1, one, one_mul, mul_one, star_one, norm_one⟩ := A
 subst hD
 intro l ε he
 obtain ⟨s1, s2, e1, e2, e3, n1, n2, hc⟩ := Zbz T0 hO l ε (Zdo F.O he)
 have m : ∀ s t, T0.D.mul (T0.D.star (T0.lmul s one)) (T0.lmul t one) = T0.lmul (O.mul (O.star s) t) one := fun s t => by
  rw [T0.lmul_star_mul, star_one, ← T0.lmul_mul, one_mul]
 have nrm : ∀ s : O.V, O.norm s ≤ 1 → T0.D.norm (T0.lmul s one) ≤ 1 := fun s hs => by
  have := Zba T0 hs one; rwa [norm_one] at this
 have c : ∀ s a, ofLt F.O (T0.D.norm (Zdz T0 s a)) ε → ofLt F.O (T0.D.norm (nsaSub T0.D (T0.D.mul (T0.lmul s one) a) (T0.D.mul a (T0.lmul s one)))) ε := fun s a => by
  rw [T0.lmul_mul_left, one_mul, T0.mul_lmul, mul_one]; exact id
 exact ⟨T0.lmul s1 one, T0.lmul s2 one, by rw [m, e1, T0.lmul_one], by rw [m, e2, T0.lmul_one], by rw [m, e3, T0.lmul_zero], nrm s1 n1, nrm s2 n2,
  fun a ha => ⟨c s1 a (Zc8 F.O (hc a ha).1), c s2 a (Zc8 F.O (hc a ha).2)⟩⟩
end
abbrev Zc6 := Nat → Nat
abbrev Zda := Zc6 → Bool
def Zcs (x : Zc6) (k v : Nat) : Zc6 := fun i => if i = k then v else x i
theorem Zbw {x : Zc6} {k v i : Nat} (h : i ≠ k) : Zcs x k v i = x i := by simp [Zcs, h]
theorem Zbd {x : Zc6} {k k' a b : Nat} (h : k ≠ k') : Zcs (Zcs x k a) k' b = Zcs (Zcs x k' b) k a := by
 funext i; by_cases h1 : i = k' <;> by_cases h2 : i = k <;> simp [Zcs, h1, h2] <;> omega
def Zcu (k : Nat) (up : Bool) (j : Nat) (f : Zda) : Zda := fun x =>
 if up then (if x k % 2 = j then f (Zcs x k (x k / 2)) else false) else f (Zcs x k (2 * x k + j))
theorem Zbi {k k' : Nat} (h : k ≠ k') (up up' : Bool) (j j' : Nat) (f : Zda) :
 Zcu k up j (Zcu k' up' j' f) = Zcu k' up' j' (Zcu k up j f) := by
 funext x
 cases up <;> cases up' <;> simp only [Zcu, Zbw h, Zbw (Ne.symm h), Zbd h, Bool.false_eq_true, if_false, if_true]
 by_cases c1 : x k % 2 = j <;> by_cases c2 : x k' % 2 = j' <;> simp [c1, c2]
theorem Zbr (k : Nat) (up : Bool) (j : Nat) (f g : Zda) :
 Zcu k up j (fun x => f x ^^ g x) = fun x => Zcu k up j f x ^^ Zcu k up j g x := by
 funext x; cases up <;> simp only [Zcu, Bool.false_eq_true, if_false, if_true] <;> by_cases hc : x k % 2 = j <;> simp [hc]
theorem Zb0 (k i j : Nat) (hi : i < 2) (f : Zda) : Zcu k false i (Zcu k true j f) = if i = j then f else fun _ => false := by
 funext x
 have e1 : (2 * x k + i) % 2 = i := by omega
 have e2 : (2 * x k + i) / 2 = x k := by omega
 have e3 : Zcs (Zcs x k (2 * x k + i)) k (x k) = x := by funext n; by_cases h : n = k <;> simp [Zcs, h]
 have e4 : Zcs x k (2 * x k + i) k = 2 * x k + i := by simp [Zcs]
 simp only [Zcu, e4, e1, e2, e3, if_true, Bool.false_eq_true, if_false]
 by_cases h : i = j <;> simp [h]
def Zb3 (T : Zda → Zda) : Prop := ∀ f g : Zda, T (fun x => f x ^^ g x) = fun x => T f x ^^ T g x
def Zb8 (N : Nat) (T : Zda → Zda) : Prop := ∀ k, N ≤ k → ∀ (up : Bool) (j : Nat) (f : Zda), T (Zcu k up j f) = Zcu k up j (T f)
abbrev Zdp : Type := {T : Zda → Zda // Zb3 T ∧ ∃ N, Zb8 N T}
theorem Zbt {T S : Zdp} (h : ∀ f x, T.1 f x = S.1 f x) : T = S := Subtype.ext (funext fun f => funext fun x => h f x)
theorem Zar {N N' : Nat} {T : Zda → Zda} (h : N ≤ N') (hT : Zb8 N T) : Zb8 N' T := fun k hk => hT k (Nat.le_trans h hk)
theorem Zad {T : Zda → Zda} (hT : Zb3 T) : T (fun _ => false) = fun _ => false := by
 have h := hT (fun _ => false) (fun _ => false)
 rw [show (fun x : Zc6 => ((fun _ : Zc6 => false) x ^^ (fun _ : Zc6 => false) x)) = fun _ => false from rfl] at h
 rw [h]; funext x; cases T (fun _ => false) x <;> rfl
def Zcz : Zdp := ⟨fun _ _ => false, fun _ _ => rfl, ⟨0, fun _ _ up j _ => by funext x; cases up <;> simp [Zcu]⟩⟩
def Zdt : Zdp := ⟨fun f => f, fun _ _ => rfl, ⟨0, fun _ _ _ _ _ => rfl⟩⟩
def Zcb (T S : Zdp) : Zdp :=
 ⟨fun f x => T.1 f x ^^ S.1 f x, fun f g => by
  funext x; simp only [T.2.1 f g, S.2.1 f g]; cases T.1 f x <;> cases T.1 g x <;> cases S.1 f x <;> cases S.1 g x <;> rfl, by
  obtain ⟨N1, h1⟩ := T.2.2; obtain ⟨N2, h2⟩ := S.2.2
  exact ⟨N1 + N2, fun k hk up j f => by
   show (fun x => T.1 (Zcu k up j f) x ^^ S.1 (Zcu k up j f) x) = Zcu k up j (fun x => T.1 f x ^^ S.1 f x)
   rw [h1 k (by omega), h2 k (by omega), Zbr]⟩⟩
def Zcj (T S : Zdp) : Zdp :=
 ⟨fun f => T.1 (S.1 f), fun f g => by
  show T.1 (S.1 (fun x => f x ^^ g x)) = fun x => T.1 (S.1 f) x ^^ T.1 (S.1 g) x; rw [S.2.1 f g, T.2.1], by
  obtain ⟨N1, h1⟩ := T.2.2; obtain ⟨N2, h2⟩ := S.2.2
  exact ⟨N1 + N2, fun k hk up j f => by show T.1 (S.1 (Zcu k up j f)) = _; rw [h2 k (by omega), h1 k (by omega)]⟩⟩
def Zcd (k : Nat) (up : Bool) (j : Nat) : Zdp :=
 ⟨Zcu k up j, Zbr k up j, ⟨k + 1, fun k' hk' up' j' f => Zbi (show k ≠ k' by omega) up up' j j' f⟩⟩
theorem Zao (a b c : Zdp) : Zcb (Zcb a b) c = Zcb a (Zcb b c) :=
 Zbt fun f x => by show ((a.1 f x ^^ b.1 f x) ^^ c.1 f x) = (a.1 f x ^^ (b.1 f x ^^ c.1 f x)); cases a.1 f x <;> cases b.1 f x <;> cases c.1 f x <;> rfl
theorem Zby (a : Zdp) : Zcb Zcz a = a := Zbt fun f x => by show (false ^^ a.1 f x) = a.1 f x; cases a.1 f x <;> rfl
theorem Za5 (a b : Zdp) : Zcb a b = Zcb b a :=
 Zbt fun f x => by show (a.1 f x ^^ b.1 f x) = (b.1 f x ^^ a.1 f x); cases a.1 f x <;> cases b.1 f x <;> rfl
theorem Zbc (a : Zdp) : Zcb a a = Zcz := Zbt fun f x => by show (a.1 f x ^^ a.1 f x) = false; cases a.1 f x <;> rfl
theorem Zaa (a b c : Zdp) : Zcj a (Zcb b c) = Zcb (Zcj a b) (Zcj a c) :=
 Zbt fun f x => by show a.1 (fun y => b.1 f y ^^ c.1 f y) x = _; rw [a.2.1]; rfl
theorem Zbo (a : Zdp) : Zcj a Zcz = Zcz := Zbt fun f x => by show a.1 (fun _ => false) x = false; rw [Zad a.2.1]
abbrev Zd1 : OrderedField where
 R := Rat
 zero := 0
 one := 1
 add := (· + ·)
 neg := (- ·)
 mul := (· * ·)
 inv := (·⁻¹)
 le := (· ≤ ·)
 zero_ne_one := by grind
 add_assoc := by grind
 zero_add := by grind
 add_comm := by grind
 add_left_neg := by grind
 mul_assoc := by grind
 one_mul := by grind
 mul_comm := by grind
 left_distrib := by grind
 mul_inv_cancel := Rat.mul_inv_cancel
 le_refl := by grind
 le_trans := by grind
 le_antisymm := by grind
 le_total := by grind
 add_le_add_left := by grind
 mul_nonneg _ _ := Rat.mul_nonneg
def Zce : Bool → Rat
 | false => 0
 | true => 1
abbrev Zc4 : StarField where
 O := Zd1
 K := Bool
 zero := false
 one := true
 add := (· ^^ ·)
 neg a := a
 mul := (· && ·)
 conj a := a
 abs := Zce
 zero_ne_one := by decide
 add_assoc := by decide
 zero_add := by decide
 add_comm := by decide
 add_left_neg := by decide
 mul_assoc := by decide
 one_mul := by decide
 mul_comm := by decide
 left_distrib := by decide
 mul_eq_zero := by decide
 conj_zero := rfl
 conj_one := rfl
 conj_add _ _ := rfl
 conj_mul _ _ := rfl
 conj_conj _ := rfl
 abs_nonneg a := by cases a <;> simp [Zce] <;> grind
 abs_zero := rfl
 abs_one := rfl
 abs_eq_zero a h := by cases a; rfl; exact absurd h (by simp [Zce])
 abs_add_le a b := by cases a <;> cases b <;> simp [Zce] <;> grind
 abs_mul a b := by cases a <;> cases b <;> simp [Zce]
 abs_conj _ := rfl
abbrev Zdh := Zdp × Zdp
def Zdw : Zdh := (Zcz, Zcz)
def Zcc (p q : Zdh) : Zdh := (Zcb p.1 q.1, Zcb p.2 q.2)
def Zcl (b : Bool) (p : Zdh) : Zdh := cond b p Zdw
def Zcg (p q : Zdh) : Zdh := (Zcj p.1 q.1, Zcj q.2 p.2)
def Zb4 (p : Zdh) : Zdh := (p.2, p.1)
noncomputable def Zdc (p : Zdh) : Rat := open Classical in if p = Zdw then 0 else 1
theorem Za1 (p : Zdh) : Zdc p ≤ 1 := by unfold Zdc; split <;> grind
theorem Zaw (p : Zdh) : 0 ≤ Zdc p := by unfold Zdc; split <;> grind
theorem Zb7 : Zdc Zdw = 0 := by simp [Zdc]
theorem Zbn (p : Zdh) : Zcc Zdw p = p := by show (Zcb Zcz _, Zcb Zcz _) = p; rw [Zby, Zby]
theorem Za6 (p : Zdh) : Zcc p p = Zdw := by show (Zcb _ _, Zcb _ _) = Zdw; rw [Zbc, Zbc]; rfl
theorem Za3 (p q : Zdh) : Zcc p q = Zcc q p := by show (Zcb _ _, Zcb _ _) = (Zcb _ _, Zcb _ _); rw [Za5 p.1, Za5 p.2]
theorem Zbl (p : Zdh) : Zcg p Zdw = Zdw := by show (Zcj p.1 Zcz, Zcj Zcz p.2) = Zdw; rw [Zbo]; rfl
theorem Zb2 (p : Zdh) : Zcg Zdw p = Zdw := by show (Zcj Zcz p.1, Zcj p.2 Zcz) = Zdw; rw [Zbo]; rfl
noncomputable def Zdb : UnitalNormedStarAlg Zc4 where
 V := Zdh
 zero := Zdw
 add := Zcc
 neg p := p
 smul := Zcl
 mul := Zcg
 star := Zb4
 norm := Zdc
 add_assoc x y z := by show (Zcb (Zcb _ _) _, Zcb (Zcb _ _) _) = (Zcb _ (Zcb _ _), Zcb _ (Zcb _ _)); rw [Zao, Zao]
 zero_add := Zbn
 add_comm := Za3
 add_left_neg := Za6
 one_smul _ := rfl
 mul_smul a b x := by cases a <;> cases b <;> rfl
 smul_add a x y := by cases a; exact (Zbn Zdw).symm; rfl
 add_smul a b x := by
  cases a <;> cases b
  · exact (Zbn Zdw).symm
  · exact (Zbn x).symm
  · exact (Za3 _ _).trans (Zbn x) |>.symm
  · exact (Za6 x).symm
 mul_assoc _ _ _ := rfl
 left_distrib x y z := by show (Zcj _ (Zcb _ _), Zcj (Zcb _ _) _) = (Zcb _ _, Zcb _ _); rw [Zaa]; rfl
 right_distrib x y z := by show (Zcj (Zcb _ _) _, Zcj _ (Zcb _ _)) = (Zcb _ _, Zcb _ _); rw [Zaa]; rfl
 smul_mul a x y := by cases a; exact Zb2 y; rfl
 mul_smul_right a x y := by cases a; exact Zbl x; rfl
 star_add _ _ := rfl
 star_smul a x := by cases a <;> rfl
 star_mul _ _ := rfl
 star_star _ := rfl
 norm_nonneg := Zaw
 norm_zero := Zb7
 norm_eq_zero x h := by unfold Zdc at h; split at h; assumption; exact absurd h (by grind)
 norm_neg _ := rfl
 norm_add_le x y := by
  show Zdc (Zcc x y) ≤ Zdc x + Zdc y
  have := Zaw x; have := Zaw y
  unfold Zdc; split <;> split <;> split <;> simp_all [Zbn] <;> grind
 norm_smul a x := by cases a; show Zdc Zdw = 0 * Zdc x; rw [Zb7]; grind; show Zdc x = 1 * Zdc x; grind
 norm_mul_le x y := by
  show Zdc (Zcg x y) ≤ Zdc x * Zdc y
  unfold Zdc; split <;> split <;> split <;> simp_all [Zb2, Zbl] <;> grind
 norm_star x := by
  show Zdc (Zb4 x) = Zdc x
  unfold Zdc; congr 1; apply propext; constructor <;> intro h <;> simp_all [Zdw, Zb4, Prod.ext_iff]
 one := (Zdt, Zdt)
 one_mul _ := rfl
 mul_one _ := rfl
 star_one := rfl
 norm_one := by
  show Zdc (Zdt, Zdt) = 1; unfold Zdc; rw [if_neg]; intro h
  have := congrFun (congrFun (congrArg Subtype.val (congrArg Prod.fst h)) (fun _ => true)) (fun _ => 0); exact Bool.noConfusion this
def Zdy : NormedStarAlg Zc4 where
 V := Bool
 zero := false
 add := (· ^^ ·)
 neg a := a
 smul := (· && ·)
 mul := (· && ·)
 star a := a
 norm := Zce
 add_assoc := by decide
 zero_add := by decide
 add_comm := by decide
 add_left_neg := by decide
 one_smul := by decide
 mul_smul := by decide
 smul_add := by decide
 add_smul := by decide
 mul_assoc := by decide
 left_distrib := by decide
 right_distrib := by decide
 smul_mul := by decide
 mul_smul_right := by decide
 star_add _ _ := rfl
 star_smul _ _ := rfl
 star_mul := by decide
 star_star _ := rfl
 norm_nonneg := Zc4.abs_nonneg
 norm_zero := rfl
 norm_eq_zero := Zc4.abs_eq_zero
 norm_neg _ := rfl
 norm_add_le := Zc4.abs_add_le
 norm_smul := Zc4.abs_mul
 norm_mul_le a b := by cases a <;> cases b <;> simp [Zce] <;> grind
 norm_star _ := rfl
noncomputable def Zdx : TensorProductAlg Zdb Zdy where
 D := Zdb.toNormedStarAlg
 pure a b := Zdb.smul b a
 lmul a x := Zdb.mul a x
 rmul a x := Zdb.mul x a
 pure_norm_le a b := by
  show Zdc (Zcl b a) ≤ Zdc a * Zce b
  have := Zaw a; cases b; show Zdc Zdw ≤ _; rw [Zb7]; simp [Zce]; show Zdc a ≤ _; simp [Zce]
 dense_tensors (x : Zdh) ε h := ⟨[(x, true)], by
  show ofLt Zd1 (Zdc (Zcc x (Zcc x Zdw))) ε
  rw [Za3 x Zdw, Zbn, Za6, Zb7]; exact h⟩
 lmul_pure a a' b := Zdb.mul_smul_right b a a'
 rmul_pure a a' b := Zdb.smul_mul b a' a
 lmul_zero := Zat Zdb.toNormedStarAlg
 lmul_one := Zdb.one_mul
 rmul_one := Zdb.mul_one
 lmul_add := Zdb.left_distrib
 rmul_add a x y := Zdb.right_distrib x y a
 lmul_neg _ _ := rfl
 rmul_neg _ _ := rfl
 lmul_mul _ _ _ := rfl
 rmul_mul _ _ _ := rfl
 lmul_rmul_comm _ _ _ := rfl
 lmul_norm_le := Zdb.norm_mul_le
 rmul_norm_le a x := by have : Zdc (Zcg x a) ≤ Zdc x * Zdc a := Zdb.norm_mul_le x a; show Zdc (Zcg x a) ≤ Zdc a * Zdc x; grind
 lmul_star_mul _ _ _ := rfl
 mul_lmul _ _ _ := rfl
 lmul_mul_left _ _ _ := rfl
 mul_rmul_right _ _ _ := rfl
 pure_sub_left a1 a2 b := (Zdb.smul_add b a1 a2).symm
 hasApproxUnit (x : Zdh) ε h := ⟨Zdb.one, rfl, by rw [Zdb.norm_one]; exact Zd1.le_refl _, by
  show ofLt Zd1 (Zdc (Zcc x x)) ε; rw [Za6, Zb7]; exact h, by show ofLt Zd1 (Zdc (Zcc x x)) ε; rw [Za6, Zb7]; exact h⟩
theorem Zca : ∀ l : List Zdh, ∃ N, ∀ p, p ∈ l → Zb8 N p.1.1 ∧ Zb8 N p.2.1
 | [] => ⟨0, fun p hp => nomatch hp⟩
 | q :: l => by
  obtain ⟨N, hN⟩ := Zca l; obtain ⟨N1, h1⟩ := q.1.2.2; obtain ⟨N2, h2⟩ := q.2.2.2
  refine ⟨N + N1 + N2, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with hp | hp
  · subst hp; exact ⟨Zar (by omega) h1, Zar (by omega) h2⟩
  · exact ⟨Zar (by omega) (hN p hp).1, Zar (by omega) (hN p hp).2⟩
def Zb9 (N j : Nat) : Zdh := (Zcd N true j, Zcd N false j)
theorem Za4 (N i j : Nat) (hi : i < 2) (hj : j < 2) :
 Zcg (Zb4 (Zb9 N i)) (Zb9 N j) = if i = j then ((Zdt, Zdt) : Zdh) else Zdw := by
 show (Zcj (Zcd N false i) (Zcd N true j), Zcj (Zcd N false j) (Zcd N true i)) = _
 have e : ∀ a b, a < 2 → Zcj (Zcd N false a) (Zcd N true b) = if a = b then Zdt else Zcz := fun a b ha => by
  by_cases h : a = b <;> simp only [h, if_true, if_false] <;> apply Zbt <;> intro f x
  · show Zcu N false b (Zcu N true b f) x = f x; rw [Zb0 N b b (by omega) f, if_pos rfl]
  · show Zcu N false a (Zcu N true b f) x = false; rw [Zb0 N a b ha f, if_neg h]
 rw [e i j hi, e j i hj]; by_cases h : i = j
 · subst h; simp
 · rw [if_neg h, if_neg (Ne.symm h), if_neg h]; rfl
theorem Zb5 : HasAsympCentralIsometries Zdb := by
 intro l ε he
 obtain ⟨N, hN⟩ := Zca l
 have o := Za4 N
 refine ⟨Zb9 N 0, Zb9 N 1, (o 0 0 (by decide) (by decide)).trans rfl, (o 1 1 (by decide) (by decide)).trans rfl,
  (o 0 1 (by decide) (by decide)).trans rfl, Za1 _, Za1 _, fun a ha => ?_⟩
 have k : ∀ j, ofLt Zc4.O (Zdc (Zcc (Zcg (Zb9 N j) a) (Zcg a (Zb9 N j)))) ε := fun j => by
  have e : Zcg (Zb9 N j) a = Zcg a (Zb9 N j) := by
   show (Zcj (Zcd N true j) a.1, Zcj a.2 (Zcd N false j)) = (Zcj a.1 (Zcd N true j), Zcj (Zcd N false j) a.2)
   congr 1 <;> apply Zbt <;> intro f x
   · exact congrFun ((hN a ha).1 N (Nat.le_refl N) true j f).symm x
   · exact congrFun ((hN a ha).2 N (Nat.le_refl N) false j f) x
  rw [e, Za6, Zb7]; exact he
 exact ⟨k 0, k 1⟩
end OMA.mo_302027_proof
open OMA.S_mo_302027 OMA.mo_302027_proof in
theorem OMA.solution : type_of% @OMA.S_mo_302027.main := by
 refine ⟨fun F A B T h chi => ?_, fun F A B T hA => ⟨Zbm T hA, Zci T hA, Zbu T, Zbe T.D⟩,
  fun F A U h => ?_, fun F O A0 A T0 hD hO => ?_, ⟨Zc4, Zdb, Zdy, Zdx, Zb5, Zbm Zdx Zb5, Zb4 (Zb9 0 0), Zb9 0 1, ?_, ?_, ?_⟩⟩
 · obtain ⟨s1, s2, e1, e2, e3, -⟩ := h; exact Zbv T s1 s2 e1 e2 e3 chi
 · have hA := Zau A U h; exact ⟨hA, fun B T => Zbm T hA⟩
 · have hA := Zaz O A0 T0 hO A hD; exact ⟨hA, fun B T => Zbm T hA⟩
 · intro h; have e := Za4 0 0 0 (by decide) (by decide)
   rw [show Zb4 (Zb9 0 0) = Zdw from h, Zb2, if_pos rfl] at e
   have := congrFun (congrFun (congrArg Subtype.val (congrArg Prod.fst e)) (fun _ => true)) (fun _ => 0); exact Bool.noConfusion this
 · intro h; have e := Za4 0 1 1 (by decide) (by decide)
   rw [show Zb9 0 1 = Zdw from h, Zbl, if_pos rfl] at e
   have := congrFun (congrFun (congrArg Subtype.val (congrArg Prod.fst e)) (fun _ => true)) (fun _ => 0); exact Bool.noConfusion this
 · exact (Za4 0 0 1 (by decide) (by decide)).trans rfl