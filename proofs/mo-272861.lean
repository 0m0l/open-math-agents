import OMAStatements.S_mo_272861

open OMA.S_mo_272861

namespace OMA.P_mo_272861

/-! ## Helpers for Pillar 1: Cartan-Mostow Polar Decomposition -/

lemma grp_inv_one (G : GroupData) : G.inv G.one = G.one := by
  have h := G.mul_one (G.inv G.one)
  rw [G.inv_mul] at h
  exact h.symm

lemma grp_mul_right_cancel (G : GroupData) {a b c : G.carrier}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  simp only [G.mul_assoc, G.mul_inv, G.mul_one] at h1
  exact h1

lemma grp_mul_left_cancel (G : GroupData) {a b c : G.carrier}
    (h : G.mul c a = G.mul c b) : a = b := by
  have h1 := congrArg (fun x => G.mul (G.inv c) x) h
  simp only [← G.mul_assoc, G.inv_mul, G.one_mul] at h1
  exact h1

lemma grp_inv_unique (G : GroupData) {a b : G.carrier} (h : G.mul a b = G.one) :
    b = G.inv a := by
  apply grp_mul_left_cancel G (c := a)
  rw [h, G.mul_inv]

lemma grp_inv_inv (G : GroupData) (a : G.carrier) : G.inv (G.inv a) = a := by
  symm
  exact grp_inv_unique G (G.inv_mul a)

lemma grp_inv_mul_rev (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  apply grp_inv_unique G
  calc
    G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))
        = G.mul a (G.mul (G.mul b (G.inv b)) (G.inv a)) := by simp only [G.mul_assoc]
    _ = G.mul a (G.mul G.one (G.inv a)) := by rw [G.mul_inv]
    _ = G.mul a (G.inv a) := by rw [G.one_mul]
    _ = G.one := G.mul_inv a

lemma theta_one (C : CartanPolarPair) : C.theta C.G.one = C.G.one := by
  have h : C.G.mul (C.theta C.G.one) (C.theta C.G.one) = C.G.mul (C.theta C.G.one) C.G.one := by
    rw [← C.theta_mul, C.G.mul_one, C.G.mul_one]
  exact grp_mul_left_cancel C.G h

lemma theta_inv (C : CartanPolarPair) (a : C.G.carrier) :
    C.theta (C.G.inv a) = C.G.inv (C.theta a) := by
  apply grp_inv_unique C.G
  rw [← C.theta_mul, C.G.mul_inv, theta_one]

lemma inK_inv (C : CartanPolarPair) {k : C.G.carrier} (hk : InK C k) :
    InK C (C.G.inv k) := by
  unfold InK at hk ⊢
  rw [theta_inv, hk]

lemma inK_mul (C : CartanPolarPair) {k1 k2 : C.G.carrier} (h1 : InK C k1) (h2 : InK C k2) :
    InK C (C.G.mul k1 k2) := by
  unfold InK at h1 h2 ⊢
  rw [C.theta_mul, h1, h2]

lemma inNormG_mul (C : CartanPolarPair) {a b : C.G.carrier}
    (ha : InNormG C a) (hb : InNormG C b) : InNormG C (C.G.mul a b) := by
  intro t ht
  constructor
  · have h1 := (hb t ht).1
    have h2 := (ha _ h1).1
    have heq : C.G.mul (C.G.mul (C.G.mul a b) t) (C.G.inv (C.G.mul a b)) =
        C.G.mul (C.G.mul a (C.G.mul (C.G.mul b t) (C.G.inv b))) (C.G.inv a) := by
      rw [grp_inv_mul_rev]
      simp only [C.G.mul_assoc]
    rw [heq]; exact h2
  · have h1 := (ha t ht).2
    have h2 := (hb _ h1).2
    have heq : C.G.mul (C.G.mul (C.G.inv (C.G.mul a b)) t) (C.G.mul a b) =
        C.G.mul (C.G.mul (C.G.inv b) (C.G.mul (C.G.mul (C.G.inv a) t) a)) b := by
      rw [grp_inv_mul_rev]
      simp only [C.G.mul_assoc]
    rw [heq]; exact h2

lemma inNormG_inv (C : CartanPolarPair) {a : C.G.carrier} (ha : InNormG C a) :
    InNormG C (C.G.inv a) := by
  intro t ht
  rw [grp_inv_inv]
  exact ⟨(ha t ht).2, (ha t ht).1⟩

lemma inNormG_theta (C : CartanPolarPair) {a : C.G.carrier} (ha : InNormG C a) :
    InNormG C (C.theta a) := by
  intro t ht
  constructor
  · have h1 := (ha (C.theta t) (C.inT_theta t ht)).1
    have h2 := C.inT_theta _ h1
    rw [C.theta_mul, C.theta_mul, theta_inv, C.theta_invol] at h2
    exact h2
  · have h1 := (ha (C.theta t) (C.inT_theta t ht)).2
    have h2 := C.inT_theta _ h1
    rw [C.theta_mul, C.theta_mul, theta_inv, C.theta_invol] at h2
    exact h2

lemma inT_inNormG (C : CartanPolarPair) {p : C.G.carrier} (hp : C.inT p) :
    InNormG C p := by
  intro t ht
  exact ⟨C.inT_mul _ _ (C.inT_mul _ _ hp ht) (C.inT_inv _ hp),
         C.inT_mul _ _ (C.inT_mul _ _ (C.inT_inv _ hp) ht) hp⟩

lemma polar_unique (C : CartanPolarPair) (k1 p1 k2 p2 : C.G.carrier)
    (hk1 : InK C k1) (hp1 : C.inP p1) (hk2 : InK C k2) (hp2 : C.inP p2)
    (h : C.G.mul k1 p1 = C.G.mul k2 p2) : k1 = k2 ∧ p1 = p2 := by
  have ht : C.G.mul k1 (C.G.inv p1) = C.G.mul k2 (C.G.inv p2) := by
    have h1 := congrArg C.theta h
    rw [C.theta_mul, C.theta_mul, hk1, hk2, C.inP_theta p1 hp1, C.inP_theta p2 hp2] at h1
    exact h1
  have hsq : C.G.mul p1 p1 = C.G.mul p2 p2 := by
    have hinv : C.G.inv (C.G.mul k1 (C.G.inv p1)) = C.G.inv (C.G.mul k2 (C.G.inv p2)) :=
      congrArg C.G.inv ht
    have hprod : C.G.mul (C.G.inv (C.G.mul k1 (C.G.inv p1))) (C.G.mul k1 p1) =
        C.G.mul (C.G.inv (C.G.mul k2 (C.G.inv p2))) (C.G.mul k2 p2) := by
      rw [hinv, h]
    simp only [grp_inv_mul_rev, grp_inv_inv, C.G.mul_assoc] at hprod
    simp only [← C.G.mul_assoc (C.G.inv k1) k1, C.G.inv_mul, C.G.one_mul] at hprod
    simp only [← C.G.mul_assoc (C.G.inv k2) k2, C.G.inv_mul, C.G.one_mul] at hprod
    exact hprod
  have hp : p1 = p2 := C.inP_sq_inj p1 p2 hp1 hp2 hsq
  subst hp
  exact ⟨grp_mul_right_cancel C.G h, rfl⟩

lemma pillar1_thm (C : CartanPolarPair) :
    (∀ k1 p1 k2 p2, InK C k1 → C.inP p1 → InK C k2 → C.inP p2 →
      C.G.mul k1 p1 = C.G.mul k2 p2 → k1 = k2 ∧ p1 = p2) ∧
    (∀ k, InNormK C k → InNormG C k) ∧
    (∀ k1 k2, InNormK C k1 → InNormK C k2 → (SameCosetTK C k1 k2 ↔ SameCosetT C k1 k2)) ∧
    (∀ n, InNormG C n → ∃ k p, InNormK C k ∧ C.inP p ∧ C.inT p ∧
      n = C.G.mul k p ∧ SameCosetT C n k) ∧
    (∀ k1 k2, InNormK C k1 → InNormK C k2 → InNormK C (C.G.mul k1 k2)) ∧
    (∀ n1 n2 k1 k2, InNormG C n1 → InNormG C n2 → InNormK C k1 → InNormK C k2 →
      SameCosetT C n1 k1 → SameCosetT C n2 k2 →
      SameCosetT C (C.G.mul n1 n2) (C.G.mul k1 k2)) := by
  refine ⟨polar_unique C, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact C.normK_preserves_T k hk.1 (fun t ht htk =>
      ⟨(hk.2 t ⟨ht, htk⟩).1.1, (hk.2 t ⟨ht, htk⟩).2.1⟩)
  · intro k1 k2 h1 h2
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, inK_mul C (inK_inv C h1.1) h2.1⟩
  · intro n hn
    obtain ⟨k, p, hk, hp, hnp⟩ := C.polar_exists n
    have htn : C.theta n = C.G.mul k (C.G.inv p) := by
      rw [hnp, C.theta_mul, hk, C.inP_theta p hp]
    have hppsq : C.G.mul p p = C.G.mul (C.G.inv (C.theta n)) n := by
      rw [htn, hnp, grp_inv_mul_rev, grp_inv_inv]
      simp only [C.G.mul_assoc]
      rw [← C.G.mul_assoc (C.G.inv k) k, C.G.inv_mul, C.G.one_mul]
    have hppNorm : InNormG C (C.G.mul p p) := by
      rw [hppsq]
      exact inNormG_mul C (inNormG_inv C (inNormG_theta C hn)) hn
    have hpT : C.inT p := C.pos_norm_in_T p hp hppNorm
    have hkEq : k = C.G.mul n (C.G.inv p) := by
      rw [hnp, C.G.mul_assoc, C.G.mul_inv, C.G.mul_one]
    have hkNormG : InNormG C k := by
      rw [hkEq]
      exact inNormG_mul C hn (inNormG_inv C (inT_inNormG C hpT))
    have hkNormK : InNormK C k := by
      refine ⟨hk, fun t ht => ⟨⟨(hkNormG t ht.1).1, ?_⟩, ⟨(hkNormG t ht.1).2, ?_⟩⟩⟩
      · unfold InK
        rw [C.theta_mul, C.theta_mul, theta_inv, hk, ht.2]
      · unfold InK
        rw [C.theta_mul, C.theta_mul, theta_inv, hk, ht.2]
    have hcos : SameCosetT C n k := by
      unfold SameCosetT
      have heq : C.G.mul (C.G.inv n) k = C.G.inv p := by
        rw [hnp, grp_inv_mul_rev, C.G.mul_assoc, C.G.inv_mul, C.G.mul_one]
      rw [heq]
      exact C.inT_inv p hpT
    exact ⟨k, p, hkNormK, hp, hpT, hnp, hcos⟩
  · intro k1 k2 h1 h2
    refine ⟨inK_mul C h1.1 h2.1, fun t ht => ?_⟩
    constructor
    · have h := (h1.2 _ (h2.2 t ht).1).1
      have heq : C.G.mul (C.G.mul (C.G.mul k1 k2) t) (C.G.inv (C.G.mul k1 k2)) =
          C.G.mul (C.G.mul k1 (C.G.mul (C.G.mul k2 t) (C.G.inv k2))) (C.G.inv k1) := by
        rw [grp_inv_mul_rev]
        simp only [C.G.mul_assoc]
      rw [heq]; exact h
    · have h := (h2.2 _ (h1.2 t ht).2).2
      have heq : C.G.mul (C.G.mul (C.G.inv (C.G.mul k1 k2)) t) (C.G.mul k1 k2) =
          C.G.mul (C.G.mul (C.G.inv k2) (C.G.mul (C.G.mul (C.G.inv k1) t) k1)) k2 := by
        rw [grp_inv_mul_rev]
        simp only [C.G.mul_assoc]
      rw [heq]; exact h
  · intro n1 n2 k1 k2 _ hn2 _ _ hc1 hc2
    unfold SameCosetT at hc1 hc2 ⊢
    have heq : C.G.mul (C.G.inv (C.G.mul n1 n2)) (C.G.mul k1 k2) =
        C.G.mul (C.G.mul (C.G.mul (C.G.inv n2) (C.G.mul (C.G.inv n1) k1)) n2)
          (C.G.mul (C.G.inv n2) k2) := by
      rw [grp_inv_mul_rev]
      simp only [C.G.mul_assoc]
      rw [← C.G.mul_assoc n2 (C.G.inv n2) k2, C.G.mul_inv, C.G.one_mul]
    rw [heq]
    exact C.inT_mul _ _ (hn2 _ hc1).2 hc2

/-! ## Helpers for Pillar 2: Compact Transfer & Reductive Retraction -/

lemma finSumQ_const {A : GradedQAlg} {d : Nat} (y : A.deg d) :
    ∀ n : Nat, finSumQ (A := A) (d := d) (fun _ : Fin n => y) = A.smul d (n : Rat) y
  | 0 => by
    change A.zero d = A.smul d (0 : Rat) y
    exact (A.zero_smul d y).symm
  | n + 1 => by
    change A.add d (finSumQ (fun _ : Fin n => y)) y = A.smul d ((n + 1 : Nat) : Rat) y
    rw [finSumQ_const y n]
    have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
      exact Rat.natCast_add n 1
    rw [hcast, A.add_smul, A.one_smul]

lemma finSumQ_congr {A : GradedQAlg} {d n : Nat} (f g : Fin n → A.deg d)
    (h : ∀ i, f i = g i) : finSumQ f = finSumQ g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A.add d (finSumQ _) (f _) = A.add d (finSumQ _) (g _)
    rw [ih _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h]

lemma nat_cast_ne_zero_rat {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have : n = 0 := by
    have h1 := congrArg (fun q : Rat => q.num) h
    have h2 : (n : Int) = 0 := by simpa using h1
    omega
  omega

lemma pillar2_thm (D : CompactTransferData) :
    (∀ d x1 x2, D.rhoK.toFun d x1 = D.rhoK.toFun d x2 → x1 = x2) ∧
    (∀ d (y : D.HBTK.deg d), (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y) ∧
    (∀ R : ReductiveRetraction D,
      (∀ d x1 x2, R.rhoG.toFun d x1 = R.rhoG.toFun d x2 → x1 = x2) ∧
      (∀ d (y : R.HBT.deg d), (∃ x, R.rhoG.toFun d x = y) ↔ IsWInvariant R.actG y)) := by
  have hne : (D.WK.card : Rat) ≠ 0 := nat_cast_ne_zero_rat D.WK.card_pos
  have hinjK : ∀ d x1 x2, D.rhoK.toFun d x1 = D.rhoK.toFun d x2 → x1 = x2 := by
    intro d x1 x2 h
    have ht := congrArg (D.tau d) h
    rw [D.tau_rho, D.tau_rho] at ht
    have hs := congrArg (D.HBK.smul d (D.WK.card : Rat)⁻¹) ht
    rw [← D.HBK.smul_mul, ← D.HBK.smul_mul, Rat.inv_mul_cancel _ hne,
        D.HBK.one_smul, D.HBK.one_smul] at hs
    exact hs
  have hsurjK : ∀ d (y : D.HBTK.deg d), (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y := by
    intro d y
    constructor
    · rintro ⟨x, rfl⟩
      exact D.rho_inv d x
    · intro hy
      refine ⟨D.HBK.smul d (D.WK.card : Rat)⁻¹ (D.tau d y), ?_⟩
      rw [D.rhoK.map_smul, D.rho_tau]
      rw [finSumQ_congr _ (fun _ => y) hy, finSumQ_const]
      rw [← D.HBTK.smul_mul, Rat.inv_mul_cancel _ hne, D.HBTK.one_smul]
  refine ⟨hinjK, hsurjK, ?_⟩
  intro R
  constructor
  · intro d x1 x2 h
    have h1 := congrArg (R.alphaT.toFun d) h
    rw [R.comm_sq, R.comm_sq] at h1
    have h2 := hinjK d _ _ h1
    have h3 := congrArg (R.alphaGInv.toFun d) h2
    rw [R.alphaG_left, R.alphaG_left] at h3
    exact h3
  · intro d y
    constructor
    · rintro ⟨x, rfl⟩ w
      have h1 : R.alphaT.toFun d (R.actG.act d w (R.rhoG.toFun d x)) =
          R.alphaT.toFun d (R.rhoG.toFun d x) := by
        rw [← R.isoW_right w, R.alphaT_equiv, R.comm_sq, D.rho_inv]
      have h2 := congrArg (R.alphaTInv.toFun d) h1
      rw [R.alphaT_left, R.alphaT_left] at h2
      exact h2
    · intro hy
      have hyK : IsWInvariant D.actK (R.alphaT.toFun d y) := by
        intro w
        rw [← R.alphaT_equiv, hy (R.isoW w)]
      obtain ⟨xK, hxK⟩ := (hsurjK d (R.alphaT.toFun d y)).2 hyK
      refine ⟨R.alphaGInv.toFun d xK, ?_⟩
      have h1 : R.alphaT.toFun d (R.rhoG.toFun d (R.alphaGInv.toFun d xK)) =
          R.alphaT.toFun d y := by
        rw [R.comm_sq, R.alphaG_right, hxK]
      have h2 := congrArg (R.alphaTInv.toFun d) h1
      rw [R.alphaT_left, R.alphaT_left] at h2
      exact h2

/-! ## Helpers for Pillar 3a: `GL_2` Monomial CartanPolarPair -/

lemma monom2_ext {a b : Monom2} (hs : a.swap = b.swap) (h1 : a.d1 = b.d1) (h2 : a.d2 = b.d2) :
    a = b := by
  cases a; cases b
  cases hs; cases h1; cases h2
  rfl

lemma monom2_mul_assoc (a b c : Monom2) :
    monom2Mul (monom2Mul a b) c = monom2Mul a (monom2Mul b c) := by
  apply monom2_ext
  · simp [monom2Mul]
  · simp [monom2Mul]; cases a.swap <;> cases b.swap <;> simp [Rat.mul_assoc]
  · simp [monom2Mul]; cases a.swap <;> cases b.swap <;> simp [Rat.mul_assoc]

lemma monom2_one_mul (a : Monom2) : monom2Mul monom2One a = a := by
  apply monom2_ext <;> simp [monom2Mul, monom2One]

lemma monom2_mul_one (a : Monom2) : monom2Mul a monom2One = a := by
  apply monom2_ext <;> simp [monom2Mul, monom2One]

lemma monom2_inv_mul (a : Monom2) : monom2Mul (monom2Inv a) a = monom2One := by
  apply monom2_ext
  · simp [monom2Mul, monom2Inv, monom2One]
  · simp [monom2Mul, monom2Inv, monom2One]
    by_cases hs : a.swap = true <;> simp [hs, Rat.inv_mul_cancel, a.d1_ne, a.d2_ne]
  · simp [monom2Mul, monom2Inv, monom2One]
    by_cases hs : a.swap = true <;> simp [hs, Rat.inv_mul_cancel, a.d1_ne, a.d2_ne]

lemma monom2_mul_inv (a : Monom2) : monom2Mul a (monom2Inv a) = monom2One := by
  apply monom2_ext
  · simp [monom2Mul, monom2Inv, monom2One]
  · simp [monom2Mul, monom2Inv, monom2One]
    cases hs : a.swap <;> simp [Rat.mul_inv_cancel, a.d1_ne, a.d2_ne]
  · simp [monom2Mul, monom2Inv, monom2One]
    cases hs : a.swap <;> simp [Rat.mul_inv_cancel, a.d1_ne, a.d2_ne]

def monom2GroupData : GroupData where
  carrier := Monom2
  one := monom2One
  mul := monom2Mul
  inv := monom2Inv
  mul_assoc := monom2_mul_assoc
  one_mul := monom2_one_mul
  mul_one := monom2_mul_one
  inv_mul := monom2_inv_mul
  mul_inv := monom2_mul_inv

lemma rat_inv_inv (q : Rat) : q⁻¹⁻¹ = q := Rat.inv_inv q

lemma rat_mul_inv_rev (a b : Rat) : (a * b)⁻¹ = b⁻¹ * a⁻¹ := Rat.inv_mul_rev a b

lemma rat_inv_one : (1 : Rat)⁻¹ = 1 :=
  Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1)

lemma rat_inv_neg_one : (-1 : Rat)⁻¹ = -1 :=
  Rat.inv_eq_of_mul_eq_one (by rw [Rat.neg_mul, Rat.mul_neg, Rat.one_mul, Rat.neg_neg])

lemma rat_pos_sq_inj {p q : Rat} (hp : 0 < p) (hq : 0 < q) (h : p * p = q * q) : p = q := by
  by_cases hlt : p < q
  · have h1 : p * p < p * q := Rat.mul_lt_mul_of_pos_left hlt hp
    have h2 : p * q < q * q := Rat.mul_lt_mul_of_pos_right hlt hq
    have hle : p * p ≤ p * q := Rat.le_of_lt h1
    have hgt : ¬ q * q ≤ p * q := (Rat.lt_iff_le_and_not_ge.mp h2).2
    rw [h] at hle
    exact absurd hle hgt
  · by_cases hgt : q < p
    · have h1 : q * q < q * p := Rat.mul_lt_mul_of_pos_left hgt hq
      have h2 : q * p < p * p := Rat.mul_lt_mul_of_pos_right hgt hp
      have hle : q * q ≤ q * p := Rat.le_of_lt h1
      have hng : ¬ p * p ≤ q * p := (Rat.lt_iff_le_and_not_ge.mp h2).2
      rw [← h] at hle
      exact absurd hle hng
    · exact Rat.le_antisymm (Rat.not_lt.mp hgt) (Rat.not_lt.mp hlt)

def ratSign (q : Rat) : Rat := if 0 < q then 1 else -1

def ratAbs (q : Rat) : Rat := if 0 < q then q else -q

lemma ratSign_ne (q : Rat) : ratSign q ≠ 0 := by
  unfold ratSign; split <;> decide

lemma ratSign_inv (q : Rat) : (ratSign q)⁻¹ = ratSign q := by
  unfold ratSign
  split
  · exact rat_inv_one
  · exact rat_inv_neg_one

lemma ratAbs_pos {q : Rat} (hq : q ≠ 0) : 0 < ratAbs q := by
  unfold ratAbs
  split
  · assumption
  · rename_i h
    have hle : q ≤ 0 := Rat.not_lt.mp h
    have hlt : q < 0 := Rat.lt_of_le_of_ne hle hq
    have hneg := Rat.neg_lt_neg hlt
    rw [Rat.neg_zero] at hneg
    exact hneg

lemma ratAbs_ne {q : Rat} (hq : q ≠ 0) : ratAbs q ≠ 0 := by
  intro hz
  have := ratAbs_pos hq
  rw [hz] at this
  exact Rat.lt_irrefl this

lemma ratSign_mul_ratAbs (q : Rat) : ratSign q * ratAbs q = q := by
  unfold ratSign ratAbs
  split
  · exact Rat.one_mul q
  · simp [Rat.neg_mul, Rat.one_mul]

def monom2CartanPair : CartanPolarPair where
  G := monom2GroupData
  theta := monom2Theta
  theta_mul := by
    intro a b
    apply monom2_ext
    · rfl
    · dsimp only [monom2GroupData, monom2Theta, monom2Mul]
      cases a.swap <;> simp [rat_mul_inv_rev, Rat.mul_comm]
    · dsimp only [monom2GroupData, monom2Theta, monom2Mul]
      cases a.swap <;> simp [rat_mul_inv_rev, Rat.mul_comm]
  theta_invol := by
    intro a
    apply monom2_ext
    · rfl
    · simp [monom2Theta, rat_inv_inv]
    · simp [monom2Theta, rat_inv_inv]
  inP := fun a => a.swap = false ∧ 0 < a.d1 ∧ 0 < a.d2
  inP_one := by
    refine ⟨rfl, ?_, ?_⟩ <;> decide
  inP_theta := by
    intro p hp
    apply monom2_ext
    · rfl
    · simp [monom2Theta, monom2Inv, monom2GroupData, hp.1]
    · simp [monom2Theta, monom2Inv, monom2GroupData, hp.1]
  inP_sq_inj := by
    intro p q hp hq hsq
    have hs : p.swap = q.swap := by rw [hp.1, hq.1]
    have h1 : p.d1 * p.d1 = q.d1 * q.d1 := by
      have := congrArg Monom2.d1 hsq
      simp [monom2GroupData, monom2Mul, hp.1, hq.1] at this
      exact this
    have h2 : p.d2 * p.d2 = q.d2 * q.d2 := by
      have := congrArg Monom2.d2 hsq
      simp [monom2GroupData, monom2Mul, hp.1, hq.1] at this
      exact this
    exact monom2_ext hs (rat_pos_sq_inj hp.2.1 hq.2.1 h1) (rat_pos_sq_inj hp.2.2 hq.2.2 h2)
  polar_exists := by
    intro g
    refine ⟨⟨g.swap, ratSign g.d1, ratSign g.d2, ratSign_ne _, ratSign_ne _⟩,
      ⟨false, if g.swap then ratAbs g.d2 else ratAbs g.d1,
        if g.swap then ratAbs g.d1 else ratAbs g.d2,
        by cases g.swap <;> simp [ratAbs_ne g.d1_ne, ratAbs_ne g.d2_ne],
        by cases g.swap <;> simp [ratAbs_ne g.d1_ne, ratAbs_ne g.d2_ne]⟩, ?_, ?_, ?_⟩
    · apply monom2_ext
      · rfl
      · simp [monom2Theta, ratSign_inv]
      · simp [monom2Theta, ratSign_inv]
    · refine ⟨rfl, ?_, ?_⟩
      · cases g.swap <;> simp [ratAbs_pos g.d1_ne, ratAbs_pos g.d2_ne]
      · cases g.swap <;> simp [ratAbs_pos g.d1_ne, ratAbs_pos g.d2_ne]
    · apply monom2_ext
      · simp [monom2GroupData, monom2Mul]
      · cases g.swap <;> simp [monom2GroupData, monom2Mul, ratSign_mul_ratAbs]
      · cases g.swap <;> simp [monom2GroupData, monom2Mul, ratSign_mul_ratAbs]
  inT := fun a => a.swap = false
  inT_one := rfl
  inT_mul := by
    intro a b ha hb
    simp [monom2GroupData, monom2Mul, ha, hb]
  inT_inv := by
    intro a ha
    simp [monom2GroupData, monom2Inv, ha]
  inT_theta := by
    intro t ht
    simp [monom2Theta, ht]
  normK_preserves_T := by
    intro k _ _ t ht
    constructor
    · simp [monom2GroupData, monom2Mul, monom2Inv, ht]
    · simp [monom2GroupData, monom2Mul, monom2Inv, ht]
  pos_norm_in_T := by
    intro p hp _
    exact hp.1

lemma pillar3a_thm :
    ∃ C : CartanPolarPair,
      C.G.carrier = Monom2 ∧
      ∃ h : C.G.carrier = Monom2,
        (∀ a, h ▸ C.theta (h.symm ▸ a) = monom2Theta a) ∧
        (∀ a b, h ▸ C.G.mul (h.symm ▸ a) (h.symm ▸ b) = monom2Mul a b) ∧
        (∀ a, h ▸ C.G.inv (h.symm ▸ a) = monom2Inv a) ∧
        (h ▸ C.G.one = monom2One) ∧
        InNormK C (h.symm ▸ monom2Swap) ∧
        ¬ C.inT (h.symm ▸ monom2Swap) := by
  refine ⟨monom2CartanPair, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · refine ⟨?_, fun t ht => ?_⟩
    · apply monom2_ext <;> simp [monom2CartanPair, monom2Theta, monom2Swap, rat_inv_one]
    · have hs : monom2CartanPair.theta monom2Swap = monom2Swap := by
        apply monom2_ext <;> simp [monom2CartanPair, monom2Theta, monom2Swap, rat_inv_one]
      have hts : t.swap = false := ht.1
      constructor
      · refine ⟨by simp [monom2CartanPair, monom2GroupData, monom2Mul, monom2Inv, monom2Swap, hts], ?_⟩
        unfold InK at ht ⊢
        rw [monom2CartanPair.theta_mul, monom2CartanPair.theta_mul,
            theta_inv monom2CartanPair, hs, ht.2]
      · refine ⟨by simp [monom2CartanPair, monom2GroupData, monom2Mul, monom2Inv, monom2Swap, hts], ?_⟩
        unfold InK at ht ⊢
        rw [monom2CartanPair.theta_mul, monom2CartanPair.theta_mul,
            theta_inv monom2CartanPair, hs, ht.2]
  · intro h
    simp [monom2CartanPair, monom2Swap] at h

/-! ## Helpers for Pillar 3b: `finSumRat`, `HomogPoly2`, and `chernSplit` -/

lemma finSumRat_zero {n : Nat} : finSumRat (fun _ : Fin n => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finSumRat (fun _ : Fin n => (0 : Rat)) + 0 = 0
    rw [ih, Rat.zero_add]

lemma finSumRat_congr {n : Nat} (f g : Fin n → Rat) (h : ∀ i, f i = g i) :
    finSumRat f = finSumRat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finSumRat _ + f _ = finSumRat _ + g _
    rw [ih _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h]

lemma finSumRat_add {n : Nat} (f g : Fin n → Rat) :
    finSumRat (fun i => f i + g i) = finSumRat f + finSumRat g := by
  induction n with
  | zero => simp [finSumRat, Rat.add_zero]
  | succ n ih =>
    change finSumRat _ + (f _ + g _) = (finSumRat _ + f _) + (finSumRat _ + g _)
    rw [ih]
    have hmid : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (b + d) := by
      intro a b c d
      rw [Rat.add_assoc a b (c + d), Rat.add_assoc a c (b + d)]
      congr 1
      rw [← Rat.add_assoc b c d, Rat.add_comm b c, Rat.add_assoc c b d]
    exact hmid _ _ _ _

lemma finSumRat_mul_left {n : Nat} (c : Rat) (f : Fin n → Rat) :
    finSumRat (fun i => c * f i) = c * finSumRat f := by
  induction n with
  | zero => simp [finSumRat]
  | succ n ih =>
    change finSumRat _ + c * f _ = c * (finSumRat _ + f _)
    rw [ih, Rat.mul_add]

lemma finSumRat_rev {n : Nat} (f : Fin n → Rat) :
    finSumRat (fun i : Fin n => f ⟨n - 1 - i.val, by omega⟩) = finSumRat f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : ∀ (g : Fin (n + 1) → Rat),
        finSumRat g = g ⟨0, Nat.zero_lt_succ n⟩ +
          finSumRat (fun i : Fin n => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      intro g
      clear ih f
      induction n with
      | zero => simp [finSumRat, Rat.zero_add, Rat.add_zero]
      | succ m ihm =>
        change finSumRat (fun i : Fin (m + 1) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
            g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
          g ⟨0, Nat.zero_lt_succ (m + 1)⟩ +
            (finSumRat (fun i : Fin m => g ⟨i.val + 1, by omega⟩) +
              g ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
        rw [ihm (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Rat.add_assoc]
    rw [hsplit]
    change f ⟨n + 1 - 1 - 0, by omega⟩ +
        finSumRat (fun i : Fin n => f ⟨n + 1 - 1 - (i.val + 1), by omega⟩) =
      finSumRat (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩
    have h1 : finSumRat (fun i : Fin n => f ⟨n + 1 - 1 - (i.val + 1), by omega⟩) =
        finSumRat (fun i : Fin n => f ⟨n - 1 - i.val, by omega⟩) :=
      finSumRat_congr _ _ (fun i => by congr 1; exact Fin.ext (by dsimp only; omega))
    rw [h1, ih (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have h2 : f ⟨n + 1 - 1 - 0, by omega⟩ = f ⟨n, Nat.lt_succ_self n⟩ := rfl
    rw [h2, Rat.add_comm]

lemma finSumRat_single {n : Nat} (k : Fin n) (v : Rat) :
    finSumRat (fun i : Fin n => if i = k then v else 0) = v := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    change finSumRat (fun i : Fin n => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = k then v else 0) +
        (if (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = k then v else 0) = v
    by_cases hk : k.val = n
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk_eq
      rw [if_pos rfl]
      have hz : finSumRat (fun i : Fin n => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then v else 0) = 0 := by
        rw [finSumRat_congr _ (fun _ => 0) (fun i => by
          rw [if_neg]; intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        exact finSumRat_zero
      rw [hz, Rat.zero_add]
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h; exact hk (congrArg Fin.val h).symm
      rw [if_neg hne, Rat.add_zero]
      have hlt : k.val < n := by omega
      rw [finSumRat_congr _ (fun i : Fin n => if i = ⟨k.val, hlt⟩ then v else 0) (fun i => by
        by_cases he : i.val = k.val
        · rw [if_pos (Fin.ext he), if_pos (Fin.ext he)]
        · rw [if_neg (fun h => he (congrArg Fin.val h)), if_neg (fun h => he (congrArg Fin.val h))])]
      exact ih ⟨k.val, hlt⟩

lemma poly2Swap_invol {d : Nat} (f : HomogPoly2 d) : poly2Swap (poly2Swap f) = f := by
  funext i
  change f ⟨d - (d - i.val), by omega⟩ = f i
  congr 1; exact Fin.ext (by dsimp only; omega)

lemma poly2Swap_mul {d1 d2 : Nat} (f : HomogPoly2 d1) (g : HomogPoly2 d2) :
    poly2Swap (poly2Mul f g) = poly2Mul (poly2Swap f) (poly2Swap g) := by
  funext k
  change finSumRat (fun i : Fin (d1 + 1) =>
      if h : i.val ≤ d1 + d2 - k.val ∧ d1 + d2 - k.val - i.val < d2 + 1 then
        f i * g ⟨d1 + d2 - k.val - i.val, h.2⟩
      else 0) =
    finSumRat (fun i : Fin (d1 + 1) =>
      if h : i.val ≤ k.val ∧ k.val - i.val < d2 + 1 then
        f ⟨d1 - i.val, by omega⟩ * g ⟨d2 - (k.val - i.val), by omega⟩
      else 0)
  rw [← finSumRat_rev (fun i : Fin (d1 + 1) =>
      if h : i.val ≤ d1 + d2 - k.val ∧ d1 + d2 - k.val - i.val < d2 + 1 then
        f i * g ⟨d1 + d2 - k.val - i.val, h.2⟩
      else 0)]
  apply finSumRat_congr
  intro i
  have hi : d1 + 1 - 1 - i.val = d1 - i.val := by omega
  by_cases h : i.val ≤ k.val ∧ k.val - i.val < d2 + 1
  · have h' : d1 + 1 - 1 - i.val ≤ d1 + d2 - k.val ∧
        d1 + d2 - k.val - (d1 + 1 - 1 - i.val) < d2 + 1 := by omega
    rw [dif_pos h', dif_pos h]
    have hlhs : f ⟨d1 + 1 - 1 - i.val, by omega⟩ = f ⟨d1 - i.val, by omega⟩ := rfl
    have hrhs : g ⟨d1 + d2 - k.val - (⟨d1 + 1 - 1 - i.val, by omega⟩ : Fin (d1 + 1)).val, h'.2⟩ =
        g ⟨d2 - (k.val - i.val), by omega⟩ := by
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hlhs, hrhs]
  · have h' : ¬(d1 + 1 - 1 - i.val ≤ d1 + d2 - k.val ∧
        d1 + d2 - k.val - (d1 + 1 - 1 - i.val) < d2 + 1) := by omega
    rw [dif_neg h', dif_neg h]

lemma poly2Swap_C1 : poly2Swap poly2C1 = poly2C1 := rfl

lemma poly2Swap_C2 : poly2Swap poly2C2 = poly2C2 := by
  funext i
  change (if 2 - i.val = 1 then (1 : Rat) else 0) = (if i.val = 1 then 1 else 0)
  by_cases h : i.val = 1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

lemma poly2Swap_C1Pow (a : Nat) : poly2Swap (poly2C1Pow a) = poly2C1Pow a := by
  induction a with
  | zero =>
    funext i; rfl
  | succ a ih =>
    change poly2Swap (poly2Mul (poly2C1Pow a) poly2C1) = poly2Mul (poly2C1Pow a) poly2C1
    rw [poly2Swap_mul, ih, poly2Swap_C1]

lemma poly2Swap_chernMonom (a b : Nat) :
    poly2Swap (poly2ChernMonom a b) = poly2ChernMonom a b := by
  induction b with
  | zero => exact poly2Swap_C1Pow a
  | succ b ih =>
    change poly2Swap (poly2Mul (poly2ChernMonom a b) poly2C2) =
      poly2Mul (poly2ChernMonom a b) poly2C2
    rw [poly2Swap_mul, ih, poly2Swap_C2]

lemma poly2Swap_chernBasis (d : Nat) (j : Fin (d / 2 + 1)) :
    poly2Swap (chernBasisInPoly2 d j) = chernBasisInPoly2 d j := by
  funext i
  have h := congrFun (poly2Swap_chernMonom (d - 2 * j.val) j.val) ⟨i.val, by omega⟩
  change poly2ChernMonom (d - 2 * j.val) j.val ⟨d - i.val, by omega⟩ =
    poly2ChernMonom (d - 2 * j.val) j.val ⟨i.val, by omega⟩
  have heq : (⟨d - 2 * j.val + 2 * j.val - i.val, by omega⟩ : Fin (d - 2 * j.val + 2 * j.val + 1)) =
      ⟨d - i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
  change poly2ChernMonom (d - 2 * j.val) j.val ⟨d - 2 * j.val + 2 * j.val - i.val, by omega⟩ =
    poly2ChernMonom (d - 2 * j.val) j.val ⟨i.val, by omega⟩ at h
  rw [heq] at h
  exact h

lemma poly2Swap_chernSplit (d : Nat) (p : ChernPoly2 d) :
    poly2Swap (chernSplit d p) = chernSplit d p := by
  funext i
  change finSumRat (fun j => p j * chernBasisInPoly2 d j ⟨d - i.val, by omega⟩) =
    finSumRat (fun j => p j * chernBasisInPoly2 d j i)
  apply finSumRat_congr
  intro j
  congr 1
  exact congrFun (poly2Swap_chernBasis d j) i

lemma poly2MulC2_eval {d : Nat} (f : HomogPoly2 d) (k : Fin (d + 2 + 1)) :
    poly2MulC2 f k =
      if h : 1 ≤ k.val ∧ k.val - 1 < d + 1 then f ⟨k.val - 1, h.2⟩ else 0 := by
  change finSumRat (fun i : Fin (d + 1) =>
      if h : i.val ≤ k.val ∧ k.val - i.val < 3 then
        f i * (if k.val - i.val = 1 then (1 : Rat) else 0)
      else 0) = _
  by_cases h : 1 ≤ k.val ∧ k.val - 1 < d + 1
  · rw [dif_pos h]
    rw [finSumRat_congr _ (fun i : Fin (d + 1) => if i = ⟨k.val - 1, h.2⟩ then f ⟨k.val - 1, h.2⟩ else 0) (fun i => by
      by_cases hi : i.val = k.val - 1
      · have heq : i = ⟨k.val - 1, h.2⟩ := Fin.ext hi
        rw [if_pos heq, dif_pos (by omega), if_pos (by omega), Rat.mul_one, heq]
      · have hne : i ≠ ⟨k.val - 1, h.2⟩ := fun he => hi (congrArg Fin.val he)
        rw [if_neg hne]
        by_cases hcond : i.val ≤ k.val ∧ k.val - i.val < 3
        · rw [dif_pos hcond, if_neg (by omega), Rat.mul_zero]
        · rw [dif_neg hcond])]
    exact finSumRat_single ⟨k.val - 1, h.2⟩ (f ⟨k.val - 1, h.2⟩)
  · rw [dif_neg h]
    rw [finSumRat_congr _ (fun _ => (0 : Rat)) (fun i => by
      by_cases hcond : i.val ≤ k.val ∧ k.val - i.val < 3
      · rw [dif_pos hcond, if_neg (by omega), Rat.mul_zero]
      · rw [dif_neg hcond])]
    exact finSumRat_zero

lemma poly2C1Pow_zero (a : Nat) : poly2C1Pow a ⟨0, Nat.zero_lt_succ a⟩ = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change finSumRat (fun i : Fin (a + 1) =>
      if h : i.val ≤ 0 ∧ 0 - i.val < 2 then poly2C1Pow a i * (1 : Rat) else 0) = 1
    rw [finSumRat_congr _ (fun i : Fin (a + 1) => if i = ⟨0, Nat.zero_lt_succ a⟩ then (1 : Rat) else 0) (fun i => by
      by_cases hi : i.val = 0
      · have heq : i = ⟨0, Nat.zero_lt_succ a⟩ := Fin.ext hi
        rw [if_pos heq, dif_pos (by omega), heq, ih, Rat.mul_one]
      · have hne : i ≠ ⟨0, Nat.zero_lt_succ a⟩ := fun he => hi (congrArg Fin.val he)
        rw [if_neg hne, dif_neg (by omega)])]
    exact finSumRat_single ⟨0, Nat.zero_lt_succ a⟩ 1

lemma poly2ChernMonom_lt (a b : Nat) (k : Fin (a + 2 * b + 1)) (hk : k.val < b) :
    poly2ChernMonom a b k = 0 := by
  induction b with
  | zero => omega
  | succ b ih =>
    change poly2MulC2 (poly2ChernMonom a b) k = 0
    rw [poly2MulC2_eval]
    by_cases h : 1 ≤ k.val ∧ k.val - 1 < a + 2 * b + 1
    · rw [dif_pos h]
      exact ih ⟨k.val - 1, h.2⟩ (by dsimp only; omega)
    · rw [dif_neg h]

lemma poly2ChernMonom_diag (a b : Nat) :
    poly2ChernMonom a b ⟨b, by omega⟩ = 1 := by
  induction b with
  | zero => exact poly2C1Pow_zero a
  | succ b ih =>
    change poly2MulC2 (poly2ChernMonom a b) ⟨b + 1, by omega⟩ = 1
    rw [poly2MulC2_eval, dif_pos (by dsimp only; omega)]
    exact ih

lemma chernBasis_lt (d : Nat) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)) (h : i.val < j.val) :
    chernBasisInPoly2 d j i = 0 :=
  poly2ChernMonom_lt (d - 2 * j.val) j.val ⟨i.val, by omega⟩ h

lemma chernBasis_diag (d : Nat) (j : Fin (d / 2 + 1)) :
    chernBasisInPoly2 d j ⟨j.val, by omega⟩ = 1 :=
  poly2ChernMonom_diag (d - 2 * j.val) j.val

lemma chernSplit_eval_zero_of_lt (d : Nat) (p : ChernPoly2 d) (k : Nat) (hk : k < d / 2 + 1)
    (hp : ∀ j : Fin (d / 2 + 1), j.val < k → p j = 0) :
    chernSplit d p ⟨k, by omega⟩ = p ⟨k, hk⟩ := by
  change finSumRat (fun j : Fin (d / 2 + 1) => p j * chernBasisInPoly2 d j ⟨k, by omega⟩) = p ⟨k, hk⟩
  rw [finSumRat_congr _ (fun j : Fin (d / 2 + 1) => if j = ⟨k, hk⟩ then p ⟨k, hk⟩ else 0) (fun j => by
    by_cases hj : j.val = k
    · have heq : j = ⟨k, hk⟩ := Fin.ext hj
      rw [if_pos heq, heq, chernBasis_diag, Rat.mul_one]
    · have hne : j ≠ ⟨k, hk⟩ := fun he => hj (congrArg Fin.val he)
      rw [if_neg hne]
      by_cases hlt : j.val < k
      · rw [hp j hlt, Rat.zero_mul]
      · rw [chernBasis_lt d j ⟨k, by omega⟩ (by dsimp only; omega), Rat.mul_zero])]
  exact finSumRat_single ⟨k, hk⟩ (p ⟨k, hk⟩)

lemma chernSplit_add (d : Nat) (p q : ChernPoly2 d) :
    chernSplit d (fun j => p j + q j) = fun i => chernSplit d p i + chernSplit d q i := by
  funext i
  change finSumRat (fun j => (p j + q j) * chernBasisInPoly2 d j i) =
    finSumRat (fun j => p j * chernBasisInPoly2 d j i) +
      finSumRat (fun j => q j * chernBasisInPoly2 d j i)
  rw [← finSumRat_add]
  apply finSumRat_congr
  intro j
  exact Rat.add_mul (p j) (q j) (chernBasisInPoly2 d j i)

lemma chernSplit_single (d : Nat) (k : Fin (d / 2 + 1)) (c : Rat) (i : Fin (d + 1)) :
    chernSplit d (fun j => if j = k then c else 0) i = c * chernBasisInPoly2 d k i := by
  change finSumRat (fun j => (if j = k then c else 0) * chernBasisInPoly2 d j i) = _
  rw [finSumRat_congr _ (fun j => if j = k then c * chernBasisInPoly2 d k i else 0) (fun j => by
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj])]
  exact finSumRat_single k (c * chernBasisInPoly2 d k i)

lemma chernSplit_injective (d : Nat) (p1 p2 : ChernPoly2 d)
    (h : chernSplit d p1 = chernSplit d p2) : p1 = p2 := by
  have hzero : ∀ (q : ChernPoly2 d), (∀ i, chernSplit d q i = 0) → ∀ j, q j = 0 := by
    intro q hq j
    have hind : ∀ n : Nat, ∀ j' : Fin (d / 2 + 1), j'.val < n → q j' = 0 := by
      intro n
      induction n with
      | zero => intro _ hlt; omega
      | succ n ih =>
        intro j' hlt
        by_cases hjn : j'.val < n
        · exact ih j' hjn
        · have heq : j'.val = n := by omega
          have hn_lt : n < d / 2 + 1 := by omega
          have h1 := chernSplit_eval_zero_of_lt d q n hn_lt ih
          rw [hq ⟨n, by omega⟩] at h1
          have : j' = ⟨n, hn_lt⟩ := Fin.ext heq
          rw [this, ← h1]
    exact hind (d / 2 + 1) j j.isLt
  have hdiff : ∀ i, chernSplit d (fun j => p1 j + -p2 j) i = 0 := by
    intro i
    rw [chernSplit_add]
    have hneg : chernSplit d (fun j => -p2 j) i = -chernSplit d p2 i := by
      change finSumRat (fun j => (-p2 j) * chernBasisInPoly2 d j i) =
        -finSumRat (fun j => p2 j * chernBasisInPoly2 d j i)
      have := finSumRat_mul_left (-1 : Rat) (fun j => p2 j * chernBasisInPoly2 d j i)
      rw [Rat.neg_mul, Rat.one_mul] at this
      rw [← this]
      apply finSumRat_congr
      intro j
      rw [Rat.neg_mul, Rat.neg_mul, Rat.one_mul]
    dsimp only
    rw [hneg, congrFun h i, Rat.add_neg_cancel]
  funext j
  have h0 := hzero _ hdiff j
  have h1 := congrArg (· + p2 j) h0
  rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero, Rat.zero_add] at h1
  exact h1

lemma rat_add_sub_cancel (a b : Rat) : (a + -b) + b = a := by
  rw [Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

lemma chernSplit_surj_step (d : Nat) (f : HomogPoly2 d) (hf : poly2Swap f = f) :
    ∀ k : Nat, k ≤ d / 2 + 1 →
      ∃ p : ChernPoly2 d, ∀ i : Fin (d + 1), i.val < k → chernSplit d p i = f i := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun _ hi => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hp⟩ := ih (by omega)
    have hk_lt : k < d / 2 + 1 := by omega
    let idx : Fin (d + 1) := ⟨k, by omega⟩
    let c : Rat := f idx + -chernSplit d p idx
    let p' : ChernPoly2 d := fun j => p j + (if j = ⟨k, hk_lt⟩ then c else 0)
    refine ⟨p', fun i hi => ?_⟩
    have hsum : chernSplit d p' i = chernSplit d p i + c * chernBasisInPoly2 d ⟨k, hk_lt⟩ i := by
      rw [chernSplit_add]
      dsimp only
      rw [chernSplit_single]
    rw [hsum]
    by_cases hik : i.val < k
    · rw [chernBasis_lt d ⟨k, hk_lt⟩ i hik, Rat.mul_zero, Rat.add_zero, hp i hik]
    · have hieq : i = idx := Fin.ext (by change i.val = k; omega)
      rw [hieq]
      change chernSplit d p idx + c * chernBasisInPoly2 d ⟨k, hk_lt⟩ ⟨k, by omega⟩ = f idx
      rw [chernBasis_diag, Rat.mul_one, Rat.add_comm]
      exact rat_add_sub_cancel (f idx) (chernSplit d p idx)

lemma pillar3b_thm (d : Nat) :
    (∀ p1 p2 : ChernPoly2 d, chernSplit d p1 = chernSplit d p2 → p1 = p2) ∧
    (∀ f : HomogPoly2 d, (∃ p : ChernPoly2 d, chernSplit d p = f) ↔ poly2Swap f = f) := by
  refine ⟨chernSplit_injective d, fun f => ?_⟩
  constructor
  · rintro ⟨p, rfl⟩
    exact poly2Swap_chernSplit d p
  · intro hf
    obtain ⟨p, hp⟩ := chernSplit_surj_step d f hf (d / 2 + 1) (Nat.le_refl _)
    refine ⟨p, ?_⟩
    funext i
    by_cases hi : i.val < d / 2 + 1
    · exact hp i hi
    · have hsym_f := congrFun hf i
      have hsym_p := congrFun (poly2Swap_chernSplit d p) i
      change chernSplit d p ⟨d - i.val, by omega⟩ = chernSplit d p i at hsym_p
      change f ⟨d - i.val, by omega⟩ = f i at hsym_f
      rw [← hsym_p, ← hsym_f]
      exact hp ⟨d - i.val, by omega⟩ (by change d - i.val < d / 2 + 1; omega)

/-! ## Helpers for Pillar 3c: Concrete `CompactTransferData` and `ReductiveRetraction` -/

def fin2Grp : FinGrp where
  card := 2
  card_pos := by decide
  one := ⟨0, by decide⟩
  mul := fun a b => ⟨(a.val + b.val) % 2, by omega⟩
  inv := fun a => a
  mul_assoc := by
    intro a b c
    apply Fin.ext
    dsimp only
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    omega
  one_mul := by
    intro a; apply Fin.ext; dsimp only; have ha := a.isLt; omega
  mul_one := by
    intro a; apply Fin.ext; dsimp only; have ha := a.isLt; omega
  inv_mul := by
    intro a; apply Fin.ext; dsimp only; have ha := a.isLt; omega
  mul_inv := by
    intro a; apply Fin.ext; dsimp only; have ha := a.isLt; omega

def homogPoly2Alg : GradedQAlg where
  deg := HomogPoly2
  zero := fun _ _ => 0
  add := fun _ f g i => f i + g i
  neg := fun _ f i => -f i
  smul := fun _ q f i => q * f i
  one := fun _ => 1
  mul := poly2Mul
  add_comm := fun _ x y => funext fun i => Rat.add_comm (x i) (y i)
  add_assoc := fun _ x y z => funext fun i => Rat.add_assoc (x i) (y i) (z i)
  zero_add := fun _ x => funext fun i => Rat.zero_add (x i)
  add_neg_cancel := fun _ x => funext fun i => Rat.add_neg_cancel (x i)
  smul_add := fun _ q x y => funext fun i => Rat.mul_add q (x i) (y i)
  add_smul := fun _ q r x => funext fun i => Rat.add_mul q r (x i)
  smul_mul := fun _ q r x => funext fun i => Rat.mul_assoc q r (x i)
  one_smul := fun _ x => funext fun i => Rat.one_mul (x i)
  zero_smul := fun _ x => funext fun i => Rat.zero_mul (x i)

def symPoly2Alg : GradedQAlg where
  deg := fun d => { f : HomogPoly2 d // poly2Swap f = f }
  zero := fun _ => ⟨fun _ => 0, rfl⟩
  add := fun _ f g => ⟨fun i => f.val i + g.val i, by
    funext i
    change poly2Swap f.val i + poly2Swap g.val i = f.val i + g.val i
    rw [congrFun f.property i, congrFun g.property i]⟩
  neg := fun _ f => ⟨fun i => -f.val i, by
    funext i
    change -poly2Swap f.val i = -f.val i
    rw [congrFun f.property i]⟩
  smul := fun _ q f => ⟨fun i => q * f.val i, by
    funext i
    change q * poly2Swap f.val i = q * f.val i
    rw [congrFun f.property i]⟩
  one := ⟨fun _ => 1, rfl⟩
  mul := fun f g => ⟨poly2Mul f.val g.val, by
    rw [poly2Swap_mul, f.property, g.property]⟩
  add_comm := fun _ x y => Subtype.ext (funext fun i => Rat.add_comm (x.val i) (y.val i))
  add_assoc := fun _ x y z => Subtype.ext (funext fun i => Rat.add_assoc (x.val i) (y.val i) (z.val i))
  zero_add := fun _ x => Subtype.ext (funext fun i => Rat.zero_add (x.val i))
  add_neg_cancel := fun _ x => Subtype.ext (funext fun i => Rat.add_neg_cancel (x.val i))
  smul_add := fun _ q x y => Subtype.ext (funext fun i => Rat.mul_add q (x.val i) (y.val i))
  add_smul := fun _ q r x => Subtype.ext (funext fun i => Rat.add_mul q r (x.val i))
  smul_mul := fun _ q r x => Subtype.ext (funext fun i => Rat.mul_assoc q r (x.val i))
  one_smul := fun _ x => Subtype.ext (funext fun i => Rat.one_mul (x.val i))
  zero_smul := fun _ x => Subtype.ext (funext fun i => Rat.zero_mul (x.val i))

def s2Action : GradedWAction fin2Grp homogPoly2Alg where
  act := fun _ w f => if w.val = 0 then f else poly2Swap f
  act_one := fun _ _ => rfl
  act_mul := by
    intro d w1 w2 f
    have h1 : w1.val < 2 := w1.isLt
    have h2 : w2.val < 2 := w2.isLt
    by_cases hw1 : w1.val = 0 <;> by_cases hw2 : w2.val = 0
    · simp only [fin2Grp, hw1, hw2, ↓reduceIte]
    · have hw2' : w2.val = 1 := by omega
      simp only [fin2Grp, hw1, hw2', ↓reduceIte]
    · have hw1' : w1.val = 1 := by omega
      simp only [fin2Grp, hw1', hw2, ↓reduceIte]
    · have hw1' : w1.val = 1 := by omega
      have hw2' : w2.val = 1 := by omega
      simp only [fin2Grp, hw1', hw2', ↓reduceIte]
      exact (poly2Swap_invol f).symm
  act_add := by
    intro d w x y
    by_cases hw : w.val = 0
    · simp [hw]
    · simp [hw]; rfl
  act_smul := by
    intro d w q x
    by_cases hw : w.val = 0
    · simp [hw]
    · simp [hw]; rfl
  act_zero := by
    intro d w
    by_cases hw : w.val = 0
    · simp [hw]
    · simp [hw]; rfl

def symInclHom : GradedQAlgHom symPoly2Alg homogPoly2Alg where
  toFun := fun _ f => f.val
  map_zero := fun _ => rfl
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl

def gl2TransferData : CompactTransferData where
  WK := fin2Grp
  HBK := symPoly2Alg
  HBTK := homogPoly2Alg
  actK := s2Action
  rhoK := symInclHom
  tau := fun _ y => ⟨fun i => y i + poly2Swap y i, by
    funext i
    change y ⟨_, _⟩ + poly2Swap y ⟨_, _⟩ = y i + poly2Swap y i
    have h1 : y ⟨_, _⟩ = poly2Swap y i := rfl
    have h2 : poly2Swap y ⟨_, _⟩ = y i := congrFun (poly2Swap_invol y) i
    rw [h1, h2, Rat.add_comm]⟩
  tau_smul := by
    intro d q y
    apply Subtype.ext
    funext i
    exact (Rat.mul_add q (y i) (poly2Swap y i)).symm
  tau_rho := by
    intro d x
    apply Subtype.ext
    funext i
    change x.val i + poly2Swap x.val i = (2 : Rat) * x.val i
    rw [congrFun x.property i]
    have h2 : (2 : Rat) = 1 + 1 := by
      exact Rat.natCast_add 1 1
    rw [h2, Rat.add_mul, Rat.one_mul]
  rho_tau := by
    intro d y
    funext i
    change y i + poly2Swap y i = (0 + y i) + poly2Swap y i
    rw [Rat.zero_add]
  rho_inv := by
    intro d x w
    by_cases hw : w.val = 0
    · simp only [s2Action, symInclHom, hw, ↓reduceIte]; rfl
    · simp only [s2Action, symInclHom, hw, ↓reduceIte]; exact x.property

def idHom (A : GradedQAlg) : GradedQAlgHom A A where
  toFun := fun _ x => x
  map_zero := fun _ => rfl
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl

def gl2Retraction : ReductiveRetraction gl2TransferData where
  WG := fin2Grp
  HBG := symPoly2Alg
  HBT := homogPoly2Alg
  actG := s2Action
  rhoG := symInclHom
  isoW := id
  isoWInv := id
  isoW_left := fun _ => rfl
  isoW_right := fun _ => rfl
  alphaG := idHom symPoly2Alg
  alphaGInv := idHom symPoly2Alg
  alphaG_left := fun _ _ => rfl
  alphaG_right := fun _ _ => rfl
  alphaT := idHom homogPoly2Alg
  alphaTInv := idHom homogPoly2Alg
  alphaT_left := fun _ _ => rfl
  alphaT_right := fun _ _ => rfl
  comm_sq := fun _ _ => rfl
  alphaT_equiv := fun _ _ _ => rfl

end OMA.P_mo_272861

theorem OMA.solution : type_of% @OMA.S_mo_272861.main :=
  ⟨OMA.P_mo_272861.pillar1_thm,
   OMA.P_mo_272861.pillar2_thm,
   OMA.P_mo_272861.pillar3a_thm,
   OMA.P_mo_272861.pillar3b_thm,
   ⟨OMA.P_mo_272861.gl2TransferData, OMA.P_mo_272861.gl2Retraction, rfl, rfl, rfl⟩⟩
