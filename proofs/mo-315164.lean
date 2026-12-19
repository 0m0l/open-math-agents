import OMAStatements.S_mo_315164
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_315164.Pf
open OMA.S_mo_315164

instance instRZero (R : CommRingData) : Zero R.Carrier := ⟨R.zero⟩
instance instROne (R : CommRingData) : One R.Carrier := ⟨R.one⟩
instance instRAdd (R : CommRingData) : Add R.Carrier := ⟨R.add⟩
instance instRMul (R : CommRingData) : Mul R.Carrier := ⟨R.mul⟩
instance instRNeg (R : CommRingData) : Neg R.Carrier := ⟨R.neg⟩

instance instCR (R : CommRingData) : CommRing R.Carrier :=
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun x => by rw [show -x + x = R.add x (R.neg x) from R.add_comm _ _]; exact R.add_neg x)
    R.mul_assoc R.mul_comm R.one_mul R.mul_add

instance instMZero {R : CommRingData} (M : RMod R) : Zero M.Carrier := ⟨M.zero⟩
instance instMAdd {R : CommRingData} (M : RMod R) : Add M.Carrier := ⟨M.add⟩
instance instMNeg {R : CommRingData} (M : RMod R) : Neg M.Carrier := ⟨M.neg⟩
instance instMSMul {R : CommRingData} (M : RMod R) : SMul R.Carrier M.Carrier := ⟨M.smul⟩

instance instACG {R : CommRingData} (M : RMod R) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := fun x => by
    show M.add x M.zero = x
    rw [M.add_comm]; exact M.zero_add x
  add_comm := M.add_comm
  neg_add_cancel := fun x => by
    show M.add (M.neg x) x = M.zero
    rw [M.add_comm]; exact M.add_neg x
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instMod {R : CommRingData} (M : RMod R) : Module R.Carrier M.Carrier :=
  Module.ofMinimalAxioms M.smul_add M.add_smul M.mul_smul M.one_smul

example (R : CommRingData) (M : RMod R) (r : R.Carrier) (x y : M.Carrier) :
    r • (x - y) = r • x - r • y := by rw [smul_sub]

theorem modFinSum_eq {R : CommRingData} (M : RMod R) :
    ∀ {n : Nat} (f : Fin n → M.Carrier), modFinSum M f = ∑ i, f i
  | 0, f => by simp [modFinSum]; rfl
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← modFinSum_eq M (fun i => f i.succ)]
    rfl

theorem signSmul_eq {R : CommRingData} (M : RMod R) (b : Bool) (x : M.Carrier) :
    signSmul M b x = if b then -x else x := rfl

theorem signSmul_xor {R : CommRingData} (M : RMod R) (a b : Bool) (x : M.Carrier) :
    signSmul M (xor a b) x = signSmul M a (signSmul M b x) := by
  cases a <;> cases b <;> simp [signSmul_eq]

theorem signSmul_neg {R : CommRingData} (M : RMod R) (a : Bool) (x : M.Carrier) :
    signSmul M a (-x) = - signSmul M a x := by
  cases a <;> simp [signSmul_eq]

theorem signSmul_add {R : CommRingData} (M : RMod R) (a : Bool) (x y : M.Carrier) :
    signSmul M a (x + y) = signSmul M a x + signSmul M a y := by
  cases a <;> simp [signSmul_eq]; abel

theorem signSmul_zero {R : CommRingData} (M : RMod R) (a : Bool) :
    signSmul M a 0 = 0 := by
  cases a <;> simp [signSmul_eq]

theorem signSmul_smul {R : CommRingData} (M : RMod R) (a : Bool) (r : R.Carrier) (x : M.Carrier) :
    signSmul M a (r • x) = r • signSmul M a x := by
  cases a <;> simp [signSmul_eq]

theorem signSmul_sum {R : CommRingData} (M : RMod R) (a : Bool) {ι : Type} (s : Finset ι)
    (g : ι → M.Carrier) : signSmul M a (∑ i ∈ s, g i) = ∑ i ∈ s, signSmul M a (g i) := by
  cases a <;> simp [signSmul_eq]

theorem HomInput.ext' {R : CommRingData} {L : PosGradedLieSuperAlg R} (x y : HomInput L)
    (hd : x.deg = y.deg) (hp : x.par = y.par) (hv : x.val = y.val) : x = y := by
  cases x; cases y; simp only at hd hp hv; subst hd hp hv; rfl

/-! Bool-valued xor folding -/

theorem boolFinXor_false : ∀ {n : Nat}, boolFinXor (fun _ : Fin n => false) = false
  | 0 => rfl
  | n + 1 => by simp [boolFinXor, boolFinXor_false]

theorem boolFinXor_prefix_succ : ∀ {n : Nat} (g : Fin n → Bool) (i : Nat) (hi : i < n),
    boolFinXor (fun k : Fin n => if k.val < i + 1 then g k else false) =
      xor (boolFinXor (fun k : Fin n => if k.val < i then g k else false)) (g ⟨i, hi⟩)
  | 0, g, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, g, 0, hi => by
    simp only [boolFinXor, Fin.val_zero, Nat.lt_irrefl, if_false, Fin.val_succ]
    simp only [show ∀ k : Nat, (k + 1 < 0 + 1) = False from fun k => by simp,
      show ∀ k : Nat, (k + 1 < 0) = False from fun k => by simp, if_false, boolFinXor_false]
    simp
  | n + 1, g, i + 1, hi => by
    simp only [boolFinXor, Fin.val_zero, Fin.val_succ]
    have := boolFinXor_prefix_succ (fun k : Fin n => g k.succ) i (by omega)
    simp only [Nat.add_lt_add_iff_right] at this ⊢
    rw [this]
    simp only [show (0 : Nat) < i + 1 + 1 from by omega, show (0 : Nat) < i + 1 from by omega,
      if_true]
    rw [Bool.xor_assoc]
    rfl

theorem prefixPar_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) : prefixPar xs 0 = false := by
  unfold prefixPar
  simp [boolFinXor_false]

theorem prefixPar_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Nat) (hi : i < n) :
    prefixPar xs (i + 1) = xor (prefixPar xs i) (xs ⟨i, hi⟩).par :=
  boolFinXor_prefix_succ (fun k => (xs k).par) i hi

theorem fcongr {α : Type} {n : Nat} (xs : Fin n → α) {a b : Fin n} (h : a.val = b.val) :
    xs a = xs b := by rw [Fin.ext h]

theorem finSwapAdj_val {α : Type} {n : Nat} (xs : Fin n → α) (a : Nat) (ha : a + 1 < n) (k : Fin n) :
    finSwapAdj xs a ha k =
      xs ⟨if k.val = a then a + 1 else if k.val = a + 1 then a else k.val, by split_ifs <;> omega⟩ := by
  unfold finSwapAdj
  split_ifs <;> exact fcongr xs (by simp_all)

theorem finRemove_val {α : Type} {n : Nat} (i : Fin (n + 1)) (xs : Fin (n + 1) → α) (k : Fin n) :
    finRemove i xs k = xs ⟨if k.val < i.val then k.val else k.val + 1, by split_ifs <;> omega⟩ := by
  unfold finRemove finSkip
  split_ifs <;> rfl

theorem prefixPar_swap_eq {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) :
    ∀ k, k ≤ n → k ≠ a + 1 → prefixPar (finSwapAdj xs a ha) k = prefixPar xs k := by
  have h1 : ∀ k, k ≤ a → prefixPar (finSwapAdj xs a ha) k = prefixPar xs k := by
    intro k hk
    induction k with
    | zero => rw [prefixPar_zero, prefixPar_zero]
    | succ k ih =>
      rw [prefixPar_succ _ k (by omega), prefixPar_succ _ k (by omega), ih (by omega),
        finSwapAdj_val]
      congr 3
      simp only [Fin.mk.injEq]; split_ifs <;> omega
  have h2 : ∀ j, a + 2 + j ≤ n →
      prefixPar (finSwapAdj xs a ha) (a + 2 + j) = prefixPar xs (a + 2 + j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [show a + 2 + 0 = (a + 1) + 1 by omega, prefixPar_succ _ _ ha, prefixPar_succ _ _ ha,
        prefixPar_succ _ _ (by omega), prefixPar_succ _ _ (by omega), h1 a le_rfl,
        finSwapAdj_val, finSwapAdj_val]
      simp only [if_true, show a + 1 ≠ a by omega, if_false]
      cases (xs ⟨a, by omega⟩).par <;> cases (xs ⟨a + 1, ha⟩).par <;> simp
    | succ j ih =>
      intro hj
      rw [show a + 2 + (j + 1) = (a + 2 + j) + 1 by omega, prefixPar_succ _ _ (by omega),
        prefixPar_succ _ _ (by omega), ih (by omega), finSwapAdj_val]
      congr 3
      simp only [Fin.mk.injEq]; split_ifs <;> omega
  intro k hkn hk
  by_cases hka : k ≤ a
  · exact h1 k hka
  · obtain ⟨j, rfl⟩ : ∃ j, k = a + 2 + j := ⟨k - (a + 2), by omega⟩
    exact h2 j hkn

theorem prefixPar_swap_mid {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (a : Nat) (ha : a + 1 < n) :
    prefixPar (finSwapAdj xs a ha) (a + 1) = xor (prefixPar xs a) (xs ⟨a + 1, ha⟩).par := by
  rw [prefixPar_succ _ _ (by omega), prefixPar_swap_eq xs a ha a (by omega) (by omega),
    finSwapAdj_val]
  simp

theorem fin_F1 {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1) :
    finRemove ⟨a + 1, ha⟩ (finSwapAdj xs a ha) = finRemove ⟨a, by omega⟩ xs := by
  funext k
  simp only [finRemove_val, finSwapAdj_val]
  apply fcongr; simp only; split_ifs <;> omega

theorem fin_F2 {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1) :
    finRemove ⟨a, by omega⟩ (finSwapAdj xs a ha) = finRemove ⟨a + 1, ha⟩ xs := by
  funext k
  simp only [finRemove_val, finSwapAdj_val]
  apply fcongr; simp only; split_ifs <;> omega

theorem fin_F3 {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1)
    (i : Fin (n + 1)) (hi : i.val < a) :
    finRemove i (finSwapAdj xs a ha) = finSwapAdj (finRemove i xs) (a - 1) (by omega) := by
  funext k
  simp only [finRemove_val, finSwapAdj_val]
  apply fcongr; simp only; split_ifs <;> omega

theorem fin_F4 {α : Type} {n : Nat} (xs : Fin (n + 1) → α) (a : Nat) (ha : a + 1 < n + 1)
    (i : Fin (n + 1)) (hi : a + 1 < i.val) :
    finRemove i (finSwapAdj xs a ha) = finSwapAdj (finRemove i xs) a (by omega) := by
  funext k
  simp only [finRemove_val, finSwapAdj_val]
  apply fcongr; simp only; split_ifs <;> omega

/-! Bracket linearity -/

section Br
variable {R : CommRingData} (L : PosGradedLieSuperAlg R)

theorem br_add_right (x y z : L.mod.Carrier) : L.bracket x (y + z) = L.bracket x y + L.bracket x z :=
  L.bracket_add_right x y z

theorem br_add_left (x y z : L.mod.Carrier) : L.bracket (x + y) z = L.bracket x z + L.bracket y z :=
  L.bracket_add_left x y z

theorem br_zero_right (x : L.mod.Carrier) : L.bracket x 0 = 0 := by
  have := L.bracket_smul_right 0 x 0
  have h0 : ∀ y : L.mod.Carrier, (0 : R.Carrier) • y = 0 := fun y => zero_smul _ y
  have e1 : L.mod.smul 0 (0 : L.mod.Carrier) = 0 := h0 0
  have e2 : L.mod.smul 0 (L.bracket x 0) = 0 := h0 _
  rw [e1, e2] at this; exact this

theorem br_zero_left (x : L.mod.Carrier) : L.bracket 0 x = 0 := by
  have := L.bracket_smul_left 0 0 x
  have h0 : ∀ y : L.mod.Carrier, (0 : R.Carrier) • y = 0 := fun y => zero_smul _ y
  have e1 : L.mod.smul 0 (0 : L.mod.Carrier) = 0 := h0 0
  have e2 : L.mod.smul 0 (L.bracket 0 x) = 0 := h0 _
  rw [e1, e2] at this; exact this

theorem br_neg_right (x y : L.mod.Carrier) : L.bracket x (-y) = - L.bracket x y := by
  have := br_add_right L x y (-y)
  rw [add_neg_cancel, br_zero_right] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem br_neg_left (x y : L.mod.Carrier) : L.bracket (-x) y = - L.bracket x y := by
  have := br_add_left L x (-x) y
  rw [add_neg_cancel, br_zero_left] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem br_sign_right (b : Bool) (x y : L.mod.Carrier) :
    L.bracket x (signSmul L.mod b y) = signSmul L.mod b (L.bracket x y) := by
  cases b <;> simp [signSmul_eq, br_neg_right]

theorem br_sum_right (x : L.mod.Carrier) {ι : Type} (s : Finset ι) (g : ι → L.mod.Carrier) :
    L.bracket x (∑ i ∈ s, g i) = ∑ i ∈ s, L.bracket x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [br_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, br_add_right, ih]

end Br

def SwapProp {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f : (Fin n → HomInput L) → M.Carrier) : Prop :=
  ∀ (xs : Fin n → HomInput L) (i : Nat) (hi : i + 1 < n),
    f (finSwapAdj xs i hi) =
      signSmul M (xor true ((xs ⟨i, Nat.lt_of_succ_lt hi⟩).par && (xs ⟨i + 1, hi⟩).par)) (f xs)

theorem dAdj_swap {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : SwapProp L L.mod f) :
    SwapProp L L.mod (dAdjRaw L f) := by
  intro xs a ha
  unfold dAdjRaw
  rw [modFinSum_eq, modFinSum_eq, signSmul_sum,
    ← Equiv.sum_comp (Equiv.swap (⟨a, by omega⟩ : Fin (n + 1)) ⟨a + 1, ha⟩)]
  apply Finset.sum_congr rfl
  intro i _
  have hmod : ((a + 1) % 2 == 1) = !(a % 2 == 1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
      simp [Nat.add_mod, h]
  rcases lt_trichotomy i.val a with hi | hi | hi
  · -- i < a
    have he : Equiv.swap (⟨a, by omega⟩ : Fin (n + 1)) ⟨a + 1, ha⟩ i = i := by
      apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> rw [Fin.ext_iff] at h <;> simp at h <;> omega
    have e1 : finSwapAdj xs a ha i = xs i := by
      rw [finSwapAdj_val]; apply fcongr; simp only; split_ifs <;> omega
    rw [he, fin_F3 xs a ha i hi, hf, br_sign_right, ← signSmul_xor, ← signSmul_xor, e1]
    congr 1
    have e2 : prefixPar (finSwapAdj xs a ha) i.val = prefixPar xs i.val :=
      prefixPar_swap_eq xs a ha i.val (by omega) (by omega)
    have e3 : finRemove i xs ⟨a - 1, by omega⟩ = xs ⟨a, by omega⟩ := by
      rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega
    have e4 : finRemove i xs ⟨a - 1 + 1, by omega⟩ = xs ⟨a + 1, ha⟩ := by
      rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega
    unfold pullSignBool
    rw [e1, e2, e3, e4]
    cases (i.val % 2 == 1) <;> cases ((xs i).par && prefixPar xs i.val) <;>
      cases (xs ⟨a, by omega⟩).par <;> cases (xs ⟨a + 1, ha⟩).par <;> rfl
  · -- i = a
    have hi' : i = ⟨a, by omega⟩ := Fin.ext hi
    rw [hi']
    rw [Equiv.swap_apply_left, fin_F1]
    have e1 : finSwapAdj xs a ha ⟨a + 1, ha⟩ = xs ⟨a, by omega⟩ := by
      rw [finSwapAdj_val]; apply fcongr; simp
    rw [e1, ← signSmul_xor]
    congr 1
    unfold pullSignBool
    rw [e1, prefixPar_swap_mid]
    simp only
    rw [hmod]
    cases (a % 2 == 1) <;> cases prefixPar xs a <;>
      cases (xs ⟨a, by omega⟩).par <;> cases (xs ⟨a + 1, ha⟩).par <;> rfl
  · rcases Nat.lt_or_ge (a + 1) i.val with hi2 | hi2
    · -- i > a + 1
      have he : Equiv.swap (⟨a, by omega⟩ : Fin (n + 1)) ⟨a + 1, ha⟩ i = i := by
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> rw [Fin.ext_iff] at h <;> simp at h <;> omega
      have e1 : finSwapAdj xs a ha i = xs i := by
        rw [finSwapAdj_val]; apply fcongr; simp only; split_ifs <;> omega
      rw [he, fin_F4 xs a ha i hi2, hf, br_sign_right, ← signSmul_xor, ← signSmul_xor, e1]
      congr 1
      have e2 : prefixPar (finSwapAdj xs a ha) i.val = prefixPar xs i.val :=
        prefixPar_swap_eq xs a ha i.val (by omega) (by omega)
      have e3 : finRemove i xs ⟨a, by omega⟩ = xs ⟨a, by omega⟩ := by
        rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega
      have e4 : finRemove i xs ⟨a + 1, by omega⟩ = xs ⟨a + 1, ha⟩ := by
        rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega
      unfold pullSignBool
      rw [e1, e2, e3, e4]
      cases (i.val % 2 == 1) <;> cases ((xs i).par && prefixPar xs i.val) <;>
        cases (xs ⟨a, by omega⟩).par <;> cases (xs ⟨a + 1, ha⟩).par <;> rfl
    · -- i = a + 1
      have hi' : i = ⟨a + 1, ha⟩ := Fin.ext (by simp only; omega)
      rw [hi']
      rw [Equiv.swap_apply_right, fin_F2]
      have e1 : finSwapAdj xs a ha ⟨a, by omega⟩ = xs ⟨a + 1, ha⟩ := by
        rw [finSwapAdj_val]; apply fcongr; simp
      rw [e1, ← signSmul_xor]
      congr 1
      unfold pullSignBool
      rw [e1, prefixPar_swap_eq xs a ha a (by omega) (by omega),
        prefixPar_succ xs a (by omega)]
      simp only
      rw [hmod]
      cases (a % 2 == 1) <;> cases prefixPar xs a <;>
        cases (xs ⟨a, by omega⟩).par <;> cases (xs ⟨a + 1, ha⟩).par <;> rfl

/-! Linearity relations -/

def SamePar {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs ys : Fin n → HomInput L) : Prop := ∀ k, (xs k).par = (ys k).par

theorem prefixPar_samePar {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {xs ys : Fin n → HomInput L} (h : SamePar xs ys) (i : Nat) : prefixPar xs i = prefixPar ys i := by
  unfold prefixPar; congr 1; funext k; rw [h k]

theorem pullSign_samePar {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {xs ys : Fin n → HomInput L} (h : SamePar xs ys) (i : Fin n) :
    pullSignBool xs i = pullSignBool ys i := by
  unfold pullSignBool; rw [h i, prefixPar_samePar h]

theorem samePar_remove {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {xs ys : Fin (n + 1) → HomInput L} (h : SamePar xs ys) (i : Fin (n + 1)) :
    SamePar (finRemove i xs) (finRemove i ys) := fun k => h _

theorem pullPair_samePar {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {xs ys : Fin (n + 1) → HomInput L} (h : SamePar xs ys) (i : Fin (n + 1)) (j : Fin n) :
    pullPairSignBool xs i j = pullPairSignBool ys i j := by
  unfold pullPairSignBool
  rw [pullSign_samePar h, pullSign_samePar (samePar_remove h i)]

structure AddRel {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (j : Fin n)
    (xs xs1 xs2 : Fin n → HomInput L) : Prop where
  off1 : ∀ k, k ≠ j → xs1 k = xs k
  off2 : ∀ k, k ≠ j → xs2 k = xs k
  deg1 : (xs1 j).deg = (xs j).deg
  deg2 : (xs2 j).deg = (xs j).deg
  par1 : (xs1 j).par = (xs j).par
  par2 : (xs2 j).par = (xs j).par
  val : (xs j).val = (xs1 j).val + (xs2 j).val

structure SmulRel {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (j : Fin n)
    (r : R.Carrier) (xs xs1 : Fin n → HomInput L) : Prop where
  off1 : ∀ k, k ≠ j → xs1 k = xs k
  deg1 : (xs1 j).deg = (xs j).deg
  par1 : (xs1 j).par = (xs j).par
  val : (xs j).val = r • (xs1 j).val

theorem AddRel.sp1 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} {j : Fin n}
    {xs xs1 xs2 : Fin n → HomInput L} (h : AddRel j xs xs1 xs2) : SamePar xs1 xs := by
  intro k; by_cases hk : k = j
  · subst hk; exact h.par1
  · rw [h.off1 k hk]

theorem AddRel.sp2 {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} {j : Fin n}
    {xs xs1 xs2 : Fin n → HomInput L} (h : AddRel j xs xs1 xs2) : SamePar xs2 xs := by
  intro k; by_cases hk : k = j
  · subst hk; exact h.par2
  · rw [h.off2 k hk]

theorem SmulRel.sp {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} {j : Fin n}
    {r : R.Carrier} {xs xs1 : Fin n → HomInput L} (h : SmulRel j r xs xs1) : SamePar xs1 xs := by
  intro k; by_cases hk : k = j
  · subst hk; exact h.par1
  · rw [h.off1 k hk]

theorem finUpdate_self_eq {α : Type} {n : Nat} (xs : Fin n → α) (j : Fin n) :
    finUpdate xs j (xs j) = xs := by
  funext k; unfold finUpdate; split_ifs with h
  · rw [h]
  · rfl

theorem sam_add {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    {j : Fin n} {xs xs1 xs2 : Fin n → HomInput L} (h : AddRel j xs xs1 xs2) :
    f xs = f xs1 + f xs2 := by
  have hx : xs = finUpdate xs1 j (homAdd L (xs1 j) (xs2 j) (h.deg1.trans h.deg2.symm)
      (h.par1.trans h.par2.symm)) := by
    funext k; unfold finUpdate; split_ifs with hk
    · subst hk; exact HomInput.ext' _ _ h.deg1.symm h.par1.symm h.val
    · rw [h.off1 k hk]
  have h1 : xs1 = finUpdate xs1 j (xs1 j) := (finUpdate_self_eq xs1 j).symm
  have h2 : xs2 = finUpdate xs1 j (xs2 j) := by
    funext k; unfold finUpdate; split_ifs with hk
    · subst hk; rfl
    · rw [h.off1 k hk, h.off2 k hk]
  rw [hx, hf.1, ← h1, ← h2]; rfl

theorem sam_smul {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    {j : Fin n} {r : R.Carrier} {xs xs1 : Fin n → HomInput L} (h : SmulRel j r xs xs1) :
    f xs = r • f xs1 := by
  have hx : xs = finUpdate xs1 j (homSmul L r (xs1 j)) := by
    funext k; unfold finUpdate; split_ifs with hk
    · subst hk; exact HomInput.ext' _ _ h.deg1.symm h.par1.symm h.val
    · rw [h.off1 k hk]
  rw [hx, hf.2.1, finUpdate_self_eq]; rfl

theorem AddRel.remove_ne {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {j : Fin (n + 1)} {xs xs1 xs2 : Fin (n + 1) → HomInput L} (h : AddRel j xs xs1 xs2)
    (k : Fin (n + 1)) (j' : Fin n) (hj : finSkip k j' = j) :
    AddRel j' (finRemove k xs) (finRemove k xs1) (finRemove k xs2) := by
  have hinj : ∀ a b : Fin n, finSkip k a = finSkip k b → a = b := by
    intro a b hab; unfold finSkip at hab; apply Fin.ext
    split_ifs at hab <;> simp [Fin.ext_iff] at hab <;> omega
  refine ⟨fun a ha => h.off1 _ (fun e => ha (hinj _ _ (e.trans hj.symm))),
    fun a ha => h.off2 _ (fun e => ha (hinj _ _ (e.trans hj.symm))), ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [finRemove, hj] <;> [exact h.deg1; exact h.deg2; exact h.par1; exact h.par2; exact h.val]

theorem AddRel.remove_eq {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {j : Fin (n + 1)} {xs xs1 xs2 : Fin (n + 1) → HomInput L} (h : AddRel j xs xs1 xs2) :
    finRemove j xs1 = finRemove j xs ∧ finRemove j xs2 = finRemove j xs := by
  have hne : ∀ a : Fin n, finSkip j a ≠ j := by
    intro a e; unfold finSkip at e; split_ifs at e <;> simp [Fin.ext_iff] at e <;> omega
  exact ⟨funext fun a => h.off1 _ (hne a), funext fun a => h.off2 _ (hne a)⟩

theorem SmulRel.remove_ne {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {j : Fin (n + 1)} {r : R.Carrier} {xs xs1 : Fin (n + 1) → HomInput L} (h : SmulRel j r xs xs1)
    (k : Fin (n + 1)) (j' : Fin n) (hj : finSkip k j' = j) :
    SmulRel j' r (finRemove k xs) (finRemove k xs1) := by
  have hinj : ∀ a b : Fin n, finSkip k a = finSkip k b → a = b := by
    intro a b hab; unfold finSkip at hab; apply Fin.ext
    split_ifs at hab <;> simp [Fin.ext_iff] at hab <;> omega
  refine ⟨fun a ha => h.off1 _ (fun e => ha (hinj _ _ (e.trans hj.symm))), ?_, ?_, ?_⟩ <;>
    simp only [finRemove, hj] <;> [exact h.deg1; exact h.par1; exact h.val]

theorem SmulRel.remove_eq {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {j : Fin (n + 1)} {r : R.Carrier} {xs xs1 : Fin (n + 1) → HomInput L} (h : SmulRel j r xs xs1) :
    finRemove j xs1 = finRemove j xs := by
  have hne : ∀ a : Fin n, finSkip j a ≠ j := by
    intro a e; unfold finSkip at e; split_ifs at e <;> simp [Fin.ext_iff] at e <;> omega
  exact funext fun a => h.off1 _ (hne a)

theorem finSkip_surj {n : Nat} (k j : Fin (n + 1)) (h : j ≠ k) : ∃ j' : Fin n, finSkip k j' = j := by
  by_cases hj : j.val < k.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩; unfold finSkip; simp [hj]
  · have : k.val < j.val := by
      rcases Nat.lt_or_ge k.val j.val with h' | h'
      · exact h'
      · exact absurd (Fin.ext (by omega)) h
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩; unfold finSkip
    simp only [show ¬ (j.val - 1 < k.val) by omega, if_false]; apply Fin.ext; simp; omega

theorem finCons_zero {α : Type} {n : Nat} (x : α) (xs : Fin n → α) :
    finCons x xs ⟨0, Nat.zero_lt_succ _⟩ = x := rfl

theorem finCons_succ {α : Type} {n : Nat} (x : α) (xs : Fin n → α) (k : Fin n) :
    finCons x xs k.succ = xs k := rfl

theorem AddRel.cons_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {j : Fin n} {xs xs1 xs2 : Fin n → HomInput L} (h : AddRel j xs xs1 xs2) (b : HomInput L) :
    AddRel j.succ (finCons b xs) (finCons b xs1) (finCons b xs2) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, h.deg1, h.deg2, h.par1, h.par2, h.val⟩ <;>
  · obtain ⟨k, hkv⟩ := k
    cases k with
    | zero => rfl
    | succ k =>
      have : (⟨k, by omega⟩ : Fin n) ≠ j := fun e => hk (by subst e; rfl)
      first | exact h.off1 _ this | exact h.off2 _ this

theorem SmulRel.cons_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {j : Fin n} {r : R.Carrier} {xs xs1 : Fin n → HomInput L} (h : SmulRel j r xs xs1) (b : HomInput L) :
    SmulRel j.succ r (finCons b xs) (finCons b xs1) := by
  refine ⟨fun k hk => ?_, h.deg1, h.par1, h.val⟩
  obtain ⟨k, hkv⟩ := k
  cases k with
  | zero => rfl
  | succ k =>
    have : (⟨k, by omega⟩ : Fin n) ≠ j := fun e => hk (by subst e; rfl)
    exact h.off1 _ this

theorem AddRel.cons_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (b b1 b2 : HomInput L) (hd1 : b1.deg = b.deg) (hd2 : b2.deg = b.deg)
    (hp1 : b1.par = b.par) (hp2 : b2.par = b.par) (hv : b.val = b1.val + b2.val) :
    AddRel ⟨0, Nat.zero_lt_succ _⟩ (finCons b xs) (finCons b1 xs) (finCons b2 xs) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, hd1, hd2, hp1, hp2, hv⟩ <;>
  · obtain ⟨k, hkv⟩ := k
    cases k with
    | zero => exact absurd rfl hk
    | succ k => rfl

theorem SmulRel.cons_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (r : R.Carrier) (xs : Fin n → HomInput L) (b b1 : HomInput L) (hd1 : b1.deg = b.deg)
    (hp1 : b1.par = b.par) (hv : b.val = r • b1.val) :
    SmulRel ⟨0, Nat.zero_lt_succ _⟩ r (finCons b xs) (finCons b1 xs) := by
  refine ⟨fun k hk => ?_, hd1, hp1, hv⟩
  obtain ⟨k, hkv⟩ := k
  cases k with
  | zero => exact absurd rfl hk
  | succ k => rfl

theorem br_smul_left' {R : CommRingData} (L : PosGradedLieSuperAlg R) (r : R.Carrier)
    (x y : L.mod.Carrier) : L.bracket (r • x) y = r • L.bracket x y := L.bracket_smul_left r x y

theorem br_smul_right' {R : CommRingData} (L : PosGradedLieSuperAlg R) (r : R.Carrier)
    (x y : L.mod.Carrier) : L.bracket x (r • y) = r • L.bracket x y := L.bracket_smul_right r x y

theorem dAdj_addRel {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {f : (Fin n → HomInput L) → L.mod.Carrier} (hf : IsSuperAltMultilinear L L.mod f)
    {j : Fin (n + 1)} {xs xs1 xs2 : Fin (n + 1) → HomInput L} (h : AddRel j xs xs1 xs2) :
    dAdjRaw L f xs = dAdjRaw L f xs1 + dAdjRaw L f xs2 := by
  unfold dAdjRaw
  rw [modFinSum_eq, modFinSum_eq, modFinSum_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [pullSign_samePar h.sp1, pullSign_samePar h.sp2, ← signSmul_add]
  congr 1
  by_cases hk : k = j
  · subst hk
    rw [h.remove_eq.1, h.remove_eq.2, h.val, br_add_left]
  · obtain ⟨j', hj'⟩ := finSkip_surj k j (Ne.symm hk)
    rw [sam_add hf (h.remove_ne k j' hj'), h.off1 k hk, h.off2 k hk, br_add_right]

theorem dAdj_smulRel {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {f : (Fin n → HomInput L) → L.mod.Carrier} (hf : IsSuperAltMultilinear L L.mod f)
    {j : Fin (n + 1)} {r : R.Carrier} {xs xs1 : Fin (n + 1) → HomInput L} (h : SmulRel j r xs xs1) :
    dAdjRaw L f xs = r • dAdjRaw L f xs1 := by
  unfold dAdjRaw
  rw [modFinSum_eq, modFinSum_eq, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pullSign_samePar h.sp, ← signSmul_smul]
  congr 1
  by_cases hk : k = j
  · subst hk
    rw [h.remove_eq, h.val, br_smul_left']
  · obtain ⟨j', hj'⟩ := finSkip_surj k j (Ne.symm hk)
    rw [sam_smul hf (h.remove_ne k j' hj'), h.off1 k hk, br_smul_right']

theorem homBracket_deg {R : CommRingData} {L : PosGradedLieSuperAlg R} (x y : HomInput L) :
    (homBracket L x y).deg = x.deg + y.deg := rfl

theorem dTriv_eq {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → M.Carrier) (xs : Fin (n + 2) → HomInput L) :
    dTrivRaw L M f xs = -(∑ i : Fin (n + 2), ∑ j' : Fin (n + 1),
      if i.val ≤ j'.val then signSmul M (pullPairSignBool xs i j')
        (f (finCons (homBracket L (xs i) (finRemove i xs j')) (finRemove j' (finRemove i xs))))
      else 0) := by
  simp only [dTrivRaw, modFinSum_eq]; rfl

theorem dAdj_eq {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dAdjRaw L f xs = ∑ i : Fin (n + 1), signSmul L.mod (pullSignBool xs i)
        (L.bracket (xs i).val (f (finRemove i xs))) := by
  simp only [dAdjRaw, modFinSum_eq]

theorem dTriv_addRel {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    {j : Fin (n + 1)} {xs xs1 xs2 : Fin (n + 1) → HomInput L} (h : AddRel j xs xs1 xs2) :
    dTrivRaw L M f xs = dTrivRaw L M f xs1 + dTrivRaw L M f xs2 := by
  cases n with
  | zero => simp only [dTrivRaw]; exact (add_zero (0 : M.Carrier)).symm
  | succ n =>
  rw [dTriv_eq, dTriv_eq, dTriv_eq, ← neg_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hik
  · rw [pullPair_samePar h.sp1, pullPair_samePar h.sp2, ← signSmul_add]
    congr 1
    by_cases hi : i = j
    · subst hi
      rw [h.remove_eq.1, h.remove_eq.2]
      apply sam_add hf
      apply AddRel.cons_zero _ _ _ _ (by simp [homBracket, h.deg1]) (by simp [homBracket, h.deg2])
        (by simp [homBracket, h.par1]) (by simp [homBracket, h.par2])
      simp only [homBracket]; rw [h.val, br_add_left]
    · obtain ⟨j1, hj1⟩ := finSkip_surj i j (Ne.symm hi)
      have h1 := h.remove_ne i j1 hj1
      rw [h.off1 i hi, h.off2 i hi]
      by_cases hk : k = j1
      · subst hk
        rw [h1.remove_eq.1, h1.remove_eq.2]
        apply sam_add hf
        apply AddRel.cons_zero _ _ _ _ (by simp [homBracket, h1.deg1]) (by simp [homBracket, h1.deg2])
          (by simp [homBracket, h1.par1]) (by simp [homBracket, h1.par2])
        simp only [homBracket]; rw [h1.val, br_add_right]
      · obtain ⟨j2, hj2⟩ := finSkip_surj k j1 (Ne.symm hk)
        have h2 := h1.remove_ne k j2 hj2
        rw [h1.off1 k hk, h1.off2 k hk]
        exact sam_add hf (h2.cons_succ _)
  · simp

theorem dTriv_smulRel {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    {j : Fin (n + 1)} {r : R.Carrier} {xs xs1 : Fin (n + 1) → HomInput L} (h : SmulRel j r xs xs1) :
    dTrivRaw L M f xs = r • dTrivRaw L M f xs1 := by
  cases n with
  | zero => simp only [dTrivRaw]; exact (smul_zero r).symm
  | succ n =>
  rw [dTriv_eq, dTriv_eq, smul_neg]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs with hik
  · rw [pullPair_samePar h.sp, ← signSmul_smul]
    congr 1
    by_cases hi : i = j
    · subst hi
      rw [h.remove_eq]
      apply sam_smul hf
      apply SmulRel.cons_zero _ _ _ _ (by simp [homBracket, h.deg1]) (by simp [homBracket, h.par1])
      simp only [homBracket]; rw [h.val, br_smul_left']
    · obtain ⟨j1, hj1⟩ := finSkip_surj i j (Ne.symm hi)
      have h1 := h.remove_ne i j1 hj1
      rw [h.off1 i hi]
      by_cases hk : k = j1
      · subst hk
        rw [h1.remove_eq]
        apply sam_smul hf
        apply SmulRel.cons_zero _ _ _ _ (by simp [homBracket, h1.deg1]) (by simp [homBracket, h1.par1])
        simp only [homBracket]; rw [h1.val, br_smul_right']
      · obtain ⟨j2, hj2⟩ := finSkip_surj k j1 (Ne.symm hk)
        have h2 := h1.remove_ne k j2 hj2
        rw [h1.off1 k hk]
        exact sam_smul hf (h2.cons_succ _)
  · simp

theorem addRel_update {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Fin n) (x y : HomInput L) (hd : x.deg = y.deg) (hp : x.par = y.par) :
    AddRel i (finUpdate xs i (homAdd L x y hd hp)) (finUpdate xs i x) (finUpdate xs i y) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [finUpdate, *, homAdd] <;> first | exact hd.symm | exact hp.symm | rfl

theorem smulRel_update {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Fin n) (r : R.Carrier) (x : HomInput L) :
    SmulRel i r (finUpdate xs i (homSmul L r x)) (finUpdate xs i x) := by
  refine ⟨fun k hk => ?_, ?_, ?_, ?_⟩ <;> simp [finUpdate, *, homSmul] <;> rfl

theorem sam_of {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {g : (Fin n → HomInput L) → M.Carrier}
    (ha : ∀ (j : Fin n) (xs xs1 xs2 : Fin n → HomInput L), AddRel j xs xs1 xs2 → g xs = g xs1 + g xs2)
    (hs : ∀ (j : Fin n) (r : R.Carrier) (xs xs1 : Fin n → HomInput L), SmulRel j r xs xs1 → g xs = r • g xs1)
    (hw : SwapProp L M g) : IsSuperAltMultilinear L M g :=
  ⟨fun xs i x y hd hp => ha _ _ _ _ (addRel_update xs i x y hd hp),
   fun xs i r x => hs _ _ _ _ (smulRel_update xs i r x), hw⟩

theorem prefixPar_remove {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 1) → HomInput L) (i : Fin (n + 1)) :
    ∀ k, k ≤ n → prefixPar (finRemove i xs) k =
      if k ≤ i.val then prefixPar xs k else xor (prefixPar xs (k + 1)) (xs i).par := by
  intro k hk
  induction k with
  | zero => simp [prefixPar_zero]
  | succ k ih =>
    rw [prefixPar_succ _ k (by omega), ih (by omega)]
    by_cases h1 : k + 1 ≤ i.val
    · have hel : finRemove i xs ⟨k, by omega⟩ = xs ⟨k, by omega⟩ := by
        rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega
      rw [hel, if_pos (by omega), if_pos h1, prefixPar_succ xs k (by omega)]
    · have hel : finRemove i xs ⟨k, by omega⟩ = xs ⟨k + 1, by omega⟩ := by
        rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega
      rw [hel, if_neg h1]
      by_cases h2 : k = i.val
      · rw [if_pos (by omega), prefixPar_succ xs (k + 1) (by omega), prefixPar_succ xs k (by omega)]
        have e1 : xs ⟨k, by omega⟩ = xs i := fcongr xs (by simp only; omega)
        rw [e1]
        cases (xs i).par <;> cases prefixPar xs k <;> cases (xs ⟨k + 1, by omega⟩).par <;> simp
      · rw [if_neg (by omega), prefixPar_succ xs (k + 1) (by omega)]
        cases (xs ⟨k + 1, by omega⟩).par <;> cases (xs i).par <;> cases prefixPar xs (k + 1) <;> simp

theorem pullSign_eq {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Fin n) :
    pullSignBool xs i = xor (i.val % 2 == 1) ((xs i).par && prefixPar xs i.val) := rfl

theorem sgn_closed {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (i j : Fin (n + 2)) (hij : i.val < j.val) :
    pullPairSignBool xs i ⟨j.val - 1, by omega⟩ =
      xor (xor (i.val % 2 == 1) ((xs i).par && prefixPar xs i.val))
        (xor ((j.val - 1) % 2 == 1) ((xs j).par && xor (prefixPar xs j.val) (xs i).par)) := by
  have hel : finRemove i xs ⟨j.val - 1, by omega⟩ = xs j := by
    rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega
  unfold pullPairSignBool
  rw [pullSign_eq, pullSign_eq, hel, prefixPar_remove xs i (j.val - 1) (by have := j.isLt; omega)]
  simp only
  by_cases hj : j.val - 1 ≤ i.val
  · rw [if_pos hj]
    have hji : j.val = i.val + 1 := by omega
    rw [hji, prefixPar_succ xs i.val (by omega)]
    have e1 : xs ⟨i.val, by omega⟩ = xs i := rfl
    rw [e1, Nat.add_sub_cancel]
    generalize prefixPar xs i.val = P
    generalize (xs i).par = a
    generalize (xs j).par = b
    generalize (i.val % 2 == 1) = c
    revert P a b c; decide
  · rw [if_neg hj, show j.val - 1 + 1 = j.val by omega]

theorem cons_swap {α : Type} {n : Nat} (b : α) (R : Fin n → α) (k : Nat) (hk : k + 1 < n) :
    finCons b (finSwapAdj R k hk) = finSwapAdj (finCons b R) (k + 1) (by omega) := by
  funext t
  obtain ⟨t, ht⟩ := t
  cases t with
  | zero => rfl
  | succ t =>
    show finSwapAdj R k hk ⟨t, _⟩ = _
    rw [finSwapAdj_val, finSwapAdj_val]
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> first | omega | rfl

theorem sam_signval {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    {j : Fin n} {xs xs1 : Fin n → HomInput L} (s : Bool)
    (hoff : ∀ k, k ≠ j → xs1 k = xs k) (hd : (xs1 j).deg = (xs j).deg) (hp : (xs1 j).par = (xs j).par)
    (hv : (xs j).val = signSmul L.mod s (xs1 j).val) : f xs = signSmul M s (f xs1) := by
  cases s
  · have : xs = xs1 := by
      funext k; by_cases hk : k = j
      · subst hk; exact (HomInput.ext' _ _ hd hp hv.symm).symm
      · exact (hoff k hk).symm
    rw [this]; rfl
  · have := sam_smul hf (j := j) (r := -1) (xs := xs) (xs1 := xs1) ⟨hoff, hd, hp, by
      rw [hv]; show -(xs1 j).val = (-1 : R.Carrier) • (xs1 j).val; rw [neg_one_smul]⟩
    rw [this, neg_one_smul]; rfl

def triTerm {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → M.Carrier) (xs : Fin (n + 2) → HomInput L)
    (i j : Fin (n + 2)) : M.Carrier :=
  signSmul M (pullPairSignBool xs i ⟨j.val - 1, by have := j.isLt; omega⟩)
    (f (finCons (homBracket L (xs i) (xs j))
      (finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs))))

theorem dTriv_pair {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → M.Carrier) (xs : Fin (n + 2) → HomInput L) :
    dTrivRaw L M f xs = -(∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter
      (fun p => p.1 < p.2), triTerm L M f xs p.1 p.2) := by
  rw [dTriv_eq]
  congr 1
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.not_lt_zero, if_false, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : i.val ≤ k.val
  · rw [if_pos hk, if_pos (by rw [Fin.lt_def]; simp; omega)]
    unfold triTerm
    have e1 : (⟨k.succ.val - 1, by have := k.succ.isLt; omega⟩ : Fin (n + 1)) = k := by
      apply Fin.ext; simp
    have e2 : finRemove i xs k = xs k.succ := by
      rw [finRemove_val]; apply fcongr; simp only [Fin.val_succ]; split_ifs <;> omega
    rw [e1, e2]
  · rw [if_neg hk, if_neg (by rw [Fin.lt_def]; simp; omega)]

section SwapCases
variable {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}

theorem sw_other {α : Type} {N : Nat} (xs : Fin N → α) (a : Nat) (ha : a + 1 < N) (k : Fin N)
    (h1 : k.val ≠ a) (h2 : k.val ≠ a + 1) : finSwapAdj xs a ha k = xs k := by
  rw [finSwapAdj_val]; apply fcongr; simp only; split_ifs <;> omega

theorem sw_a {α : Type} {N : Nat} (xs : Fin N → α) (a : Nat) (ha : a + 1 < N) (k : Fin N)
    (h1 : k.val = a) : finSwapAdj xs a ha k = xs ⟨a + 1, ha⟩ := by
  rw [finSwapAdj_val]; apply fcongr; simp only; split_ifs <;> omega

theorem sw_a1 {α : Type} {N : Nat} (xs : Fin N → α) (a : Nat) (ha : a + 1 < N) (k : Fin N)
    (h1 : k.val = a + 1) : finSwapAdj xs a ha k = xs ⟨a, by omega⟩ := by
  rw [finSwapAdj_val]; apply fcongr; simp only; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
theorem triA (f : (Fin (n + 1) → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f)
    (xs : Fin (n + 2) → HomInput L) (a : Nat) (ha : a + 1 < n + 2) (i j : Fin (n + 2))
    (hij : i.val < j.val) (hi1 : i.val ≠ a) (hi2 : i.val ≠ a + 1) (hj1 : j.val ≠ a) (hj2 : j.val ≠ a + 1) :
    triTerm L M f (finSwapAdj xs a ha) i j =
      signSmul M (xor true ((xs ⟨a, by omega⟩).par && (xs ⟨a + 1, ha⟩).par)) (triTerm L M f xs i j) := by
  unfold triTerm
  have hb : n ≥ 2 := by omega
  obtain ⟨c, hc, hcdef⟩ : ∃ c : Nat, c + 1 < n ∧
      c = a - (if i.val < a then 1 else 0) - (if j.val < a then 1 else 0) :=
    ⟨_, by split_ifs <;> omega, rfl⟩
  have hR : finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i (finSwapAdj xs a ha)) =
      finSwapAdj (finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs)) c hc := by
    funext k; simp only [finRemove_val, finSwapAdj_val]; apply fcongr; simp only
    split_ifs at hcdef <;> split_ifs <;> omega
  rw [sw_other xs a ha i hi1 hi2, sw_other xs a ha j hj1 hj2, hR, cons_swap, hf.2.2,
    ← signSmul_xor, ← signSmul_xor]
  congr 1
  have e1 : (finCons (homBracket L (xs i) (xs j))
      (finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs)) ⟨c + 1, by omega⟩).par =
      (xs ⟨a, by omega⟩).par := by
    show (finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs) ⟨c, by omega⟩).par = _
    simp only [finRemove_val]; congr 1; apply fcongr; simp only
    split_ifs at hcdef <;> split_ifs <;> omega
  have e2 : (finCons (homBracket L (xs i) (xs j))
      (finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs)) ⟨c + 1 + 1, by omega⟩).par =
      (xs ⟨a + 1, ha⟩).par := by
    show (finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs) ⟨c + 1, by omega⟩).par = _
    simp only [finRemove_val]; congr 1; apply fcongr; simp only
    split_ifs at hcdef <;> split_ifs <;> omega
  rw [e1, e2, sgn_closed _ i j hij, sgn_closed _ i j hij, sw_other xs a ha i hi1 hi2,
    sw_other xs a ha j hj1 hj2, prefixPar_swap_eq xs a ha i.val (by omega) hi2,
    prefixPar_swap_eq xs a ha j.val (by omega) hj2]
  rw [Bool.xor_comm]

end SwapCases

section SwapCases2
variable {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}

theorem amod (a : Nat) : ((a + 1) % 2 == 1) = !(a % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [Nat.add_mod, h]

theorem br_skew_sign (x y : HomInput L) :
    (homBracket L y x).val = signSmul L.mod (xor true (x.par && y.par)) (homBracket L x y).val := by
  show L.bracket y.val x.val = _
  rw [L.bracket_skew y.deg x.deg y.par x.par y.val x.val y.is_hom x.is_hom, Bool.and_comm]
  rfl

set_option maxHeartbeats 2000000 in
theorem triB (f : (Fin (n + 1) → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f)
    (xs : Fin (n + 2) → HomInput L) (a : Nat) (ha : a + 1 < n + 2) :
    triTerm L M f (finSwapAdj xs a ha) ⟨a, by omega⟩ ⟨a + 1, ha⟩ =
      signSmul M (xor true ((xs ⟨a, by omega⟩).par && (xs ⟨a + 1, ha⟩).par))
        (triTerm L M f xs ⟨a, by omega⟩ ⟨a + 1, ha⟩) := by
  unfold triTerm
  have hR : finRemove ⟨(a + 1) - 1, by omega⟩ (finRemove ⟨a, by omega⟩ (finSwapAdj xs a ha)) =
      finRemove ⟨(a + 1) - 1, by omega⟩ (finRemove ⟨a, by omega⟩ xs) := by
    funext k; simp only [finRemove_val, finSwapAdj_val]; apply fcongr; simp only
    split_ifs <;> omega
  simp only
  rw [hR, sw_a xs a ha _ rfl, sw_a1 xs a ha _ rfl, ← signSmul_xor]
  rw [sam_signval hf (j := ⟨0, by omega⟩)
    (xs1 := finCons (homBracket L (xs ⟨a, by omega⟩) (xs ⟨a + 1, ha⟩))
      (finRemove ⟨(a + 1) - 1, by omega⟩ (finRemove ⟨a, by omega⟩ xs)))
    (xor true ((xs ⟨a, by omega⟩).par && (xs ⟨a + 1, ha⟩).par))
    (fun k hk => by
      obtain ⟨k, hkv⟩ := k
      cases k with
      | zero => exact absurd rfl hk
      | succ k => rfl)
    (by show _ + _ = _ + _; omega) (by show xor _ _ = xor _ _; rw [Bool.xor_comm])
    (br_skew_sign _ _), ← signSmul_xor]
  congr 1
  have h1 := sgn_closed (finSwapAdj xs a ha) ⟨a, by omega⟩ ⟨a + 1, ha⟩ (by simp)
  have h2 := sgn_closed xs ⟨a, by omega⟩ ⟨a + 1, ha⟩ (by simp)
  simp only at h1 h2
  rw [h1, h2, sw_a xs a ha _ rfl, sw_a1 xs a ha _ rfl, prefixPar_swap_eq xs a ha a (by omega) (by omega),
    prefixPar_swap_mid, prefixPar_succ xs a (by omega), Nat.add_sub_cancel]
  generalize prefixPar xs a = P
  generalize (xs ⟨a, by omega⟩).par = u
  generalize (xs ⟨a + 1, ha⟩).par = v
  generalize (a % 2 == 1) = c
  revert P u v c; decide

end SwapCases2

section SwapCases3
variable {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}

set_option maxHeartbeats 2000000 in
theorem triC1 (f : (Fin (n + 1) → HomInput L) → M.Carrier)
    (xs : Fin (n + 2) → HomInput L) (a : Nat) (ha : a + 1 < n + 2) (j : Fin (n + 2))
    (hj : a + 1 < j.val) :
    triTerm L M f (finSwapAdj xs a ha) ⟨a, by omega⟩ j =
      signSmul M (xor true ((xs ⟨a, by omega⟩).par && (xs ⟨a + 1, ha⟩).par))
        (triTerm L M f xs ⟨a + 1, ha⟩ j) := by
  unfold triTerm
  have hR : finRemove ⟨j.val - 1, by omega⟩ (finRemove ⟨a, by omega⟩ (finSwapAdj xs a ha)) =
      finRemove ⟨j.val - 1, by omega⟩ (finRemove ⟨a + 1, ha⟩ xs) := by
    funext k; simp only [finRemove_val, finSwapAdj_val]; apply fcongr; simp only
    split_ifs <;> omega
  rw [hR, sw_a xs a ha _ rfl, sw_other xs a ha j (by omega) (by omega), ← signSmul_xor]
  congr 1
  rw [sgn_closed _ _ j (by simp; omega), sgn_closed _ _ j (by simp; omega)]
  simp only
  rw [sw_a xs a ha _ rfl, sw_other xs a ha j (by omega) (by omega),
    prefixPar_swap_eq xs a ha a (by omega) (by omega),
    prefixPar_swap_eq xs a ha j.val (by omega) (by omega), prefixPar_succ xs a (by omega), amod]
  generalize prefixPar xs a = P
  generalize prefixPar xs j.val = Q
  generalize (xs ⟨a, by omega⟩).par = u
  generalize (xs ⟨a + 1, ha⟩).par = v
  generalize (xs j).par = w
  generalize (a % 2 == 1) = c
  generalize ((j.val - 1) % 2 == 1) = d
  revert P Q u v w c d; decide

set_option maxHeartbeats 2000000 in
theorem triC2 (f : (Fin (n + 1) → HomInput L) → M.Carrier)
    (xs : Fin (n + 2) → HomInput L) (a : Nat) (ha : a + 1 < n + 2) (j : Fin (n + 2))
    (hj : a + 1 < j.val) :
    triTerm L M f (finSwapAdj xs a ha) ⟨a + 1, ha⟩ j =
      signSmul M (xor true ((xs ⟨a, by omega⟩).par && (xs ⟨a + 1, ha⟩).par))
        (triTerm L M f xs ⟨a, by omega⟩ j) := by
  unfold triTerm
  have hR : finRemove ⟨j.val - 1, by omega⟩ (finRemove ⟨a + 1, ha⟩ (finSwapAdj xs a ha)) =
      finRemove ⟨j.val - 1, by omega⟩ (finRemove ⟨a, by omega⟩ xs) := by
    funext k; simp only [finRemove_val, finSwapAdj_val]; apply fcongr; simp only
    split_ifs <;> omega
  rw [hR, sw_a1 xs a ha _ rfl, sw_other xs a ha j (by omega) (by omega), ← signSmul_xor]
  congr 1
  rw [sgn_closed _ _ j (by simp; omega), sgn_closed _ _ j (by simp; omega)]
  simp only
  rw [sw_a1 xs a ha _ rfl, sw_other xs a ha j (by omega) (by omega),
    prefixPar_swap_mid,
    prefixPar_swap_eq xs a ha j.val (by omega) (by omega), amod]
  generalize prefixPar xs a = P
  generalize prefixPar xs j.val = Q
  generalize (xs ⟨a, by omega⟩).par = u
  generalize (xs ⟨a + 1, ha⟩).par = v
  generalize (xs j).par = w
  generalize (a % 2 == 1) = c
  generalize ((j.val - 1) % 2 == 1) = d
  revert P Q u v w c d; decide

set_option maxHeartbeats 2000000 in
theorem triC3 (f : (Fin (n + 1) → HomInput L) → M.Carrier)
    (xs : Fin (n + 2) → HomInput L) (a : Nat) (ha : a + 1 < n + 2) (i : Fin (n + 2))
    (hi : i.val < a) :
    triTerm L M f (finSwapAdj xs a ha) i ⟨a, by omega⟩ =
      signSmul M (xor true ((xs ⟨a, by omega⟩).par && (xs ⟨a + 1, ha⟩).par))
        (triTerm L M f xs i ⟨a + 1, ha⟩) := by
  unfold triTerm
  have hR : finRemove ⟨a - 1, by omega⟩ (finRemove i (finSwapAdj xs a ha)) =
      finRemove ⟨a + 1 - 1, by omega⟩ (finRemove i xs) := by
    funext k; simp only [finRemove_val, finSwapAdj_val]; apply fcongr; simp only
    split_ifs <;> omega
  simp only
  rw [hR, sw_a xs a ha ⟨a, by omega⟩ rfl, sw_other xs a ha i (by omega) (by omega), ← signSmul_xor]
  congr 1
  have h1 := sgn_closed (finSwapAdj xs a ha) i ⟨a, by omega⟩ (by simp; omega)
  have h2 := sgn_closed xs i ⟨a + 1, ha⟩ (by simp; omega)
  simp only at h1 h2
  rw [h1, h2, sw_a xs a ha ⟨a, by omega⟩ rfl, sw_other xs a ha i (by omega) (by omega),
    prefixPar_swap_eq xs a ha a (by omega) (by omega),
    prefixPar_swap_eq xs a ha i.val (by omega) (by omega), prefixPar_succ xs a (by omega),
    Nat.add_sub_cancel]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, amod b]
  generalize prefixPar xs (b + 1) = P
  generalize prefixPar xs i.val = Q
  generalize (xs ⟨b + 1, by omega⟩).par = u
  generalize (xs ⟨b + 1 + 1, ha⟩).par = v
  generalize (xs i).par = w
  generalize (b % 2 == 1) = c
  generalize (i.val % 2 == 1) = d
  revert P Q u v w c d; decide

set_option maxHeartbeats 2000000 in
theorem triC4 (f : (Fin (n + 1) → HomInput L) → M.Carrier)
    (xs : Fin (n + 2) → HomInput L) (a : Nat) (ha : a + 1 < n + 2) (i : Fin (n + 2))
    (hi : i.val < a) :
    triTerm L M f (finSwapAdj xs a ha) i ⟨a + 1, ha⟩ =
      signSmul M (xor true ((xs ⟨a, by omega⟩).par && (xs ⟨a + 1, ha⟩).par))
        (triTerm L M f xs i ⟨a, by omega⟩) := by
  unfold triTerm
  have hR : finRemove ⟨a + 1 - 1, by omega⟩ (finRemove i (finSwapAdj xs a ha)) =
      finRemove ⟨a - 1, by omega⟩ (finRemove i xs) := by
    funext k; simp only [finRemove_val, finSwapAdj_val]; apply fcongr; simp only
    split_ifs <;> omega
  simp only
  rw [hR, sw_a1 xs a ha ⟨a + 1, ha⟩ rfl, sw_other xs a ha i (by omega) (by omega), ← signSmul_xor]
  congr 1
  have h1 := sgn_closed (finSwapAdj xs a ha) i ⟨a + 1, ha⟩ (by simp; omega)
  have h2 := sgn_closed xs i ⟨a, by omega⟩ (by simp; omega)
  simp only at h1 h2
  rw [h1, h2, sw_a1 xs a ha ⟨a + 1, ha⟩ rfl, sw_other xs a ha i (by omega) (by omega),
    prefixPar_swap_mid,
    prefixPar_swap_eq xs a ha i.val (by omega) (by omega), Nat.add_sub_cancel]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel, amod b]
  generalize prefixPar xs (b + 1) = P
  generalize prefixPar xs i.val = Q
  generalize (xs ⟨b + 1, by omega⟩).par = u
  generalize (xs ⟨b + 1 + 1, ha⟩).par = v
  generalize (xs i).par = w
  generalize (b % 2 == 1) = c
  generalize (i.val % 2 == 1) = d
  revert P Q u v w c d; decide

end SwapCases3

def sortPair {N : Nat} (e : Equiv.Perm (Fin N)) (p : Fin N × Fin N) : Fin N × Fin N :=
  if e p.1 < e p.2 then (e p.1, e p.2) else (e p.2, e p.1)

theorem sortPair_mem {N : Nat} (e : Equiv.Perm (Fin N)) (p : Fin N × Fin N) (hp : p.1 < p.2) :
    (sortPair e p).1 < (sortPair e p).2 := by
  unfold sortPair
  have hne : e p.1 ≠ e p.2 := fun h => absurd (e.injective h) (ne_of_lt hp)
  split_ifs with h
  · exact h
  · simp only; exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)

theorem sortPair_inv {N : Nat} (e : Equiv.Perm (Fin N)) (he : ∀ x, e (e x) = x)
    (p : Fin N × Fin N) (hp : p.1 < p.2) : sortPair e (sortPair e p) = p := by
  unfold sortPair
  by_cases h : e p.1 < e p.2
  · rw [if_pos h]; simp only [he]; rw [if_pos hp]
  · rw [if_neg h]; simp only [he]; rw [if_neg (not_lt.2 (le_of_lt hp))]

theorem dTriv_swap {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin n → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f) :
    SwapProp L M (dTrivRaw L M f) := by
  intro xs a ha
  cases n with
  | zero => simp only [dTrivRaw]; exact (signSmul_zero M _).symm
  | succ n =>
  rw [dTriv_pair, dTriv_pair, signSmul_neg, signSmul_sum]
  congr 1
  set e : Equiv.Perm (Fin (n + 2)) := Equiv.swap ⟨a, by omega⟩ ⟨a + 1, ha⟩ with he_def
  have he : ∀ x, e (e x) = x := fun x => Equiv.swap_apply_self _ _ x
  apply Finset.sum_nbij' (sortPair e) (sortPair e)
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact sortPair_mem e p hp
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact sortPair_mem e p hp
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact sortPair_inv e he p hp
  · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact sortPair_inv e he p hp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨iv, hiv⟩, ⟨jv, hjv⟩⟩ := p
    simp only [Fin.mk_lt_mk] at hp
    have eA : e ⟨a, by omega⟩ = ⟨a + 1, ha⟩ := Equiv.swap_apply_left _ _
    have eB : e ⟨a + 1, ha⟩ = ⟨a, by omega⟩ := Equiv.swap_apply_right _ _
    have eO : ∀ k : Fin (n + 2), k.val ≠ a → k.val ≠ a + 1 → e k = k := by
      intro k h1 h2
      apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> rw [Fin.ext_iff] at h <;> simp at h <;> omega
    unfold sortPair
    simp only
    by_cases hi1 : iv = a
    · subst hi1
      by_cases hj1 : jv = iv + 1
      · subst hj1
        rw [eA, eB, if_neg (by simp)]
        exact triB f hf xs iv ha
      · rw [eA, eO ⟨jv, hjv⟩ (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
        exact triC1 f xs iv ha ⟨jv, hjv⟩ (by simp; omega)
    · by_cases hi2 : iv = a + 1
      · subst hi2
        rw [eB, eO ⟨jv, hjv⟩ (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
        exact triC2 f xs a ha ⟨jv, hjv⟩ (by simp; omega)
      · rw [eO ⟨iv, hiv⟩ (by simp; omega) (by simp; omega)]
        by_cases hj1 : jv = a
        · subst hj1
          rw [eA, if_pos (by simp; omega)]
          exact triC3 f xs jv ha ⟨iv, hiv⟩ (by simp; omega)
        · by_cases hj2 : jv = a + 1
          · subst hj2
            rw [eB, if_pos (by simp; omega)]
            exact triC4 f xs a ha ⟨iv, hiv⟩ (by simp; omega)
          · rw [eO ⟨jv, hjv⟩ (by simp; omega) (by simp; omega), if_pos (by simp; omega)]
            exact triA f hf xs a ha _ _ (by simp; omega) (by simp; omega) (by simp; omega)
              (by simp; omega) (by simp; omega)

theorem dTriv_sam {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f) :
    IsSuperAltMultilinear L M (dTrivRaw L M f) :=
  sam_of (fun _ _ _ _ h => dTriv_addRel hf h) (fun _ _ _ _ h => dTriv_smulRel hf h) (dTriv_swap f hf)

theorem dAdj_sam {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    {f : (Fin n → HomInput L) → L.mod.Carrier} (hf : IsSuperAltMultilinear L L.mod f) :
    IsSuperAltMultilinear L L.mod (dAdjRaw L f) :=
  sam_of (fun _ _ _ _ h => dAdj_addRel hf h) (fun _ _ _ _ h => dAdj_smulRel hf h)
    (dAdj_swap L f hf.2.2)

theorem sam_add_fun {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f g : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (hg : IsSuperAltMultilinear L M g) :
    IsSuperAltMultilinear L M (fun xs => M.add (f xs) (g xs)) := by
  refine ⟨fun xs i x y hd hp => ?_, fun xs i r x => ?_, fun xs i hi => ?_⟩
  · show f _ + g _ = (f _ + g _) + (f _ + g _)
    rw [hf.1, hg.1]; show (f _ + f _) + (g _ + g _) = _; abel
  · show f _ + g _ = r • (f _ + g _)
    rw [hf.2.1, hg.2.1, smul_add]; rfl
  · show f _ + g _ = signSmul M _ (f _ + g _)
    rw [hf.2.2, hg.2.2, signSmul_add]

theorem pairs_LP1 {β : Type} [AddCommMonoid β] {n : Nat} (G : Fin (n + 2) → Fin (n + 1) → β) :
    ∑ l : Fin (n + 2), ∑ t : Fin (n + 1), (if l.val ≤ t.val then G l t else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 < p.2),
        G p.1 ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ := by
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.not_lt_zero, if_false, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : i.val ≤ k.val
  · rw [if_pos hk, if_pos (by rw [Fin.lt_def]; simp; omega)]
    exact congrArg (G i) (Fin.ext (by simp))
  · rw [if_neg hk, if_neg (by rw [Fin.lt_def]; simp; omega)]

theorem pairs_LP2 {β : Type} [AddCommMonoid β] {n : Nat} (G : Fin (n + 2) → Fin (n + 1) → β) :
    ∑ l : Fin (n + 2), ∑ t : Fin (n + 1), (if t.val < l.val then G l t else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 < p.2),
        G p.2 ⟨min p.1.val n, by omega⟩ := by
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  rw [if_neg (by rw [Fin.lt_def]; simp; omega), add_zero]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.val < l.val
  · rw [if_pos ht, if_pos (by rw [Fin.lt_def]; simp; omega)]
    congr 1; apply Fin.ext; simp; omega
  · rw [if_neg ht, if_neg (by rw [Fin.lt_def]; simp; omega)]

theorem signSmul_not_add {R : CommRingData} (M : RMod R) (b : Bool) (z : M.Carrier) :
    signSmul M b z + signSmul M (xor true b) z = 0 := by
  cases b <;> simp [signSmul_eq]

theorem remove_remove_lt {α : Type} {n : Nat} (xs : Fin (n + 2) → α) (i j : Fin (n + 2))
    (hij : i.val < j.val) :
    finRemove ⟨min i.val n, by omega⟩ (finRemove j xs) =
      finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs) := by
  funext k; simp only [finRemove_val]; apply fcongr; simp only
  split_ifs <;> omega

theorem remove_at_lt {α : Type} {n : Nat} (xs : Fin (n + 2) → α) (i j : Fin (n + 2))
    (hij : i.val < j.val) : finRemove j xs ⟨min i.val n, by omega⟩ = xs i := by
  rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega

theorem remove_at_gt {α : Type} {n : Nat} (xs : Fin (n + 2) → α) (i j : Fin (n + 2))
    (hij : i.val < j.val) : finRemove i xs ⟨j.val - 1, by have := j.isLt; omega⟩ = xs j := by
  rw [finRemove_val]; apply fcongr; simp only; split_ifs <;> omega

theorem sign_rev {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (i j : Fin (n + 2)) (hij : i.val < j.val) :
    xor (pullSignBool xs j) (pullSignBool (finRemove j xs) ⟨min i.val n, by omega⟩) =
      xor (xor true ((xs i).par && (xs j).par)) (pullPairSignBool xs i ⟨j.val - 1, by have := j.isLt; omega⟩) := by
  rw [sgn_closed xs i j hij, pullSign_eq, pullSign_eq, remove_at_lt xs i j hij,
    prefixPar_remove xs j _ (by omega)]
  simp only
  rw [if_pos (by omega), show min i.val n = i.val by omega]
  obtain ⟨b, hb⟩ : ∃ b, j.val = b + 1 := ⟨j.val - 1, by omega⟩
  rw [hb, Nat.add_sub_cancel, amod b]
  generalize prefixPar xs i.val = P
  generalize prefixPar xs (b + 1) = Q
  generalize (xs i).par = u
  generalize (xs j).par = v
  generalize (b % 2 == 1) = c
  generalize (i.val % 2 == 1) = d
  revert P Q u v c d; decide

theorem partQ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hdeg : ∀ ys, ∃ k, L.IsDeg k (f ys))
    (xs : Fin (n + 2) → HomInput L) :
    dAdjRaw L (dAdjRaw L f) xs =
      ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 < p.2),
        signSmul L.mod (pullPairSignBool xs p.1 ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
          (L.bracket (homBracket L (xs p.1) (xs p.2)).val
            (f (finRemove ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ (finRemove p.1 xs)))) := by
  rw [dAdj_eq]
  simp only [dAdj_eq, br_sum_right, signSmul_sum, br_sign_right, ← signSmul_xor]
  have hsplit : ∀ (l : Fin (n + 2)) (t : Fin (n + 1)) (z : L.mod.Carrier),
      z = (if l.val ≤ t.val then z else 0) + (if t.val < l.val then z else 0) := by
    intro l t z; split_ifs <;> first | omega | simp
  rw [Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun t _ => hsplit l t _))]
  simp only [Finset.sum_add_distrib]
  rw [pairs_LP1 (fun l t => signSmul L.mod (xor (pullSignBool xs l) (pullSignBool (finRemove l xs) t))
      (L.bracket (xs l).val (L.bracket (finRemove l xs t).val (f (finRemove t (finRemove l xs)))))),
    pairs_LP2 (fun l t => signSmul L.mod (xor (pullSignBool xs l) (pullSignBool (finRemove l xs) t))
      (L.bracket (xs l).val (L.bracket (finRemove l xs t).val (f (finRemove t (finRemove l xs)))))),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨i, j⟩ := p
  simp only at hp ⊢
  have hij : i.val < j.val := hp
  have e : xor (pullSignBool xs i) (pullSignBool (finRemove i xs) ⟨j.val - 1, by have := j.isLt; omega⟩)
      = pullPairSignBool xs i ⟨j.val - 1, by have := j.isLt; omega⟩ := rfl
  rw [remove_at_gt xs i j hij, remove_at_lt xs i j hij, remove_remove_lt xs i j hij,
    sign_rev xs i j hij, e, Bool.xor_comm _ (pullPairSignBool xs i _), signSmul_xor _ (pullPairSignBool xs i _),
    ← signSmul_add]
  congr 1
  obtain ⟨k, hk⟩ := hdeg (finRemove ⟨j.val - 1, by have := j.isLt; omega⟩ (finRemove i xs))
  rw [L.bracket_jacobi_deg (xs i).deg (xs j).deg k (xs i).par (xs j).par _ _ _ (xs i).is_hom
    (xs j).is_hom hk]
  have hA : ∀ A B C : L.mod.Carrier, L.mod.add A B + C = A + (B + C) := fun A B C => add_assoc A B C
  rw [hA, signSmul_not_add, add_zero]
  rfl

theorem prefixPar_remove' {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 1) → HomInput L) (k : Fin (n + 1)) (t : Fin n) :
    prefixPar (finRemove k xs) t.val =
      xor (prefixPar xs (finSkip k t).val) (if k.val < (finSkip k t).val then (xs k).par else false) := by
  rw [prefixPar_remove xs k t.val (by omega)]
  unfold finSkip
  by_cases h1 : t.val < k.val
  · rw [if_pos (show t.val ≤ k.val by omega), if_pos h1]
    simp only
    rw [if_neg (show ¬ k.val < t.val by omega)]; simp
  · rw [if_neg h1]
    simp only
    rw [if_pos (show k.val < t.val + 1 by omega)]
    by_cases h2 : t.val = k.val
    · rw [if_pos (show t.val ≤ k.val by omega), prefixPar_succ xs t.val (by omega)]
      have e : xs ⟨t.val, by omega⟩ = xs k := fcongr xs (by simp only; omega)
      rw [e]; cases prefixPar xs t.val <;> cases (xs k).par <;> rfl
    · rw [if_neg (show ¬ t.val ≤ k.val by omega)]

theorem prefixPar_cons_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (b : HomInput L) (W : Fin n → HomInput L) :
    ∀ k, k ≤ n → prefixPar (finCons b W) (k + 1) = xor b.par (prefixPar W k) := by
  intro k hk
  induction k with
  | zero =>
    rw [prefixPar_succ _ 0 (by omega), prefixPar_zero, prefixPar_zero]
    show xor false b.par = xor b.par false
    cases b.par <;> rfl
  | succ k ih =>
    rw [prefixPar_succ _ (k + 1) (by omega), ih (by omega), prefixPar_succ W k (by omega), Bool.xor_assoc]
    rfl

theorem neg_signSmul {R : CommRingData} (M : RMod R) (b : Bool) (z : M.Carrier) :
    -signSmul M b z = signSmul M (xor true b) z := by
  cases b <;> simp [signSmul_eq]

theorem finRemove_cons_zero {α : Type} {n : Nat} (b : α) (W : Fin n → α) :
    finRemove ⟨0, Nat.zero_lt_succ _⟩ (finCons b W) = W := by
  funext k; rfl

theorem finRemove_cons_succ {α : Type} {n : Nat} (b : α) (W : Fin (n + 1) → α) (t : Fin (n + 1)) :
    finRemove t.succ (finCons b W) = finCons b (finRemove t W) := by
  funext k
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => rfl
  | succ k =>
    show finCons b W (finSkip t.succ ⟨k + 1, hk⟩) = finRemove t W ⟨k, by omega⟩
    rw [finRemove_val]; unfold finSkip
    simp only [Fin.val_succ]
    split_ifs <;> first | omega | rfl

theorem dAdj_cons {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → L.mod.Carrier) (b : HomInput L) (W : Fin (n + 1) → HomInput L) :
    dAdjRaw L f (finCons b W) = L.bracket b.val (f W) +
      ∑ t : Fin (n + 1), signSmul L.mod (pullSignBool (finCons b W) t.succ)
        (L.bracket (W t).val (f (finCons b (finRemove t W)))) := by
  rw [dAdj_eq, Fin.sum_univ_succ]
  congr 1
  · have e0 : pullSignBool (finCons b W) 0 = false := by
      rw [pullSign_eq, Fin.val_zero, prefixPar_zero]; simp
    have e1 : finRemove (0 : Fin (n + 2)) (finCons b W) = W := by funext k; rfl
    rw [e0, e1]; rfl
  · apply Finset.sum_congr rfl; intro t _; rw [finRemove_cons_succ]; rfl

theorem par_sub1 (k : Nat) (hk : 1 ≤ k) : ((k - 1) % 2 == 1) = !(k % 2 == 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, amod]; simp

theorem par_sub2 (k : Nat) (hk : 2 ≤ k) : ((k - 2) % 2 == 1) = (k % 2 == 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, k = b + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [Nat.add_mod, h]

theorem finSkip_val {n : Nat} (k : Fin (n + 1)) (t : Fin n) :
    (finSkip k t).val = if t.val < k.val then t.val else t.val + 1 := by
  unfold finSkip; split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
theorem ptR {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → L.mod.Carrier) (xs : Fin (n + 3) → HomInput L)
    (l : Fin (n + 3)) (u v : Fin (n + 2)) (huv : u.val < v.val) (i j : Fin (n + 3)) (t : Fin (n + 1))
    (hi : i.val = if u.val < l.val then u.val else u.val + 1)
    (hj : j.val = if v.val < l.val then v.val else v.val + 1)
    (ht : t.val = l.val - (if i.val < l.val then 1 else 0) - (if j.val < l.val then 1 else 0)) :
    signSmul L.mod (pullSignBool xs l) (L.bracket (xs l).val (triTerm L L.mod f (finRemove l xs) u v)) =
      -signSmul L.mod (pullPairSignBool xs i ⟨j.val - 1, by omega⟩)
        (signSmul L.mod (pullSignBool (finCons (homBracket L (xs i) (xs j))
            (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))) t.succ)
          (L.bracket ((finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) t).val
            (f (finCons (homBracket L (xs i) (xs j))
              (finRemove t (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))))))) := by
  have hij : i.val < j.val := by split_ifs at hi hj <;> omega
  have hli : l.val ≠ i.val := by split_ifs at hi <;> omega
  have hlj : l.val ≠ j.val := by split_ifs at hj <;> omega
  have hWu : finRemove l xs u = xs i := by
    rw [finRemove_val]; apply fcongr; simp only; split_ifs at hi ⊢ <;> omega
  have hWv : finRemove l xs v = xs j := by
    rw [finRemove_val]; apply fcongr; simp only; split_ifs at hj ⊢ <;> omega
  have hRt : finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs) t = xs l := by
    rw [finRemove_val, finRemove_val]; apply fcongr; simp only
    split_ifs at ht ⊢ <;> omega
  have hrest : finRemove ⟨v.val - 1, by omega⟩ (finRemove u (finRemove l xs)) =
      finRemove t (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) := by
    funext k; simp only [finRemove_val]; apply fcongr; simp only
    split_ifs at hi hj ht <;> split_ifs <;> omega
  unfold triTerm
  rw [hWu, hWv, hrest, hRt, br_sign_right, ← signSmul_xor, ← signSmul_xor, neg_signSmul]
  congr 1
  -- sign identity
  have sk1 : finSkip l u = i := Fin.ext (by rw [finSkip_val]; exact hi.symm)
  have sk2 : finSkip l v = j := Fin.ext (by rw [finSkip_val]; exact hj.symm)
  have hsv : (⟨v.val - 1, by omega⟩ : Fin (n + 1)) = ⟨v.val - 1, by omega⟩ := rfl
  rw [sgn_closed (finRemove l xs) u v huv, sgn_closed xs i j hij, hWu, hWv,
    prefixPar_remove' xs l u, prefixPar_remove' xs l v, sk1, sk2, pullSign_eq, pullSign_eq]
  have hcs : finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) t.succ
      = xs l := hRt
  rw [hcs, Fin.val_succ, prefixPar_cons_succ _ _ t.val (by omega),
    prefixPar_remove' (finRemove i xs) ⟨j.val - 1, by omega⟩ t]
  have sk3v : (finSkip (⟨j.val - 1, by omega⟩ : Fin (n + 2)) t).val =
      if l.val < i.val then l.val else l.val - 1 := by
    rw [finSkip_val]; simp only; split_ifs at ht ⊢ <;> omega
  obtain ⟨s, hs⟩ : ∃ s : Fin (n + 2), finSkip (⟨j.val - 1, by omega⟩ : Fin (n + 2)) t = s := ⟨_, rfl⟩
  rw [hs] at sk3v ⊢
  have sk4 : finSkip i s = l := Fin.ext (by rw [finSkip_val, sk3v]; split_ifs <;> omega)
  rw [prefixPar_remove' xs i s, sk4]
  have hY : finRemove i xs ⟨j.val - 1, by omega⟩ = xs j := remove_at_gt xs i j hij
  rw [hY, sk3v]
  show xor (xor (l.val % 2 == 1) ((xs l).par && prefixPar xs l.val)) _ =
    xor true (xor _ (xor ((t.val + 1) % 2 == 1) ((xs l).par &&
      xor (xor (xs i).par (xs j).par) _)))
  rw [amod]
  -- case analysis on position of l
  rcases lt_or_gt_of_ne hli with h1 | h1
  · -- l < i < j
    have hu' : u.val = i.val - 1 := by split_ifs at hi <;> omega
    have hv' : v.val = j.val - 1 := by split_ifs at hj <;> omega
    have ht' : t.val = l.val := by split_ifs at ht <;> omega
    rw [hu', hv', ht', par_sub1 i.val (by omega), show j.val - 1 - 1 = j.val - 2 by omega,
      par_sub2 j.val (by omega), if_pos h1, if_pos (show l.val < j.val by omega),
      if_pos h1, if_neg (show ¬ (j.val - 1 < l.val) by omega), if_neg (show ¬ i.val < l.val by omega),
      par_sub1 j.val (by omega)]
    generalize prefixPar xs l.val = A
    generalize prefixPar xs i.val = B
    generalize prefixPar xs j.val = C
    generalize (xs l).par = a
    generalize (xs i).par = b
    generalize (xs j).par = c
    generalize (l.val % 2 == 1) = d
    generalize (i.val % 2 == 1) = e
    generalize (j.val % 2 == 1) = g
    generalize ((j.val - 1) % 2 == 1) = h
    revert A B C a b c d e g h; decide
  · rcases lt_or_gt_of_ne hlj with h2 | h2
    · -- i < l < j
      have hu' : u.val = i.val := by split_ifs at hi <;> omega
      have hv' : v.val = j.val - 1 := by split_ifs at hj <;> omega
      have ht' : t.val = l.val - 1 := by split_ifs at ht <;> omega
      rw [hu', hv', ht', show j.val - 1 - 1 = j.val - 2 by omega,
        par_sub2 j.val (by omega), if_neg (show ¬ l.val < i.val by omega), if_pos h2,
        if_neg (show ¬ l.val < i.val by omega), if_neg (show ¬ (j.val - 1 < l.val - 1) by omega),
        if_pos (show i.val < l.val by omega), par_sub1 l.val (by omega), par_sub1 j.val (by omega)]
      generalize prefixPar xs l.val = A
      generalize prefixPar xs i.val = B
      generalize prefixPar xs j.val = C
      generalize (xs l).par = a
      generalize (xs i).par = b
      generalize (xs j).par = c
      generalize (l.val % 2 == 1) = d
      generalize (i.val % 2 == 1) = e
      generalize (j.val % 2 == 1) = g
      generalize ((j.val - 1) % 2 == 1) = h
      revert A B C a b c d e g h; decide
    · -- i < j < l
      have hu' : u.val = i.val := by split_ifs at hi <;> omega
      have hv' : v.val = j.val := by split_ifs at hj <;> omega
      have ht' : t.val = l.val - 2 := by split_ifs at ht <;> omega
      rw [hu', hv', ht', if_neg (show ¬ l.val < i.val by omega), if_neg (show ¬ l.val < j.val by omega),
        if_neg (show ¬ l.val < i.val by omega), if_pos (show j.val - 1 < l.val - 1 by omega),
        if_pos (show i.val < l.val by omega), par_sub2 l.val (by omega), par_sub1 j.val (by omega)]
      generalize prefixPar xs l.val = A
      generalize prefixPar xs i.val = B
      generalize prefixPar xs j.val = C
      generalize (xs l).par = a
      generalize (xs i).par = b
      generalize (xs j).par = c
      generalize (l.val % 2 == 1) = d
      generalize (i.val % 2 == 1) = e
      generalize (j.val % 2 == 1) = g
      generalize ((j.val - 1) % 2 == 1) = h
      revert A B C a b c d e g h; decide

def phiR (n : Nat) (q : Fin (n + 3) × (Fin (n + 2) × Fin (n + 2))) : (Fin (n + 3) × Fin (n + 3)) × Fin (n + 1) :=
  ((⟨min (if q.2.1.val < q.1.val then q.2.1.val else q.2.1.val + 1) (n + 2), by omega⟩,
    ⟨min (if q.2.2.val < q.1.val then q.2.2.val else q.2.2.val + 1) (n + 2), by omega⟩),
   ⟨min (q.1.val - (if (if q.2.1.val < q.1.val then q.2.1.val else q.2.1.val + 1) < q.1.val then 1 else 0)
      - (if (if q.2.2.val < q.1.val then q.2.2.val else q.2.2.val + 1) < q.1.val then 1 else 0)) n, by omega⟩)

def psiR (n : Nat) (y : (Fin (n + 3) × Fin (n + 3)) × Fin (n + 1)) : Fin (n + 3) × (Fin (n + 2) × Fin (n + 2)) :=
  let m := if (if y.2.val < y.1.2.val - 1 then y.2.val else y.2.val + 1) < y.1.1.val
    then (if y.2.val < y.1.2.val - 1 then y.2.val else y.2.val + 1)
    else (if y.2.val < y.1.2.val - 1 then y.2.val else y.2.val + 1) + 1
  (⟨min m (n + 2), by omega⟩,
   (⟨min (if y.1.1.val < m then y.1.1.val else y.1.1.val - 1) (n + 1), by omega⟩,
    ⟨min (if y.1.2.val < m then y.1.2.val else y.1.2.val - 1) (n + 1), by omega⟩))

def termA {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → L.mod.Carrier) (xs : Fin (n + 3) → HomInput L)
    (y : (Fin (n + 3) × Fin (n + 3)) × Fin (n + 1)) : L.mod.Carrier :=
  if h : y.1.1.val < y.1.2.val then
  signSmul L.mod (pullPairSignBool xs y.1.1 ⟨y.1.2.val - 1, by omega⟩)
    (signSmul L.mod (pullSignBool (finCons (homBracket L (xs y.1.1) (xs y.1.2))
        (finRemove ⟨y.1.2.val - 1, by omega⟩ (finRemove y.1.1 xs))) y.2.succ)
      (L.bracket ((finRemove ⟨y.1.2.val - 1, by omega⟩ (finRemove y.1.1 xs)) y.2).val
        (f (finCons (homBracket L (xs y.1.1) (xs y.1.2))
          (finRemove y.2 (finRemove ⟨y.1.2.val - 1, by omega⟩ (finRemove y.1.1 xs)))))))
  else 0

set_option maxHeartbeats 4000000 in
theorem partR {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → L.mod.Carrier) (xs : Fin (n + 3) → HomInput L) :
    dAdjRaw L (dTrivRaw L L.mod f) xs =
      ∑ y ∈ ((Finset.univ : Finset (Fin (n + 3) × Fin (n + 3))).filter (fun p => p.1 < p.2)) ×ˢ
        (Finset.univ : Finset (Fin (n + 1))), termA L f xs y := by
  rw [dAdj_eq]
  simp only [dTriv_pair, br_neg_right, br_sum_right, signSmul_neg, signSmul_sum, Finset.sum_neg_distrib]
  rw [← Finset.sum_product', neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
  apply Finset.sum_nbij' (phiR n) (psiR n)
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq ⊢
    unfold phiR; dsimp only; try simp only [and_true, true_and]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq ⊢
    unfold psiR; dsimp only; try simp only [and_true, true_and]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def] at hq
    obtain ⟨l, u, v⟩ := q
    simp only at hq
    unfold phiR psiR
    simp only [Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def] at hq
    obtain ⟨⟨i, j⟩, t⟩ := q
    simp only at hq
    unfold phiR psiR
    simp only [Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
    obtain ⟨l, u, v⟩ := q
    simp only at hq ⊢
    have hlt : (phiR n (l, u, v)).1.1.val < (phiR n (l, u, v)).1.2.val := by
      unfold phiR; simp only; split_ifs <;> omega
    unfold termA
    rw [dif_pos hlt, ptR f xs l u v hq (phiR n (l, u, v)).1.1 (phiR n (l, u, v)).1.2 (phiR n (l, u, v)).2
      (by unfold phiR; simp only; split_ifs <;> omega) (by unfold phiR; simp only; split_ifs <;> omega)
      (by unfold phiR; simp only; split_ifs <;> omega)]

theorem dTriv_add_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (g h : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun ys => g ys + h ys) xs = dTrivRaw L M g xs + dTrivRaw L M h xs := by
  cases n with
  | zero => exact (add_zero (0 : M.Carrier)).symm
  | succ n =>
    rw [dTriv_eq, dTriv_eq, dTriv_eq, ← neg_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    split_ifs
    · rw [signSmul_add]
    · simp

theorem dAdj_add_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (g h : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dAdjRaw L (fun ys => g ys + h ys) xs = dAdjRaw L g xs + dAdjRaw L h xs := by
  rw [dAdj_eq, dAdj_eq, dAdj_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [br_add_right, signSmul_add]

theorem dTriv_zero_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun _ : Fin n → HomInput L => (0 : M.Carrier)) xs = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [dTriv_eq]
    simp [signSmul_zero]

theorem dAdj_zero_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (xs : Fin (n + 1) → HomInput L) :
    dAdjRaw L (fun _ : Fin n → HomInput L => (0 : L.mod.Carrier)) xs = 0 := by
  rw [dAdj_eq]; simp [br_zero_right, signSmul_zero]

theorem dTriv_arity0 {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R)
    (f : (Fin 0 → HomInput L) → M.Carrier) : dTrivRaw L M f = fun _ => (0 : M.Carrier) := rfl

theorem dTriv_dAdj_succ {R : CommRingData} (L : PosGradedLieSuperAlg R) {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → L.mod.Carrier) (xs : Fin (n + 3) → HomInput L) :
    dTrivRaw L L.mod (dAdjRaw L f) xs =
      -(∑ p ∈ (Finset.univ : Finset (Fin (n + 3) × Fin (n + 3))).filter (fun p => p.1 < p.2),
        signSmul L.mod (pullPairSignBool xs p.1 ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
          (L.bracket (homBracket L (xs p.1) (xs p.2)).val
            (f (finRemove ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ (finRemove p.1 xs))))) -
      ∑ y ∈ ((Finset.univ : Finset (Fin (n + 3) × Fin (n + 3))).filter (fun p => p.1 < p.2)) ×ˢ
        (Finset.univ : Finset (Fin (n + 1))), termA L f xs y := by
  rw [dTriv_pair, Finset.sum_product, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  unfold triTerm
  rw [dAdj_cons, signSmul_add, signSmul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  unfold termA
  simp only
  rw [dif_pos (show p.1.val < p.2.val from hp)]

theorem dTriv_dAdj_zero {R : CommRingData} (L : PosGradedLieSuperAlg R)
    (f : (Fin 0 → HomInput L) → L.mod.Carrier) (xs : Fin 2 → HomInput L) :
    dTrivRaw L L.mod (dAdjRaw L f) xs =
      -(∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2),
        signSmul L.mod (pullPairSignBool xs p.1 ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
          (L.bracket (homBracket L (xs p.1) (xs p.2)).val
            (f (finRemove ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ (finRemove p.1 xs))))) := by
  rw [dTriv_pair]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  unfold triTerm
  congr 1
  rw [dAdj_eq, Fin.sum_univ_one]
  have e0 : pullSignBool (finCons (homBracket L (xs p.1) (xs p.2))
      (finRemove ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ (finRemove p.1 xs))) 0 = false := by
    rw [pullSign_eq, Fin.val_zero, prefixPar_zero]; simp
  rw [e0]
  show L.bracket (homBracket L (xs p.1) (xs p.2)).val (f _) = _
  congr 2

theorem dCE_sq_core {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hdeg : ∀ ys, ∃ k, L.IsDeg k (f ys))
    (hTT : ∀ xs, dTrivRaw L L.mod (dTrivRaw L L.mod f) xs = 0) :
    dCERaw L (dCERaw L f) = fun _ => L.mod.zero := by
  funext xs
  show dTrivRaw L L.mod (fun ys => dTrivRaw L L.mod f ys + dAdjRaw L f ys) xs +
    dAdjRaw L (fun ys => dTrivRaw L L.mod f ys + dAdjRaw L f ys) xs = 0
  rw [dTriv_add_fun, dAdj_add_fun, hTT, zero_add]
  cases n with
  | zero =>
    have h0 : dAdjRaw L (dTrivRaw L L.mod f) xs = 0 := dAdj_zero_fun L xs
    rw [dTriv_dAdj_zero, partQ f hdeg, h0]
    abel
  | succ n =>
    rw [dTriv_dAdj_succ, partR, partQ f hdeg]
    abel

theorem pair_split {β : Type} [AddCommMonoid β] {m : Nat} (G : Fin (m + 2) → Fin (m + 2) → β) :
    ∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p => p.1 < p.2), G p.1 p.2 =
      ∑ t : Fin (m + 1), G 0 t.succ +
      ∑ q ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2),
        G q.1.succ q.2.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product,
    ← Finset.univ_product_univ, Finset.sum_product, Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]; simp
  · apply Finset.sum_congr rfl; intro u _
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_lt_succ_iff]

def iotaC {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {m : Nat}
    (f : (Fin (m + 1) → HomInput L) → M.Carrier) (b : HomInput L) :
    (Fin m → HomInput L) → M.Carrier := fun Z => f (finCons b Z)

def kappaC {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {m : Nat}
    (f : (Fin (m + 1) → HomInput L) → M.Carrier) (b : HomInput L) :
    (Fin (m + 1) → HomInput L) → M.Carrier := fun W =>
  -(∑ t : Fin (m + 1), signSmul M (pullSignBool W t) (f (finCons (homBracket L b (W t)) (finRemove t W))))

theorem cons_cons_swap {α : Type} {m : Nat} (b c : α) (W : Fin m → α) :
    finCons c (finCons b W) = finSwapAdj (finCons b (finCons c W)) 0 (by omega) := by
  funext k
  rw [finSwapAdj_val]
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => rfl

theorem iota_sam {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {m : Nat}
    {f : (Fin (m + 1) → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f) (b : HomInput L) :
    IsSuperAltMultilinear L M (iotaC f b) := by
  refine sam_of (fun j xs xs1 xs2 h => sam_add hf (h.cons_succ b))
    (fun j r xs xs1 h => sam_smul hf (h.cons_succ b)) (fun xs i hi => ?_)
  unfold iotaC
  rw [cons_swap, hf.2.2]
  rfl

theorem triTerm_cons_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {m : Nat}
    (f : (Fin (m + 1) → HomInput L) → M.Carrier) (b : HomInput L) (W : Fin (m + 1) → HomInput L)
    (t : Fin (m + 1)) :
    triTerm L M f (finCons b W) 0 t.succ =
      signSmul M (pullSignBool W t) (f (finCons (homBracket L b (W t)) (finRemove t W))) := by
  unfold triTerm
  have e1 : (⟨t.succ.val - 1, by have := t.isLt; simp; omega⟩ : Fin (m + 1)) = t := Fin.ext (by simp)
  have e2 : finRemove (0 : Fin (m + 2)) (finCons b W) = W := by funext k; rfl
  rw [e1, e2]
  have e3 : pullPairSignBool (finCons b W) 0 t = pullSignBool W t := by
    unfold pullPairSignBool
    rw [e2, pullSign_eq, Fin.val_zero, prefixPar_zero]; simp
  rw [e3]; rfl

theorem triTerm_cons_succ {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {m : Nat}
    (f : (Fin (m + 2) → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f)
    (b : HomInput L) (W : Fin (m + 2) → HomInput L) (u v : Fin (m + 2)) (huv : u.val < v.val) :
    triTerm L M f (finCons b W) u.succ v.succ = - triTerm L M (iotaC f b) W u v := by
  unfold triTerm iotaC
  rw [sgn_closed (finCons b W) u.succ v.succ (by simp; omega), sgn_closed W u v huv]
  have e1 : (⟨v.succ.val - 1, by have := v.isLt; simp only [Fin.val_succ]; omega⟩ : Fin (m + 2)) = v :=
    Fin.ext (by simp)
  have hv : v = (⟨v.val - 1, by omega⟩ : Fin (m + 1)).succ := Fin.ext (by simp; omega)
  have e2 : finRemove v (finRemove u.succ (finCons b W)) =
      finCons b (finRemove ⟨v.val - 1, by omega⟩ (finRemove u W)) := by
    rw [finRemove_cons_succ]
    conv_lhs => rw [hv]
    rw [finRemove_cons_succ]
  rw [e1, e2]
  have e4 : finCons b W u.succ = W u := rfl
  have e5 : finCons b W v.succ = W v := rfl
  rw [e4, e5, cons_cons_swap, hf.2.2, ← signSmul_xor, neg_signSmul]
  congr 1
  simp only [Fin.val_succ]
  rw [prefixPar_cons_succ _ _ u.val (by omega), prefixPar_cons_succ _ _ v.val (by omega), amod,
    show v.val + 1 - 1 = v.val by omega]
  have e6 : (finCons b (finCons (homBracket L (W u) (W v))
      (finRemove ⟨v.val - 1, by omega⟩ (finRemove u W))) ⟨0, by omega⟩).par = b.par := rfl
  have e7 : (finCons b (finCons (homBracket L (W u) (W v))
      (finRemove ⟨v.val - 1, by omega⟩ (finRemove u W))) ⟨0 + 1, by omega⟩).par =
      xor (W u).par (W v).par := rfl
  rw [e6, e7, par_sub1 v.val (by omega)]
  generalize prefixPar W u.val = P
  generalize prefixPar W v.val = Q
  generalize (W u).par = a
  generalize (W v).par = c
  generalize b.par = d
  generalize (u.val % 2 == 1) = e
  generalize (v.val % 2 == 1) = g
  revert P Q a c d e g; decide

theorem dTriv_cons {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {m : Nat}
    (f : (Fin (m + 1) → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f)
    (b : HomInput L) (W : Fin (m + 1) → HomInput L) :
    dTrivRaw L M f (finCons b W) = kappaC L M f b W - dTrivRaw L M (iotaC f b) W := by
  cases m with
  | zero =>
    rw [dTriv_pair, pair_split]
    have h0 : dTrivRaw L M (iotaC f b) W = 0 := rfl
    rw [h0, sub_zero]
    unfold kappaC
    simp only [triTerm_cons_zero]
    have hE : ((Finset.univ : Finset (Fin 1 × Fin 1)).filter (fun p => p.1 < p.2)) = ∅ := by
      ext p; simp [Fin.lt_def]
    rw [hE, Finset.sum_empty, add_zero]
  | succ k =>
    rw [dTriv_pair, pair_split, dTriv_pair (f := iotaC f b)]
    unfold kappaC
    simp only [triTerm_cons_zero]
    rw [neg_add, sub_eq_add_neg, neg_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [triTerm_cons_succ f hf b W q.1 q.2 hq, neg_neg]

def homSign {R : CommRingData} (L : PosGradedLieSuperAlg R) (s : Bool) (x : HomInput L) : HomInput L where
  deg := x.deg
  deg_pos := x.deg_pos
  par := x.par
  val := signSmul L.mod s x.val
  is_hom := by
    cases s
    · exact x.is_hom
    · exact L.hom_neg _ _ _ x.is_hom

theorem f_lin3 {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {m : Nat}
    {f : (Fin (m + 1) → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f)
    (z z1 z2 : HomInput L) (Rr : Fin m → HomInput L) (s : Bool)
    (hd1 : z1.deg = z.deg) (hd2 : z2.deg = z.deg) (hp1 : z1.par = z.par) (hp2 : z2.par = z.par)
    (hv : z.val = z1.val + signSmul L.mod s z2.val) :
    f (finCons z Rr) = f (finCons z1 Rr) + signSmul M s (f (finCons z2 Rr)) := by
  rw [sam_add hf (AddRel.cons_zero Rr z z1 (homSign L s z2) hd1 hd2 hp1 hp2 hv)]
  congr 1
  apply sam_signval hf (j := ⟨0, by omega⟩) s
  · intro k hk
    obtain ⟨k, hkv⟩ := k
    cases k with
    | zero => exact absurd rfl hk
    | succ k => rfl
  · rfl
  · rfl
  · rfl

theorem partJ {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f)
    (b : HomInput L) (W : Fin (n + 2) → HomInput L) :
    ∑ t : Fin (n + 2), ∑ s : Fin (n + 1),
      signSmul M (xor (pullSignBool W t) (pullSignBool (finRemove t W) s))
        (f (finCons (homBracket L (homBracket L b (W t)) (finRemove t W s)) (finRemove s (finRemove t W)))) =
    ∑ p ∈ (Finset.univ : Finset (Fin (n + 2) × Fin (n + 2))).filter (fun p => p.1 < p.2),
      signSmul M (pullPairSignBool W p.1 ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
        (f (finCons (homBracket L b (homBracket L (W p.1) (W p.2)))
          (finRemove ⟨p.2.val - 1, by have := p.2.isLt; omega⟩ (finRemove p.1 W)))) := by
  have hsplit : ∀ (l : Fin (n + 2)) (t : Fin (n + 1)) (z : M.Carrier),
      z = (if l.val ≤ t.val then z else 0) + (if t.val < l.val then z else 0) := by
    intro l t z; split_ifs <;> first | omega | simp
  rw [Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun t _ => hsplit l t _))]
  simp only [Finset.sum_add_distrib]
  rw [pairs_LP1 (fun l t => signSmul M (xor (pullSignBool W l) (pullSignBool (finRemove l W) t))
      (f (finCons (homBracket L (homBracket L b (W l)) (finRemove l W t)) (finRemove t (finRemove l W))))),
    pairs_LP2 (fun l t => signSmul M (xor (pullSignBool W l) (pullSignBool (finRemove l W) t))
      (f (finCons (homBracket L (homBracket L b (W l)) (finRemove l W t)) (finRemove t (finRemove l W))))),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨i, j⟩ := p
  simp only at hp ⊢
  have hij : i.val < j.val := hp
  have e : xor (pullSignBool W i) (pullSignBool (finRemove i W) ⟨j.val - 1, by have := j.isLt; omega⟩)
      = pullPairSignBool W i ⟨j.val - 1, by have := j.isLt; omega⟩ := rfl
  rw [remove_at_gt W i j hij, remove_at_lt W i j hij, remove_remove_lt W i j hij,
    sign_rev W i j hij, e, Bool.xor_comm _ (pullPairSignBool W i _), signSmul_xor _ (pullPairSignBool W i _),
    ← signSmul_add]
  congr 1
  symm
  apply f_lin3 hf
  · show _ + _ + _ = _ + (_ + _); omega
  · show _ + _ + _ = _ + (_ + _); omega
  · show xor (xor _ _) _ = xor _ (xor _ _); rw [Bool.xor_assoc]
  · show xor (xor _ _) _ = xor _ (xor _ _); rw [Bool.xor_assoc, Bool.xor_comm (W j).par (W i).par]
  · show L.bracket b.val (L.bracket (W i).val (W j).val) =
      L.bracket (L.bracket b.val (W i).val) (W j).val + signSmul L.mod _ (L.bracket (L.bracket b.val (W j).val) (W i).val)
    rw [L.bracket_jacobi b.deg (W i).deg (W j).deg b.par (W i).par (W j).par _ _ _ b.is_hom (W i).is_hom (W j).is_hom]
    show L.bracket (L.bracket b.val (W i).val) (W j).val + _ = _
    congr 1
    rw [L.bracket_skew (W i).deg (b.deg + (W j).deg) (W i).par (xor b.par (W j).par) _ _ (W i).is_hom
      (L.bracket_hom _ _ _ _ _ _ b.is_hom (W j).is_hom), ← signSmul_xor]
    congr 1
    generalize b.par = a; generalize (W i).par = c; generalize (W j).par = d
    revert a c d; decide

set_option maxHeartbeats 4000000 in
theorem ptK {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin (n + 2) → HomInput L) → M.Carrier) (b : HomInput L) (xs : Fin (n + 3) → HomInput L)
    (l : Fin (n + 3)) (u v : Fin (n + 2)) (huv : u.val < v.val) (i j : Fin (n + 3)) (t : Fin (n + 1))
    (hi : i.val = if u.val < l.val then u.val else u.val + 1)
    (hj : j.val = if v.val < l.val then v.val else v.val + 1)
    (ht : t.val = l.val - (if i.val < l.val then 1 else 0) - (if j.val < l.val then 1 else 0)) :
    -(signSmul M (pullSignBool xs l) (triTerm L M (iotaC f (homBracket L b (xs l))) (finRemove l xs) u v)) =
      signSmul M (pullPairSignBool xs i ⟨j.val - 1, by omega⟩)
        (signSmul M (pullSignBool (finCons (homBracket L (xs i) (xs j))
            (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))) t.succ)
          (f (finCons (homBracket L b ((finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) t))
            (finCons (homBracket L (xs i) (xs j))
              (finRemove t (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs))))))) := by
  have hij : i.val < j.val := by split_ifs at hi hj <;> omega
  have hli : l.val ≠ i.val := by split_ifs at hi <;> omega
  have hlj : l.val ≠ j.val := by split_ifs at hj <;> omega
  have hWu : finRemove l xs u = xs i := by
    rw [finRemove_val]; apply fcongr; simp only; split_ifs at hi ⊢ <;> omega
  have hWv : finRemove l xs v = xs j := by
    rw [finRemove_val]; apply fcongr; simp only; split_ifs at hj ⊢ <;> omega
  have hRt : finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs) t = xs l := by
    rw [finRemove_val, finRemove_val]; apply fcongr; simp only
    split_ifs at ht ⊢ <;> omega
  have hrest : finRemove ⟨v.val - 1, by omega⟩ (finRemove u (finRemove l xs)) =
      finRemove t (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) := by
    funext k; simp only [finRemove_val]; apply fcongr; simp only
    split_ifs at hi hj ht <;> split_ifs <;> omega
  unfold triTerm iotaC
  rw [hWu, hWv, hrest, hRt, ← signSmul_xor, ← signSmul_xor, neg_signSmul]
  congr 1
  -- sign identity
  have sk1 : finSkip l u = i := Fin.ext (by rw [finSkip_val]; exact hi.symm)
  have sk2 : finSkip l v = j := Fin.ext (by rw [finSkip_val]; exact hj.symm)
  have hsv : (⟨v.val - 1, by omega⟩ : Fin (n + 1)) = ⟨v.val - 1, by omega⟩ := rfl
  rw [sgn_closed (finRemove l xs) u v huv, sgn_closed xs i j hij, hWu, hWv,
    prefixPar_remove' xs l u, prefixPar_remove' xs l v, sk1, sk2, pullSign_eq, pullSign_eq]
  have hcs : finCons (homBracket L (xs i) (xs j)) (finRemove ⟨j.val - 1, by omega⟩ (finRemove i xs)) t.succ
      = xs l := hRt
  rw [hcs, Fin.val_succ, prefixPar_cons_succ _ _ t.val (by omega),
    prefixPar_remove' (finRemove i xs) ⟨j.val - 1, by omega⟩ t]
  have sk3v : (finSkip (⟨j.val - 1, by omega⟩ : Fin (n + 2)) t).val =
      if l.val < i.val then l.val else l.val - 1 := by
    rw [finSkip_val]; simp only; split_ifs at ht ⊢ <;> omega
  obtain ⟨s, hs⟩ : ∃ s : Fin (n + 2), finSkip (⟨j.val - 1, by omega⟩ : Fin (n + 2)) t = s := ⟨_, rfl⟩
  rw [hs] at sk3v ⊢
  have sk4 : finSkip i s = l := Fin.ext (by rw [finSkip_val, sk3v]; split_ifs <;> omega)
  rw [prefixPar_remove' xs i s, sk4]
  have hY : finRemove i xs ⟨j.val - 1, by omega⟩ = xs j := remove_at_gt xs i j hij
  rw [hY, sk3v]
  have key : ∀ x y : Bool, x = xor true y → xor true x = y := by decide
  apply key
  show xor (xor (l.val % 2 == 1) ((xs l).par && prefixPar xs l.val)) _ =
    xor true (xor _ (xor ((t.val + 1) % 2 == 1) ((xs l).par &&
      xor (xor (xs i).par (xs j).par) _)))
  rw [amod]
  -- case analysis on position of l
  rcases lt_or_gt_of_ne hli with h1 | h1
  · -- l < i < j
    have hu' : u.val = i.val - 1 := by split_ifs at hi <;> omega
    have hv' : v.val = j.val - 1 := by split_ifs at hj <;> omega
    have ht' : t.val = l.val := by split_ifs at ht <;> omega
    rw [hu', hv', ht', par_sub1 i.val (by omega), show j.val - 1 - 1 = j.val - 2 by omega,
      par_sub2 j.val (by omega), if_pos h1, if_pos (show l.val < j.val by omega),
      if_pos h1, if_neg (show ¬ (j.val - 1 < l.val) by omega), if_neg (show ¬ i.val < l.val by omega),
      par_sub1 j.val (by omega)]
    generalize prefixPar xs l.val = A
    generalize prefixPar xs i.val = B
    generalize prefixPar xs j.val = C
    generalize (xs l).par = a
    generalize (xs i).par = b
    generalize (xs j).par = c
    generalize (l.val % 2 == 1) = d
    generalize (i.val % 2 == 1) = e
    generalize (j.val % 2 == 1) = g
    generalize ((j.val - 1) % 2 == 1) = h
    revert A B C a b c d e g h; decide
  · rcases lt_or_gt_of_ne hlj with h2 | h2
    · -- i < l < j
      have hu' : u.val = i.val := by split_ifs at hi <;> omega
      have hv' : v.val = j.val - 1 := by split_ifs at hj <;> omega
      have ht' : t.val = l.val - 1 := by split_ifs at ht <;> omega
      rw [hu', hv', ht', show j.val - 1 - 1 = j.val - 2 by omega,
        par_sub2 j.val (by omega), if_neg (show ¬ l.val < i.val by omega), if_pos h2,
        if_neg (show ¬ l.val < i.val by omega), if_neg (show ¬ (j.val - 1 < l.val - 1) by omega),
        if_pos (show i.val < l.val by omega), par_sub1 l.val (by omega), par_sub1 j.val (by omega)]
      generalize prefixPar xs l.val = A
      generalize prefixPar xs i.val = B
      generalize prefixPar xs j.val = C
      generalize (xs l).par = a
      generalize (xs i).par = b
      generalize (xs j).par = c
      generalize (l.val % 2 == 1) = d
      generalize (i.val % 2 == 1) = e
      generalize (j.val % 2 == 1) = g
      generalize ((j.val - 1) % 2 == 1) = h
      revert A B C a b c d e g h; decide
    · -- i < j < l
      have hu' : u.val = i.val := by split_ifs at hi <;> omega
      have hv' : v.val = j.val := by split_ifs at hj <;> omega
      have ht' : t.val = l.val - 2 := by split_ifs at ht <;> omega
      rw [hu', hv', ht', if_neg (show ¬ l.val < i.val by omega), if_neg (show ¬ l.val < j.val by omega),
        if_neg (show ¬ l.val < i.val by omega), if_pos (show j.val - 1 < l.val - 1 by omega),
        if_pos (show i.val < l.val by omega), par_sub2 l.val (by omega), par_sub1 j.val (by omega)]
      generalize prefixPar xs l.val = A
      generalize prefixPar xs i.val = B
      generalize prefixPar xs j.val = C
      generalize (xs l).par = a
      generalize (xs i).par = b
      generalize (xs j).par = c
      generalize (l.val % 2 == 1) = d
      generalize (i.val % 2 == 1) = e
      generalize (j.val % 2 == 1) = g
      generalize ((j.val - 1) % 2 == 1) = h
      revert A B C a b c d e g h; decide

def termK {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (f : (Fin (n + 2) → HomInput L) → M.Carrier) (b : HomInput L) (xs : Fin (n + 3) → HomInput L)
    (y : (Fin (n + 3) × Fin (n + 3)) × Fin (n + 1)) : M.Carrier :=
  if h : y.1.1.val < y.1.2.val then
  signSmul M (pullPairSignBool xs y.1.1 ⟨y.1.2.val - 1, by omega⟩)
    (signSmul M (pullSignBool (finCons (homBracket L (xs y.1.1) (xs y.1.2))
        (finRemove ⟨y.1.2.val - 1, by omega⟩ (finRemove y.1.1 xs))) y.2.succ)
      (f (finCons (homBracket L b ((finRemove ⟨y.1.2.val - 1, by omega⟩ (finRemove y.1.1 xs)) y.2))
        (finCons (homBracket L (xs y.1.1) (xs y.1.2))
          (finRemove y.2 (finRemove ⟨y.1.2.val - 1, by omega⟩ (finRemove y.1.1 xs)))))))
  else 0

set_option maxHeartbeats 4000000 in
theorem partK {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin (n + 2) → HomInput L) → M.Carrier) (b : HomInput L) (xs : Fin (n + 3) → HomInput L) :
    ∑ l : Fin (n + 3), signSmul M (pullSignBool xs l)
        (dTrivRaw L M (iotaC f (homBracket L b (xs l))) (finRemove l xs)) =
      ∑ y ∈ ((Finset.univ : Finset (Fin (n + 3) × Fin (n + 3))).filter (fun p => p.1 < p.2)) ×ˢ
        (Finset.univ : Finset (Fin (n + 1))), termK L M f b xs y := by
  simp only [dTriv_pair, signSmul_neg, signSmul_sum, Finset.sum_neg_distrib]
  rw [← Finset.sum_neg_distrib]
  simp only [← Finset.sum_neg_distrib]
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (phiR n) (psiR n)
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq ⊢
    unfold phiR; dsimp only; try simp only [and_true, true_and]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq ⊢
    unfold psiR; dsimp only; try simp only [and_true, true_and]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def] at hq
    obtain ⟨l, u, v⟩ := q
    simp only at hq
    unfold phiR psiR
    simp only [Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def] at hq
    obtain ⟨⟨i, j⟩, t⟩ := q
    simp only at hq
    unfold phiR psiR
    simp only [Prod.mk.injEq, Fin.ext_iff]
    split_ifs <;> omega
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hq
    obtain ⟨l, u, v⟩ := q
    simp only at hq ⊢
    have hlt : (phiR n (l, u, v)).1.1.val < (phiR n (l, u, v)).1.2.val := by
      unfold phiR; simp only; split_ifs <;> omega
    unfold termK
    rw [dif_pos hlt, ← ptK f b xs l u v hq (phiR n (l, u, v)).1.1 (phiR n (l, u, v)).1.2 (phiR n (l, u, v)).2
      (by unfold phiR; simp only; split_ifs <;> omega) (by unfold phiR; simp only; split_ifs <;> omega)
      (by unfold phiR; simp only; split_ifs <;> omega)]

theorem kappa_cons {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin (n + 2) → HomInput L) → M.Carrier) (b d : HomInput L) (Rr : Fin (n + 1) → HomInput L) :
    kappaC L M f b (finCons d Rr) = -(f (finCons (homBracket L b d) Rr) +
      ∑ s : Fin (n + 1), signSmul M (pullSignBool (finCons d Rr) s.succ)
        (f (finCons (homBracket L b (Rr s)) (finCons d (finRemove s Rr))))) := by
  unfold kappaC
  congr 1
  rw [Fin.sum_univ_succ]
  have e0 : pullSignBool (finCons d Rr) 0 = false := by
    rw [pullSign_eq, Fin.val_zero, prefixPar_zero]; simp
  have e1 : finRemove (0 : Fin (n + 2)) (finCons d Rr) = Rr := by funext k; rfl
  rw [e0, e1]
  congr 1
  apply Finset.sum_congr rfl; intro s _
  rw [finRemove_cons_succ]; rfl

theorem kappa_cons0 {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R}
    (f : (Fin 1 → HomInput L) → M.Carrier) (b d : HomInput L) (Rr : Fin 0 → HomInput L) :
    kappaC L M f b (finCons d Rr) = -(f (finCons (homBracket L b d) Rr)) := by
  unfold kappaC
  congr 1
  rw [Fin.sum_univ_one]
  have e0 : pullSignBool (finCons d Rr) 0 = false := by
    rw [pullSign_eq, Fin.val_zero, prefixPar_zero]; simp
  rw [e0]
  rfl

theorem dTriv_neg_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (h : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun ys => -h ys) xs = -dTrivRaw L M h xs := by
  cases n with
  | zero => exact neg_zero.symm
  | succ n =>
    rw [dTriv_eq, dTriv_eq, neg_neg, neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro k _
    split_ifs
    · rw [signSmul_neg]
    · simp

theorem dTriv_sub_fun {R : CommRingData} (L : PosGradedLieSuperAlg R) (M : RMod R) {n : Nat}
    (g h : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun ys => g ys - h ys) xs = dTrivRaw L M g xs - dTrivRaw L M h xs := by
  simp only [sub_eq_add_neg]
  rw [dTriv_add_fun L M g (fun ys => -h ys), dTriv_neg_fun]

theorem signSmul_sub {R : CommRingData} (M : RMod R) (a : Bool) (x y : M.Carrier) :
    signSmul M a (x - y) = signSmul M a x - signSmul M a y := by
  cases a <;> simp [signSmul_eq]; abel

theorem KD_left {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f)
    (b : HomInput L) (W : Fin (n + 2) → HomInput L) :
    kappaC L M (dTrivRaw L M f) b W =
      (∑ t : Fin (n + 2), ∑ s : Fin (n + 1),
        signSmul M (xor (pullSignBool W t) (pullSignBool (finRemove t W) s))
          (f (finCons (homBracket L (homBracket L b (W t)) (finRemove t W s)) (finRemove s (finRemove t W))))) +
      ∑ l : Fin (n + 2), signSmul M (pullSignBool W l)
        (dTrivRaw L M (iotaC f (homBracket L b (W l))) (finRemove l W)) := by
  show -(∑ t : Fin (n + 2), signSmul M (pullSignBool W t)
      (dTrivRaw L M f (finCons (homBracket L b (W t)) (finRemove t W)))) = _
  have key : ∀ t : Fin (n + 2), signSmul M (pullSignBool W t)
      (dTrivRaw L M f (finCons (homBracket L b (W t)) (finRemove t W))) =
      -(∑ s : Fin (n + 1), signSmul M (xor (pullSignBool W t) (pullSignBool (finRemove t W) s))
          (f (finCons (homBracket L (homBracket L b (W t)) (finRemove t W s)) (finRemove s (finRemove t W))))) -
        signSmul M (pullSignBool W t) (dTrivRaw L M (iotaC f (homBracket L b (W t))) (finRemove t W)) := by
    intro t
    rw [dTriv_cons f hf, signSmul_sub]
    congr 1
    unfold kappaC
    rw [signSmul_neg, signSmul_sum]
    simp only [← signSmul_xor]
  rw [Finset.sum_congr rfl (fun t _ => key t), Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

theorem KD {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin (n + 1) → HomInput L) → M.Carrier) (hf : IsSuperAltMultilinear L M f)
    (b : HomInput L) (W : Fin (n + 2) → HomInput L) :
    kappaC L M (dTrivRaw L M f) b W = dTrivRaw L M (kappaC L M f b) W := by
  rw [KD_left f hf b W, partJ f hf b W, dTriv_pair]
  cases n with
  | zero =>
    have h0 : ∀ l : Fin 2, signSmul M (pullSignBool W l)
        (dTrivRaw L M (iotaC f (homBracket L b (W l))) (finRemove l W)) = 0 := by
      intro l; exact signSmul_zero M _
    rw [Finset.sum_congr rfl (fun l _ => h0 l), Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    unfold triTerm
    rw [kappa_cons0, signSmul_neg, neg_neg]
  | succ n =>
    rw [partK f b W, ← Finset.sum_neg_distrib, Finset.sum_product, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    unfold triTerm
    rw [kappa_cons, signSmul_neg, neg_neg, signSmul_add, signSmul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    unfold termK
    simp only
    rw [dif_pos (show p.1.val < p.2.val from hp)]

theorem cons_eta {α : Type} {n : Nat} (xs : Fin (n + 1) → α) :
    finCons (xs 0) (fun k => xs k.succ) = xs := by
  funext k
  obtain ⟨k, hk⟩ := k
  cases k with
  | zero => rfl
  | succ k => rfl

theorem dTriv_sq {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} :
    ∀ (N : Nat) (f : (Fin N → HomInput L) → M.Carrier), IsSuperAltMultilinear L M f →
      ∀ xs, dTrivRaw L M (dTrivRaw L M f) xs = 0
  | 0, f, _, xs => dTriv_zero_fun L M xs
  | m + 1, f, hf, xs => by
    rw [← cons_eta xs, dTriv_cons (dTrivRaw L M f) (dTriv_sam hf)]
    have hI : iotaC (dTrivRaw L M f) (xs 0) =
        fun W => kappaC L M f (xs 0) W - dTrivRaw L M (iotaC f (xs 0)) W := by
      funext W; exact dTriv_cons f hf (xs 0) W
    rw [hI, dTriv_sub_fun, dTriv_sq m (iotaC f (xs 0)) (iota_sam hf (xs 0)), sub_zero, KD f hf, sub_self]

theorem natFinSum_eq : ∀ {n : Nat} (f : Fin n → Nat), natFinSum f = ∑ i, f i
  | 0, f => by simp [natFinSum]
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← natFinSum_eq (fun i => f i.succ)]
    rfl

theorem finSkip_eq_succAbove {n : Nat} (i : Fin (n + 1)) (k : Fin n) : finSkip i k = i.succAbove k := by
  apply Fin.ext
  rw [finSkip_val]
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem totalDeg_remove {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 1) → HomInput L) (i : Fin (n + 1)) :
    totalDeg xs = (xs i).deg + totalDeg (finRemove i xs) := by
  unfold totalDeg
  rw [natFinSum_eq, natFinSum_eq, Fin.sum_univ_succAbove _ i]
  congr 1

theorem totalDeg_cons {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (x : HomInput L) (ys : Fin n → HomInput L) :
    totalDeg (finCons x ys) = x.deg + totalDeg ys := rfl

theorem totalDeg_tri {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin (n + 2) → HomInput L) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    totalDeg (finCons (homBracket L (xs i) (finRemove i xs j)) (finRemove j (finRemove i xs))) =
      totalDeg xs := by
  rw [totalDeg_cons, totalDeg_remove xs i, totalDeg_remove (finRemove i xs) j]
  show (xs i).deg + (finRemove i xs j).deg + _ = _
  omega

theorem isDeg_sum {R : CommRingData} (L : PosGradedLieSuperAlg R) (k : Int) {ι : Type}
    (s : Finset ι) (g : ι → L.mod.Carrier) (h : ∀ i ∈ s, L.IsDeg k (g i)) :
    L.IsDeg k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.deg_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact L.deg_add k _ _ (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isDeg_sign {R : CommRingData} (L : PosGradedLieSuperAlg R) (k : Int) (b : Bool)
    (x : L.mod.Carrier) (h : L.IsDeg k x) : L.IsDeg k (signSmul L.mod b x) := by
  cases b
  · exact h
  · exact L.deg_neg k x h

theorem dTriv_vanish {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L)
    (h : ∀ ys, totalDeg ys = totalDeg xs → f ys = 0) : dTrivRaw L M f xs = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [dTriv_eq]
    have : ∀ i j, (if (i : Fin (n + 2)).val ≤ (j : Fin (n + 1)).val then signSmul M (pullPairSignBool xs i j)
        (f (finCons (homBracket L (xs i) (finRemove i xs j)) (finRemove j (finRemove i xs)))) else 0) = 0 := by
      intro i j
      split_ifs
      · rw [h _ (totalDeg_tri xs i j), signSmul_zero]
      · rfl
    simp only [this, Finset.sum_const_zero, neg_zero]

theorem dTriv_isDeg {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L) (k : Int)
    (h : ∀ ys, totalDeg ys = totalDeg xs → L.IsDeg k (f ys)) : L.IsDeg k (dTrivRaw L L.mod f xs) := by
  cases n with
  | zero => exact L.deg_zero k
  | succ n =>
    rw [dTriv_eq]
    apply L.deg_neg
    apply isDeg_sum; intro i _
    apply isDeg_sum; intro j _
    split_ifs
    · exact isDeg_sign L k _ _ (h _ (totalDeg_tri xs i j))
    · exact L.deg_zero k

theorem dAdj_vanish {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (f : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L)
    (h : ∀ i, f (finRemove i xs) = 0) : dAdjRaw L f xs = 0 := by
  rw [dAdj_eq]
  simp [h, br_zero_right, signSmul_zero]

theorem dAdj_isDeg {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (m : Int)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (xs : Fin (n + 1) → HomInput L)
    (h : ∀ ys, L.IsDeg (Int.ofNat (totalDeg ys) + m) (f ys)) :
    L.IsDeg (Int.ofNat (totalDeg xs) + m) (dAdjRaw L f xs) := by
  rw [dAdj_eq]
  apply isDeg_sum; intro i _
  apply isDeg_sign
  have := L.bracket_deg (xs i).deg _ (xs i).par (xs i).val _ (xs i).is_hom (h (finRemove i xs))
  rw [totalDeg_remove xs i]
  convert this using 1
  simp only [Int.ofNat_eq_coe]; push_cast; ring

theorem P1a {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat)
    (f : (Fin n → HomInput L) → R.Carrier) (hf : IsScalarCochain L p n f) :
    IsScalarCochain L p (n + 1) (dTrivRaw L (rModSelf R) f) ∧
      dTrivRaw L (rModSelf R) (dTrivRaw L (rModSelf R) f) = fun _ => R.zero :=
  ⟨⟨dTriv_sam hf.1, fun xs hxs => dTriv_vanish (M := rModSelf R) f xs (fun ys hy => hf.2 ys (hy ▸ hxs))⟩,
    funext fun xs => dTriv_sq (M := rModSelf R) n f hf.1 xs⟩

theorem P1b {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : IsAdjCochain L m n f) :
    IsAdjCochain L m (n + 1) (dTrivRaw L L.mod f) ∧
        IsAdjCochain L m (n + 1) (dAdjRaw L f) ∧
        IsAdjCochain L m (n + 1) (dCERaw L f) ∧
        dTrivRaw L L.mod (dTrivRaw L L.mod f) = (fun _ => L.mod.zero) ∧
        dCERaw L (dCERaw L f) = fun _ => L.mod.zero := by
  have h1 : IsAdjCochain L m (n + 1) (dTrivRaw L L.mod f) :=
    ⟨dTriv_sam hf.1, fun xs => dTriv_isDeg f xs _ (fun ys hy => hy ▸ hf.2 ys)⟩
  have h2 : IsAdjCochain L m (n + 1) (dAdjRaw L f) :=
    ⟨dAdj_sam hf.1, fun xs => dAdj_isDeg m f xs hf.2⟩
  exact ⟨h1, h2, ⟨sam_add_fun h1.1 h2.1, fun xs => L.deg_add _ _ _ (h1.2 xs) (h2.2 xs)⟩,
    funext fun xs => dTriv_sq n f hf.1 xs,
    dCE_sq_core f (fun ys => ⟨_, hf.2 ys⟩) (dTriv_sq n f hf.1)⟩

theorem filt_triv {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (p : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) :
    InFilt L p (dTrivRaw L L.mod f) :=
  fun xs hxs => dTriv_vanish f xs (fun ys hy => hf ys (hy ▸ hxs))

theorem filt_adj {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (p : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) :
    InFilt L (p + 1) (dAdjRaw L f) :=
  fun xs hxs => dAdj_vanish f xs (fun i => hf _ (by
    have := totalDeg_remove xs i; have := (xs i).deg_pos; omega))

theorem filt_ce {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (p : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) :
    InFilt L p (dCERaw L f) := by
  intro xs hxs
  show dTrivRaw L L.mod f xs + dAdjRaw L f xs = 0
  rw [filt_triv p f hf xs hxs, filt_adj p f hf xs (by omega)]; exact add_zero _

theorem P1c {R : CommRingData} (L : PosGradedLieSuperAlg R) (p n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) :
    InFilt L p (dTrivRaw L L.mod f) ∧ InFilt L (p + 1) (dAdjRaw L f) ∧ InFilt L p (dCERaw L f) :=
  ⟨filt_triv p f hf, filt_adj p f hf, filt_ce p f hf⟩

theorem dTriv_congr {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    (f g : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L)
    (h : ∀ ys, totalDeg ys = totalDeg xs → f ys = g ys) :
    dTrivRaw L M f xs = dTrivRaw L M g xs := by
  have := dTriv_vanish (fun ys => f ys - g ys) xs (fun ys hy => by simp [h ys hy])
  rw [dTriv_sub_fun] at this
  exact sub_eq_zero.mp this

theorem dAdj_decomp {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (p k : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f)
    (xs : Fin (n + 1) → HomInput L) (hx : totalDeg xs = p + k) :
    dAdjRaw L f xs = modFinSum L.mod (fun j : Fin k =>
      dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs) := by
  rw [modFinSum_eq, dAdj_eq]
  simp only [dAdjDegRaw, modFinSum_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  have hr := totalDeg_remove xs i
  have hd := (xs i).deg_pos
  by_cases hik : (xs i).deg ≤ k
  · rw [Finset.sum_eq_single (⟨(xs i).deg - 1, by omega⟩ : Fin k)]
    · rw [if_pos (by simp only; omega)]
      unfold homPartRaw
      rw [if_pos (by simp only; omega)]
    · intro b _ hb
      rw [if_neg]
      · rfl
      intro h; apply hb; apply Fin.ext; simp only; omega
    · simp
  · rw [hf _ (by omega)]
    rw [show L.bracket (xs i).val L.mod.zero = 0 from br_zero_right L _, signSmul_zero]
    symm; apply Finset.sum_eq_zero; intro j _
    rw [if_neg (by omega)]; rfl

theorem P2i {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat} (p : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hf : InFilt L p f) (k : Nat)
    (xs : Fin (n + 1) → HomInput L) (hx : totalDeg xs = p + k) :
    dCERaw L f xs =
      L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
        (modFinSum L.mod (fun j : Fin k =>
          dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs)) := by
  show dTrivRaw L L.mod f xs + dAdjRaw L f xs = _
  rw [dTriv_congr f (homPartRaw L (p + k) f) xs
    (fun ys hy => by unfold homPartRaw; rw [if_pos (hy.trans hx)]), dAdj_decomp p k f hf xs hx]
  rfl

theorem P2 {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat)
    (f : (Fin n → HomInput L) → L.mod.Carrier) (hfa : IsAdjCochain L m n f) (hf : InFilt L p f) :
      (∀ (k : Nat) (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
        dCERaw L f xs =
          L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
            (modFinSum L.mod (fun j : Fin k =>
              dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs))) ∧
      (∀ (r : Nat),
        InFilt L (p + r) (dCERaw L f) ↔
          ∀ (k : Nat), k < r → ∀ (xs : Fin (n + 1) → HomInput L), totalDeg xs = p + k →
            L.mod.add (dTrivRaw L L.mod (homPartRaw L (p + k) f) xs)
              (modFinSum L.mod (fun j : Fin k =>
                dAdjDegRaw L (j.val + 1) (homPartRaw L (p + k - (j.val + 1)) f) xs)) = L.mod.zero) ∧
      (∀ (r : Nat), 1 ≤ r → InFilt L (p + r) (dCERaw L f) →
        (∀ xs, totalDeg xs = p + r → homPartRaw L (p + r) f = (fun _ => L.mod.zero) →
          dCERaw L f xs =
            modFinSum L.mod (fun j : Fin r =>
              dAdjDegRaw L (j.val + 1) (homPartRaw L (p + r - (j.val + 1)) f) xs)) ∧
        dTrivRaw L L.mod (homPartRaw L (p + r) (dCERaw L f)) = fun _ => L.mod.zero) := by
  refine ⟨fun k xs hx => P2i p f hf k xs hx, fun r => ⟨?_, ?_⟩, fun r _ hF => ⟨?_, ?_⟩⟩
  · intro H k hk xs hx
    rw [← P2i p f hf k xs hx]; exact H xs (by omega)
  · intro H xs hxs
    by_cases hlt : totalDeg xs < p
    · exact filt_ce p f hf xs hlt
    · obtain ⟨k, hk⟩ : ∃ k, totalDeg xs = p + k := ⟨totalDeg xs - p, by omega⟩
      rw [P2i p f hf k xs hk]; exact H k (by omega) xs hk
  · intro xs hx h0
    rw [P2i p f hf r xs hx, h0]
    have : dTrivRaw L L.mod (fun _ : Fin n → HomInput L => L.mod.zero) xs = 0 :=
      dTriv_zero_fun L L.mod xs
    rw [this]; exact zero_add _
  · funext xs
    by_cases hx : totalDeg xs = p + r
    · have hg := (P1b L m n f hfa).2.2.1
      have h2 := P2i (p + r) (dCERaw L f) hF 0 xs (by omega)
      have h3 := congrFun (P1b L m n f hfa).2.2.2.2 xs
      rw [h2] at h3
      simp only [Nat.add_zero] at h3
      have h4 : modFinSum L.mod (fun j : Fin 0 =>
          dAdjDegRaw L (j.val + 1) (homPartRaw L (p + r - (j.val + 1)) (dCERaw L f)) xs) = 0 := rfl
      rw [h4] at h3
      exact (add_zero _).symm.trans h3
    · apply dTriv_vanish
      intro ys hy
      unfold homPartRaw; rw [if_neg (by omega)]; rfl

theorem dTriv_map {R : CommRingData} {L : PosGradedLieSuperAlg R} {M N : RMod R} {n : Nat}
    (φ : M.Carrier → N.Carrier) (P : M.Carrier → Prop)
    (P0 : P 0) (Padd : ∀ a b, P a → P b → P (a + b)) (Pneg : ∀ a, P a → P (-a))
    (φ0 : φ 0 = 0) (φadd : ∀ a b, P a → P b → φ (a + b) = φ a + φ b)
    (φneg : ∀ a, P a → φ (-a) = -φ a)
    (f : (Fin n → HomInput L) → M.Carrier) (xs : Fin (n + 1) → HomInput L)
    (hP : ∀ ys, totalDeg ys = totalDeg xs → P (f ys)) :
    φ (dTrivRaw L M f xs) = dTrivRaw L N (fun ys => φ (f ys)) xs := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (g : ι → M.Carrier), (∀ i ∈ s, P (g i)) →
      P (∑ i ∈ s, g i) ∧ φ (∑ i ∈ s, g i) = ∑ i ∈ s, φ (g i) := by
    intro ι s g hg
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨P0, φ0⟩
    | insert a s ha ih =>
      obtain ⟨h1, h2⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨Padd _ _ (hg a (Finset.mem_insert_self a s)) h1,
        by rw [φadd _ _ (hg a (Finset.mem_insert_self a s)) h1, h2]⟩
  cases n with
  | zero => exact φ0
  | succ n =>
    rw [dTriv_eq, dTriv_eq]
    have hP2 : ∀ (i : Fin (n + 2)) (k : Fin (n + 1)), P (if i.val ≤ k.val then
        signSmul M (pullPairSignBool xs i k)
          (f (finCons (homBracket L (xs i) (finRemove i xs k)) (finRemove k (finRemove i xs))))
        else 0) := by
      intro i k; split_ifs
      · cases pullPairSignBool xs i k
        · exact hP _ (totalDeg_tri xs i k)
        · exact Pneg _ (hP _ (totalDeg_tri xs i k))
      · exact P0
    rw [φneg _ (hsum _ _ (fun i _ => (hsum _ _ (fun k _ => hP2 i k)).1)).1]
    rw [(hsum _ _ (fun i _ => (hsum _ _ (fun k _ => hP2 i k)).1)).2]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [(hsum _ _ (fun k _ => hP2 i k)).2]
    apply Finset.sum_congr rfl; intro k _
    split_ifs
    · cases pullPairSignBool xs i k
      · rfl
      · exact φneg _ (hP _ (totalDeg_tri xs i k))
    · exact φ0

theorem dTriv_fsum {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {ι : Type} (s : Finset ι) (g : ι → (Fin n → HomInput L) → M.Carrier)
    (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L M (fun ys => ∑ i ∈ s, g i ys) xs = ∑ i ∈ s, dTrivRaw L M (g i) xs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact dTriv_zero_fun L M xs
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [dTriv_add_fun L M (g a) (fun ys => ∑ i ∈ s, g i ys), ih]

theorem totalDeg_update {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Fin n) (x y : HomInput L) (h : x.deg = y.deg) :
    totalDeg (finUpdate xs i x) = totalDeg (finUpdate xs i y) := by
  unfold totalDeg; rw [natFinSum_eq, natFinSum_eq]
  apply Finset.sum_congr rfl; intro k _
  unfold finUpdate; split_ifs
  · exact h
  · rfl

theorem totalDeg_swap {R : CommRingData} {L : PosGradedLieSuperAlg R} {n : Nat}
    (xs : Fin n → HomInput L) (i : Nat) (hi : i + 1 < n) :
    totalDeg (finSwapAdj xs i hi) = totalDeg xs := by
  unfold totalDeg; rw [natFinSum_eq, natFinSum_eq]
  have : ∀ k, (finSwapAdj xs i hi k).deg =
      (xs (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ k)).deg := by
    intro k
    unfold finSwapAdj
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff] <;> omega
  simp only [this]
  exact Equiv.sum_comp (Equiv.swap _ _) (fun k => (xs k).deg)

theorem coord_sum {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {r : Nat}
    (fc : FreeComponent L K r) (j : Fin r) {ι : Type} (s : Finset ι) (g : ι → L.mod.Carrier)
    (h : ∀ i ∈ s, L.IsDeg K (g i)) :
    fc.coord j (∑ i ∈ s, g i) = ∑ i ∈ s, fc.coord j (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fc.coord_zero j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [← ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    exact fc.coord_add j _ _ (h a (Finset.mem_insert_self a s))
      (isDeg_sum L K s g (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem coord_sign {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {r : Nat}
    (fc : FreeComponent L K r) (j : Fin r) (b : Bool) (x : L.mod.Carrier) (h : L.IsDeg K x) :
    fc.coord j (signSmul L.mod b x) = signSmul (rModSelf R) b (fc.coord j x) := by
  cases b
  · rfl
  · exact fc.coord_neg j x h

def CF {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {r : Nat}
    (fc : FreeComponent L K r) (p : Nat) (j : Fin r) {n : Nat}
    (g : (Fin n → HomInput L) → L.mod.Carrier) : (Fin n → HomInput L) → R.Carrier :=
  fun xs => if totalDeg xs = p then fc.coord j (g xs) else R.zero

theorem degp {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p n : Nat}
    {g : (Fin n → HomInput L) → L.mod.Carrier} (hg : IsAdjCochain L m n g)
    (xs : Fin n → HomInput L) (hx : totalDeg xs = p) : L.IsDeg (Int.ofNat p + m) (g xs) :=
  hx ▸ hg.2 xs

theorem sign_zero_R {R : CommRingData} (b : Bool) : R.zero = signSmul (rModSelf R) b R.zero :=
  (signSmul_zero (rModSelf R) b).symm

theorem CF_scalar {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r) {n : Nat}
    (g : (Fin n → HomInput L) → L.mod.Carrier) (hg : IsAdjCochain L m n g) :
    IsScalarCochain L p n (CF fc p j g) := by
  refine ⟨⟨fun xs i x y hd hp => ?_, fun xs i c x => ?_, fun xs i hi => ?_⟩, fun xs hx => if_neg hx⟩
  · unfold CF
    rw [totalDeg_update xs i (homAdd L x y hd hp) x rfl, totalDeg_update xs i y x hd.symm]
    split_ifs with h
    · rw [hg.1.1]
      exact fc.coord_add j _ _ (degp hg _ h)
        (degp hg _ (by rw [totalDeg_update xs i y x hd.symm]; exact h))
    · exact (add_zero (0 : R.Carrier)).symm
  · unfold CF
    rw [totalDeg_update xs i (homSmul L c x) x rfl]
    split_ifs with h
    · rw [hg.1.2.1]
      exact fc.coord_smul j _ _ (degp hg _ h)
    · exact (mul_zero c).symm
  · unfold CF
    rw [totalDeg_swap]
    split_ifs with h
    · rw [hg.1.2.2]
      exact coord_sign fc j _ _ (degp hg _ h)
    · exact sign_zero_R _

theorem CF_dTriv {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r) {n : Nat}
    (g : (Fin n → HomInput L) → L.mod.Carrier) (hg : IsAdjCochain L m n g)
    (xs : Fin (n + 1) → HomInput L) (hx : totalDeg xs = p) :
    fc.coord j (dTrivRaw L L.mod g xs) = dTrivRaw L (rModSelf R) (CF fc p j g) xs := by
  rw [dTriv_map (N := rModSelf R) (fc.coord j) (L.IsDeg (Int.ofNat p + m)) (L.deg_zero _)
    (L.deg_add _) (L.deg_neg _) (fc.coord_zero j) (fc.coord_add j) (fc.coord_neg j) g xs
    (fun ys hy => degp hg ys (hy.trans hx))]
  apply dTriv_congr
  intro ys hy
  unfold CF; rw [if_pos (hy.trans hx)]

theorem E1_dTriv {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p n : Nat}
    (f : E1Cocycle L m p n) (xs : Fin (n + 1) → HomInput L) (hx : totalDeg xs = p) :
    dTrivRaw L L.mod f.1 xs = 0 := by
  have h1 : dTrivRaw L L.mod f.1 xs + dAdjRaw L f.1 xs = 0 := f.2.2.2 xs (by omega)
  rw [filt_adj p f.1 f.2.2.1 xs (by omega)] at h1
  exact (add_zero _).symm.trans h1

def CFC {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r) {n : Nat}
    (f : E1Cocycle L m p n) : ScalarCocycle L p n :=
  Subtype.mk (CF fc p j f.1) ⟨CF_scalar fc j f.1 f.2.1, funext fun xs => by
    by_cases hx : totalDeg xs = p
    · rw [← CF_dTriv fc j f.1 f.2.1 xs hx, E1_dTriv f xs hx]
      exact fc.coord_zero j
    · exact dTriv_vanish (M := rModSelf R) _ xs (fun ys hy => by
        unfold CF; rw [if_neg (by rw [hy]; exact hx)]; rfl)⟩

theorem resp {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) (j : Fin r) :
    ∀ {n : Nat} (a b : E1Cocycle L m p n), E1CohRel L m p a b →
      ScalarCohRel L p (CFC fc j a) (CFC fc j b)
  | 0, a, b, hab => by
    show CF fc p j a.1 = CF fc p j b.1
    funext xs; unfold CF; split_ifs with h
    · rw [hab xs h]
    · rfl
  | k + 1, a, b, hab => by
    obtain ⟨h, hh, hfilt, heq⟩ := hab
    refine ⟨CF fc p j h, CF_scalar fc j h hh, fun xs => ?_⟩
    show CF fc p j a.1 xs = R.add (CF fc p j b.1 xs) (dTrivRaw L (rModSelf R) (CF fc p j h) xs)
    by_cases hx : totalDeg xs = p
    · rw [← CF_dTriv fc j h hh xs hx]
      unfold CF; rw [if_pos hx, if_pos hx, heq xs hx]
      have hd : dAdjRaw L h xs = 0 := filt_adj p h hfilt xs (by omega)
      show fc.coord j (b.1 xs + (dTrivRaw L L.mod h xs + dAdjRaw L h xs)) = _
      rw [hd, add_zero]
      exact fc.coord_add j _ _ (degp b.2.1 xs hx) (degp (P1b L m k h hh).1 xs hx)
    · have e : dTrivRaw L (rModSelf R) (CF fc p j h) xs = R.zero :=
        dTriv_vanish (M := rModSelf R) _ xs (fun ys hy => by
          unfold CF; rw [if_neg (by rw [hy]; exact hx)]; rfl)
      rw [e]; unfold CF; rw [if_neg hx, if_neg hx]
      exact (add_zero (0 : R.Carrier)).symm

def LC {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {r : Nat}
    (fc : FreeComponent L K r) {n : Nat} (φ : Fin r → (Fin n → HomInput L) → R.Carrier) :
    (Fin n → HomInput L) → L.mod.Carrier :=
  fun xs => ∑ j, φ j xs • fc.basis j

theorem sign_smul_comm {R : CommRingData} (M : RMod R) (s : Bool) (a : R.Carrier) (v : M.Carrier) :
    M.smul (signSmul (rModSelf R) s a) v = signSmul M s (a • v) := by
  cases s
  · rfl
  · exact neg_smul a v

theorem smul_negR {R : CommRingData} (M : RMod R) (a : R.Carrier) (v : M.Carrier) :
    M.smul (R.neg a) v = M.neg (M.smul a v) := neg_smul a v

theorem smul_zeroR {R : CommRingData} (M : RMod R) (v : M.Carrier) :
    M.smul R.zero v = M.zero := zero_smul R.Carrier v

theorem ralg1 (R : CommRingData) (y D : R.Carrier) : y = R.add (R.add y D) (R.neg D) := by
  show y = y + D + -D; ring

theorem ralg2 (R : CommRingData) (z D1 D2 : R.Carrier) :
    R.add (R.add z D2) D1 = R.add z (R.add D2 D1) := by
  show z + D2 + D1 = z + (D2 + D1); ring

theorem LC_adj {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) {n : Nat}
    (φ : Fin r → (Fin n → HomInput L) → R.Carrier) (hφ : ∀ j, IsScalarCochain L p n (φ j)) :
    IsAdjCochain L m n (LC fc φ) := by
  refine ⟨⟨fun xs i x y hd hp => ?_, fun xs i c x => ?_, fun xs i hi => ?_⟩, fun xs => ?_⟩
  · show ∑ j : Fin r, φ j _ • fc.basis j = (∑ j : Fin r, φ j _ • fc.basis j) + ∑ j : Fin r, φ j _ • fc.basis j
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [(hφ j).1.1 xs i x y hd hp]
    exact add_smul _ _ _
  · show ∑ j : Fin r, φ j _ • fc.basis j = c • ∑ j : Fin r, φ j _ • fc.basis j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [(hφ j).1.2.1 xs i c x]
    exact mul_smul _ _ _
  · show ∑ j : Fin r, φ j _ • fc.basis j = signSmul L.mod _ (∑ j : Fin r, φ j _ • fc.basis j)
    rw [signSmul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [(hφ j).1.2.2 xs i hi]; exact sign_smul_comm L.mod _ _ _
  · by_cases hx : totalDeg xs = p
    · rw [hx]
      apply isDeg_sum; intro j _
      exact L.deg_smul _ _ _ (fc.basis_deg j)
    · have : LC fc φ xs = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [(hφ j).2 xs hx]; exact zero_smul R.Carrier _
      rw [this]; exact L.deg_zero _

theorem LC_filt {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {p r : Nat}
    (fc : FreeComponent L K r) {n : Nat}
    (φ : Fin r → (Fin n → HomInput L) → R.Carrier) (hφ : ∀ j, IsScalarCochain L p n (φ j)) :
    InFilt L p (LC fc φ) := by
  intro xs hx
  apply Finset.sum_eq_zero; intro j _
  rw [(hφ j).2 xs (by omega)]; exact zero_smul R.Carrier _

theorem LC_dTriv {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {r : Nat}
    (fc : FreeComponent L K r) {n : Nat}
    (φ : Fin r → (Fin n → HomInput L) → R.Carrier) (xs : Fin (n + 1) → HomInput L) :
    dTrivRaw L L.mod (LC fc φ) xs =
      ∑ j, L.mod.smul (dTrivRaw L (rModSelf R) (φ j) xs) (fc.basis j) := by
  show dTrivRaw L L.mod (fun ys => ∑ j, φ j ys • fc.basis j) xs = _
  rw [dTriv_fsum]
  apply Finset.sum_congr rfl; intro j _
  refine (dTriv_map (M := rModSelf R) (N := L.mod) (fun c => L.mod.smul c (fc.basis j))
    (fun _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    (smul_zeroR L.mod (fc.basis j)) (fun a b _ _ => L.mod.add_smul a b (fc.basis j))
    (fun a _ => smul_negR L.mod a (fc.basis j)) (φ j) xs (fun _ _ => trivial)).symm

theorem LC_dCE_p {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {p r : Nat}
    (fc : FreeComponent L K r) {n : Nat}
    (φ : Fin r → (Fin n → HomInput L) → R.Carrier) (hφ : ∀ j, IsScalarCochain L p n (φ j))
    (xs : Fin (n + 1) → HomInput L) (hx : totalDeg xs = p) :
    dCERaw L (LC fc φ) xs =
      ∑ j, L.mod.smul (dTrivRaw L (rModSelf R) (φ j) xs) (fc.basis j) := by
  show dTrivRaw L L.mod (LC fc φ) xs + dAdjRaw L (LC fc φ) xs = _
  rw [filt_adj p _ (LC_filt fc φ hφ) xs (by omega), LC_dTriv]
  exact add_zero _

theorem coord_LC {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {r : Nat}
    (fc : FreeComponent L K r) {n : Nat}
    (φ : Fin r → (Fin n → HomInput L) → R.Carrier) (j : Fin r) (xs : Fin n → HomInput L) :
    fc.coord j (LC fc φ xs) = φ j xs := by
  show fc.coord j (∑ i, φ i xs • fc.basis i) = _
  rw [coord_sum fc j Finset.univ (fun i => φ i xs • fc.basis i) (fun i _ => L.deg_smul _ _ _ (fc.basis_deg i))]
  rw [Finset.sum_eq_single j]
  · show fc.coord j (L.mod.smul (φ j xs) (fc.basis j)) = _
    rw [fc.coord_smul j _ _ (fc.basis_deg j), fc.coord_basis, if_pos rfl]
    exact mul_one (φ j xs)
  · intro i _ hi
    show fc.coord j (L.mod.smul (φ i xs) (fc.basis i)) = 0
    rw [fc.coord_smul j _ _ (fc.basis_deg i), fc.coord_basis, if_neg hi]
    exact mul_zero (φ i xs)
  · simp

theorem expand_sum {R : CommRingData} {L : PosGradedLieSuperAlg R} {K : Int} {r : Nat}
    (fc : FreeComponent L K r) (x : L.mod.Carrier) (h : L.IsDeg K x) :
    x = ∑ j, fc.coord j x • fc.basis j :=
  (fc.expand x h).trans (modFinSum_eq _ _)

def LCC {R : CommRingData} {L : PosGradedLieSuperAlg R} {m : Int} {p r : Nat}
    (fc : FreeComponent L (Int.ofNat p + m) r) {n : Nat}
    (s : Fin r → ScalarCocycle L p n) : E1Cocycle L m p n :=
  Subtype.mk (LC fc (fun j => (s j).1)) ⟨LC_adj fc _ (fun j => (s j).2.1),
    LC_filt fc _ (fun j => (s j).2.1), by
      intro xs hxs
      by_cases hlt : totalDeg xs < p
      · exact filt_ce p _ (LC_filt fc _ (fun j => (s j).2.1)) xs hlt
      · rw [LC_dCE_p fc _ (fun j => (s j).2.1) xs (by omega)]
        apply Finset.sum_eq_zero; intro j _
        rw [congrFun (s j).2.2 xs]
        exact zero_smul R.Carrier _⟩

theorem scal_zero {R : CommRingData} {L : PosGradedLieSuperAlg R} {p k : Nat} :
    IsScalarCochain L p k (fun _ => R.zero) :=
  ⟨⟨fun _ _ _ _ _ _ => (add_zero (0 : R.Carrier)).symm, fun _ _ c _ => (mul_zero c).symm,
    fun _ _ _ => sign_zero_R _⟩, fun _ _ => rfl⟩

theorem scal_add {R : CommRingData} {L : PosGradedLieSuperAlg R} {p k : Nat}
    {h1 h2 : (Fin k → HomInput L) → R.Carrier} (e1 : IsScalarCochain L p k h1)
    (e2 : IsScalarCochain L p k h2) : IsScalarCochain L p k (fun ys => R.add (h1 ys) (h2 ys)) :=
  ⟨sam_add_fun (M := rModSelf R) e1.1 e2.1, fun xs hx => by
    show R.add (h1 xs) (h2 xs) = R.zero
    rw [e1.2 xs hx, e2.2 xs hx]; exact add_zero (0 : R.Carrier)⟩

theorem sam_neg_fun {R : CommRingData} {L : PosGradedLieSuperAlg R} {M : RMod R} {n : Nat}
    {f : (Fin n → HomInput L) → M.Carrier} (hf : IsSuperAltMultilinear L M f) :
    IsSuperAltMultilinear L M (fun xs => -(f xs)) := by
  refine ⟨fun xs i x y hd hp => ?_, fun xs i r x => ?_, fun xs i hi => ?_⟩
  · show -f _ = -f _ + -f _
    rw [hf.1]; show -(f _ + f _) = _; abel
  · show -f _ = r • -f _
    rw [hf.2.1, smul_neg]; rfl
  · show -f _ = signSmul M _ (-f _)
    rw [hf.2.2, signSmul_neg]

theorem scal_neg {R : CommRingData} {L : PosGradedLieSuperAlg R} {p k : Nat}
    {h1 : (Fin k → HomInput L) → R.Carrier} (e1 : IsScalarCochain L p k h1) :
    IsScalarCochain L p k (fun ys => R.neg (h1 ys)) :=
  ⟨sam_neg_fun (M := rModSelf R) e1.1, fun xs hx => by
    show R.neg (h1 xs) = R.zero
    rw [e1.2 xs hx]; exact neg_zero (G := R.Carrier)⟩

theorem eqv0 {R : CommRingData} {L : PosGradedLieSuperAlg R} {p : Nat}
    (a b : ScalarCocycle L p 0) (h : Relation.EqvGen (ScalarCohRel L p) a b) : a.1 = b.1 := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem eqv_scal {R : CommRingData} {L : PosGradedLieSuperAlg R} {p k : Nat}
    (a b : ScalarCocycle L p (k + 1)) (h : Relation.EqvGen (ScalarCohRel L p) a b) :
    ∃ hh : (Fin k → HomInput L) → R.Carrier, IsScalarCochain L p k hh ∧
      ∀ xs, a.1 xs = R.add (b.1 xs) (dTrivRaw L (rModSelf R) hh xs) := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x =>
    refine ⟨fun _ => R.zero, scal_zero, fun xs => ?_⟩
    rw [show dTrivRaw L (rModSelf R) (fun _ => R.zero) xs = R.zero from dTriv_zero_fun L (rModSelf R) xs]
    exact (add_zero (x.1 xs : R.Carrier)).symm
  | symm x y _ ih =>
    obtain ⟨hh, e1, e2⟩ := ih
    refine ⟨fun ys => R.neg (hh ys), scal_neg e1, fun xs => ?_⟩
    have e : dTrivRaw L (rModSelf R) (fun ys => R.neg (hh ys)) xs =
        R.neg (dTrivRaw L (rModSelf R) hh xs) := dTriv_neg_fun L (rModSelf R) hh xs
    rw [e, e2 xs]
    exact ralg1 R _ _
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨h1, e1, f1⟩ := ih1
    obtain ⟨h2, e2, f2⟩ := ih2
    refine ⟨fun ys => R.add (h2 ys) (h1 ys), scal_add e2 e1, fun xs => ?_⟩
    have e : dTrivRaw L (rModSelf R) (fun ys => R.add (h2 ys) (h1 ys)) xs =
        R.add (dTrivRaw L (rModSelf R) h2 xs) (dTrivRaw L (rModSelf R) h1 xs) :=
      dTriv_add_fun L (rModSelf R) h2 h1 xs
    rw [e, f1 xs, f2 xs]
    exact ralg2 R _ _ _

theorem E1iso {R : CommRingData} (L : PosGradedLieSuperAlg R) (m : Int) (p n : Nat)
    (r : Nat) (fc : FreeComponent L (Int.ofNat p + m) r) :
    ∃ (toFun : E1Term L m p n → (Fin r → ScalarCoh L p n))
      (invFun : (Fin r → ScalarCoh L p n) → E1Term L m p n),
      (∀ x, invFun (toFun x) = x) ∧
      (∀ y, toFun (invFun y) = y) ∧
      (∀ (f : E1Cocycle L m p n) (j : Fin r),
        ∃ (c : ScalarCocycle L p n),
          toFun (Quot.mk _ f) j = Quot.mk _ c ∧
          ∀ xs, c.1 xs = if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero) := by
  refine ⟨fun x j => Quot.lift (fun f => (Quot.mk _ (CFC fc j f) : ScalarCoh L p n))
      (fun a b hab => Quot.sound (resp fc j a b hab)) x,
    fun y => Quot.mk _ (LCC fc (fun j => (y j).out)), ?_, ?_,
    fun f j => ⟨CFC fc j f, rfl, fun xs => rfl⟩⟩
  · intro x
    induction x using Quot.ind with
    | mk f =>
    apply Quot.sound
    have hs : ∀ j, Relation.EqvGen (ScalarCohRel L p)
        (Quot.out (Quot.mk (ScalarCohRel L p) (CFC fc j f))) (CFC fc j f) :=
      fun j => Quot.eqvGen_exact (Quot.out_eq _)
    show E1CohRel L m p (LCC fc (fun j =>
      Quot.out (Quot.mk (ScalarCohRel L p) (CFC fc j f)))) f
    cases n with
    | zero =>
      intro xs hx
      show ∑ j, (Quot.out (Quot.mk (ScalarCohRel L p) (CFC fc j f))).1 xs • fc.basis j = f.1 xs
      rw [expand_sum fc (f.1 xs) (degp f.2.1 xs hx)]
      apply Finset.sum_congr rfl; intro j _
      rw [congrFun (eqv0 _ _ (hs j)) xs]
      show (if totalDeg xs = p then _ else _) • _ = _
      rw [if_pos hx]
    | succ k =>
      choose H hH hHeq using fun j => eqv_scal _ _ (hs j)
      refine ⟨LC fc H, LC_adj fc H hH, LC_filt fc H hH, fun xs hx => ?_⟩
      rw [LC_dCE_p fc H hH xs hx]
      show ∑ j, (Quot.out (Quot.mk (ScalarCohRel L p) (CFC fc j f))).1 xs • fc.basis j = f.1 xs + _
      rw [expand_sum fc (f.1 xs) (degp f.2.1 xs hx), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [hHeq j xs]
      show (R.add (if totalDeg xs = p then fc.coord j (f.1 xs) else R.zero) _) • fc.basis j = _
      rw [if_pos hx]
      exact add_smul _ _ _
  · intro y
    funext j
    show Quot.mk _ (CFC fc j (LCC fc (fun j => (y j).out))) = y j
    have : CFC fc j (LCC fc (fun j => (y j).out)) = (y j).out := by
      apply Subtype.ext
      funext xs
      show (if totalDeg xs = p then _ else _) = _
      split_ifs with hx
      · exact coord_LC fc _ j xs
      · exact ((y j).out.2.1.2 xs hx).symm
    rw [this]
    exact Quot.out_eq (y j)

abbrev ZR : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  mul_add := Int.mul_add
  add_mul := Int.add_mul

abbrev ZM : RMod ZR where
  Carrier := Fin 5 → Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun c v => c • v
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul Int

def E5 (i : Fin 5) : Fin 5 → Int := fun t => if t = i then 1 else 0

def par5 (i : Fin 5) : Bool := i.val % 2 == 0

def br5 (x y : Fin 5 → Int) : Fin 5 → Int := fun t =>
  if t.val = 1 then 2 * x 0 * y 0
  else if t.val = 3 then 2 * x 0 * y 2 + 2 * x 2 * y 0
  else if t.val = 4 then -(x 0 * y 3) + x 3 * y 0 - 2 * x 1 * y 2 + 2 * x 2 * y 1
  else 0

def IsHom5 (d : Nat) (p : Bool) (x : Fin 5 → Int) : Prop :=
  ∀ i : Fin 5, x i ≠ 0 → i.val + 1 = d ∧ par5 i = p

def IsDeg5 (k : Int) (x : Fin 5 → Int) : Prop :=
  ∀ i : Fin 5, x i ≠ 0 → (i.val : Int) + 1 = k

theorem br5_add_left (x y z : Fin 5 → Int) : br5 (x + y) z = br5 x z + br5 y z := by
  funext t; simp only [br5, Pi.add_apply]; split_ifs <;> ring

theorem br5_add_right (x y z : Fin 5 → Int) : br5 x (y + z) = br5 x y + br5 x z := by
  funext t; simp only [br5, Pi.add_apply]; split_ifs <;> ring

theorem br5_smul_left (r : Int) (x y : Fin 5 → Int) : br5 (r • x) y = r • br5 x y := by
  funext t; simp only [br5, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem br5_smul_right (r : Int) (x y : Fin 5 → Int) : br5 x (r • y) = r • br5 x y := by
  funext t; simp only [br5, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem br5_ss (a b : Int) (x y : Fin 5 → Int) : br5 (a • x) (b • y) = (a * b) • br5 x y := by
  funext t; simp only [br5, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem br5_zero_left (y : Fin 5 → Int) : br5 0 y = 0 := by
  funext t; simp only [br5, Pi.zero_apply]; split_ifs <;> ring

theorem br5_zero_right (y : Fin 5 → Int) : br5 y 0 = 0 := by
  funext t; simp only [br5, Pi.zero_apply]; split_ifs <;> ring

theorem jacB : ∀ i j k : Fin 5, br5 (E5 i) (br5 (E5 j) (E5 k)) =
    br5 (br5 (E5 i) (E5 j)) (E5 k) +
      (if (par5 i && par5 j) then -(br5 (E5 j) (br5 (E5 i) (E5 k))) else br5 (E5 j) (br5 (E5 i) (E5 k))) := by
  decide

theorem skewB : ∀ i j : Fin 5, br5 (E5 i) (E5 j) =
    if xor true (par5 i && par5 j) then -(br5 (E5 j) (E5 i)) else br5 (E5 j) (E5 i) := by
  decide

theorem homB : ∀ i j t : Fin 5, br5 (E5 i) (E5 j) t ≠ 0 →
    t.val + 1 = (i.val + 1) + (j.val + 1) ∧ par5 t = xor (par5 i) (par5 j) := by
  decide

theorem hom5_cases {d : Nat} {p : Bool} {x : Fin 5 → Int} (hx : IsHom5 d p x) :
    x = 0 ∨ ∃ i : Fin 5, x = x i • E5 i ∧ i.val + 1 = d ∧ par5 i = p := by
  by_cases h : ∃ i, x i ≠ 0
  · obtain ⟨i, hi⟩ := h
    right
    refine ⟨i, funext fun t => ?_, hx i hi⟩
    simp only [Pi.smul_apply, E5, smul_eq_mul]
    split_ifs with ht
    · subst ht; ring
    · by_contra hne
      have h1 := (hx t (by simpa using hne)).1
      have h2 := (hx i hi).1
      exact ht (Fin.ext (by omega))
  · left; push Not at h; funext t; exact h t

theorem deg5_cases {k : Int} {x : Fin 5 → Int} (hx : IsDeg5 k x) :
    x = 0 ∨ ∃ i : Fin 5, x = x i • E5 i ∧ (i.val : Int) + 1 = k := by
  by_cases h : ∃ i, x i ≠ 0
  · obtain ⟨i, hi⟩ := h
    right
    refine ⟨i, funext fun t => ?_, hx i hi⟩
    simp only [Pi.smul_apply, E5, smul_eq_mul]
    split_ifs with ht
    · subst ht; ring
    · by_contra hne
      have h1 := hx t (by simpa using hne)
      have h2 := hx i hi
      exact ht (Fin.ext (by omega))
  · left; push Not at h; funext t; exact h t

theorem hom5_smul {d : Nat} {p : Bool} (a : Int) {x : Fin 5 → Int} (hx : IsHom5 d p x) :
    IsHom5 d p (a • x) := fun i h => hx i (by intro h0; apply h; simp [h0])

theorem deg5_smul {k : Int} (a : Int) {x : Fin 5 → Int} (hx : IsDeg5 k x) :
    IsDeg5 k (a • x) := fun i h => hx i (by intro h0; apply h; simp [h0])

theorem hom5_zero (d : Nat) (p : Bool) : IsHom5 d p 0 := fun _ h => (h rfl).elim
theorem deg5_zero (k : Int) : IsDeg5 k 0 := fun _ h => (h rfl).elim

theorem hom5_add {d : Nat} {p : Bool} {x y : Fin 5 → Int} (hx : IsHom5 d p x) (hy : IsHom5 d p y) :
    IsHom5 d p (x + y) := by
  intro i h
  by_cases hxi : x i = 0
  · exact hy i (by intro hyi; apply h; simp [hxi, hyi])
  · exact hx i hxi

theorem deg5_add {k : Int} {x y : Fin 5 → Int} (hx : IsDeg5 k x) (hy : IsDeg5 k y) :
    IsDeg5 k (x + y) := by
  intro i h
  by_cases hxi : x i = 0
  · exact hy i (by intro hyi; apply h; simp [hxi, hyi])
  · exact hx i hxi

theorem hom5_neg {d : Nat} {p : Bool} {x : Fin 5 → Int} (hx : IsHom5 d p x) : IsHom5 d p (-x) :=
  fun i h => hx i (by intro h0; apply h; simp [h0])

theorem deg5_neg {k : Int} {x : Fin 5 → Int} (hx : IsDeg5 k x) : IsDeg5 k (-x) :=
  fun i h => hx i (by intro h0; apply h; simp [h0])

theorem hom5_basis_br (i j : Fin 5) :
    IsHom5 ((i.val + 1) + (j.val + 1)) (xor (par5 i) (par5 j)) (br5 (E5 i) (E5 j)) :=
  fun t h => homB i j t h

theorem br5_hom {d₁ d₂ : Nat} {p₁ p₂ : Bool} {x y : Fin 5 → Int} (hx : IsHom5 d₁ p₁ x)
    (hy : IsHom5 d₂ p₂ y) : IsHom5 (d₁ + d₂) (xor p₁ p₂) (br5 x y) := by
  rcases hom5_cases hx with rfl | ⟨i, hxe, rfl, rfl⟩
  · rw [br5_zero_left]; exact hom5_zero _ _
  rcases hom5_cases hy with rfl | ⟨j, hye, rfl, rfl⟩
  · rw [br5_zero_right]; exact hom5_zero _ _
  rw [hxe, hye, br5_ss]
  exact hom5_smul _ (hom5_basis_br i j)

theorem br5_deg {d₁ : Nat} {k₂ : Int} {p₁ : Bool} {x y : Fin 5 → Int} (hx : IsHom5 d₁ p₁ x)
    (hy : IsDeg5 k₂ y) : IsDeg5 (Int.ofNat d₁ + k₂) (br5 x y) := by
  rcases hom5_cases hx with rfl | ⟨i, hxe, rfl, rfl⟩
  · rw [br5_zero_left]; exact deg5_zero _
  rcases deg5_cases hy with rfl | ⟨j, hye, rfl⟩
  · rw [br5_zero_right]; exact deg5_zero _
  rw [hxe, hye, br5_ss]
  apply deg5_smul
  intro t ht
  have := (homB i j t ht).1
  simp only [Int.ofNat_eq_coe]
  omega

theorem br5_skew {d₁ d₂ : Nat} {p₁ p₂ : Bool} {x y : Fin 5 → Int} (hx : IsHom5 d₁ p₁ x)
    (hy : IsHom5 d₂ p₂ y) :
    br5 x y = signSmul ZM (xor true (p₁ && p₂)) (br5 y x) := by
  rcases hom5_cases hx with rfl | ⟨i, hxe, rfl, rfl⟩
  · rw [br5_zero_left, br5_zero_right]; cases (xor true (p₁ && p₂)) <;> simp [signSmul]
  rcases hom5_cases hy with rfl | ⟨j, hye, rfl, rfl⟩
  · rw [br5_zero_left, br5_zero_right]; cases (xor true (par5 i && p₂)) <;> simp [signSmul]
  rw [hxe, hye, br5_ss, br5_ss, skewB i j]
  generalize x i = a
  generalize y j = b
  cases (xor true (par5 i && par5 j))
  · simp only [signSmul, Bool.false_eq_true, if_false]; rw [mul_comm]
  · simp only [signSmul, if_true]; funext t; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

theorem br5_jac {d₁ d₂ : Nat} {p₁ p₂ : Bool} {x y z : Fin 5 → Int} (hx : IsHom5 d₁ p₁ x)
    (hy : IsHom5 d₂ p₂ y) (hz : ∀ t, z t ≠ 0 → ∃ k : Fin 5, z = z k • E5 k) :
    br5 x (br5 y z) = br5 (br5 x y) z + signSmul ZM (p₁ && p₂) (br5 y (br5 x z)) := by
  rcases hom5_cases hx with rfl | ⟨i, hxe, rfl, rfl⟩
  · simp only [br5_zero_left, br5_zero_right]; cases (p₁ && p₂) <;> simp [signSmul]
  rcases hom5_cases hy with rfl | ⟨j, hye, rfl, rfl⟩
  · simp only [br5_zero_left, br5_zero_right]; cases (par5 i && p₂) <;> simp [signSmul]
  by_cases hz0 : ∃ t, z t ≠ 0
  · obtain ⟨t, ht⟩ := hz0
    obtain ⟨k, hze⟩ := hz t ht
    rw [hxe, hye, hze]
    simp only [br5_ss]
    have hJ := jacB i j k
    generalize x i = a
    generalize y j = b
    generalize z k = c
    generalize (par5 i && par5 j) = s at hJ ⊢
    funext u
    have hu := congrFun hJ u
    cases s
    · simp only [signSmul, Bool.false_eq_true, if_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
      rw [hu]; ring
    · simp only [signSmul, if_true, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hu ⊢
      rw [hu]; ring
  · push Not at hz0
    have : z = 0 := funext hz0
    subst this
    simp only [br5_zero_left, br5_zero_right]; cases (par5 i && par5 j) <;> simp [signSmul]

abbrev LNS : PosGradedLieSuperAlg ZR where
  mod := ZM
  bracket := br5
  IsHom := IsHom5
  IsDeg := IsDeg5
  hom_zero := hom5_zero
  hom_add := fun _ _ _ _ hx hy => hom5_add hx hy
  hom_neg := fun _ _ _ hx => hom5_neg hx
  hom_smul := fun _ _ r _ hx => hom5_smul r hx
  deg_zero := deg5_zero
  deg_add := fun _ _ _ hx hy => deg5_add hx hy
  deg_neg := fun _ _ hx => deg5_neg hx
  deg_smul := fun _ r _ hx => deg5_smul r hx
  hom_to_deg := fun d p x hx i h => by
    have := (hx i h).1
    simp only [Int.ofNat_eq_natCast]
    omega
  bracket_add_left := br5_add_left
  bracket_add_right := br5_add_right
  bracket_smul_left := br5_smul_left
  bracket_smul_right := br5_smul_right
  bracket_hom := fun _ _ _ _ _ _ hx hy => br5_hom hx hy
  bracket_deg := fun _ _ _ _ _ hx hy => br5_deg hx hy
  bracket_skew := fun _ _ _ _ _ _ hx hy => br5_skew hx hy
  bracket_jacobi := fun _ _ d₃ _ _ p₃ _ _ z hx hy hz => br5_jac hx hy (fun t ht => by
    rcases hom5_cases hz with h0 | ⟨k, hk, _⟩
    · exact absurd (congrFun h0 t) ht
    · exact ⟨k, hk⟩)
  bracket_jacobi_deg := fun _ _ _ _ _ _ _ z hx hy hz => br5_jac hx hy (fun t ht => by
    rcases deg5_cases hz with h0 | ⟨k, hk, _⟩
    · exact absurd (congrFun h0 t) ht
    · exact ⟨k, hk⟩)

def eN (i : Fin 5) : HomInput LNS where
  deg := i.val + 1
  deg_pos := by omega
  par := par5 i
  val := E5 i
  is_hom := by
    show IsHom5 (i.val + 1) (par5 i) (E5 i)
    intro t ht
    have : t = i := by
      by_contra hne; apply ht; simp [E5, hne]
    subst this; exact ⟨rfl, rfl⟩

def psi5 (ys : Fin 1 → HomInput LNS) : Fin 5 → Int := fun t => if t.val = 3 then (ys 0).val 2 else 0

def eta5 (_ : Fin 0 → HomInput LNS) : Fin 5 → Int := E5 1

theorem hom_coord (y : HomInput LNS) (i : Fin 5) (h : y.val i ≠ 0) : i.val + 1 = y.deg :=
  (y.is_hom i h).1

theorem psi5_adj : IsAdjCochain LNS 1 1 psi5 := by
  refine ⟨⟨fun xs i x y hd hp => ?_, fun xs i c x => ?_, fun xs i hi => absurd hi (by omega)⟩,
    fun ys => ?_⟩
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    funext t
    show (if t.val = 3 then (finUpdate xs 0 (homAdd LNS x y hd hp) 0).val 2 else 0) =
      (if t.val = 3 then (finUpdate xs 0 x 0).val 2 else 0) +
        (if t.val = 3 then (finUpdate xs 0 y 0).val 2 else 0)
    simp only [finUpdate, if_true]
    split_ifs
    · rfl
    · simp
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    funext t
    show (if t.val = 3 then (finUpdate xs 0 (homSmul LNS c x) 0).val 2 else 0) =
      c * (if t.val = 3 then (finUpdate xs 0 x 0).val 2 else 0)
    simp only [finUpdate, if_true]
    split_ifs
    · rfl
    · simp
  · intro t ht
    show (t.val : Int) + 1 = Int.ofNat ((ys 0).deg + 0) + 1
    have h1 : t.val = 3 := by
      by_contra hne; apply ht; show (if t.val = 3 then _ else _) = 0; rw [if_neg hne]
    have h2 : (ys 0).val 2 ≠ 0 := by
      intro h0; apply ht; show (if t.val = 3 then _ else _) = 0; rw [if_pos h1]; exact h0
    have h3 := hom_coord (ys 0) 2 h2
    simp only [Int.ofNat_eq_natCast]
    simp only [Fin.val_two] at h3
    omega

theorem psi5_filt : InFilt LNS 3 psi5 := by
  intro ys hys
  funext t
  show (if t.val = 3 then (ys 0).val 2 else 0) = 0
  split_ifs
  · by_contra h2
    have h3 := hom_coord (ys 0) 2 h2
    have : totalDeg ys = (ys 0).deg + 0 := rfl
    simp only [Fin.val_two] at h3
    omega
  · rfl

theorem psi5_br (a b : HomInput LNS) (W : Fin 0 → HomInput LNS) :
    psi5 (finCons (homBracket LNS a b) W) = 0 := by
  funext t
  show (if t.val = 3 then br5 a.val b.val 2 else 0) = 0
  split_ifs <;> rfl

theorem psi5_dTriv (xs : Fin 2 → HomInput LNS) : dTrivRaw LNS LNS.mod psi5 xs = 0 := by
  rw [dTriv_eq]
  simp [psi5_br, signSmul_zero]

theorem psi5_dce_filt : InFilt LNS 4 (dCERaw LNS psi5) := by
  intro xs hxs
  show dTrivRaw LNS LNS.mod psi5 xs + dAdjRaw LNS psi5 xs = 0
  rw [psi5_dTriv, filt_adj 3 psi5 psi5_filt xs hxs]
  exact add_zero _

def xs13 : Fin 2 → HomInput LNS := finCons (eN 0) (fun _ => eN 2)

theorem psi5_val : dCERaw LNS psi5 xs13 = LNS.mod.neg (eN 4).val := by
  funext t; revert t; decide

theorem psi5_deg1 : dAdjDegRaw LNS 1 psi5 xs13 = LNS.mod.neg (eN 4).val := by
  funext t; revert t; decide

theorem psi5_obst (h : (Fin 1 → HomInput LNS) → LNS.mod.Carrier) (hh : IsAdjCochain LNS 1 1 h)
    (hf : InFilt LNS 4 h) : dCERaw LNS h xs13 ≠ dCERaw LNS psi5 xs13 := by
  intro heq
  rw [psi5_val] at heq
  have hd : dAdjRaw LNS h xs13 = 0 :=
    dAdj_vanish h xs13 (fun i => hf _ (by fin_cases i <;> decide))
  have hT : h (finCons (homBracket LNS (xs13 0) (finRemove 0 xs13 0)) (finRemove 0 (finRemove 0 xs13))) =
      LNS.mod.add (h (fun _ => eN 3)) (h (fun _ => eN 3)) := by
    have e1 := hh.1.1 (fun _ => eN 3) 0 (eN 3) (eN 3) rfl rfl
    have e2 : finUpdate (fun _ : Fin 1 => eN 3) 0 (eN 3) = fun _ => eN 3 := by
      funext k; simp [finUpdate]
    rw [e2] at e1
    rw [← e1]
    congr 1
    funext k
    have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst hk
    apply HomInput.ext'
    · rfl
    · rfl
    · funext t; revert t; decide
  have ht : dTrivRaw LNS LNS.mod h xs13 = LNS.mod.neg (LNS.mod.add (LNS.mod.add
      (LNS.mod.add (h (fun _ => eN 3)) (h (fun _ => eN 3))) LNS.mod.zero)
      (LNS.mod.add (LNS.mod.add LNS.mod.zero LNS.mod.zero) LNS.mod.zero)) := by
    rw [← hT]; rfl
  have e := congrFun heq 4
  have lhs : dCERaw LNS h xs13 4 = -(h (fun _ => eN 3) 4 + h (fun _ => eN 3) 4) := by
    show (dTrivRaw LNS LNS.mod h xs13 + dAdjRaw LNS h xs13) 4 = _
    rw [ht, hd]
    show -((h (fun _ => eN 3) 4 + h (fun _ => eN 3) 4 + 0) + ((0 + 0) + 0)) + 0 = _
    ring
  rw [lhs] at e
  have : (LNS.mod.neg (eN 4).val) 4 = -1 := rfl
  rw [this] at e
  omega

theorem eta5_adj : IsAdjCochain LNS 2 0 eta5 :=
  ⟨⟨fun _ i => i.elim0, fun _ i => i.elim0, fun _ i hi => absurd hi (by omega)⟩, fun ys => by
    show IsDeg5 (Int.ofNat 0 + 2) (E5 1)
    intro t ht
    have : t = 1 := by by_contra hne; apply ht; simp [E5, hne]
    subst this; rfl⟩

theorem eta5_dce_filt : InFilt LNS 3 (dCERaw LNS eta5) := by
  intro xs hxs
  have hv : (xs 0).val 2 = 0 := by
    by_contra h2
    have h3 := hom_coord (xs 0) 2 h2
    have : totalDeg xs = (xs 0).deg + 0 := rfl
    simp only [Fin.val_two] at h3
    omega
  have hb : br5 (xs 0).val (E5 1) = 0 := by
    funext t; simp only [br5, E5, hv]; split_ifs <;> simp_all
  show (0 : Fin 5 → Int) + ((signSmul LNS.mod (pullSignBool xs 0) (br5 (xs 0).val (E5 1))) + 0) = 0
  rw [hb]; cases pullSignBool xs 0 <;> simp [signSmul]

theorem eta5_deg3 : dAdjDegRaw LNS 3 eta5 (fun _ => eN 2) = LNS.mod.add (eN 4).val (eN 4).val := by
  funext t; revert t; decide

theorem P3 : ∃ (R : CommRingData) (L : PosGradedLieSuperAlg R)
       (e₁ e₂ e₃ e₄ e₅ : HomInput L),
      e₁.deg = 1 ∧ e₁.par = true ∧
      e₂.deg = 2 ∧ e₂.par = false ∧
      e₃.deg = 3 ∧ e₃.par = true ∧
      e₄.deg = 4 ∧ e₄.par = false ∧
      e₅.deg = 5 ∧ e₅.par = true ∧
      e₅.val ≠ L.mod.zero ∧
      L.bracket e₁.val e₁.val = L.mod.add e₂.val e₂.val ∧
      L.bracket e₁.val e₃.val = L.mod.add e₄.val e₄.val ∧
      L.bracket e₂.val e₃.val = L.mod.neg (L.mod.add e₅.val e₅.val) ∧
      L.bracket e₄.val e₁.val = e₅.val ∧
      (∃ (ψ : (Fin 1 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 1 1 ψ ∧ InFilt L 3 ψ ∧ InFilt L 4 (dCERaw L ψ) ∧
        dAdjDegRaw L 1 ψ (finCons e₁ (fun _ => e₃)) = L.mod.neg e₅.val ∧
        L.mod.neg e₅.val ≠ L.mod.zero ∧
        (∀ h : (Fin 1 → HomInput L) → L.mod.Carrier,
          IsAdjCochain L 1 1 h → InFilt L 4 h →
          dCERaw L h (finCons e₁ (fun _ => e₃)) ≠ dCERaw L ψ (finCons e₁ (fun _ => e₃)))) ∧
      (∃ (η : (Fin 0 → HomInput L) → L.mod.Carrier),
        IsAdjCochain L 2 0 η ∧ InFilt L 0 η ∧ InFilt L 3 (dCERaw L η) ∧
        dAdjDegRaw L 3 η (fun _ => e₃) = L.mod.add e₅.val e₅.val ∧
        L.mod.add e₅.val e₅.val ≠ L.mod.zero) := by
  refine ⟨ZR, LNS, eN 0, eN 1, eN 2, eN 3, eN 4, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ⟨psi5, psi5_adj, psi5_filt, psi5_dce_filt, psi5_deg1, ?_, psi5_obst⟩,
    ⟨eta5, eta5_adj, fun _ h => absurd h (Nat.not_lt_zero _), eta5_dce_filt, eta5_deg3, ?_⟩⟩
  · intro h; have := congrFun h 4; revert this; decide
  · funext t; revert t; decide
  · funext t; revert t; decide
  · funext t; revert t; decide
  · funext t; revert t; decide
  · intro h; have := congrFun h 4; revert this; decide
  · intro h; have := congrFun h 4; revert this; decide

end OMA.S_mo_315164.Pf

open OMA.S_mo_315164 OMA.S_mo_315164.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_315164.main :=
  ⟨fun _ L m p n => ⟨fun f hf => P1a L p n f hf, fun f hf => P1b L m n f hf,
      fun f hf => P1c L p n f hf, fun r fc => E1iso L m p n r fc⟩,
    fun _ L m p n f hfa hf => P2 L m p n f hfa hf,
    P3⟩
