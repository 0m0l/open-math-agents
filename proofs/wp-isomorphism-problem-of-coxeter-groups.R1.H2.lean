import OMAReductions.R_wp_isomorphism_problem_of_coxeter_groups_R1

-- Credit: @longvvy

/-!
# Effective enumeration of finite quotient tests for Coxeter groups

We prove `OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1.H2` by constructing a primitive
recursive (hence `Computable`) function `test : List (List ℕ) × ℕ → Bool`:
1. Each index `i : ℕ` unpacks via `Nat.unpair i = (k, t)` to a candidate multiplication table
   in base `n = k + 1` on `Fin n` with identity `0`. A primitive recursive checker
   `isValidGroup n t` verifies associativity, left/right identity, and existence of left
   inverses; invalid indices fall back to the trivial group on `Fin 1`. Wrapping `Fin (effN i)`
   in a dedicated structure `FinGrp i` gives a clean `Group (FinGrp i)` instance.
2. Every finite group `G` is isomorphic to `FinGrp i` for some `i : ℕ`.
3. Given an encoded Coxeter matrix `mat = encode A` of rank `m = mat.length`, `test (mat, i)`
   searches over all `code < n ^ m` encoding maps `g : Fin m → FinGrp i`, checking both the
   Coxeter liftability relations `(g a * g b) ^ A a b = 1` and surjectivity of the induced
   homomorphism `A.Group →* FinGrp i` via an `n`-step bitmask reachability closure.
-/

open OMA.S_wp_isomorphism_problem_of_coxeter_groups

namespace CoxeterQuotientH2

/-! ## Section 1: Base-`n` encoding and elementary bitmask operations -/

private def baseEncode (n : ℕ) : (N : ℕ) → (Fin N → ℕ) → ℕ
  | 0, _ => 0
  | N + 1, d => d 0 + n * baseEncode n N (fun j => d j.succ)

private lemma baseEncode_lt (n : ℕ) :
    ∀ (N : ℕ) (d : Fin N → ℕ), (∀ j, d j < n) → baseEncode n N d < n ^ N := by
  intro N
  induction N with
  | zero => intro _ _; simp [baseEncode]
  | succ N ih =>
    intro d hd
    simp only [baseEncode, pow_succ']
    have h1 := hd 0
    have h2 := ih (fun j => d j.succ) (fun j => hd j.succ)
    have h3 : n * baseEncode n N (fun j => d j.succ) + n ≤ n * n ^ N := by
      have : baseEncode n N (fun j => d j.succ) + 1 ≤ n ^ N := h2
      calc n * baseEncode n N (fun j => d j.succ) + n
          = n * (baseEncode n N (fun j => d j.succ) + 1) := by ring
        _ ≤ n * n ^ N := Nat.mul_le_mul_left n this
    omega

private lemma baseEncode_digit (n : ℕ) (hn : 0 < n) :
    ∀ (N : ℕ) (d : Fin N → ℕ), (∀ j, d j < n) →
      ∀ (k : Fin N), (baseEncode n N d / n ^ k.val) % n = d k := by
  intro N
  induction N with
  | zero => intro _ _ k; exact Fin.elim0 k
  | succ N ih =>
    intro d hd k
    refine Fin.cases ?_ ?_ k
    · simp only [baseEncode, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
    · intro j
      simp only [baseEncode, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hn,
        Nat.div_eq_of_lt (hd 0), Nat.zero_add]
      exact ih (fun i => d i.succ) (fun i => hd i.succ) j

private def bitTest (mask x : ℕ) : Bool :=
  decide ((mask / 2 ^ x) % 2 = 1)

private def bitOr (mask y : ℕ) : ℕ :=
  bif bitTest mask y then mask else mask + 2 ^ y

private lemma bitTest_one (x : ℕ) : bitTest 1 x = decide (x = 0) := by
  cases x with
  | zero => decide
  | succ x =>
    simp only [bitTest, Nat.succ_ne_zero, decide_false, decide_eq_false_iff_not]
    have hpow : 1 < 2 ^ (x + 1) := by
      have : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by norm_num)
      rw [pow_succ]; omega
    rw [Nat.div_eq_of_lt hpow]
    omega

private lemma bitTest_bitOr (mask y z : ℕ) :
    bitTest (bitOr mask y) z = (bitTest mask z || decide (z = y)) := by
  unfold bitOr
  cases hy : bitTest mask y with
  | true =>
    simp only [Bool.cond_true]
    by_cases hzy : z = y
    · subst hzy; simp [hy]
    · simp [hzy]
  | false =>
    simp only [Bool.cond_false]
    have hy0 : (mask / 2 ^ y) % 2 = 0 := by
      simp only [bitTest, decide_eq_false_iff_not] at hy
      omega
    rcases lt_trichotomy z y with hlt | rfl | hgt
    · have hne : z ≠ y := ne_of_lt hlt
      simp only [hne, decide_false, Bool.or_false, bitTest]
      have hpow : 2 ^ y = 2 ^ z * 2 ^ (y - z) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      have hdiv : (mask + 2 ^ y) / 2 ^ z = mask / 2 ^ z + 2 ^ (y - z) := by
        rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
      have heven : 2 ^ (y - z) % 2 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, y - z = k + 1 := ⟨y - z - 1, by omega⟩
        rw [hk, pow_succ]; omega
      have hmod : (mask / 2 ^ z + 2 ^ (y - z)) % 2 = (mask / 2 ^ z) % 2 := by
        rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
      rw [hdiv, hmod]
    · simp only [decide_true, Bool.or_true, bitTest, decide_eq_true_eq]
      have hdiv : (mask + 2 ^ z) / 2 ^ z = mask / 2 ^ z + 1 := by
        have := Nat.add_mul_div_left mask 1 (show 0 < 2 ^ z by positivity)
        simpa only [Nat.mul_one] using this
      rw [hdiv]; omega
    · have hne : z ≠ y := ne_of_gt hgt
      simp only [hne, decide_false, Bool.or_false, bitTest]
      have hdiv : (mask + 2 ^ y) / 2 ^ z = mask / 2 ^ z := by
        set q := mask / 2 ^ z
        set r := mask % 2 ^ z
        have hmask : mask = 2 ^ z * q + r := (Nat.div_add_mod mask (2 ^ z)).symm
        have hr_lt : r < 2 ^ z := Nat.mod_lt mask (by positivity)
        have hpow_yz : 2 ^ z = 2 ^ (y + 1) * 2 ^ (z - (y + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hpow_y1 : 2 ^ (y + 1) = 2 ^ y * 2 := pow_succ 2 y
        have hry : (r / 2 ^ y) % 2 = 0 := by
          have h1 : mask / 2 ^ y = 2 * (2 ^ (z - (y + 1)) * q) + r / 2 ^ y := by
            conv_lhs => rw [hmask, hpow_yz, hpow_y1]
            have : 2 ^ y * 2 * 2 ^ (z - (y + 1)) * q = 2 ^ y * (2 * (2 ^ (z - (y + 1)) * q)) := by ring
            rw [this, Nat.mul_add_div (by positivity)]
          rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at hy0
          exact hy0
        have hr_add_lt : r + 2 ^ y < 2 ^ z := by
          set q' := r / 2 ^ (y + 1)
          set r' := r % 2 ^ (y + 1)
          have hr_eq : r = 2 ^ (y + 1) * q' + r' := (Nat.div_add_mod r (2 ^ (y + 1))).symm
          have hr'_lt : r' < 2 ^ (y + 1) := Nat.mod_lt r (by positivity)
          have hr'_div : r' / 2 ^ y = 0 := by
            have h1 : r / 2 ^ y = 2 * q' + r' / 2 ^ y := by
              conv_lhs => rw [hr_eq, hpow_y1]
              have : 2 ^ y * 2 * q' = 2 ^ y * (2 * q') := by ring
              rw [this, Nat.mul_add_div (by positivity)]
            have hmod : (r' / 2 ^ y) % 2 = 0 := by
              rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at hry
              exact hry
            have h2 : r' / 2 ^ y < 2 := by
              rw [Nat.div_lt_iff_lt_mul (by positivity)]
              rw [mul_comm, ← hpow_y1]
              exact hr'_lt
            generalize r' / 2 ^ y = q0 at hmod h2 ⊢
            omega
          have hr'_lt_y : r' < 2 ^ y := by
            by_contra hge
            push Not at hge
            have : 1 ≤ r' / 2 ^ y := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hge)
            omega
          have hq'_lt : q' < 2 ^ (z - (y + 1)) := by
            have : 2 ^ (y + 1) * q' < 2 ^ (y + 1) * 2 ^ (z - (y + 1)) := by
              rw [← hpow_yz]; omega
            exact Nat.lt_of_mul_lt_mul_left this
          have hq'_le : 2 ^ (y + 1) * (q' + 1) ≤ 2 ^ z := by
            rw [hpow_yz]; exact Nat.mul_le_mul_left _ hq'_lt
          have hstep : 2 ^ (y + 1) * (q' + 1) = 2 ^ (y + 1) * q' + 2 ^ y + 2 ^ y := by
            rw [hpow_y1]; ring
          omega
        conv_lhs => rw [hmask]
        rw [Nat.add_assoc, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr_add_lt, Nat.add_zero]
      rw [hdiv]

/-! ## Section 2: Finite group table encoding & canonical finite groups `FinGrp i` -/

private def mulTbl (n t a b : ℕ) : ℕ :=
  (t / n ^ (a * n + b)) % n

private def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | b + 1, p => allLt b p && p b

private def anyLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | b + 1, p => anyLt b p || p b

private lemma allLt_eq_natRec (bound : ℕ) (p : ℕ → Bool) :
    allLt bound p = Nat.rec true (fun k acc => acc && p k) bound := by
  induction bound with
  | zero => rfl
  | succ b ih => simp [allLt, ih]

private lemma anyLt_eq_natRec (bound : ℕ) (p : ℕ → Bool) :
    anyLt bound p = Nat.rec false (fun k acc => acc || p k) bound := by
  induction bound with
  | zero => rfl
  | succ b ih => simp [anyLt, ih]

private lemma allLt_eq_true (bound : ℕ) (p : ℕ → Bool) :
    allLt bound p = true ↔ ∀ k < bound, p k = true := by
  induction bound with
  | zero => simp [allLt]
  | succ b ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact h1 k hlt
      · exact h2
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h b (Nat.lt_succ_self b)⟩

private lemma anyLt_eq_true (bound : ℕ) (p : ℕ → Bool) :
    anyLt bound p = true ↔ ∃ k < bound, p k = true := by
  induction bound with
  | zero => simp [anyLt]
  | succ b ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, hp⟩ | hp)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hp⟩
      · exact ⟨b, Nat.lt_succ_self b, hp⟩
    · rintro ⟨k, hk, hp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · left; exact ⟨k, hlt, hp⟩
      · right; exact hp

private def assocC (n t a b : ℕ) : Bool :=
  allLt n (fun c => decide (mulTbl n t (mulTbl n t a b) c = mulTbl n t a (mulTbl n t b c)))

private def assocB (n t a : ℕ) : Bool :=
  allLt n (fun b => assocC n t a b)

private def validAssoc (n t : ℕ) : Bool :=
  allLt n (fun a => assocB n t a)

private def isValidGroup (n t : ℕ) : Bool :=
  decide (0 < n) &&
  allLt n (fun a => decide (mulTbl n t 0 a = a) && decide (mulTbl n t a 0 = a)) &&
  validAssoc n t &&
  allLt n (fun a => anyLt n (fun b => decide (mulTbl n t b a = 0)))

private lemma isValidGroup_one_zero : isValidGroup 1 0 = true := by
  decide

private def effN (i : ℕ) : ℕ :=
  bif isValidGroup ((Nat.unpair i).1 + 1) (Nat.unpair i).2 then (Nat.unpair i).1 + 1 else 1

private def effT (i : ℕ) : ℕ :=
  bif isValidGroup ((Nat.unpair i).1 + 1) (Nat.unpair i).2 then (Nat.unpair i).2 else 0

private lemma eff_valid (i : ℕ) : isValidGroup (effN i) (effT i) = true := by
  unfold effN effT
  cases h : isValidGroup ((Nat.unpair i).1 + 1) (Nat.unpair i).2 with
  | true => simp [h]
  | false => exact isValidGroup_one_zero

private lemma effN_pos (i : ℕ) : 0 < effN i := by
  have hv := eff_valid i
  simp only [isValidGroup, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.1

private structure FinGrp (i : ℕ) where
  val : Fin (effN i)

private lemma FinGrp.ext {i : ℕ} {a b : FinGrp i} (h : a.val.val = b.val.val) : a = b := by
  cases a; cases b; congr 1; exact Fin.ext h

private instance instFiniteFinGrp (i : ℕ) : Finite (FinGrp i) :=
  Finite.of_equiv (Fin (effN i)) ⟨FinGrp.mk, FinGrp.val, fun _ => rfl, fun _ => rfl⟩

private lemma eff_axioms (i : ℕ) :
    (∀ a < effN i, mulTbl (effN i) (effT i) 0 a = a ∧ mulTbl (effN i) (effT i) a 0 = a) ∧
    (∀ a < effN i, ∀ b < effN i, ∀ c < effN i,
      mulTbl (effN i) (effT i) (mulTbl (effN i) (effT i) a b) c =
      mulTbl (effN i) (effT i) a (mulTbl (effN i) (effT i) b c)) ∧
    (∀ a < effN i, ∃ b < effN i, mulTbl (effN i) (effT i) b a = 0) := by
  have hv := eff_valid i
  simp only [isValidGroup, validAssoc, assocB, assocC, Bool.and_eq_true, decide_eq_true_eq,
    allLt_eq_true, anyLt_eq_true] at hv
  exact ⟨hv.1.1.2, hv.1.2, hv.2⟩

private def finGrpMul {i : ℕ} (a b : FinGrp i) : FinGrp i :=
  ⟨⟨mulTbl (effN i) (effT i) a.val.val b.val.val, Nat.mod_lt _ (effN_pos i)⟩⟩

private def finGrpOne (i : ℕ) : FinGrp i :=
  ⟨⟨0, effN_pos i⟩⟩

private noncomputable def finGrpInv {i : ℕ} (a : FinGrp i) : FinGrp i :=
  let h := (eff_axioms i).2.2 a.val.val a.val.isLt
  ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩⟩

private noncomputable instance instGroupFinGrp (i : ℕ) : Group (FinGrp i) where
  mul := finGrpMul
  one := finGrpOne i
  inv := finGrpInv
  div a b := finGrpMul a (finGrpInv b)
  div_eq_mul_inv _ _ := rfl
  mul_assoc a b c := FinGrp.ext ((eff_axioms i).2.1 a.val.val a.val.isLt
    b.val.val b.val.isLt c.val.val c.val.isLt)
  one_mul a := FinGrp.ext ((eff_axioms i).1 a.val.val a.val.isLt).1
  mul_one a := FinGrp.ext ((eff_axioms i).1 a.val.val a.val.isLt).2
  inv_mul_cancel a := FinGrp.ext (Classical.choose_spec ((eff_axioms i).2.2 a.val.val a.val.isLt)).2

private lemma finGrp_one_val (i : ℕ) : (1 : FinGrp i).val.val = 0 := rfl

private lemma finGrp_mul_val {i : ℕ} (a b : FinGrp i) :
    (a * b).val.val = mulTbl (effN i) (effT i) a.val.val b.val.val := rfl

private def gPow (n t x : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => mulTbl n t (gPow n t x e) x

private lemma gPow_eq_natRec (n t x e : ℕ) :
    gPow n t x e = Nat.rec 0 (fun _ acc => mulTbl n t acc x) e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [gPow, ih]

private lemma gPow_eq_pow {i : ℕ} (x : FinGrp i) (e : ℕ) :
    gPow (effN i) (effT i) x.val.val e = (x ^ e).val.val := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [gPow, pow_succ, ih, finGrp_mul_val]

private lemma exists_index_iso (G : Type) [Group G] [Finite G] :
    ∃ i : ℕ, Nonempty (G ≃* FinGrp i) := by
  have : Fintype G := Fintype.ofFinite G
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨1⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card G = k + 1 := ⟨Fintype.card G - 1, by omega⟩
  let e0 : G ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  let e : G ≃ Fin (k + 1) := e0.trans (Equiv.swap (e0 1) 0)
  have he1 : e 1 = 0 := by simp [e]
  let n := k + 1
  have hn : 0 < n := Nat.succ_pos k
  let f : Fin (n * n) → ℕ := fun idx =>
    (e (e.symm ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩ *
        e.symm ⟨idx.val % n, Nat.mod_lt _ hn⟩)).val
  let t : ℕ := baseEncode n (n * n) f
  have hf_lt : ∀ idx : Fin (n * n), f idx < n := fun idx => (e _).isLt
  have hmul_eq : ∀ a b : Fin n, mulTbl n t a.val b.val = (e (e.symm a * e.symm b)).val := by
    intro a b
    have hidx_lt : a.val * n + b.val < n * n := by
      have ha : a.val + 1 ≤ n := a.isLt
      have : a.val * n + n ≤ n * n := by
        calc a.val * n + n = (a.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n ha
      have hb : b.val < n := b.isLt
      omega
    have hd := baseEncode_digit n hn (n * n) f hf_lt ⟨a.val * n + b.val, hidx_lt⟩
    unfold mulTbl
    rw [hd]
    simp only [f]
    have hdiv : (⟨(a.val * n + b.val) / n, Nat.div_lt_of_lt_mul hidx_lt⟩ : Fin n) = a := by
      apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hmod : (⟨(a.val * n + b.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = b := by
      apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [hdiv, hmod]
  have hvalid : isValidGroup n t = true := by
    simp only [isValidGroup, validAssoc, assocB, assocC, Bool.and_eq_true, decide_eq_true_eq,
      allLt_eq_true, anyLt_eq_true]
    refine ⟨⟨⟨hn, ?_⟩, ?_⟩, ?_⟩
    · intro a ha
      have h0 : e.symm ⟨0, hn⟩ = 1 := by
        apply e.injective; rw [e.apply_symm_apply, he1]; rfl
      have h1 := hmul_eq ⟨0, hn⟩ ⟨a, ha⟩
      have h2 := hmul_eq ⟨a, ha⟩ ⟨0, hn⟩
      rw [h0, one_mul, e.apply_symm_apply] at h1
      rw [h0, mul_one, e.apply_symm_apply] at h2
      exact ⟨h1, h2⟩
    · intro a ha b hb c hc
      have h1 := hmul_eq ⟨a, ha⟩ ⟨b, hb⟩
      have h2 := hmul_eq ⟨mulTbl n t a b, Nat.mod_lt _ hn⟩ ⟨c, hc⟩
      have h3 := hmul_eq ⟨b, hb⟩ ⟨c, hc⟩
      have h4 := hmul_eq ⟨a, ha⟩ ⟨mulTbl n t b c, Nat.mod_lt _ hn⟩
      have hab : (⟨mulTbl n t a b, Nat.mod_lt _ hn⟩ : Fin n) = e (e.symm ⟨a, ha⟩ * e.symm ⟨b, hb⟩) :=
        Fin.ext h1
      have hbc : (⟨mulTbl n t b c, Nat.mod_lt _ hn⟩ : Fin n) = e (e.symm ⟨b, hb⟩ * e.symm ⟨c, hc⟩) :=
        Fin.ext h3
      have hl : mulTbl n t (mulTbl n t a b) c = (e (e.symm ⟨mulTbl n t a b, Nat.mod_lt _ hn⟩ * e.symm ⟨c, hc⟩)).val := h2
      have hr : mulTbl n t a (mulTbl n t b c) = (e (e.symm ⟨a, ha⟩ * e.symm ⟨mulTbl n t b c, Nat.mod_lt _ hn⟩)).val := h4
      rw [hl, hr, hab, hbc, e.symm_apply_apply, e.symm_apply_apply, mul_assoc]
    · intro a ha
      let b : Fin n := e (e.symm ⟨a, ha⟩)⁻¹
      refine ⟨b.val, b.isLt, ?_⟩
      have hba := hmul_eq b ⟨a, ha⟩
      simp only [b, e.symm_apply_apply, inv_mul_cancel, he1] at hba
      exact hba
  let i := Nat.pair k t
  have heffN : effN i = n := by
    simp [effN, i, Nat.unpair_pair, hvalid, n]
  have heffT : effT i = t := by
    simp [effT, i, Nat.unpair_pair, hvalid, n]
  let e' : G ≃ FinGrp i :=
    (e.trans (finCongr heffN.symm)).trans ⟨FinGrp.mk, FinGrp.val, fun _ => rfl, fun _ => rfl⟩
  refine ⟨i, ⟨{
    toEquiv := e'
    map_mul' := fun x y => by
      apply FinGrp.ext
      change (e' (x * y)).val.val = (e' x * e' y).val.val
      rw [finGrp_mul_val]
      have hx : (e' x).val.val = (e x).val := by simp [e']
      have hy : (e' y).val.val = (e y).val := by simp [e']
      have hxy : (e' (x * y)).val.val = (e (x * y)).val := by simp [e']
      rw [hx, hy, hxy, heffN, heffT, hmul_eq (e x) (e y), e.symm_apply_apply, e.symm_apply_apply]
  }⟩⟩

/-! ## Section 3: Packed bitmask reachability & quotient tester `test` -/

private def pack4 (a b c d : ℕ) : ℕ :=
  Nat.pair (Nat.pair a b) (Nat.pair c d)

private def cfgN (cfg : ℕ) : ℕ := (Nat.unpair (Nat.unpair cfg).1).1
private def cfgT (cfg : ℕ) : ℕ := (Nat.unpair (Nat.unpair cfg).1).2
private def cfgM (cfg : ℕ) : ℕ := (Nat.unpair (Nat.unpair cfg).2).1
private def cfgC (cfg : ℕ) : ℕ := (Nat.unpair (Nat.unpair cfg).2).2

private lemma cfg_pack4 (a b c d : ℕ) :
    cfgN (pack4 a b c d) = a ∧ cfgT (pack4 a b c d) = b ∧
    cfgM (pack4 a b c d) = c ∧ cfgC (pack4 a b c d) = d := by
  simp [pack4, cfgN, cfgT, cfgM, cfgC, Nat.unpair_pair]

private def matGet (mat : List (List ℕ)) (a b : ℕ) : ℕ :=
  (mat.getD a []).getD b 0

private def genAt (n code a : ℕ) : ℕ :=
  (code / n ^ a) % n

private def checkRel (mat : List (List ℕ)) (cfg : ℕ) : Bool :=
  allLt (cfgM cfg) (fun a => allLt (cfgM cfg) (fun b =>
    decide (gPow (cfgN cfg) (cfgT cfg)
      (mulTbl (cfgN cfg) (cfgT cfg) (genAt (cfgN cfg) (cfgC cfg) a) (genAt (cfgN cfg) (cfgC cfg) b))
      (matGet mat a b) = 0)))

private def addGenLoop (cfg x mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | a + 1 => bitOr (addGenLoop cfg x mask a) (mulTbl (cfgN cfg) (cfgT cfg) x (genAt (cfgN cfg) (cfgC cfg) a))

private def addGenStep (cfg x mask : ℕ) : ℕ :=
  addGenLoop cfg x mask (cfgM cfg)

private def stepMaskLoop (cfg mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | x + 1 =>
    let acc := stepMaskLoop cfg mask x
    bif bitTest mask x then addGenStep cfg x acc else acc

private def stepMask (cfg mask : ℕ) : ℕ :=
  stepMaskLoop cfg mask (cfgN cfg)

private def reachMaskLoop (cfg : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => stepMask cfg (reachMaskLoop cfg r)

private def reachMask (cfg : ℕ) : ℕ :=
  reachMaskLoop cfg (cfgN cfg)

private def checkSurj (cfg : ℕ) : Bool :=
  allLt (cfgN cfg) (fun y => bitTest (reachMask cfg) y)

private def testPred (p : List (List ℕ) × ℕ) (code : ℕ) : Bool :=
  checkRel p.1 (pack4 (effN p.2) (effT p.2) p.1.length code) &&
  checkSurj (pack4 (effN p.2) (effT p.2) p.1.length code)

private def test (p : List (List ℕ) × ℕ) : Bool :=
  anyLt ((effN p.2) ^ p.1.length) (testPred p)

private lemma encode_length {m : ℕ} (A : CoxeterMatrix (Fin m)) :
    (encode A).length = m := by
  simp [encode]

private lemma matGet_encode {m : ℕ} (A : CoxeterMatrix (Fin m)) (a b : Fin m) :
    matGet (encode A) a.val b.val = A a b := by
  unfold matGet encode
  have h1 : (List.ofFn fun i : Fin m => List.ofFn fun j : Fin m => A i j).getD a.val [] =
      List.ofFn fun j : Fin m => A a j := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [a.isLt]
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [b.isLt]

private lemma bitTest_addGenLoop (cfg x mask z k : ℕ) :
    bitTest (addGenLoop cfg x mask k) z =
      (bitTest mask z || anyLt k (fun a => decide (z = mulTbl (cfgN cfg) (cfgT cfg) x (genAt (cfgN cfg) (cfgC cfg) a)))) := by
  induction k with
  | zero => simp [addGenLoop, anyLt]
  | succ k ih =>
    simp only [addGenLoop, anyLt, bitTest_bitOr, ih, Bool.or_assoc]

private lemma bitTest_stepMaskLoop_iff (cfg mask z k : ℕ) :
    bitTest (stepMaskLoop cfg mask k) z = true ↔
      bitTest mask z = true ∨
        ∃ x < k, ∃ a < cfgM cfg, bitTest mask x = true ∧
          z = mulTbl (cfgN cfg) (cfgT cfg) x (genAt (cfgN cfg) (cfgC cfg) a) := by
  induction k with
  | zero => simp [stepMaskLoop]
  | succ k ih =>
    simp only [stepMaskLoop]
    cases hkx : bitTest mask k with
    | true =>
      simp only [Bool.cond_true, addGenStep, bitTest_addGenLoop, Bool.or_eq_true, ih, anyLt_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ((hz | ⟨x, hx, a, ha, hmx, heq⟩) | ⟨a, ha, heq⟩)
        · left; exact hz
        · right; exact ⟨x, Nat.lt_succ_of_lt hx, a, ha, hmx, heq⟩
        · right; exact ⟨k, Nat.lt_succ_self k, a, ha, hkx, heq⟩
      · rintro (hz | ⟨x, hx, a, ha, hmx, heq⟩)
        · left; left; exact hz
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · left; right; exact ⟨x, hlt, a, ha, hmx, heq⟩
          · right; exact ⟨a, ha, heq⟩
    | false =>
      simp only [Bool.cond_false, ih]
      constructor
      · rintro (hz | ⟨x, hx, a, ha, hmx, heq⟩)
        · left; exact hz
        · right; exact ⟨x, Nat.lt_succ_of_lt hx, a, ha, hmx, heq⟩
      · rintro (hz | ⟨x, hx, a, ha, hmx, heq⟩)
        · left; exact hz
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · right; exact ⟨x, hlt, a, ha, hmx, heq⟩
          · rw [hkx] at hmx; cases hmx

private lemma checkSurj_iff {m i : ℕ} (A : CoxeterMatrix (Fin m)) (code : ℕ)
    (hg : A.IsLiftable (fun a : Fin m =>
      (⟨⟨genAt (effN i) code a.val, Nat.mod_lt _ (effN_pos i)⟩⟩ : FinGrp i))) :
    checkSurj (pack4 (effN i) (effT i) m code) = true ↔
      Function.Surjective
        (A.toCoxeterSystem.lift
          (⟨fun a : Fin m => (⟨⟨genAt (effN i) code a.val, Nat.mod_lt _ (effN_pos i)⟩⟩ : FinGrp i), hg⟩ :
            {f : Fin m → FinGrp i // A.IsLiftable f})) := by
  set n := effN i
  set t := effT i
  set cfg := pack4 n t m code
  have hcfg : cfgN cfg = n ∧ cfgT cfg = t ∧ cfgM cfg = m ∧ cfgC cfg = code := cfg_pack4 n t m code
  have hn : 0 < n := effN_pos i
  let g : Fin m → FinGrp i := fun a => ⟨⟨genAt n code a.val, Nat.mod_lt _ hn⟩⟩
  let f : A.Group →* FinGrp i := A.toCoxeterSystem.lift ⟨g, hg⟩
  have hf_simple : ∀ a : Fin m, f (A.toCoxeterSystem.simple a) = g a :=
    fun a => A.toCoxeterSystem.lift_apply_simple hg a
  let S : ℕ → Finset (Fin n) := fun r => Finset.univ.filter (fun y => bitTest (reachMaskLoop cfg r) y.val = true)
  have hS_sub_range : ∀ r, ∀ y ∈ S r, (⟨y⟩ : FinGrp i) ∈ Set.range f := by
    intro r
    induction r with
    | zero =>
      intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, reachMaskLoop, bitTest_one,
        decide_eq_true_eq] at hy
      refine ⟨1, ?_⟩
      rw [map_one]
      exact FinGrp.ext hy.symm
    | succ r ih =>
      intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, reachMaskLoop, stepMask,
        bitTest_stepMaskLoop_iff, hcfg.1, hcfg.2.1, hcfg.2.2.1, hcfg.2.2.2] at hy
      rcases hy with hprev | ⟨x, hx, a, ha, hmx, heq⟩
      · exact ih y (by simp [S, hprev])
      · obtain ⟨w, hw⟩ := ih ⟨x, hx⟩ (by simp [S, hmx])
        refine ⟨w * A.toCoxeterSystem.simple ⟨a, ha⟩, ?_⟩
        rw [map_mul, hw, hf_simple]
        apply FinGrp.ext
        rw [finGrp_mul_val]
        exact heq.symm
  have hS_mono : ∀ r, S r ⊆ S (r + 1) := by
    intro r y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simp only [reachMaskLoop, stepMask, bitTest_stepMaskLoop_iff]
    exact Or.inl hy
  have hS_mono_le : ∀ r₁ r₂, r₁ ≤ r₂ → S r₁ ⊆ S r₂ := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact Finset.Subset.trans ih (hS_mono _)
  have hS0_card : 1 ≤ (S 0).card := by
    have hmem : (⟨0, hn⟩ : Fin n) ∈ S 0 := by simp [S, reachMaskLoop, bitTest_one]
    exact Finset.card_pos.2 ⟨_, hmem⟩
  have hfix : ∃ r < n, S r = S (r + 1) := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ r ≤ n, r + 1 ≤ (S r).card := by
      intro r
      induction r with
      | zero => intro _; exact hS0_card
      | succ r ih =>
        intro hr
        have hlt : (S r).card < (S (r + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS_mono r, hno r (by omega)⟩)
        have := ih (by omega)
        omega
    have hcard_le : (S n).card ≤ n := by
      simpa using Finset.card_le_univ (S n)
    have := hgrow n le_rfl
    omega
  have hrange_sub_Sn : ∀ y : FinGrp i, y ∈ Set.range f → y.val ∈ S n := by
    obtain ⟨r, hr, heq⟩ := hfix
    have hclosed : ∀ w : A.Group, (f w).val ∈ S r := by
      intro w
      refine A.toCoxeterSystem.simple_induction_right (p := fun w => (f w).val ∈ S r) w ?_ ?_
      · rw [map_one]
        exact hS_mono_le 0 r (Nat.zero_le r) (by simp [S, reachMaskLoop, bitTest_one, finGrp_one_val])
      · intro w a hw
        rw [map_mul, hf_simple, heq]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simp only [reachMaskLoop, stepMask, bitTest_stepMaskLoop_iff, hcfg.1, hcfg.2.1,
          hcfg.2.2.1, hcfg.2.2.2]
        right
        exact ⟨(f w).val.val, (f w).val.isLt, a.val, a.isLt, hw, finGrp_mul_val (f w) (g a)⟩
    rintro y ⟨w, rfl⟩
    exact hS_mono_le r n (le_of_lt hr) (hclosed w)
  simp only [checkSurj, allLt_eq_true, reachMask, hcfg.1]
  constructor
  · intro hall y
    exact hS_sub_range n y.val (by simp [S, hall y.val.val y.val.isLt])
  · intro hsurj y hy
    have hmem := hrange_sub_Sn ⟨⟨y, hy⟩⟩ (hsurj ⟨⟨y, hy⟩⟩)
    simpa [S] using hmem

private lemma test_spec (i m : ℕ) (A : CoxeterMatrix (Fin m)) :
    test (encode A, i) = true ↔ ∃ f : A.Group →* FinGrp i, Function.Surjective f := by
  let n := effN i
  let t := effT i
  have hn : 0 < n := effN_pos i
  simp only [test, testPred, encode_length, anyLt_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨code, _, hrel, hsurj⟩
    have hcfg := cfg_pack4 (effN i) (effT i) m code
    let g : Fin m → FinGrp i := fun a => ⟨⟨genAt (effN i) code a.val, Nat.mod_lt _ hn⟩⟩
    have hg : A.IsLiftable g := by
      intro a b
      simp only [checkRel, allLt_eq_true, decide_eq_true_eq, hcfg.1, hcfg.2.1,
        hcfg.2.2.1, hcfg.2.2.2] at hrel
      have hab := hrel a.val a.isLt b.val b.isLt
      rw [matGet_encode] at hab
      apply FinGrp.ext
      rw [finGrp_one_val, ← gPow_eq_pow (g a * g b) (A a b), finGrp_mul_val]
      exact hab
    exact ⟨A.toCoxeterSystem.lift ⟨g, hg⟩, (checkSurj_iff A code hg).1 hsurj⟩
  · rintro ⟨f, hsurj⟩
    let g : Fin m → FinGrp i := fun a => f (A.toCoxeterSystem.simple a)
    let code : ℕ := baseEncode n m (fun a => (g a).val.val)
    have hcode_lt : code < n ^ m := baseEncode_lt n m (fun a => (g a).val.val) (fun a => (g a).val.isLt)
    have hgen : ∀ a : Fin m, genAt n code a.val = (g a).val.val := fun a =>
      baseEncode_digit n hn m (fun a => (g a).val.val) (fun a => (g a).val.isLt) a
    let g' : Fin m → FinGrp i := fun a => ⟨⟨genAt n code a.val, Nat.mod_lt _ hn⟩⟩
    have hg'_eq : ∀ a : Fin m, g' a = g a := fun a => FinGrp.ext (hgen a)
    have hg : A.IsLiftable g' := by
      intro a b
      rw [hg'_eq a, hg'_eq b]
      simp only [g, ← map_mul, ← map_pow, A.toCoxeterSystem.simple_mul_simple_pow, map_one]
    have hcfg := cfg_pack4 n t m code
    have hrel : checkRel (encode A) (pack4 n t m code) = true := by
      simp only [checkRel, allLt_eq_true, decide_eq_true_eq, hcfg.1, hcfg.2.1,
        hcfg.2.2.1, hcfg.2.2.2]
      intro a ha b hb
      rw [matGet_encode A ⟨a, ha⟩ ⟨b, hb⟩]
      have hpow := gPow_eq_pow (g' ⟨a, ha⟩ * g' ⟨b, hb⟩) (A ⟨a, ha⟩ ⟨b, hb⟩)
      rw [finGrp_mul_val] at hpow
      rw [hpow, hg ⟨a, ha⟩ ⟨b, hb⟩, finGrp_one_val]
    have hf_eq : A.toCoxeterSystem.lift ⟨g', hg⟩ = f := by
      apply A.toCoxeterSystem.ext_simple
      intro a
      rw [A.toCoxeterSystem.lift_apply_simple]
      exact hg'_eq a
    refine ⟨code, hcode_lt, hrel, (checkSurj_iff A code hg).2 (hf_eq.symm ▸ hsurj)⟩

/-! ## Section 4: `Primrec test` (hence `Computable test`) -/

private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private lemma primrec_eq_nat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (PrimrecRel.comp Primrec.eq hf hg).decide

private lemma primrec_lt_nat {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a < g a)) :=
  (PrimrecRel.comp Primrec.nat_lt hf hg).decide

private lemma bool_cond_false (b c : Bool) : (bif b then c else false) = (b && c) := by
  cases b <;> rfl

private lemma bool_cond_true (b c : Bool) : (bif b then true else c) = (b || c) := by
  cases b <;> rfl

private lemma primrec_band {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a && g a) :=
  (Primrec.cond hf hg (Primrec.const false)).of_eq fun a => bool_cond_false (f a) (g a)

private lemma primrec_bor {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a || g a) :=
  (Primrec.cond hf (Primrec.const true) hg).of_eq fun a => bool_cond_true (f a) (g a)

private lemma primrec_allLt_nat {b : ℕ → ℕ} {p : ℕ × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun c : ℕ => allLt (b c) (fun k => p (c, k))) := by
  have hstep : Primrec₂ (fun (c : ℕ) (q : ℕ × Bool) => q.2 && p (c, q.1)) :=
    primrec_band (Primrec.snd.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.nat_rec' hb (Primrec.const true) hstep).of_eq fun c => by
    dsimp only; exact (allLt_eq_natRec _ _).symm

private lemma primrec_anyLt_nat {b : ℕ → ℕ} {p : ℕ × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun c : ℕ => anyLt (b c) (fun k => p (c, k))) := by
  have hstep : Primrec₂ (fun (c : ℕ) (q : ℕ × Bool) => q.2 || p (c, q.1)) :=
    primrec_bor (Primrec.snd.comp Primrec.snd)
      (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.nat_rec' hb (Primrec.const false) hstep).of_eq fun c => by
    dsimp only; exact (anyLt_eq_natRec _ _).symm

private lemma primrec_allLt {α : Type*} [Primcodable α] {b : α → ℕ} {p : α × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun a => allLt (b a) (fun k => p (a, k))) := by
  have hb' : Primrec (fun c : ℕ => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := α) c) 0 b) :=
    Primrec.option_casesOn Primrec.decode (Primrec.const 0) (hb.comp Primrec.snd).to₂
  have hp' : Primrec (fun ck : ℕ × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := α) ck.1) true (fun a => p (a, ck.2))) :=
    Primrec.option_casesOn (Primrec.decode.comp Primrec.fst) (Primrec.const true)
      (hp.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂
  exact ((primrec_allLt_nat hb' hp').comp Primrec.encode).of_eq fun a => by
    simp only [Encodable.encodek]

private lemma primrec_anyLt {α : Type*} [Primcodable α] {b : α → ℕ} {p : α × ℕ → Bool}
    (hb : Primrec b) (hp : Primrec p) :
    Primrec (fun a => anyLt (b a) (fun k => p (a, k))) := by
  have hb' : Primrec (fun c : ℕ => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := α) c) 0 b) :=
    Primrec.option_casesOn Primrec.decode (Primrec.const 0) (hb.comp Primrec.snd).to₂
  have hp' : Primrec (fun ck : ℕ × ℕ =>
      Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := α) ck.1) false (fun a => p (a, ck.2))) :=
    Primrec.option_casesOn (Primrec.decode.comp Primrec.fst) (Primrec.const false)
      (hp.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))).to₂
  exact ((primrec_anyLt_nat hb' hp').comp Primrec.encode).of_eq fun a => by
    simp only [Encodable.encodek]

private lemma primrec_pack4 {α : Type*} [Primcodable α] {fa fb fc fd : α → ℕ}
    (ha : Primrec fa) (hb : Primrec fb) (hc : Primrec fc) (hd : Primrec fd) :
    Primrec (fun x => pack4 (fa x) (fb x) (fc x) (fd x)) :=
  (Primrec₂.natPair.comp (Primrec₂.natPair.comp ha hb) (Primrec₂.natPair.comp hc hd)).of_eq
    fun _ => rfl

private lemma primrec_cfgN : Primrec cfgN :=
  (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).of_eq fun _ => rfl

private lemma primrec_cfgT : Primrec cfgT :=
  (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).of_eq fun _ => rfl

private lemma primrec_cfgM : Primrec cfgM :=
  (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).of_eq fun _ => rfl

private lemma primrec_cfgC : Primrec cfgC :=
  (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).of_eq fun _ => rfl

private lemma primrec_mulTbl_pack :
    Primrec (fun s : ℕ => mulTbl (cfgN s) (cfgT s) (cfgM s) (cfgC s)) := by
  have h1 : Primrec (fun s : ℕ => (cfgT s / cfgN s ^ (cfgM s * cfgN s + cfgC s)) % cfgN s) :=
    Primrec.nat_mod.comp
      (Primrec.nat_div.comp primrec_cfgT
        (primrec_pow.comp primrec_cfgN
          (Primrec.nat_add.comp (Primrec.nat_mul.comp primrec_cfgM primrec_cfgN) primrec_cfgC)))
      primrec_cfgN
  exact h1.of_eq fun _ => rfl

private lemma primrec_mulTbl {α : Type*} [Primcodable α] {fn ft fa fb : α → ℕ}
    (hn : Primrec fn) (ht : Primrec ft) (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun x => mulTbl (fn x) (ft x) (fa x) (fb x)) :=
  (primrec_mulTbl_pack.comp (primrec_pack4 hn ht ha hb)).of_eq fun x => by
    have h := cfg_pack4 (fn x) (ft x) (fa x) (fb x)
    simp only [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma primrec_genAt {α : Type*} [Primcodable α] {fn fc fa : α → ℕ}
    (hn : Primrec fn) (hc : Primrec fc) (ha : Primrec fa) :
    Primrec (fun x => genAt (fn x) (fc x) (fa x)) :=
  (Primrec.nat_mod.comp (Primrec.nat_div.comp hc (primrec_pow.comp hn ha)) hn).of_eq fun _ => rfl

private lemma primrec_bitTest {α : Type*} [Primcodable α] {fm fx : α → ℕ}
    (hm : Primrec fm) (hx : Primrec fx) :
    Primrec (fun a => bitTest (fm a) (fx a)) :=
  (primrec_eq_nat
    (Primrec.nat_mod.comp (Primrec.nat_div.comp hm (primrec_pow.comp (Primrec.const 2) hx)) (Primrec.const 2))
    (Primrec.const 1)).of_eq fun _ => rfl

private lemma primrec_bitOr {α : Type*} [Primcodable α] {fm fy : α → ℕ}
    (hm : Primrec fm) (hy : Primrec fy) :
    Primrec (fun a => bitOr (fm a) (fy a)) :=
  (Primrec.cond (primrec_bitTest hm hy) hm
    (Primrec.nat_add.comp hm (primrec_pow.comp (Primrec.const 2) hy))).of_eq fun _ => rfl

private lemma primrec_gPow_pack :
    Primrec (fun s : ℕ => gPow (cfgN s) (cfgT s) (cfgM s) (cfgC s)) := by
  have hstep : Primrec₂ (fun (s : ℕ) (q : ℕ × ℕ) => mulTbl (cfgN s) (cfgT s) q.2 (cfgM s)) :=
    primrec_mulTbl (primrec_cfgN.comp Primrec.fst) (primrec_cfgT.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd) (primrec_cfgM.comp Primrec.fst)
  exact (Primrec.nat_rec' primrec_cfgC (Primrec.const 0) hstep).of_eq fun s => (gPow_eq_natRec _ _ _ _).symm

private lemma primrec_gPow {α : Type*} [Primcodable α] {fn ft fx fe : α → ℕ}
    (hn : Primrec fn) (ht : Primrec ft) (hx : Primrec fx) (he : Primrec fe) :
    Primrec (fun a => gPow (fn a) (ft a) (fx a) (fe a)) :=
  (primrec_gPow_pack.comp (primrec_pack4 hn ht hx he)).of_eq fun a => by
    have h := cfg_pack4 (fn a) (ft a) (fx a) (fe a)
    simp only [h.1, h.2.1, h.2.2.1, h.2.2.2]

private lemma primrec_validId :
    Primrec (fun p : ℕ × ℕ =>
      allLt p.1 (fun a => decide (mulTbl p.1 p.2 0 a = a) && decide (mulTbl p.1 p.2 a 0 = a))) :=
  primrec_allLt Primrec.fst
    (primrec_band
      (primrec_eq_nat
        (primrec_mulTbl (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) (Primrec.const 0) Primrec.snd)
        Primrec.snd)
      (primrec_eq_nat
        (primrec_mulTbl (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd (Primrec.const 0))
        Primrec.snd))

private lemma primrec_assocC :
    Primrec (fun s : ℕ => assocC (cfgN s) (cfgT s) (cfgM s) (cfgC s)) :=
  (primrec_allLt primrec_cfgN
    (primrec_eq_nat
      (primrec_mulTbl (primrec_cfgN.comp Primrec.fst) (primrec_cfgT.comp Primrec.fst)
        (primrec_mulTbl_pack.comp Primrec.fst) Primrec.snd)
      (primrec_mulTbl (primrec_cfgN.comp Primrec.fst) (primrec_cfgT.comp Primrec.fst)
        (primrec_cfgM.comp Primrec.fst)
        (primrec_mulTbl (primrec_cfgN.comp Primrec.fst) (primrec_cfgT.comp Primrec.fst)
          (primrec_cfgC.comp Primrec.fst) Primrec.snd)))).of_eq fun _ => rfl

private lemma primrec_assocB :
    Primrec (fun x : (ℕ × ℕ) × ℕ => assocB x.1.1 x.1.2 x.2) := by
  have hinner : Primrec (fun y : ((ℕ × ℕ) × ℕ) × ℕ => assocC y.1.1.1 y.1.1.2 y.1.2 y.2) :=
    (primrec_assocC.comp (primrec_pack4
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
      Primrec.snd)).of_eq fun y => by
      have h := cfg_pack4 y.1.1.1 y.1.1.2 y.1.2 y.2
      simp only [h.1, h.2.1, h.2.2.1, h.2.2.2]
  exact (primrec_allLt (Primrec.fst.comp Primrec.fst) hinner).of_eq fun _ => rfl

private lemma primrec_validAssoc :
    Primrec (fun p : ℕ × ℕ => validAssoc p.1 p.2) :=
  (primrec_allLt Primrec.fst primrec_assocB).of_eq fun _ => rfl

private lemma primrec_validInv :
    Primrec (fun p : ℕ × ℕ =>
      allLt p.1 (fun a => anyLt p.1 (fun b => decide (mulTbl p.1 p.2 b a = 0)))) :=
  primrec_allLt Primrec.fst
    (primrec_anyLt (Primrec.fst.comp Primrec.fst)
      (primrec_eq_nat
        (primrec_mulTbl (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.const 0)))

private lemma primrec_isValidGroup : Primrec (fun p : ℕ × ℕ => isValidGroup p.1 p.2) := by
  have hpos : Primrec (fun p : ℕ × ℕ => decide (0 < p.1)) :=
    primrec_lt_nat (Primrec.const 0) Primrec.fst
  exact (primrec_band (primrec_band (primrec_band hpos primrec_validId) primrec_validAssoc)
    primrec_validInv).of_eq fun _ => rfl

private lemma primrec_effN : Primrec effN := by
  have hk1 : Primrec (fun i : ℕ => (Nat.unpair i).1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)
  have ht : Primrec (fun i : ℕ => (Nat.unpair i).2) := Primrec.snd.comp Primrec.unpair
  exact (Primrec.cond (primrec_isValidGroup.comp (hk1.pair ht)) hk1 (Primrec.const 1)).of_eq fun _ => rfl

private lemma primrec_effT : Primrec effT := by
  have hk1 : Primrec (fun i : ℕ => (Nat.unpair i).1 + 1) := Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)
  have ht : Primrec (fun i : ℕ => (Nat.unpair i).2) := Primrec.snd.comp Primrec.unpair
  exact (Primrec.cond (primrec_isValidGroup.comp (hk1.pair ht)) ht (Primrec.const 0)).of_eq fun _ => rfl

private lemma primrec_matGet {α : Type*} [Primcodable α] {fm : α → List (List ℕ)} {fa fb : α → ℕ}
    (hm : Primrec fm) (ha : Primrec fa) (hb : Primrec fb) :
    Primrec (fun x => matGet (fm x) (fa x) (fb x)) := by
  have hrow : Primrec (fun x => (fm x).getD (fa x) []) :=
    (Primrec.list_getD ([] : List ℕ)).comp hm ha
  exact ((Primrec.list_getD (0 : ℕ)).comp hrow hb).of_eq fun _ => rfl

private lemma primrec_checkRel :
    Primrec (fun p : List (List ℕ) × ℕ => checkRel p.1 p.2) := by
  have hM : Primrec (fun p : List (List ℕ) × ℕ => cfgM p.2) := primrec_cfgM.comp Primrec.snd
  have hinner : Primrec (fun y : (List (List ℕ) × ℕ) × ℕ =>
      allLt (cfgM y.1.2) (fun b =>
        decide (gPow (cfgN y.1.2) (cfgT y.1.2)
          (mulTbl (cfgN y.1.2) (cfgT y.1.2)
            (genAt (cfgN y.1.2) (cfgC y.1.2) y.2)
            (genAt (cfgN y.1.2) (cfgC y.1.2) b))
          (matGet y.1.1 y.2 b) = 0))) := by
    have hrel_b : Primrec (fun z : ((List (List ℕ) × ℕ) × ℕ) × ℕ =>
        decide (gPow (cfgN z.1.1.2) (cfgT z.1.1.2)
          (mulTbl (cfgN z.1.1.2) (cfgT z.1.1.2)
            (genAt (cfgN z.1.1.2) (cfgC z.1.1.2) z.1.2)
            (genAt (cfgN z.1.1.2) (cfgC z.1.1.2) z.2))
          (matGet z.1.1.1 z.1.2 z.2) = 0)) := by
      have hcfg : Primrec (fun z : ((List (List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hmat : Primrec (fun z : ((List (List ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have ha : Primrec (fun z : ((List (List ℕ) × ℕ) × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
      have hb : Primrec (fun z : ((List (List ℕ) × ℕ) × ℕ) × ℕ => z.2) := Primrec.snd
      have hN := primrec_cfgN.comp hcfg
      have hT := primrec_cfgT.comp hcfg
      have hC := primrec_cfgC.comp hcfg
      exact primrec_eq_nat
        (primrec_gPow hN hT
          (primrec_mulTbl hN hT (primrec_genAt hN hC ha) (primrec_genAt hN hC hb))
          (primrec_matGet hmat ha hb))
        (Primrec.const 0)
    exact primrec_allLt (hM.comp (@Primrec.fst (List (List ℕ) × ℕ) ℕ _ _)) hrel_b
  exact (primrec_allLt hM hinner).of_eq fun _ => rfl

private lemma primrec_addGenStep :
    Primrec (fun s : ℕ => addGenStep (cfgN s) (cfgT s) (cfgM s)) := by
  have hstep : Primrec₂ (fun (s : ℕ) (q : ℕ × ℕ) =>
      bitOr q.2 (mulTbl (cfgN (cfgN s)) (cfgT (cfgN s)) (cfgT s)
        (genAt (cfgN (cfgN s)) (cfgC (cfgN s)) q.1))) :=
    primrec_bitOr (Primrec.snd.comp Primrec.snd)
      (primrec_mulTbl
        (primrec_cfgN.comp (primrec_cfgN.comp Primrec.fst))
        (primrec_cfgT.comp (primrec_cfgN.comp Primrec.fst))
        (primrec_cfgT.comp Primrec.fst)
        (primrec_genAt
          (primrec_cfgN.comp (primrec_cfgN.comp Primrec.fst))
          (primrec_cfgC.comp (primrec_cfgN.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
  have hrec := Primrec.nat_rec' (primrec_cfgM.comp primrec_cfgN) primrec_cfgM hstep
  refine hrec.of_eq fun s => ?_
  have hloop : ∀ k, Nat.rec (cfgM s)
      (fun a acc => bitOr acc (mulTbl (cfgN (cfgN s)) (cfgT (cfgN s)) (cfgT s)
        (genAt (cfgN (cfgN s)) (cfgC (cfgN s)) a))) k =
      addGenLoop (cfgN s) (cfgT s) (cfgM s) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [addGenLoop, ih]
  exact hloop (cfgM (cfgN s))

private lemma primrec_stepMask :
    Primrec (fun p : ℕ × ℕ => stepMask p.1 p.2) := by
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      bif bitTest p.2 q.1 then addGenStep p.1 q.1 q.2 else q.2) :=
    Primrec.cond
      (primrec_bitTest (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      ((primrec_addGenStep.comp (primrec_pack4
        (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd) (Primrec.const 0))).of_eq fun z => by
        have h := cfg_pack4 z.1.1 z.2.1 z.2.2 0
        simp only [h.1, h.2.1, h.2.2.1])
      (Primrec.snd.comp Primrec.snd)
  have hrec := Primrec.nat_rec' (primrec_cfgN.comp Primrec.fst) Primrec.snd hstep
  refine hrec.of_eq fun p => ?_
  have hloop : ∀ k, Nat.rec p.2
      (fun x acc => bif bitTest p.2 x then addGenStep p.1 x acc else acc) k =
      stepMaskLoop p.1 p.2 k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [stepMaskLoop, ih]
  exact hloop (cfgN p.1)

private lemma primrec_reachMask : Primrec reachMask := by
  have hstep : Primrec₂ (fun (cfg : ℕ) (q : ℕ × ℕ) => stepMask cfg q.2) :=
    primrec_stepMask.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  have hrec := Primrec.nat_rec' primrec_cfgN (Primrec.const 1) hstep
  refine hrec.of_eq fun cfg => ?_
  have hloop : ∀ k, Nat.rec 1 (fun _ acc => stepMask cfg acc) k = reachMaskLoop cfg k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [reachMaskLoop, ih]
  exact hloop (cfgN cfg)

private lemma primrec_checkSurj : Primrec checkSurj :=
  (primrec_allLt primrec_cfgN (primrec_bitTest (primrec_reachMask.comp Primrec.fst) Primrec.snd)).of_eq
    fun _ => rfl

private lemma primrec_testPred :
    Primrec (fun x : (List (List ℕ) × ℕ) × ℕ => testPred x.1 x.2) := by
  have hN : Primrec (fun x : (List (List ℕ) × ℕ) × ℕ => effN x.1.2) :=
    primrec_effN.comp (Primrec.snd.comp Primrec.fst)
  have hT : Primrec (fun x : (List (List ℕ) × ℕ) × ℕ => effT x.1.2) :=
    primrec_effT.comp (Primrec.snd.comp Primrec.fst)
  have hM : Primrec (fun x : (List (List ℕ) × ℕ) × ℕ => x.1.1.length) :=
    Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)
  have hcfg : Primrec (fun x : (List (List ℕ) × ℕ) × ℕ =>
      pack4 (effN x.1.2) (effT x.1.2) x.1.1.length x.2) :=
    primrec_pack4 hN hT hM Primrec.snd
  exact (primrec_band
    (primrec_checkRel.comp ((Primrec.fst.comp Primrec.fst).pair hcfg))
    (primrec_checkSurj.comp hcfg)).of_eq fun _ => rfl

private lemma primrec_test : Primrec test :=
  (primrec_anyLt
    (primrec_pow.comp (primrec_effN.comp Primrec.snd) (Primrec.list_length.comp Primrec.fst))
    primrec_testPred).of_eq fun _ => rfl

end CoxeterQuotientH2

theorem OMA.solution : OMA.R_wp_isomorphism_problem_of_coxeter_groups_R1.H2 := by
  refine ⟨CoxeterQuotientH2.test, CoxeterQuotientH2.primrec_test.to_comp, ?_, ?_⟩
  · intro i
    refine ⟨CoxeterQuotientH2.FinGrp i, inferInstance, inferInstance, ?_⟩
    intro m A
    exact CoxeterQuotientH2.test_spec i m A
  · intro G _ _
    obtain ⟨i, ⟨e⟩⟩ := CoxeterQuotientH2.exists_index_iso G
    refine ⟨i, fun m A => ?_⟩
    rw [CoxeterQuotientH2.test_spec i m A]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨e.symm.toMonoidHom.comp f, e.symm.surjective.comp hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨e.toMonoidHom.comp f, e.surjective.comp hf⟩
