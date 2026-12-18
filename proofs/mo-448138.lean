import OMAStatements.S_mo_448138

/-!
# Proof of Higher-Order Oracle Computation of Reals (mo-448138)

Proves all three parts of `OMA.S_mo_448138.main`:
1. Strict hierarchy across every `OrdNot` successor step via a ternary-spaced
   halting-problem real `haltingReal (turingJump O)`.
2. Diagonalization against all valid computable ordinal notations `OrdNot`
   using `ordNot_code_inj` and Cantor diagonalization on `FastReal`.
3. Injection into `ℕ` (modulo `RealEq`) for any set of `OrdNot`-computable reals.
-/

namespace OMA.P_mo_448138

open OMA.S_mo_448138
open Nat.Partrec

/-! ### Basic Primrec and Computable Helpers -/

private lemma primrec_nat_pair2 : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
  Primrec.encode

private lemma computable_nat_pair2 : Computable (fun p : ℕ × ℕ => Nat.pair p.1 p.2) :=
  primrec_nat_pair2.to_comp

private lemma primrec_nat_unpair : Primrec Nat.unpair :=
  Primrec.unpair

private lemma computable_nat_unpair : Computable Nat.unpair :=
  primrec_nat_unpair.to_comp

private lemma primrec_two_pow : Primrec (fun q : ℕ => 2 ^ q) := by
  have h : (fun q : ℕ => 2 ^ q) = fun q => q.rec 1 (fun _ ih => 2 * ih) := by
    ext q
    induction q with
    | zero => simp
    | succ q ih => simp [Nat.pow_succ, Nat.mul_comm, ih]
  rw [h]
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => 2 * p.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec (Primrec.const 1) hstep).comp Primrec.id Primrec.id

private lemma computable_isZero : Computable (fun n : ℕ => decide (n = 0)) := by
  have h : (fun n : ℕ => decide (n = 0)) = fun n => n.rec true (fun _ _ => false) := by
    ext n; cases n <;> simp
  rw [h]
  have hstep : Computable₂ (fun (_ : ℕ) (_ : ℕ × Bool) => false) :=
    Computable.const false
  exact Computable.nat_rec Computable.id (Computable.const true) hstep

private lemma computable_beq {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a = g a)) := by
  have h : (fun a => decide (f a = g a)) =
      fun a => decide ((f a - g a) + (g a - f a) = 0) := by
    ext a
    simp only [decide_eq_decide]
    omega
  rw [h]
  exact computable_isZero.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_sub.to_comp.comp hf hg)
      (Primrec.nat_sub.to_comp.comp hg hf))

private lemma computable_ble {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a ≤ g a)) := by
  have h : (fun a => decide (f a ≤ g a)) = fun a => decide (f a - g a = 0) := by
    ext a
    simp only [Nat.sub_eq_zero_iff_le]
  rw [h]
  exact computable_isZero.comp (Primrec.nat_sub.to_comp.comp hf hg)

private lemma computable₂_testBit : Computable₂ Nat.testBit := by
  have h : (fun p : ℕ × ℕ => Nat.testBit p.1 p.2) =
      fun p : ℕ × ℕ => decide ((p.1 / 2 ^ p.2) % 2 = 1) := by
    ext ⟨n, q⟩
    exact Nat.testBit_eq_decide_div_mod_eq
  rw [Computable₂, h]
  exact computable_beq
    (Primrec.nat_mod.to_comp.comp
      (Primrec.nat_div.to_comp.comp Computable.fst (primrec_two_pow.to_comp.comp Computable.snd))
      (Computable.const 2))
    (Computable.const 1)

private lemma computable_bool_not {α : Type*} [Primcodable α] {f : α → Bool} (hf : Computable f) :
    Computable (fun x => !f x) := by
  have h : (fun x => !f x) = fun x => bif f x then false else true := by
    ext x; cases f x <;> rfl
  rw [h]
  exact Computable.cond hf (Computable.const false) (Computable.const true)

private lemma computable_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x && g x) := by
  have h : (fun x => f x && g x) = fun x => bif f x then g x else false := by
    ext x; cases f x <;> rfl
  rw [h]
  exact Computable.cond hf hg (Computable.const false)

private lemma computable_bool_or {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x || g x) := by
  have h : (fun x => f x || g x) = fun x => bif f x then true else g x := by
    ext x; cases f x <;> rfl
  rw [h]
  exact Computable.cond hf (Computable.const true) hg

private lemma computable_bAll_bool {f : ℕ → ℕ → Bool} (hf : Computable₂ f)
    {b : ℕ → ℕ} (hb : Computable b) :
    Computable (fun x : ℕ => Nat.rec (motive := fun _ => Bool) true (fun q ih => ih && f x q) (b x)) := by
  have hstep : Computable₂ (fun (x : ℕ) (r : ℕ × Bool) => r.2 && f x r.1) :=
    computable_bool_and
      (Computable.snd.comp (Computable.snd : Computable (fun p : ℕ × ℕ × Bool => p.2)))
      (hf.comp (Computable.fst : Computable (fun p : ℕ × ℕ × Bool => p.1))
        (Computable.fst.comp (Computable.snd : Computable (fun p : ℕ × ℕ × Bool => p.2))))
  exact Computable.nat_rec hb (Computable.const true) hstep

private lemma partrec_rfind_bool {f : ℕ → Bool} (hf : Computable f) :
    Nat.Partrec (fun p : ℕ => Nat.rfind (fun _ => Part.some (f p))) := by
  have hcomp : Nat.Partrec (fun a : ℕ => Part.some (bif f (Nat.unpair a).1 then 0 else 1)) :=
    Partrec.nat_iff.mp (Computable.cond (hf.comp (Computable.fst.comp computable_nat_unpair))
      (Computable.const 0) (Computable.const 1)).partrec
  have hr := Nat.Partrec.rfind hcomp
  refine Partrec.nat_iff.mp ((Partrec.nat_iff.mpr hr).of_eq fun p => ?_)
  congr 1
  ext _
  cases hfp : f p <;> simp [hfp]

private lemma partrec_if_some {b : ℕ → Bool} (hb : Computable b) {g : ℕ → ℕ} (hg : Computable g) :
    Nat.Partrec (fun p : ℕ => if b p = true then Part.some (g p) else Part.none) := by
  have hr : Partrec (fun p : ℕ => Nat.rfind (fun _ => Part.some (b p))) :=
    Partrec.nat_iff.mpr (partrec_rfind_bool hb)
  have hbind : Partrec (fun p : ℕ =>
      (Nat.rfind (fun _ => Part.some (b p))).bind (fun _ => Part.some (g p))) :=
    hr.bind (hg.comp (Computable.fst : Computable (fun q : ℕ × ℕ => q.1))).partrec
  refine Partrec.nat_iff.mp (hbind.of_eq fun p => ?_)
  ext v
  cases hbp : b p
  · simp only [Bool.false_eq_true, ↓reduceIte, Part.mem_bind_iff,
      @Nat.mem_rfind (fun _ => Part.some false)]
    constructor
    · rintro ⟨_, ⟨hw, _⟩, _⟩
      simp only [Part.mem_some_iff] at hw
      exact absurd hw.symm Bool.false_ne_true
    · simp
  · simp only [↓reduceIte, Part.mem_bind_iff, Part.mem_some_iff,
      @Nat.mem_rfind (fun _ => Part.some true)]
    constructor
    · rintro ⟨_, _, hw⟩
      exact hw
    · rintro rfl
      exact ⟨0, ⟨trivial, fun hm => absurd hm (Nat.not_lt_zero _)⟩, rfl⟩

private lemma code_ofNat_encode (c : Code) : Code.ofNatCode c.encodeCode = c :=
  Denumerable.ofNat_encode c

/-! ### Integer Encoding and Decoding -/

private def decodeInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)

private lemma decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  cases z with
  | ofNat m =>
    have h0 : (0 : ℤ) ≤ Int.ofNat m := Int.natCast_nonneg m
    simp only [encodeInt, decodeInt, h0, ↓reduceIte]
    have hto : (Int.ofNat m).toNat = m := rfl
    rw [hto]
    have hmod : (2 * m) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    have hdiv : (2 * m) / 2 = m := by omega
    rw [hdiv]
    rfl
  | negSucc m =>
    have h0 : ¬ (0 : ℤ) ≤ Int.negSucc m := by omega
    simp only [encodeInt, decodeInt, h0, ↓reduceIte]
    have hto : (-(Int.negSucc m)).toNat = m + 1 := by omega
    rw [hto]
    have hmod : ¬ (2 * (m + 1) - 1) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    have hdiv : (2 * (m + 1) - 1) / 2 = m := by omega
    rw [hdiv]
    omega

private lemma encodeInt_inj {z₁ z₂ : ℤ} (h : encodeInt z₁ = encodeInt z₂) : z₁ = z₂ := by
  rw [← decodeInt_encodeInt z₁, ← decodeInt_encodeInt z₂, h]

private lemma computable_decodeInt_mod16 :
    Computable (fun v : ℕ => decide (4 ≤ decodeInt v % 16 ∧ decodeInt v % 16 ≤ 12)) := by
  let f : ℕ → Bool := fun v =>
    if v % 2 = 0 then
      let m := (v / 2) % 16
      decide (4 ≤ m ∧ m ≤ 12)
    else
      let m := (v / 2 + 1) % 16
      decide (4 ≤ (16 - m) % 16 ∧ (16 - m) % 16 ≤ 12)
  have hf : Computable f := by
    have hmod2 : Computable (fun v : ℕ => decide (v % 2 = 0)) :=
      computable_beq (Primrec.nat_mod.to_comp.comp Computable.id (Computable.const 2))
        (Computable.const 0)
    have hdiv2 : Computable (fun v : ℕ => v / 2) :=
      Primrec.nat_div.to_comp.comp Computable.id (Computable.const 2)
    have hm0 : Computable (fun v : ℕ => (v / 2) % 16) :=
      Primrec.nat_mod.to_comp.comp hdiv2 (Computable.const 16)
    have hm1 : Computable (fun v : ℕ => (16 - (v / 2 + 1) % 16) % 16) :=
      Primrec.nat_mod.to_comp.comp
        (Primrec.nat_sub.to_comp.comp (Computable.const 16)
          (Primrec.nat_mod.to_comp.comp (Computable.succ.comp hdiv2) (Computable.const 16)))
        (Computable.const 16)
    have hc0 : Computable (fun v : ℕ => decide (4 ≤ (v / 2) % 16 ∧ (v / 2) % 16 ≤ 12)) := by
      have h : (fun v : ℕ => decide (4 ≤ (v / 2) % 16 ∧ (v / 2) % 16 ≤ 12)) =
          fun v => decide (4 ≤ (v / 2) % 16) && decide ((v / 2) % 16 ≤ 12) := by
        ext v; simp
      rw [h]
      exact computable_bool_and (computable_ble (Computable.const 4) hm0)
        (computable_ble hm0 (Computable.const 12))
    have hc1 : Computable (fun v : ℕ =>
        decide (4 ≤ (16 - (v / 2 + 1) % 16) % 16 ∧ (16 - (v / 2 + 1) % 16) % 16 ≤ 12)) := by
      have h : (fun v : ℕ =>
          decide (4 ≤ (16 - (v / 2 + 1) % 16) % 16 ∧ (16 - (v / 2 + 1) % 16) % 16 ≤ 12)) =
          fun v => decide (4 ≤ (16 - (v / 2 + 1) % 16) % 16) &&
            decide ((16 - (v / 2 + 1) % 16) % 16 ≤ 12) := by
        ext v; simp
      rw [h]
      exact computable_bool_and (computable_ble (Computable.const 4) hm1)
        (computable_ble hm1 (Computable.const 12))
    have heq : f = fun v => bif decide (v % 2 = 0) then
        decide (4 ≤ (v / 2) % 16 ∧ (v / 2) % 16 ≤ 12) else
        decide (4 ≤ (16 - (v / 2 + 1) % 16) % 16 ∧ (16 - (v / 2 + 1) % 16) % 16 ≤ 12) := by
      ext v
      dsimp [f]
      cases h : decide (v % 2 = 0)
      · simp [of_decide_eq_false h]
      · simp [of_decide_eq_true h]
    rw [heq]
    exact Computable.cond hmod2 hc0 hc1
  have heq2 : (fun v : ℕ => decide (4 ≤ decodeInt v % 16 ∧ decodeInt v % 16 ≤ 12)) = f := by
    ext v
    dsimp [decodeInt, f]
    split_ifs with h
    · simp only [decide_eq_decide]
      omega
    · simp only [decide_eq_decide]
      omega
  rw [heq2]
  exact hf

/-! ### Oracle Mask Construction -/

private lemma oracleValid_mask (O : Set ℕ) (k : ℕ) :
    ∃ pos neg : ℕ,
      (∀ j < k, (pos.testBit j = true ↔ j ∈ O) ∧ (neg.testBit j = true ↔ j ∉ O)) ∧
      (∀ j ≥ k, pos.testBit j = false ∧ neg.testBit j = false) := by
  classical
  induction k with
  | zero =>
    refine ⟨0, 0, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => by simp⟩
  | succ k ih =>
    obtain ⟨pos, neg, hlt, hge⟩ := ih
    by_cases hk : k ∈ O
    · refine ⟨pos ||| 2 ^ k, neg, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · have hne : j ≠ k := Nat.ne_of_lt hj'
          have hbit : (2 ^ k).testBit j = false := by
            rw [Nat.testBit_two_pow]
            exact decide_eq_false hne.symm
          rw [Nat.testBit_or, hbit, Bool.or_false]
          exact hlt j hj'
        · have hbit : (2 ^ j).testBit j = true := by
            rw [Nat.testBit_two_pow]
            exact decide_eq_true rfl
          rw [Nat.testBit_or, hbit, Bool.or_true]
          exact ⟨⟨fun _ => hk, fun _ => rfl⟩,
            ⟨fun hn => by rw [(hge j (le_refl j)).2] at hn; exact absurd hn Bool.false_ne_true,
             fun hnot => absurd hk hnot⟩⟩
      · intro j hj
        have hgt : k < j := hj
        have hne : k ≠ j := Nat.ne_of_lt hgt
        have hbit : (2 ^ k).testBit j = false := by
          rw [Nat.testBit_two_pow]
          exact decide_eq_false hne
        rw [Nat.testBit_or, hbit, Bool.or_false]
        exact hge j (Nat.le_of_lt hgt)
    · refine ⟨pos, neg ||| 2 ^ k, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · have hne : j ≠ k := Nat.ne_of_lt hj'
          have hbit : (2 ^ k).testBit j = false := by
            rw [Nat.testBit_two_pow]
            exact decide_eq_false hne.symm
          rw [Nat.testBit_or, hbit, Bool.or_false]
          exact hlt j hj'
        · have hbit : (2 ^ j).testBit j = true := by
            rw [Nat.testBit_two_pow]
            exact decide_eq_true rfl
          rw [Nat.testBit_or, hbit, Bool.or_true]
          exact ⟨⟨fun hp => by rw [(hge j (le_refl j)).1] at hp; exact absurd hp Bool.false_ne_true,
             fun hin => absurd hin hk⟩,
            ⟨fun _ => hk, fun _ => rfl⟩⟩
      · intro j hj
        have hgt : k < j := hj
        have hne : k ≠ j := Nat.ne_of_lt hgt
        have hbit : (2 ^ k).testBit j = false := by
          rw [Nat.testBit_two_pow]
          exact decide_eq_false hne
        rw [Nat.testBit_or, hbit, Bool.or_false]
        exact hge j (Nat.le_of_lt hgt)

/-! ### Part 1: Strict Hierarchy via Halting Real -/

private noncomputable def haltingNatSeq (S : Set ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    letI := Classical.propDecidable
    2 * haltingNatSeq S n + (if n % 3 = 2 ∧ n / 3 ∈ S then 1 else 0)

private noncomputable def haltingReal (S : Set ℕ) : FastReal where
  seq n := (haltingNatSeq S n : ℤ)
  cauchy n := by
    rw [haltingNatSeq]
    split_ifs <;> omega

private def natSeqFromMask (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * natSeqFromMask mask n + (if n % 3 = 2 ∧ mask.testBit (n / 3) = true then 1 else 0)

private lemma natSeqFromMask_eq (S : Set ℕ) (mask n : ℕ)
    (hmask : ∀ j < n / 3, mask.testBit j = true ↔ j ∈ S) :
    natSeqFromMask mask n = haltingNatSeq S n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSeqFromMask, haltingNatSeq]
    have hdiv_le : n / 3 ≤ (n + 1) / 3 := Nat.div_le_div_right (Nat.le_succ n)
    have ih' : natSeqFromMask mask n = haltingNatSeq S n :=
      ih (fun j hj => hmask j (lt_of_lt_of_le hj hdiv_le))
    rw [ih']
    by_cases hmod : n % 3 = 2
    · have hlt : n / 3 < (n + 1) / 3 := by omega
      have hiff := hmask (n / 3) hlt
      by_cases hmem : n / 3 ∈ S
      · have hbit : mask.testBit (n / 3) = true := hiff.mpr hmem
        simp [hmod, hmem, hbit]
      · have hbit : mask.testBit (n / 3) ≠ true := fun h => hmem (hiff.mp h)
        simp [hmod, hmem, hbit]
    · simp [hmod]

private lemma computable₂_natSeqFromMask : Computable₂ natSeqFromMask := by
  have h : (fun p : ℕ × ℕ => natSeqFromMask p.1 p.2) =
      fun p : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 0
        (fun n ih => 2 * ih + (if n % 3 = 2 ∧ p.1.testBit (n / 3) = true then 1 else 0)) p.2 := by
    ext ⟨mask, n⟩
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [natSeqFromMask]
      dsimp only
      rw [ih]
  rw [Computable₂, h]
  have hcond : Computable₂ (fun (p : ℕ × ℕ) (r : ℕ × ℕ) =>
      decide (r.1 % 3 = 2) && p.1.testBit (r.1 / 3)) :=
    computable_bool_and
      (computable_beq
        (Primrec.nat_mod.to_comp.comp
          (Computable.fst.comp (Computable.snd : Computable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2)))
          (Computable.const 3))
        (Computable.const 2))
      (computable₂_testBit.comp
        (Computable.fst.comp (Computable.fst : Computable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1)))
        (Primrec.nat_div.to_comp.comp
          (Computable.fst.comp (Computable.snd : Computable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2)))
          (Computable.const 3)))
  have hbit : Computable₂ (fun (p : ℕ × ℕ) (r : ℕ × ℕ) =>
      if r.1 % 3 = 2 ∧ p.1.testBit (r.1 / 3) = true then 1 else 0) := by
    have heq : (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        if q.2.1 % 3 = 2 ∧ q.1.1.testBit (q.2.1 / 3) = true then 1 else 0) =
        fun q => bif (decide (q.2.1 % 3 = 2) && q.1.1.testBit (q.2.1 / 3)) then 1 else 0 := by
      ext ⟨⟨mask, _⟩, ⟨n, _⟩⟩
      cases h : decide (n % 3 = 2) && mask.testBit (n / 3)
      · have h' : ¬(n % 3 = 2 ∧ mask.testBit (n / 3) = true) := by
          intro ⟨h1, h2⟩
          simp [h1, h2] at h
        simp [h']
      · have h' : n % 3 = 2 ∧ mask.testBit (n / 3) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h
        simp [h']
    rw [Computable₂, heq]
    exact Computable.cond hcond (Computable.const 1) (Computable.const 0)
  have hstep : Computable₂ (fun (p : ℕ × ℕ) (r : ℕ × ℕ) =>
      2 * r.2 + (if r.1 % 3 = 2 ∧ p.1.testBit (r.1 / 3) = true then 1 else 0)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.snd.comp (Computable.snd : Computable (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2))))
      hbit
  exact Computable.nat_rec (Computable.snd : Computable (fun p : ℕ × ℕ => p.2))
    (Computable.const 0) hstep

private def maskCheck (p : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun j ih => ih && (p.unpair.2.unpair.1.testBit j || p.unpair.2.unpair.2.testBit j))
    (p.unpair.1 / 3)

private lemma computable_maskCheck : Computable maskCheck := by
  have h : maskCheck = fun p : ℕ =>
      Nat.rec (motive := fun _ => Bool) true
        (fun j ih => ih && (p.unpair.2.unpair.1.testBit j || p.unpair.2.unpair.2.testBit j))
        (p.unpair.1 / 3) := rfl
  rw [h]
  have hf : Computable₂ (fun (p : ℕ) (j : ℕ) =>
      p.unpair.2.unpair.1.testBit j || p.unpair.2.unpair.2.testBit j) :=
    computable_bool_or
      (computable₂_testBit.comp
        ((Computable.fst.comp (computable_nat_unpair.comp
          (Computable.snd.comp computable_nat_unpair))).comp
          (Computable.fst : Computable (fun q : ℕ × ℕ => q.1)))
        (Computable.snd : Computable (fun q : ℕ × ℕ => q.2)))
      (computable₂_testBit.comp
        ((Computable.snd.comp (computable_nat_unpair.comp
          (Computable.snd.comp computable_nat_unpair))).comp
          (Computable.fst : Computable (fun q : ℕ × ℕ => q.1)))
        (Computable.snd : Computable (fun q : ℕ × ℕ => q.2)))
  exact computable_bAll_bool hf
    (Primrec.nat_div.to_comp.comp (Computable.fst.comp computable_nat_unpair) (Computable.const 3))

private def haltingMaskOut (p : ℕ) : ℕ :=
  2 * natSeqFromMask p.unpair.2.unpair.1 p.unpair.1

private lemma computable_haltingMaskOut : Computable haltingMaskOut :=
  Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (computable₂_natSeqFromMask.comp
      (Computable.fst.comp (computable_nat_unpair.comp
        (Computable.snd.comp computable_nat_unpair)))
      (Computable.fst.comp computable_nat_unpair))

private lemma haltingReal_computableIn (S : Set ℕ) :
    OracleComputableReal S (haltingReal S) := by
  refine ⟨fun n => (haltingReal S).seq n, ?_, fun n => by simp⟩
  let b := maskCheck
  have hb : Computable b := computable_maskCheck
  let g := haltingMaskOut
  have hg : Computable g := computable_haltingMaskOut
  have hpart : Nat.Partrec (fun p : ℕ => if b p = true then Part.some (g p) else Part.none) :=
    partrec_if_some hb hg
  obtain ⟨c, hc⟩ := Code.exists_code.mp hpart
  have hb_iff : ∀ n t : ℕ, b (Nat.pair n t) = true ↔
      ∀ j < n / 3, t.unpair.1.testBit j = true ∨ t.unpair.2.testBit j = true := by
    intro n t
    dsimp [b, maskCheck]
    rw [Nat.unpair_pair]
    suffices h : ∀ k : ℕ,
        Nat.rec (motive := fun _ => Bool) true
          (fun j ih => ih && (t.unpair.1.testBit j || t.unpair.2.testBit j)) k = true ↔
          ∀ j < k, t.unpair.1.testBit j = true ∨ t.unpair.2.testBit j = true from h (n / 3)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, ih]
      constructor
      · rintro ⟨hk, hlast⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
        · exact hk j hj'
        · exact hlast
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
  have henc : ∀ k : ℕ, encodeInt (k : ℤ) = 2 * k := by
    intro k
    simp only [encodeInt]
    have h0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    rw [if_pos h0]
    rfl
  refine ⟨c, ?_, ?_⟩
  · intro n
    obtain ⟨pos, neg, hlt, hge⟩ := oracleValid_mask S (n / 3)
    refine ⟨Nat.pair pos neg, ?_, ?_⟩
    · refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rw [Nat.unpair_pair] at hq
        by_cases hqn : q < n / 3
        · exact (hlt q hqn).1.mp hq
        · exfalso
          rw [(hge q (Nat.le_of_not_lt hqn)).1] at hq
          exact Bool.false_ne_true hq
      · rw [Nat.unpair_pair] at hq
        by_cases hqn : q < n / 3
        · exact (hlt q hqn).2.mp hq
        · exfalso
          rw [(hge q (Nat.le_of_not_lt hqn)).2] at hq
          exact Bool.false_ne_true hq
    · rw [hc]
      have hbt : b (Nat.pair n (Nat.pair pos neg)) = true := (hb_iff n (Nat.pair pos neg)).mpr
        (fun j hj => by
          rw [Nat.unpair_pair]
          by_cases hjS : j ∈ S
          · exact Or.inl ((hlt j hj).1.mpr hjS)
          · exact Or.inr ((hlt j hj).2.mpr hjS))
      dsimp only; rw [if_pos hbt]
      dsimp [g, haltingMaskOut, haltingReal]
      rw [Nat.unpair_pair, Nat.unpair_pair,
        natSeqFromMask_eq S pos n (fun j hj => (hlt j hj).1), henc]
  · intro n t v ht hev
    rw [hc] at hev
    dsimp only at hev
    split_ifs at hev with hbt
    · have hcov := (hb_iff n t).mp hbt
      have hmask : ∀ j < n / 3, t.unpair.1.testBit j = true ↔ j ∈ S := by
        intro j hj
        constructor
        · exact ht.1 j
        · intro hjS
          rcases hcov j hj with h1 | h2
          · exact h1
          · exact absurd hjS (ht.2 j h2)
      dsimp [g, haltingMaskOut, haltingReal] at hev ⊢
      rw [Nat.unpair_pair, natSeqFromMask_eq S t.unpair.1 n hmask] at hev
      rw [Part.some_inj.mp hev.symm, henc]
    · simp at hev

open Classical in
private lemma haltingNatSeq_mod16 (S : Set ℕ) (k : ℕ) :
    (haltingNatSeq S (3 * k + 6)) % 16 =
      8 * (if k ∈ S then 1 else 0) + (if k + 1 ∈ S then 1 else 0) := by
  have h1 : haltingNatSeq S (3 * k + 1) = 2 * haltingNatSeq S (3 * k) := by
    rw [haltingNatSeq]; simp
  have h2 : haltingNatSeq S (3 * k + 2) = 2 * haltingNatSeq S (3 * k + 1) := by
    rw [haltingNatSeq]; simp
  have h3 : haltingNatSeq S (3 * k + 3) =
      2 * haltingNatSeq S (3 * k + 2) + (if k ∈ S then 1 else 0) := by
    rw [haltingNatSeq]
    have hdiv : (3 * k + 2) / 3 = k := by omega
    simp [hdiv]
  have h4 : haltingNatSeq S (3 * k + 4) = 2 * haltingNatSeq S (3 * k + 3) := by
    rw [haltingNatSeq]; simp
  have h5 : haltingNatSeq S (3 * k + 5) = 2 * haltingNatSeq S (3 * k + 4) := by
    rw [haltingNatSeq]; simp
  have h6 : haltingNatSeq S (3 * k + 6) =
      2 * haltingNatSeq S (3 * k + 5) + (if k + 1 ∈ S then 1 else 0) := by
    rw [haltingNatSeq]
    have hdiv : (3 * k + 5) / 3 = k + 1 := by omega
    simp [hdiv]
  by_cases hk : k ∈ S <;> by_cases hk1 : k + 1 ∈ S
  · rw [if_pos hk] at h3; rw [if_pos hk1] at h6; rw [if_pos hk, if_pos hk1]; omega
  · rw [if_pos hk] at h3; rw [if_neg hk1] at h6; rw [if_pos hk, if_neg hk1]; omega
  · rw [if_neg hk] at h3; rw [if_pos hk1] at h6; rw [if_neg hk, if_pos hk1]; omega
  · rw [if_neg hk] at h3; rw [if_neg hk1] at h6; rw [if_neg hk, if_neg hk1]; omega

private lemma haltingReal_not_computableIn (O : Set ℕ) :
    ¬ OracleComputableReal O (haltingReal (turingJump O)) := by
  rintro ⟨f, ⟨c, hcex, hcdet⟩, happrox⟩
  have hiff : ∀ k : ℕ, k ∈ turingJump O ↔
      (4 ≤ f (3 * k + 6) % 16 ∧ f (3 * k + 6) % 16 ≤ 12) := by
    intro k
    have hap := happrox (3 * k + 6)
    have hmod := haltingNatSeq_mod16 (turingJump O) k
    dsimp [haltingReal] at hap
    by_cases hk : k ∈ turingJump O <;> by_cases hk1 : k + 1 ∈ turingJump O
    · rw [if_pos hk, if_pos hk1] at hmod; exact ⟨fun _ => by omega, fun _ => hk⟩
    · rw [if_pos hk, if_neg hk1] at hmod; exact ⟨fun _ => by omega, fun _ => hk⟩
    · rw [if_neg hk, if_pos hk1] at hmod; exact ⟨fun h => absurd h hk, fun _ => by omega⟩
    · rw [if_neg hk, if_neg hk1] at hmod; exact ⟨fun h => absurd h hk, fun _ => by omega⟩
  let pred : ℕ → Bool := fun v => decide (4 ≤ decodeInt v % 16 ∧ decodeInt v % 16 ≤ 12)
  have hpred : Computable pred := computable_decodeInt_mod16
  have hpart : Nat.Partrec (fun p : ℕ =>
      (c.eval (Nat.pair (3 * Nat.pair p.unpair.1 p.unpair.1 + 6) p.unpair.2)).bind
        (fun v => if (!pred v) = true then Part.some 0 else Part.none)) := by
    have hev : Partrec (fun p : ℕ =>
        c.eval (Nat.pair (3 * Nat.pair p.unpair.1 p.unpair.1 + 6) p.unpair.2)) :=
      (Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c, rfl⟩)).comp
        (computable_nat_pair2.comp
          (Computable.pair
            (Primrec.nat_add.to_comp.comp
              (Primrec.nat_mul.to_comp.comp (Computable.const 3)
                (computable_nat_pair2.comp
                  (Computable.pair
                    (Computable.fst.comp computable_nat_unpair)
                    (Computable.fst.comp computable_nat_unpair))))
              (Computable.const 6))
            (Computable.snd.comp computable_nat_unpair)))
    have hif : Partrec₂ (fun (_ : ℕ) (v : ℕ) => if (!pred v) = true then Part.some 0 else Part.none) :=
      (Partrec.nat_iff.mpr (partrec_if_some (computable_bool_not hpred) (Computable.const 0))).comp
        Computable.snd
    exact Partrec.nat_iff.mp (hev.bind hif)
  obtain ⟨d, hd⟩ := Code.exists_code.mp hpart
  let x := Nat.pair d.encodeCode d.encodeCode
  have hx1 : x ∈ turingJump O ↔
      ∃ t : ℕ, OracleValid O t ∧ (d.eval (Nat.pair d.encodeCode t)).Dom := by
    dsimp [x, turingJump]
    simp only [Nat.unpair_pair, code_ofNat_encode]
  have hx2 : x ∉ turingJump O ↔
      ∃ t : ℕ, OracleValid O t ∧ (d.eval (Nat.pair d.encodeCode t)).Dom := by
    constructor
    · intro hnot
      obtain ⟨t, ht, hct⟩ := hcex (3 * x + 6)
      refine ⟨t, ht, ?_⟩
      rw [hd]; dsimp only; rw [Nat.unpair_pair]
      change ((c.eval (Nat.pair (3 * x + 6) t)).bind
        (fun v => if (!pred v) = true then Part.some 0 else Part.none)).Dom
      rw [hct, Part.bind_some]
      have hpf : pred (encodeInt (f (3 * x + 6))) = false := by
        dsimp [pred]
        rw [decodeInt_encodeInt]
        exact decide_eq_false (fun h => hnot ((hiff x).mpr h))
      simp [hpf]
    · rintro ⟨t, ht, hdom⟩
      rw [hd] at hdom; dsimp only at hdom; rw [Nat.unpair_pair] at hdom
      change ((c.eval (Nat.pair (3 * x + 6) t)).bind
        (fun v => if (!pred v) = true then Part.some 0 else Part.none)).Dom at hdom
      obtain ⟨_, hmem⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨v, hv, hif⟩ := Part.mem_bind_iff.mp hmem
      split_ifs at hif with hpf
      · have hvf := hcdet (3 * x + 6) t v ht (Part.eq_some_iff.mpr hv)
        rw [hvf] at hpf
        dsimp [pred] at hpf
        simp only [Bool.not_eq_true', decodeInt_encodeInt] at hpf
        intro hxmem
        have htrue : decide (4 ≤ f (3 * x + 6) % 16 ∧ f (3 * x + 6) % 16 ≤ 12) = true :=
          decide_eq_true ((hiff x).mp hxmem)
        rw [htrue] at hpf
        exact Bool.false_ne_true hpf.symm
      · simp at hif
  exact iff_not_self (hx1.trans hx2.symm)

/-! ### Part 2: Diagonalization Against All Valid `OrdNot` -/

private lemma ordNot_code_inj :
    ∀ {a₁ a₂ : OrdNot}, a₁.Valid → a₂.Valid → a₁.code = a₂.code → a₁ = a₂
  | .zero, .zero, _, _, _ => rfl
  | .zero, .succ _, _, _, h => by
    have h' := congrArg (fun n => n.unpair.1) h
    simp [OrdNot.code, Nat.unpair_zero] at h'
  | .zero, .lim _ _, _, _, h => by
    have h' := congrArg (fun n => n.unpair.1) h
    simp [OrdNot.code, Nat.unpair_zero] at h'
  | .succ _, .zero, _, _, h => by
    have h' := congrArg (fun n => n.unpair.1) h
    simp [OrdNot.code, Nat.unpair_zero] at h'
  | .succ a₁, .succ a₂, ha₁, ha₂, h => by
    simp only [OrdNot.code] at h
    have h' : a₁.code = a₂.code := (Nat.pair_eq_pair.mp h).2
    exact congrArg OrdNot.succ (ordNot_code_inj ha₁ ha₂ h')
  | .succ _, .lim _ _, _, _, h => by simp [OrdNot.code] at h
  | .lim _ _, .zero, _, _, h => by
    have h' := congrArg (fun n => n.unpair.1) h
    simp [OrdNot.code, Nat.unpair_zero] at h'
  | .lim _ _, .succ _, _, _, h => by simp [OrdNot.code] at h
  | .lim e₁ f₁, .lim e₂ f₂, ha₁, ha₂, h => by
    simp only [OrdNot.code] at h
    obtain ⟨_, he⟩ := Nat.pair_eq_pair.mp h
    subst he
    congr 1
    funext n
    have h1 := (ha₁ n).1
    have h2 := (ha₂ n).1
    rw [h1] at h2
    exact ordNot_code_inj (ha₁ n).2 (ha₂ n).2 (Part.some_inj.mp h2)

private lemma realEq_of_shared_approx {r₁ r₂ : FastReal} {f : ℕ → ℤ}
    (h₁ : ∀ n : ℕ, Int.natAbs (f n - r₁.seq n) ≤ 2)
    (h₂ : ∀ n : ℕ, Int.natAbs (f n - r₂.seq n) ≤ 2) : RealEq r₁ r₂ := by
  intro n
  have hc1a := r₁.cauchy n
  have hc1b := r₁.cauchy (n + 1)
  have hc2a := r₂.cauchy n
  have hc2b := r₂.cauchy (n + 1)
  have ha1 := h₁ (n + 2)
  have ha2 := h₂ (n + 2)
  change Int.natAbs (2 * r₁.seq (n + 1) - r₁.seq (n + 2)) ≤ 1 at hc1b
  change Int.natAbs (2 * r₂.seq (n + 1) - r₂.seq (n + 2)) ≤ 1 at hc2b
  omega

private def diagAux (G : ℕ → FastReal) : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    2 * diagAux G n +
      if n % 4 = 0 then
        let k := n / 4
        if Int.natAbs ((G k).seq (4 * k + 4) - 16 * diagAux G (4 * k)) ≤ 3 then 1 else 0
      else 0

private lemma diagAux_cauchy (G : ℕ → FastReal) (n : ℕ) :
    Int.natAbs (2 * diagAux G n - diagAux G (n + 1)) ≤ 1 := by
  rw [diagAux]
  dsimp only
  split_ifs <;> omega

private def diagFastReal (G : ℕ → FastReal) : FastReal where
  seq := diagAux G
  cauchy := diagAux_cauchy G

private lemma cantor_diag_fastReal (G : ℕ → FastReal) :
    ∃ r : FastReal, ∀ k : ℕ, ¬ RealEq r (G k) := by
  refine ⟨diagFastReal G, fun k hreq => ?_⟩
  have h1 : diagAux G (4 * k + 1) = 2 * diagAux G (4 * k) +
      (if Int.natAbs ((G k).seq (4 * k + 4) - 16 * diagAux G (4 * k)) ≤ 3 then 1 else 0) := by
    rw [diagAux]
    have hmod : (4 * k) % 4 = 0 := by omega
    have hdiv : (4 * k) / 4 = k := by omega
    simp [hdiv]
  have h2 : diagAux G (4 * k + 2) = 2 * diagAux G (4 * k + 1) := by
    rw [diagAux]; simp
  have h3 : diagAux G (4 * k + 3) = 2 * diagAux G (4 * k + 2) := by
    rw [diagAux]; simp
  have h4 : diagAux G (4 * k + 4) = 2 * diagAux G (4 * k + 3) := by
    rw [diagAux]; simp
  have hap := hreq (4 * k + 4)
  dsimp [diagFastReal] at hap
  split_ifs at h1 <;> omega

private lemma computableIn_unique {O : Set ℕ} {c : Code} {f₁ f₂ : ℕ → ℤ}
    (h1a : ∀ x : ℕ, ∃ t : ℕ, OracleValid O t ∧ c.eval (Nat.pair x t) = Part.some (encodeInt (f₁ x)))
    (h2b : ∀ x t v : ℕ, OracleValid O t → c.eval (Nat.pair x t) = Part.some v → v = encodeInt (f₂ x)) :
    f₁ = f₂ := by
  funext x
  obtain ⟨t, ht, hev⟩ := h1a x
  exact encodeInt_inj (h2b x t (encodeInt (f₁ x)) ht hev)

private lemma diag_all_ordNot :
    ∃ r : FastReal, ∀ a : OrdNot, a.Valid → ¬ OracleComputableReal (transJump a) r := by
  classical
  let P (m : ℕ) (r : FastReal) : Prop :=
    ∃ a : OrdNot, a.Valid ∧ a.code = m.unpair.1 ∧
      ∃ f : ℕ → ℤ,
        (∀ x : ℕ, ∃ t : ℕ, OracleValid (transJump a) t ∧
          (Code.ofNatCode m.unpair.2).eval (Nat.pair x t) = Part.some (encodeInt (f x))) ∧
        (∀ x t v : ℕ, OracleValid (transJump a) t →
          (Code.ofNatCode m.unpair.2).eval (Nat.pair x t) = Part.some v → v = encodeInt (f x)) ∧
        ∀ n : ℕ, Int.natAbs (f n - r.seq n) ≤ 2
  let G : ℕ → FastReal := fun m =>
    if h : ∃ r : FastReal, P m r then Classical.choose h else ⟨fun _ => 0, fun _ => by simp⟩
  obtain ⟨r_diag, hr_diag⟩ := cantor_diag_fastReal G
  refine ⟨r_diag, fun a ha ⟨f, ⟨c, hca, hcb⟩, happrox⟩ => ?_⟩
  let m := Nat.pair a.code c.encodeCode
  have hex : ∃ r : FastReal, P m r :=
    ⟨r_diag, a, ha, Nat.unpair_pair a.code c.encodeCode ▸ rfl, f,
      by simpa [m, Nat.unpair_pair, code_ofNat_encode] using hca,
      by simpa [m, Nat.unpair_pair, code_ofNat_encode] using hcb,
      happrox⟩
  have hGm : P m (G m) := by
    dsimp [G]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  obtain ⟨a', ha', ha'_code, f', hf'a, _, hf'approx⟩ := hGm
  have hcode_eq : a'.code = a.code := by
    rw [ha'_code, Nat.unpair_pair]
  have ha_eq : a' = a := ordNot_code_inj ha' ha hcode_eq
  subst ha_eq
  have hf_eq : f' = f := by
    refine computableIn_unique ?_ hcb
    simpa [m, Nat.unpair_pair, code_ofNat_encode] using hf'a
  subst hf_eq
  exact hr_diag m (realEq_of_shared_approx happrox hf'approx)

/-! ### Part 3: Well-Ordering / Injection into `ℕ` -/

private lemma well_ordering_inj (S : Set FastReal)
    (hS : ∀ r ∈ S, ∃ a : OrdNot, a.Valid ∧ OracleComputableReal (transJump a) r) :
    ∃ ι : FastReal → ℕ, ∀ r₁ ∈ S, ∀ r₂ ∈ S, ι r₁ = ι r₂ → RealEq r₁ r₂ := by
  classical
  let ι : FastReal → ℕ := fun r =>
    if hr : r ∈ S then
      let a := Classical.choose (hS r hr)
      let hc := (Classical.choose_spec (hS r hr)).2
      let c := Classical.choose (Classical.choose_spec hc).1
      Nat.pair a.code c.encodeCode
    else 0
  refine ⟨ι, fun r₁ hr₁ r₂ hr₂ heq => ?_⟩
  dsimp [ι] at heq
  rw [dif_pos hr₁, dif_pos hr₂] at heq
  obtain ⟨hcode_eq, henc_eq⟩ := Nat.pair_eq_pair.mp heq
  let a₁ := Classical.choose (hS r₁ hr₁)
  let a₂ := Classical.choose (hS r₂ hr₂)
  have ha₁ : a₁.Valid := (Classical.choose_spec (hS r₁ hr₁)).1
  have ha₂ : a₂.Valid := (Classical.choose_spec (hS r₂ hr₂)).1
  have ha_eq : a₁ = a₂ := ordNot_code_inj ha₁ ha₂ hcode_eq
  let hc₁ := (Classical.choose_spec (hS r₁ hr₁)).2
  let hc₂ := (Classical.choose_spec (hS r₂ hr₂)).2
  let f₁ := Classical.choose hc₁
  let f₂ := Classical.choose hc₂
  let c₁ := Classical.choose (Classical.choose_spec hc₁).1
  let c₂ := Classical.choose (Classical.choose_spec hc₂).1
  have hc_eq : c₁ = c₂ := by
    rw [← code_ofNat_encode c₁, ← code_ofNat_encode c₂, henc_eq]
  have h1a := (Classical.choose_spec (Classical.choose_spec hc₁).1).1
  have h2b := (Classical.choose_spec (Classical.choose_spec hc₂).1).2
  have hf_eq : f₁ = f₂ := by
    refine computableIn_unique h1a ?_
    change ∀ x t v : ℕ, OracleValid (transJump a₂) t →
      c₂.eval (Nat.pair x t) = Part.some v → v = encodeInt (f₂ x) at h2b
    rw [← ha_eq, ← hc_eq] at h2b
    exact h2b
  have hap₁ : ∀ n : ℕ, Int.natAbs (f₁ n - r₁.seq n) ≤ 2 := (Classical.choose_spec hc₁).2
  have hap₂ : ∀ n : ℕ, Int.natAbs (f₂ n - r₂.seq n) ≤ 2 := (Classical.choose_spec hc₂).2
  rw [hf_eq] at hap₁
  exact realEq_of_shared_approx hap₁ hap₂

/-! ### Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_448138.main := by
  refine ⟨fun a => ⟨haltingReal (transJump (.succ a)), ?_, ?_⟩, diag_all_ordNot, well_ordering_inj⟩
  · exact haltingReal_computableIn (transJump (.succ a))
  · exact haltingReal_not_computableIn (transJump a)

end OMA.P_mo_448138

theorem OMA.solution : type_of% @OMA.S_mo_448138.main :=
  OMA.P_mo_448138.main_proof
