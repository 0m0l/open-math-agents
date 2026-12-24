import OMAStatements.S_mo_448138
open OMA.S_mo_448138 Nat.Partrec
namespace Aux448

open Primrec
def digits (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i v => 2 * v + if i % 4 = 0 then if P (i / 4) then 1 else 0 else 0) n

def realOf (P : ℕ → Prop) [DecidablePred P] : FastReal where
  seq n := digits P n
  cauchy n := by
    unfold digits
    simp only
    split_ifs <;> omega

lemma powPR : Primrec (fun n : ℕ => 2 ^ n) := by
  apply (nat_rec₁ (f := fun _ v : ℕ => v * 2) 1
    (nat_mul.comp snd (const 2))).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

lemma bitPR : PrimrecRel (fun i t : ℕ => t.testBit i = true) := by
  unfold PrimrecRel
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  exact Primrec.eq.comp (nat_mod.comp (nat_div.comp snd (powPR.comp fst)) (const 2)) (const 1)

def readBit (q : ℕ → ℕ) (t i : ℕ) := t.unpair.1.testBit (q i) = true
instance (q : ℕ → ℕ) (t : ℕ) : DecidablePred (readBit q t) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

lemma digitPR (q : ℕ → ℕ) (hq : Primrec q) :
    Primrec (fun z : ℕ => digits (readBit q z.unpair.2) z.unpair.1) := by
  unfold digits
  apply nat_rec' (h := fun (z : ℕ) (p : ℕ × ℕ) =>
    2 * p.2 + if p.1 % 4 = 0 then if readBit q z.unpair.2 (p.1 / 4) then 1 else 0 else 0)
    (fst.comp unpair) (const 0)
  unfold Primrec₂ readBit
  exact nat_add.comp (nat_mul.comp (const 2) (snd.comp snd))
    (Primrec.ite (Primrec.eq.comp (nat_mod.comp (fst.comp snd) (const 4)) (const 0))
      (Primrec.ite (bitPR.comp (hq.comp (nat_div.comp (fst.comp snd) (const 4)))
        (fst.comp (unpair.comp (snd.comp (unpair.comp fst))))) (const 1) (const 0)) (const 0))

def covers (q : ℕ → ℕ) (i t : ℕ) :=
  readBit q t i ∨ t.unpair.2.testBit (q i) = true

lemma mask (P : ℕ → Prop) (q : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, (∀ j, m.testBit j = true → P j) ∧
      ∀ i < n, P (q i) → m.testBit (q i) = true := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := ih
    by_cases hn : P (q n)
    · refine ⟨m ||| 2 ^ q n, ?_, ?_⟩
      · intro j hj
        simp [Nat.testBit_or, Nat.testBit_two_pow] at hj
        rcases hj with hj | rfl
        · exact hm _ hj
        · exact hn
      · intro i hi hp
        simp [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases e : i = n
        · exact Or.inr (by rw [e])
        · exact Or.inl (h i (by omega) hp)
    · refine ⟨m, hm, fun i hi hp => h i ?_ hp⟩
      have : i ≠ n := by rintro rfl; contradiction
      omega

lemma compute (O : Set ℕ) (q : ℕ → ℕ) (hq : Primrec q)
    (P : ℕ → Prop) [DecidablePred P] (hp : ∀ i, P i ↔ q i ∈ O) :
    OracleComputableReal O (realOf P) := by
  classical
  have hc : PrimrecRel (covers q) := by
    unfold PrimrecRel covers readBit
    exact (bitPR.comp (hq.comp fst) (fst.comp (unpair.comp snd))).or
      (bitPR.comp (hq.comp fst) (snd.comp (unpair.comp snd)))
  let F := fun z : ℕ => if ∀ i < z.unpair.1, covers q i z.unpair.2 then
    some (2 * digits (readBit q z.unpair.2) z.unpair.1) else none
  have hf : Primrec F := Primrec.ite (hc.forall_lt.comp (fst.comp unpair) (snd.comp unpair))
    (option_some.comp (nat_mul.comp (const 2) (digitPR q hq))) (const none)
  obtain ⟨c, ec⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.to_comp.ofOption)
  have he (n t : ℕ) (ht : OracleValid O t) (h : ∀ i < n, covers q i t) :
      digits (readBit q t) n = digits P n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : readBit q t (n / 4) ↔ P (n / 4) := by
        rw [hp]
        exact ⟨ht.1 _, fun a => (h (n / 4) (by omega)).resolve_right (fun b => ht.2 _ b a)⟩
      specialize ih (fun i hi => h i (by omega))
      unfold digits at *
      simp only [ih, if_congr e rfl rfl]
  refine ⟨(realOf P).seq, ⟨c, ?_, ?_⟩, by simp⟩
  · intro n
    obtain ⟨a, ha, h⟩ := mask (· ∈ O) q n
    obtain ⟨b, hb, k⟩ := mask (· ∉ O) q n
    have ht : OracleValid O (Nat.pair a b) := by simpa [OracleValid] using And.intro ha hb
    have H : ∀ i < n, covers q i (Nat.pair a b) := by
      intro i hi
      simp only [covers, readBit, Nat.unpair_pair]
      exact (Classical.em (q i ∈ O)).imp (h i hi) (k i hi)
    exact ⟨_, ht, by simp [ec, F, if_pos H, he n _ ht H, encodeInt, realOf]⟩
  · intro n t v ht hv
    by_cases H : ∀ i < n, covers q i t
    · simp [ec, F, if_pos H, he n t ht H] at hv
      simp [encodeInt, realOf, ← hv]
    · simp [ec, F, if_neg H] at hv

def test (v : ℕ) := (v + 8) % 32 < 16
instance : DecidablePred test := fun v => inferInstanceAs (Decidable ((v + 8) % 32 < 16))

def query (O : Set ℕ) (c : Code) (i : ℕ) :=
  ∃ t, OracleValid O t ∧
    ((c.eval (Nat.pair (4 * i + 4) t)).bind
      (fun v => ((if test v then some 0 else none : Option ℕ) : Part ℕ))).Dom

open Encodable

lemma jump (O : Set ℕ) : ∃ q : ℕ → ℕ, Primrec q ∧
    ∀ i, query O (Denumerable.ofNat Code i) i ↔ q i ∈ turingJump O := by
  let F := fun z : ℕ => (Denumerable.ofNat Code z.unpair.1).eval (Nat.pair (4 * z.unpair.1 + 4) z.unpair.2)
  have hf : Partrec F := Code.eval_part.comp
    (((Primrec.ofNat Code).comp (fst.comp unpair)).to_comp)
    ((Primrec₂.natPair.comp (nat_add.comp (nat_mul.comp (const 4) (fst.comp unpair))
      (const 4)) (snd.comp unpair)).to_comp)
  have hg : Primrec (fun p : ℕ × ℕ => if test p.2 then some 0 else (none : Option ℕ)) :=
    Primrec.ite (nat_lt.comp (nat_mod.comp (nat_add.comp snd (const 8)) (const 32))
      (const 16)) (const (some 0)) (const none)
  obtain ⟨c, ec⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (hf.bind (g := fun _ v => ((if test v then some 0 else none : Option ℕ) : Part ℕ))
      hg.to_comp.ofOption.to₂))
  refine ⟨Nat.pair (encode c), Primrec₂.natPair.comp (const _) Primrec.id, ?_⟩
  intro i
  have e : Code.ofNatCode (encode c) = c := Denumerable.ofNat_encode c
  simp [turingJump, e, ec, F, query]

lemma block (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
    digits P (4 * i + 4) = 16 * digits P (4 * i) + if P i then 8 else 0 := by
  have step (n : ℕ) : digits P (n+1) =
      2 * digits P n + if n % 4 = 0 then if P (n / 4) then 1 else 0 else 0 := rfl
  rw [step, step, step, step]
  rw [if_neg (show (4*i+3)%4 ≠ 0 by omega), if_neg (show (4*i+2)%4 ≠ 0 by omega),
    if_neg (show (4*i+1)%4 ≠ 0 by omega), if_pos (show (4*i)%4 = 0 by omega),
    show (4*i)/4 = i by omega]
  split <;> omega

lemma diag (P : ℕ → Prop) [DecidablePred P] (i : ℕ) (O : Set ℕ) (c : Code)
    (h : P i ↔ query O c i) (f : ℕ → ℤ)
    (total : ∀ x, ∃ t, OracleValid O t ∧ c.eval (Nat.pair x t) = Part.some (encodeInt (f x)))
    (uniq : ∀ x t v, OracleValid O t → c.eval (Nat.pair x t) = Part.some v → v = encodeInt (f x))
    (near : ∀ n, (f n - (realOf P).seq n).natAbs ≤ 2) : False := by
  let n := 4 * i + 4
  have eq : P i ↔ test (encodeInt (f n)) := by
    rw [h]
    constructor
    · rintro ⟨t, ht, hd⟩
      have dom : (c.eval (Nat.pair n t)).Dom := hd.1
      have ev : c.eval (Nat.pair n t) = Part.some (encodeInt (f n)) := by
        have e := Part.eq_some_iff.mpr (Part.get_mem dom)
        exact e.trans (congrArg Part.some (uniq _ _ _ ht e))
      unfold n at ev
      rw [ev] at hd
      by_contra hn
      unfold n at hn
      simp [hn] at hd
    · intro a
      obtain ⟨t, ht, ev⟩ := total n
      refine ⟨t, ht, ?_⟩
      unfold n at ev a
      simp [ev, a]
  specialize near n
  change (f n - (digits P (4*i+4) : ℤ)).natAbs ≤ 2 at near
  rw [block] at near
  unfold test encodeInt at eq
  by_cases hp : P i
  · rw [if_pos hp] at near
    have := eq.mp hp
    split at this <;> omega
  · rw [if_neg hp] at near
    apply hp
    apply eq.mpr
    split <;> omega

lemma uniqueNot (a b : OrdNot) (ha : a.Valid) (hb : b.Valid) (e : a.code = b.code) :
    a = b := by
  induction a generalizing b with
  | zero =>
    cases b <;> simp [OrdNot.code, Nat.pair] at * <;> split at e <;> omega
  | succ a ih =>
    cases b with
    | zero => simp [OrdNot.code, Nat.pair] at e; split at e <;> omega
    | succ b =>
      have h := congrArg Nat.unpair e
      simp [OrdNot.code] at h
      exact congrArg OrdNot.succ (ih b ha hb h)
    | lim =>
      have h := congrArg Nat.unpair e
      simp [OrdNot.code] at h
  | lim m f ih =>
    have h := congrArg Nat.unpair e
    cases b with
    | zero => simp [OrdNot.code, Nat.pair] at e; split at e <;> omega
    | succ => simp [OrdNot.code] at h
    | lim l g =>
      simp [OrdNot.code] at h
      subst l
      rw [OrdNot.Valid] at ha hb
      congr 1
      funext i
      exact ih i _ (ha i).2 (hb i).2 (Part.some_injective ((ha i).1.symm.trans (hb i).1))

def index (a : OrdNot) (c : Code) := Nat.pair a.code (encode c)

lemma inj {a b : OrdNot} {c d : Code} (ha : a.Valid) (hb : b.Valid)
    (e : index a c = index b d) : a = b ∧ c = d := by
  have h := congrArg Nat.unpair e
  simp [index] at h
  exact ⟨uniqueNot a b ha hb h.1, h.2⟩

lemma close (r s : FastReal) (h : ∀ n, (r.seq n - s.seq n).natAbs ≤ 4) : RealEq r s := by
  intro n
  have := h (n+1+1)
  have a := r.cauchy n
  have b := s.cauchy n
  have c := r.cauchy (n+1)
  have d := s.cauchy (n+1)
  omega

def witness (r : FastReal) (i : ℕ) :=
  ∃ (a : OrdNot) (c : Code) (f : ℕ → ℤ), a.Valid ∧ index a c = i ∧
    (∀ x, ∃ t, OracleValid (transJump a) t ∧ c.eval (Nat.pair x t) = Part.some (encodeInt (f x))) ∧
    (∀ x t v, OracleValid (transJump a) t → c.eval (Nat.pair x t) = Part.some v →
      v = encodeInt (f x)) ∧
    ∀ n, (f n - r.seq n).natAbs ≤ 2

lemma same (r s : FastReal) (i : ℕ) (hr : witness r i) (hs : witness s i) : RealEq r s := by
  obtain ⟨a, c, f, ha, e, hf, _, u⟩ := hr
  obtain ⟨b, d, g, hb, k, _, hg, v⟩ := hs
  obtain ⟨rfl, rfl⟩ := inj ha hb (e.trans k.symm)
  apply close
  intro n
  obtain ⟨t, ht, et⟩ := hf n
  have E := hg n t _ ht et
  have E' : f n = g n := by
    unfold encodeInt at E
    split_ifs at E <;> omega
  specialize u n
  specialize v n
  omega

end Aux448

open Aux448 Encodable

theorem OMA.solution : type_of% @OMA.S_mo_448138.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a
    let P := fun i => query (transJump a) (Denumerable.ofNat Code i) i
    obtain ⟨q, hq, hp⟩ := jump (transJump a)
    refine ⟨realOf P, compute _ q hq P hp, ?_⟩
    rintro ⟨f, ⟨c, ht, hu⟩, hn⟩
    apply diag P (encode c) (transJump a) c _ f ht hu hn
    simp [P]
  · let P := fun i => ∃ (a : OrdNot) (c : Code), a.Valid ∧ index a c = i ∧
      query (transJump a) c i
    refine ⟨realOf P, ?_⟩
    rintro a ha ⟨f, ⟨c, ht, hu⟩, hn⟩
    apply diag P (index a c) (transJump a) c _ f ht hu hn
    constructor
    · rintro ⟨b, d, hb, e, h⟩
      obtain ⟨rfl, rfl⟩ := inj hb ha e
      exact h
    · exact fun h => ⟨a, c, ha, rfl, h⟩
  · intro S h
    have H (r : FastReal) (hr : r ∈ S) : ∃ i, witness r i := by
      obtain ⟨a, ha, f, ⟨c, ht, hu⟩, hn⟩ := h r hr
      exact ⟨_, a, c, f, ha, rfl, ht, hu, hn⟩
    let I := fun r => if hr : r ∈ S then (H r hr).choose else 0
    have hi (r) (hr : r ∈ S) : witness r (I r) := by
      simp only [I, dif_pos hr]
      exact (H r hr).choose_spec
    refine ⟨I, fun r hr s hs e => same r s (I s) ?_ (hi s hs)⟩
    rw [← e]
    exact hi r hr
