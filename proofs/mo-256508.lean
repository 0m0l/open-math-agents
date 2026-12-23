import OMAStatements.S_mo_256508
import Mathlib

open Finset Matrix
open scoped BigOperators

namespace MO256508

open OMA.S_mo_256508

/-! ### Part 1: Primitive recursive toolkit over `ℕ`, `ℤ`, `List`, and `Matrix` -/

private lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Equiv.intEquivNat (Int.ofNat n) = 2 * n
  dsimp only [Equiv.intEquivNat, Equiv.trans_apply, Equiv.intEquivNatSumNat,
    Equiv.natSumNatEquivNat, Equiv.coe_fn_mk, Sum.elim_inl, Function.uncurry_apply_pair]
  simp [Nat.bit]

private lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1
  dsimp only [Equiv.intEquivNat, Equiv.trans_apply, Equiv.intEquivNatSumNat,
    Equiv.natSumNatEquivNat, Equiv.coe_fn_mk, Sum.elim_inr, Function.uncurry_apply_pair]
  simp [Nat.bit]

private lemma decode_int_two_mul (n : ℕ) :
    (Encodable.decode (2 * n) : Option ℤ) = some (Int.ofNat n) := by
  rw [← encode_int_ofNat n, Encodable.encodek]

private lemma decode_int_two_mul_add_one (n : ℕ) :
    (Encodable.decode (2 * n + 1) : Option ℤ) = some (Int.negSucc n) := by
  rw [← encode_int_negSucc n, Encodable.encodek]

private lemma primrec_int_ofNat : Primrec Int.ofNat := by
  have h1 : Primrec fun n : ℕ => ((Encodable.decode (2 * n) : Option ℤ)).getD 0 :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
      (Primrec.const (0 : ℤ))
  refine h1.of_eq fun n => ?_
  rw [decode_int_two_mul]; rfl

private lemma primrec_int_negSucc : Primrec Int.negSucc := by
  have h1 : Primrec fun n : ℕ => ((Encodable.decode (2 * n + 1) : Option ℤ)).getD 0 :=
    Primrec.option_getD.comp
      (Primrec.decode.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))
      (Primrec.const (0 : ℤ))
  refine h1.of_eq fun n => ?_
  rw [decode_int_two_mul_add_one]; rfl

private lemma primrec_int_natAbs : Primrec Int.natAbs := by
  have h1 : Primrec fun z : ℤ =>
      if Encodable.encode z % 2 = 0 then Encodable.encode z / 2 else Encodable.encode z / 2 + 1 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1))
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n => rw [encode_int_ofNat]; simp
  | negSucc n => rw [encode_int_negSucc]; simp; omega

private lemma primrec_int_isNeg : Primrec fun z : ℤ => decide (z < 0) := by
  have h1 : Primrec fun z : ℤ => decide (Encodable.encode z % 2 = 1) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1))
      (Primrec.const true) (Primrec.const false)
      |>.of_eq fun z => by by_cases h : Encodable.encode z % 2 = 1 <;> simp [h]
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n => rw [encode_int_ofNat]; simp
  | negSucc n => rw [encode_int_negSucc]; simp

private lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h1 : Primrec fun z : ℤ =>
      if Encodable.encode z = 0 then (0 : ℤ)
      else if Encodable.encode z % 2 = 0 then Int.negSucc (Encodable.encode z / 2 - 1)
      else Int.ofNat (Encodable.encode z / 2 + 1) :=
    Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0))
      (Primrec.const (0 : ℤ))
      (Primrec.ite
        (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
        (primrec_int_negSucc.comp (Primrec.nat_sub.comp
          (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)))
        (primrec_int_ofNat.comp (Primrec.nat_add.comp
          (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1))))
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero => rw [encode_int_ofNat]; simp
    | succ k => rw [encode_int_ofNat]; simp; omega
  | negSucc n =>
    rw [encode_int_negSucc]
    have h3 : (2 * n + 1) / 2 = n := by omega
    simp [h3]

private lemma primrec_int_add : Primrec₂ (HAdd.hAdd : ℤ → ℤ → ℤ) := by
  let f : ℤ × ℤ → ℤ := fun p =>
    let a := p.1.natAbs
    let b := p.2.natAbs
    if decide (p.1 < 0) = decide (p.2 < 0) then
      if decide (p.1 < 0) = true then -Int.ofNat (a + b) else Int.ofNat (a + b)
    else if a ≤ b then
      if decide (p.2 < 0) = true then -Int.ofNat (b - a) else Int.ofNat (b - a)
    else
      if decide (p.1 < 0) = true then -Int.ofNat (a - b) else Int.ofNat (a - b)
  have hf : Primrec f := by
    have ha : Primrec fun p : ℤ × ℤ => p.1.natAbs := primrec_int_natAbs.comp Primrec.fst
    have hb : Primrec fun p : ℤ × ℤ => p.2.natAbs := primrec_int_natAbs.comp Primrec.snd
    have hs1 : Primrec fun p : ℤ × ℤ => decide (p.1 < 0) := primrec_int_isNeg.comp Primrec.fst
    have hs2 : Primrec fun p : ℤ × ℤ => decide (p.2 < 0) := primrec_int_isNeg.comp Primrec.snd
    have hsum := primrec_int_ofNat.comp (Primrec.nat_add.comp ha hb)
    have hba := primrec_int_ofNat.comp (Primrec.nat_sub.comp hb ha)
    have hab := primrec_int_ofNat.comp (Primrec.nat_sub.comp ha hb)
    exact Primrec.ite (Primrec.eq.comp hs1 hs2)
      (Primrec.ite (Primrec.eq.comp hs1 (Primrec.const true)) (primrec_int_neg.comp hsum) hsum)
      (Primrec.ite (Primrec.nat_le.comp ha hb)
        (Primrec.ite (Primrec.eq.comp hs2 (Primrec.const true)) (primrec_int_neg.comp hba) hba)
        (Primrec.ite (Primrec.eq.comp hs1 (Primrec.const true)) (primrec_int_neg.comp hab) hab))
  refine hf.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat m =>
    have hm : ¬ ((m : ℤ) < 0) := by omega
    cases y with
    | ofNat k =>
      have hk : ¬ ((k : ℤ) < 0) := by omega
      dsimp only [f]
      simp [Int.ofNat_eq_natCast, hm, hk]
    | negSucc k =>
      have hk : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      dsimp only [f]
      simp only [Int.ofNat_eq_natCast, hm, hk, decide_false, decide_true, Bool.false_eq_true,
        ↓reduceIte, Int.natAbs_natCast, Int.natAbs_negSucc]
      by_cases hle : m ≤ k + 1
      · simp only [hle, ↓reduceIte, Int.negSucc_eq]; omega
      · simp only [hle, ↓reduceIte, Int.negSucc_eq]; omega
  | negSucc m =>
    have hm : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    cases y with
    | ofNat k =>
      have hk : ¬ ((k : ℤ) < 0) := by omega
      dsimp only [f]
      simp only [Int.ofNat_eq_natCast, hm, hk, decide_false, decide_true, Bool.true_eq_false,
        ↓reduceIte, Int.natAbs_natCast, Int.natAbs_negSucc, Nat.succ_eq_add_one]
      by_cases hle : m + 1 ≤ k
      · simp only [hle, ↓reduceIte, Int.negSucc_eq]
        rw [Nat.cast_sub hle]
        push_cast; omega
      · simp only [hle, ↓reduceIte, Int.negSucc_eq]; omega
    | negSucc k =>
      have hk : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      dsimp only [f]
      simp only [hm, hk, decide_true, ↓reduceIte, Int.natAbs_negSucc]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      omega

private lemma primrec_int_sub : Primrec₂ (HSub.hSub : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).of_eq fun p =>
    (sub_eq_add_neg p.1 p.2).symm

private lemma primrec_int_mul : Primrec₂ (HMul.hMul : ℤ → ℤ → ℤ) := by
  let f : ℤ × ℤ → ℤ := fun p =>
    let prod := Int.ofNat (p.1.natAbs * p.2.natAbs)
    if decide (p.1 < 0) = decide (p.2 < 0) then prod else -prod
  have hf : Primrec f := by
    have hprod := primrec_int_ofNat.comp (Primrec.nat_mul.comp
      (primrec_int_natAbs.comp Primrec.fst) (primrec_int_natAbs.comp Primrec.snd))
    exact Primrec.ite
      (Primrec.eq.comp (primrec_int_isNeg.comp Primrec.fst) (primrec_int_isNeg.comp Primrec.snd))
      hprod (primrec_int_neg.comp hprod)
  refine hf.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat m =>
    have hm : ¬ ((m : ℤ) < 0) := by omega
    cases y with
    | ofNat k =>
      have hk : ¬ ((k : ℤ) < 0) := by omega
      dsimp only [f]; simp [Int.ofNat_eq_natCast, hm, hk]
    | negSucc k =>
      have hk : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      dsimp only [f]
      simp only [Int.ofNat_eq_natCast, hm, hk, decide_false, decide_true, Bool.false_eq_true,
        ↓reduceIte, Int.natAbs_natCast, Int.natAbs_negSucc]
      simp only [Int.negSucc_eq]
      push_cast; ring
  | negSucc m =>
    have hm : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    cases y with
    | ofNat k =>
      have hk : ¬ ((k : ℤ) < 0) := by omega
      dsimp only [f]
      simp only [Int.ofNat_eq_natCast, hm, hk, decide_false, decide_true, Bool.true_eq_false,
        ↓reduceIte, Int.natAbs_natCast, Int.natAbs_negSucc]
      simp only [Int.negSucc_eq]
      push_cast; ring
    | negSucc k =>
      have hk : Int.negSucc k < 0 := Int.negSucc_lt_zero k
      dsimp only [f]
      simp only [hm, hk, decide_true, ↓reduceIte, Int.natAbs_negSucc]
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]
      push_cast; ring

private def intDvdNat (N : ℕ) (z : ℤ) : Bool :=
  decide (z.natAbs % N = 0)

private lemma intDvdNat_eq_true_iff (N : ℕ) (z : ℤ) :
    intDvdNat N z = true ↔ (N : ℤ) ∣ z := by
  simp only [intDvdNat, decide_eq_true_eq, ← Nat.dvd_iff_mod_eq_zero, Int.natCast_dvd]

private lemma primrec_intDvdNat : Primrec₂ intDvdNat := by
  have h1 : Primrec fun p : ℕ × ℤ => if p.2.natAbs % p.1 = 0 then true else false :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp (primrec_int_natAbs.comp Primrec.snd) Primrec.fst)
        (Primrec.const 0))
      (Primrec.const true) (Primrec.const false)
  refine h1.of_eq fun p => ?_
  by_cases h : p.2.natAbs % p.1 = 0 <;> simp [intDvdNat, h]

private lemma primrec_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a = g a) :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private lemma primrec_decide_le {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => decide (f a ≤ g a) :=
  (Primrec.ite (Primrec.nat_le.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a ≤ g a <;> simp [h]

private lemma primrec_decide_lt {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => decide (f a < g a) :=
  (Primrec.ite (Primrec.nat_lt.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a < g a <;> simp [h]

private lemma primrec_bool_xor : Primrec₂ Bool.xor := by
  have h1 : Primrec fun p : Bool × Bool => !(decide (p.1 = p.2)) :=
    Primrec.not.comp (primrec_decide_eq Primrec.fst Primrec.snd)
  refine h1.of_eq fun p => ?_
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

/-- Primitive recursive `all`, `any`, `mem`, and `dedup` on lists via `foldl`. -/
private def listAll {α : Type*} (p : α → Bool) (L : List α) : Bool :=
  L.foldl (fun acc x => acc && p x) true

private def listAny {α : Type*} (p : α → Bool) (L : List α) : Bool :=
  L.foldl (fun acc x => acc || p x) false

private lemma listAll_eq_true_iff {α : Type*} (p : α → Bool) (L : List α) :
    listAll p L = true ↔ ∀ x ∈ L, p x = true := by
  suffices h : ∀ (init : Bool) (L : List α),
      L.foldl (fun acc x => acc && p x) init = true ↔ init = true ∧ ∀ x ∈ L, p x = true by
    simpa [listAll] using h true L
  intro init L
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma listAny_eq_true_iff {α : Type*} (p : α → Bool) (L : List α) :
    listAny p L = true ↔ ∃ x ∈ L, p x = true := by
  suffices h : ∀ (init : Bool) (L : List α),
      L.foldl (fun acc x => acc || p x) init = true ↔ init = true ∨ ∃ x ∈ L, p x = true by
    simpa [listAny] using h false L
  intro init L
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
    tauto

private lemma primrec_listAll {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun x : α × β => p x.1 x.2) :
    Primrec fun a => listAll (p a) (f a) :=
  Primrec.list_foldl (h := fun a sb => sb.1 && p a sb.2) hf (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))))

private lemma primrec_listAny {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun x : α × β => p x.1 x.2) :
    Primrec fun a => listAny (p a) (f a) :=
  Primrec.list_foldl (h := fun a sb => sb.1 || p a sb.2) hf (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))))

private def listMem {α : Type*} [DecidableEq α] (x : α) (L : List α) : Bool :=
  listAny (fun y => decide (y = x)) L

private lemma listMem_eq_true_iff {α : Type*} [DecidableEq α] (x : α) (L : List α) :
    listMem x L = true ↔ x ∈ L := by
  rw [listMem, listAny_eq_true_iff]
  constructor
  · rintro ⟨y, hy, h⟩; rw [decide_eq_true_eq] at h; exact h ▸ hy
  · intro hx; exact ⟨x, hx, by simp⟩

private lemma primrec_listMem {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (listMem (α := α)) :=
  primrec_listAny Primrec.snd (primrec_decide_eq Primrec.snd (Primrec.fst.comp Primrec.fst))

private def dedupList {α : Type*} [DecidableEq α] (L : List α) : List α :=
  L.foldl (fun acc x => if listMem x acc = true then acc else acc ++ [x]) []

private lemma primrec_dedupList {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec (dedupList (α := α)) :=
  Primrec.list_foldl (h := fun (_ : List α) (sb : List α × α) =>
      if listMem sb.2 sb.1 = true then sb.1 else sb.1 ++ [sb.2])
    Primrec.id (Primrec.const [])
    (Primrec.ite
      (Primrec.eq.comp (primrec_listMem.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))

private lemma dedupList_props {α : Type*} [DecidableEq α] (L : List α) :
    (dedupList L).Nodup ∧ ∀ x, x ∈ dedupList L ↔ x ∈ L := by
  suffices h : ∀ (acc L : List α), acc.Nodup →
      let res := L.foldl (fun a x => if listMem x a = true then a else a ++ [x]) acc
      res.Nodup ∧ ∀ x, x ∈ res ↔ x ∈ acc ∨ x ∈ L by
    simpa [dedupList] using h [] L List.nodup_nil
  intro acc L
  induction L generalizing acc with
  | nil => intro hnd; exact ⟨hnd, by simp⟩
  | cons y ys ih =>
    intro hnd
    simp only [List.foldl_cons]
    by_cases hy : listMem y acc = true
    · rw [if_pos hy]
      have hy_mem : y ∈ acc := (listMem_eq_true_iff y acc).mp hy
      obtain ⟨hnd', hiff⟩ := ih acc hnd
      refine ⟨hnd', fun x => ?_⟩
      rw [hiff]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy_mem
        · exact Or.inr h
    · rw [if_neg hy]
      have hy_nmem : y ∉ acc := fun h => hy ((listMem_eq_true_iff y acc).mpr h)
      have hnd_next : (acc ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton y, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun h => hy_nmem (h ▸ ha)⟩
      obtain ⟨hnd', hiff⟩ := ih (acc ++ [y]) hnd_next
      refine ⟨hnd', fun x => ?_⟩
      rw [hiff]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto

/-- Filter `L` to length-`n` integer vectors and deduplicate. -/
private def cleanVecs (n : ℕ) (L : List (List ℤ)) : List (List ℤ) :=
  dedupList (L.foldl (fun acc l => if l.length = n then acc ++ [l] else acc) [])

private lemma primrec_cleanVecs : Primrec₂ cleanVecs :=
  primrec_dedupList.comp
    (Primrec.list_foldl (h := fun (p : ℕ × List (List ℤ)) (sb : List (List ℤ) × List ℤ) =>
        if sb.2.length = p.1 then sb.1 ++ [sb.2] else sb.1)
      Primrec.snd (Primrec.const [])
      (Primrec.ite
        (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp Primrec.fst))
        (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
        (Primrec.fst.comp Primrec.snd)))

private lemma cleanVecs_props (n : ℕ) (L : List (List ℤ)) :
    (cleanVecs n L).Nodup ∧ ∀ l, l ∈ cleanVecs n L ↔ l ∈ L ∧ l.length = n := by
  have hfold : ∀ (acc L : List (List ℤ)) (l : List ℤ),
      l ∈ L.foldl (fun a x => if x.length = n then a ++ [x] else a) acc ↔
        l ∈ acc ∨ (l ∈ L ∧ l.length = n) := by
    intro acc L
    induction L generalizing acc with
    | nil => intro l; simp
    | cons y ys ih =>
      intro l
      simp only [List.foldl_cons]
      by_cases hy : y.length = n
      · rw [if_pos hy, ih]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((h | rfl) | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl rfl, hy⟩
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨rfl | h1, h2⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨h1, h2⟩
      · rw [if_neg hy, ih]
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨rfl | h1, h2⟩)
          · exact Or.inl h
          · exact absurd h2 hy
          · exact Or.inr ⟨h1, h2⟩
  obtain ⟨hnd, hiff⟩ := dedupList_props (L.foldl (fun acc l => if l.length = n then acc ++ [l] else acc) [])
  refine ⟨hnd, fun l => ?_⟩
  dsimp only [cleanVecs]
  rw [hiff, hfold]
  simp

/-- Insert `x` at position `i` in `xs`. -/
private def insertAt {α : Type*} (i : ℕ) (x : α) (xs : List α) : List α :=
  (List.range (xs.length + 1)).map fun k =>
    if k < i then (xs[k]?).getD x else if k = i then x else (xs[k - 1]?).getD x

private lemma primrec_insertAt {α : Type*} [Primcodable α] :
    Primrec fun t : ℕ × α × List α => insertAt t.1 t.2.1 t.2.2 := by
  refine Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))) ?_
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))

private lemma insertAt_length {α : Type*} (i : ℕ) (x : α) (xs : List α) :
    (insertAt i x xs).length = xs.length + 1 := by
  simp [insertAt]

private lemma insertAt_getElem? {α : Type*} (i : ℕ) (x : α) (xs : List α)
    (hi : i ≤ xs.length) (k : ℕ) (hk : k < xs.length + 1) :
    (insertAt i x xs)[k]? =
      if k < i then xs[k]? else if k = i then some x else xs[k - 1]? := by
  simp only [insertAt, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  split_ifs with h1 h2
  · have hlt : k < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt]; rfl
  · rfl
  · have hlt : k - 1 < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt]; rfl

/-- All permutations of `Fin r` together with their parity (`false` = `+1`, `true` = `-1`). -/
private def signedPermsStep (r : ℕ) (prev : List (List ℕ × Bool)) : List (List ℕ × Bool) :=
  prev.foldl (fun acc ps =>
    acc ++ (List.range (r + 1)).map (fun i =>
      (insertAt i r ps.1, Bool.xor ps.2 (decide ((r - i) % 2 = 1))))) []

private def signedPerms (r : ℕ) : List (List ℕ × Bool) :=
  Nat.rec [([], false)] signedPermsStep r

private lemma primrec_signedPerms : Primrec signedPerms := by
  have hstep : Primrec₂ fun (_ : Unit) (p : ℕ × List (List ℕ × Bool)) =>
      signedPermsStep p.1 p.2 := by
    have hinner : Primrec₂ fun (a : Unit × ℕ × List (List ℕ × Bool))
        (sb : List (List ℕ × Bool) × (List ℕ × Bool)) =>
        sb.1 ++ (List.range (a.2.1 + 1)).map (fun i =>
          (insertAt i a.2.1 sb.2.1, Bool.xor sb.2.2 (decide ((a.2.1 - i) % 2 = 1)))) := by
      refine Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) ?_
      refine Primrec.list_map
        (g := fun (x : (Unit × ℕ × List (List ℕ × Bool)) × List (List ℕ × Bool) × (List ℕ × Bool)) (i : ℕ) =>
          (insertAt i x.1.2.1 x.2.2.1, Bool.xor x.2.2.2 (decide ((x.1.2.1 - i) % 2 = 1))))
        (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const 1))) ?_
      refine Primrec.pair ?_ ?_
      · exact (primrec_insertAt (α := ℕ)).comp
          (Primrec.pair Primrec.snd
            (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      · exact primrec_bool_xor.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (primrec_decide_eq
            (Primrec.nat_mod.comp
              (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
                Primrec.snd)
              (Primrec.const 2))
            (Primrec.const 1))
    exact Primrec.list_foldl (Primrec.snd.comp Primrec.snd) (Primrec.const []) hinner
  have hrec := Primrec.nat_rec (f := fun _ : Unit => [(([] : List ℕ), false)])
    (Primrec.const _) hstep
  exact (hrec.comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

private lemma list_foldl_append_map {α β : Type*} (L : List α) (f : α → List β) (init : List β) :
    L.foldl (fun acc x => acc ++ f x) init = init ++ L.flatMap f := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl_cons, ih, List.flatMap_cons, List.append_assoc]

/-- Explicit cyclic shift sending `i ↦ Fin.last r`, `k < i ↦ k`, `k > i ↦ k - 1`. -/
private def insertShift {r : ℕ} (i : Fin (r + 1)) : Equiv.Perm (Fin (r + 1)) where
  toFun k :=
    if hk1 : k.val < i.val then k
    else if hk2 : k.val = i.val then Fin.last r
    else ⟨k.val - 1, by omega⟩
  invFun k :=
    if hk1 : k.val < i.val then k
    else if hk2 : k.val = r then i
    else ⟨k.val + 1, by omega⟩
  left_inv k := by
    by_cases h1 : k.val < i.val
    · simp [h1]
    · by_cases h2 : k.val = i.val
      · have hnot : ¬ r < i.val := by omega
        simp [h2, hnot]; exact Fin.ext h2.symm
      · have hgt : i.val < k.val := by omega
        have hlt1 : ¬ k.val - 1 < i.val := by omega
        have hnr : k.val - 1 ≠ r := by omega
        simp [h1, h2, hlt1, hnr]; ext; simp; omega
  right_inv k := by
    by_cases h1 : k.val < i.val
    · simp [h1]
    · by_cases h2 : k.val = r
      · have hnot : ¬ r < i.val := by omega
        simp [h2, hnot]; exact Fin.ext h2.symm
      · have hgt : ¬ k.val + 1 < i.val := by omega
        have hne : k.val + 1 ≠ i.val := by omega
        simp [h1, h2, hgt, hne]

private lemma sign_insertShift {r : ℕ} (i : Fin (r + 1)) :
    Equiv.Perm.sign (insertShift i) = (-1 : ℤˣ) ^ (r - i.val) := by
  suffices h : ∀ (d : ℕ) (i : Fin (r + 1)), r - i.val = d →
      Equiv.Perm.sign (insertShift i) = (-1 : ℤˣ) ^ d from h (r - i.val) i rfl
  intro d
  induction d with
  | zero =>
    intro i hi
    have hir : i.val = r := by omega
    have h1 : insertShift i = 1 := by
      ext k
      simp only [insertShift, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      by_cases hk : k.val < i.val
      · simp [hk]
      · have hkeq : k.val = i.val := by omega
        simp [hkeq, hir]
    rw [h1, map_one, pow_zero]
  | succ d ih =>
    intro i hi
    have hilt : i.val + 1 < r + 1 := by omega
    let i' : Fin (r + 1) := ⟨i.val + 1, hilt⟩
    have hmul : insertShift i = insertShift i' * Equiv.swap i i' := by
      apply Equiv.ext
      intro k
      apply Fin.ext
      rw [Equiv.Perm.mul_apply]
      by_cases hki : k = i
      · subst hki
        rw [Equiv.swap_apply_left]
        dsimp only [insertShift, Equiv.coe_fn_mk, i']
        split_ifs <;> simp only [Fin.val_last] <;> omega
      · by_cases hki' : k = i'
        · subst hki'
          rw [Equiv.swap_apply_right]
          dsimp only [insertShift, Equiv.coe_fn_mk, i']
          split_ifs <;> simp only [Fin.val_last] <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne hki hki']
          have hne1 : k.val ≠ i.val := fun h => hki (Fin.ext h)
          have hne2 : k.val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
          dsimp only [insertShift, Equiv.coe_fn_mk, i']
          split_ifs <;> omega
    have hne : i ≠ i' := fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega
    rw [hmul, map_mul, ih i' (by dsimp [i']; omega), Equiv.Perm.sign_swap hne, pow_succ]

private noncomputable def castSuccEquiv (r : ℕ) : Fin r ≃ {x : Fin (r + 1) // x ≠ Fin.last r} :=
  Equiv.ofBijective (fun k : Fin r => ⟨k.castSucc, Fin.castSucc_ne_last k⟩)
    ⟨fun _ _ h => Fin.castSucc_injective r (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => ⟨x.castPred hx, Subtype.ext (Fin.castSucc_castPred x hx)⟩⟩

private noncomputable def insertPerm {r : ℕ} (i : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) :
    Equiv.Perm (Fin (r + 1)) :=
  Equiv.Perm.extendDomain σ (castSuccEquiv r) * insertShift i

private lemma insertPerm_apply {r : ℕ} (i : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) (k : Fin (r + 1)) :
    (insertPerm i σ k).val =
      if hk1 : k.val < i.val then (σ ⟨k.val, by omega⟩).val
      else if hk2 : k.val = i.val then r
      else (σ ⟨k.val - 1, by omega⟩).val := by
  dsimp only [insertPerm]
  rw [Equiv.Perm.mul_apply]
  by_cases hk1 : k.val < i.val
  · rw [dif_pos hk1]
    have hs : insertShift i k = k := by
      apply Fin.ext; dsimp only [insertShift, Equiv.coe_fn_mk]; rw [dif_pos hk1]
    rw [hs]
    have hlt : k.val < r := by omega
    have hkeq : k = (castSuccEquiv r ⟨k.val, hlt⟩).val := by ext; rfl
    conv_lhs => rw [hkeq]
    have hval := congrArg Fin.val (Equiv.Perm.extendDomain_apply_image σ (castSuccEquiv r) ⟨k.val, hlt⟩)
    exact hval
  · rw [dif_neg hk1]
    by_cases hk2 : k.val = i.val
    · rw [dif_pos hk2]
      have hs : insertShift i k = Fin.last r := by
        apply Fin.ext; dsimp only [insertShift, Equiv.coe_fn_mk]; rw [dif_neg hk1, dif_pos hk2]
      rw [hs]
      have hval := Equiv.Perm.extendDomain_apply_not_subtype σ (castSuccEquiv r)
        (by simp : ¬ (Fin.last r ≠ Fin.last r))
      rw [hval]; rfl
    · rw [dif_neg hk2]
      have hs : insertShift i k = ⟨k.val - 1, by omega⟩ := by
        apply Fin.ext; dsimp only [insertShift, Equiv.coe_fn_mk]; rw [dif_neg hk1, dif_neg hk2]
      rw [hs]
      have hlt : k.val - 1 < r := by omega
      have hjeq : (⟨k.val - 1, by omega⟩ : Fin (r + 1)) = (castSuccEquiv r ⟨k.val - 1, hlt⟩).val := by
        ext; rfl
      conv_lhs => rw [hjeq]
      have hval := congrArg Fin.val (Equiv.Perm.extendDomain_apply_image σ (castSuccEquiv r) ⟨k.val - 1, hlt⟩)
      exact hval

private lemma sign_insertPerm {r : ℕ} (i : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) :
    Equiv.Perm.sign (insertPerm i σ) = Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (r - i.val) := by
  dsimp only [insertPerm]
  rw [map_mul, Equiv.Perm.sign_extendDomain, sign_insertShift]

private lemma signedPerms_equiv (r : ℕ) :
    (signedPerms r).Nodup ∧
    (∀ ps ∈ signedPerms r,
      ∃ σ : Equiv.Perm (Fin r),
        ps.1 = List.ofFn (fun k : Fin r => (σ k).val) ∧
        (if ps.2 then (-1 : ℤˣ) else 1) = Equiv.Perm.sign σ) ∧
    (∀ σ : Equiv.Perm (Fin r),
      (List.ofFn (fun k : Fin r => (σ k).val), decide (Equiv.Perm.sign σ = -1)) ∈ signedPerms r) := by
  induction r with
  | zero =>
    have h0 : signedPerms 0 = [([], false)] := rfl
    rw [h0]
    refine ⟨List.nodup_singleton _, ?_, ?_⟩
    · intro ps hps
      rw [List.mem_singleton] at hps
      subst hps
      exact ⟨1, by simp, by simp⟩
    · intro σ
      have h1 : σ = 1 := Subsingleton.elim σ 1
      subst h1
      simp
  | succ r ih =>
    obtain ⟨ih_nd, ih_fwd, ih_bwd⟩ := ih
    have hstep_eq : signedPerms (r + 1) =
        (signedPerms r).flatMap fun ps =>
          (List.range (r + 1)).map fun i =>
            (insertAt i r ps.1, Bool.xor ps.2 (decide ((r - i) % 2 = 1))) := by
      change signedPermsStep r (signedPerms r) = _
      rw [signedPermsStep, list_foldl_append_map, List.nil_append]
    have hbool_sign : ∀ (b : Bool) (m : ℕ),
        (if Bool.xor b (decide (m % 2 = 1)) then (-1 : ℤˣ) else 1) =
          (if b then (-1 : ℤˣ) else 1) * (-1 : ℤˣ) ^ m := by
      intro b m
      have hm : (-1 : ℤˣ) ^ m = if m % 2 = 1 then -1 else 1 := by
        rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hmod : m % 2 = 0 := by omega
          rw [if_neg (by omega), ht, ← two_mul, pow_mul]; norm_num
        · have hmod : m % 2 = 1 := by omega
          rw [if_pos hmod, ht, pow_add, pow_mul]; norm_num
      rw [hm]
      cases b <;> by_cases h : m % 2 = 1 <;> simp [h]
    have hlist_insert : ∀ (σ : Equiv.Perm (Fin r)) (i : Fin (r + 1)),
        insertAt i.val r (List.ofFn fun k : Fin r => (σ k).val) =
          List.ofFn fun k : Fin (r + 1) => (insertPerm i σ k).val := by
      intro σ i
      apply List.ext_getElem?
      intro k
      by_cases hk : k < r + 1
      · rw [insertAt_getElem? i.val r _ (by simp; omega) k (by simp; omega)]
        have hrhs : (List.ofFn fun k : Fin (r + 1) => (insertPerm i σ k).val)[k]? =
            some (insertPerm i σ ⟨k, hk⟩).val := by rw [List.getElem?_ofFn, dif_pos hk]
        rw [hrhs, insertPerm_apply]
        by_cases h1 : k < i.val
        · rw [if_pos h1, dif_pos h1, List.getElem?_ofFn, dif_pos (by omega)]
        · by_cases h2 : k = i.val
          · rw [if_neg h1, if_pos h2, dif_neg h1, dif_pos h2]
          · rw [if_neg h1, if_neg h2, dif_neg h1, dif_neg h2, List.getElem?_ofFn, dif_pos (by omega)]
      · rw [List.getElem?_eq_none (by rw [insertAt_length, List.length_ofFn]; omega),
          List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
    refine ⟨?_, ?_, ?_⟩
    · -- Nodup
      rw [hstep_eq, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro ps hps
        obtain ⟨σ, hσ1, _⟩ := ih_fwd ps hps
        refine (List.nodup_range (n := r + 1)).map_on ?_
        intro i₁ hi₁ i₂ hi₂ heq
        rw [List.mem_range] at hi₁ hi₂
        have hlist := congrArg Prod.fst heq
        rw [hσ1, hlist_insert σ ⟨i₁, hi₁⟩, hlist_insert σ ⟨i₂, hi₂⟩] at hlist
        have hget := congrArg (fun L => L[i₁]?) hlist
        simp only [List.getElem?_ofFn, dif_pos hi₁, Option.some.injEq] at hget
        have h1 : (insertPerm ⟨i₁, hi₁⟩ σ ⟨i₁, hi₁⟩).val = r := by
          rw [insertPerm_apply]; simp
        rw [h1, insertPerm_apply] at hget
        by_contra hne
        by_cases hlt : i₁ < i₂
        · rw [dif_pos hlt] at hget
          exact absurd hget.symm (ne_of_lt (σ ⟨i₁, by omega⟩).isLt)
        · rw [dif_neg hlt, dif_neg hne] at hget
          exact absurd hget.symm (ne_of_lt (σ ⟨i₁ - 1, by omega⟩).isLt)
      · refine ih_nd.pairwise_of_forall_ne fun ps₁ hps₁ ps₂ hps₂ hne => ?_
        dsimp only [Function.onFun]
        rw [List.disjoint_iff_ne]
        intro a ha b hb heq
        subst heq
        rw [List.mem_map] at ha hb
        rcases ha with ⟨i₁, hi₁, h1⟩
        rcases hb with ⟨i₂, hi₂, h2⟩
        rw [List.mem_range] at hi₁ hi₂
        obtain ⟨σ₁, hσ₁, hsgn₁⟩ := ih_fwd ps₁ hps₁
        obtain ⟨σ₂, hσ₂, hsgn₂⟩ := ih_fwd ps₂ hps₂
        have hlist : insertAt i₁ r ps₁.1 = insertAt i₂ r ps₂.1 :=
          congrArg Prod.fst (h1.trans h2.symm)
        rw [hσ₁, hσ₂, hlist_insert σ₁ ⟨i₁, hi₁⟩, hlist_insert σ₂ ⟨i₂, hi₂⟩] at hlist
        have hperm : insertPerm ⟨i₁, hi₁⟩ σ₁ = insertPerm ⟨i₂, hi₂⟩ σ₂ := by
          ext k
          have hget := congrArg (fun L => L[k.val]?) hlist
          simp only [List.getElem?_ofFn, dif_pos k.isLt, Option.some.injEq] at hget
          exact hget
        have hi_eq : i₁ = i₂ := by
          have hget := congrArg (fun τ : Equiv.Perm (Fin (r + 1)) => (τ ⟨i₁, hi₁⟩).val) hperm
          rw [insertPerm_apply, insertPerm_apply] at hget
          simp only [lt_irrefl, ↓reduceDIte] at hget
          by_contra hne_i
          by_cases hlt : i₁ < i₂
          · rw [dif_pos hlt] at hget
            exact absurd hget.symm (ne_of_lt (σ₂ ⟨i₁, by omega⟩).isLt)
          · rw [dif_neg hlt, dif_neg hne_i] at hget
            exact absurd hget.symm (ne_of_lt (σ₂ ⟨i₁ - 1, by omega⟩).isLt)
        subst hi_eq
        have hσ_eq : σ₁ = σ₂ := by
          ext k
          by_cases hk : k.val < i₁
          · have hget := congrArg (fun τ : Equiv.Perm (Fin (r + 1)) => (τ ⟨k.val, by omega⟩).val) hperm
            rw [insertPerm_apply, insertPerm_apply, dif_pos hk, dif_pos hk] at hget
            exact hget
          · have hget := congrArg (fun τ : Equiv.Perm (Fin (r + 1)) => (τ ⟨k.val + 1, by omega⟩).val) hperm
            have hnot1 : ¬ k.val + 1 < i₁ := by omega
            have hnot2 : k.val + 1 ≠ i₁ := by omega
            rw [insertPerm_apply, insertPerm_apply, dif_neg hnot1, dif_neg hnot2,
              dif_neg hnot1, dif_neg hnot2] at hget
            simpa using hget
        apply hne
        apply Prod.ext
        · rw [hσ₁, hσ₂, hσ_eq]
        · have hs : (if ps₁.2 then (-1 : ℤˣ) else 1) = (if ps₂.2 then (-1 : ℤˣ) else 1) := by
            rw [hsgn₁, hsgn₂, hσ_eq]
          cases h1b : ps₁.2 <;> cases h2b : ps₂.2 <;> simp_all
    · -- Forward: every element of signedPerms (r+1) corresponds to a perm with exact sign
      intro ps hps
      rw [hstep_eq, List.mem_flatMap] at hps
      rcases hps with ⟨ps₀, hps₀, hi_mem⟩
      rw [List.mem_map] at hi_mem
      rcases hi_mem with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      obtain ⟨σ, hσ1, hσ2⟩ := ih_fwd ps₀ hps₀
      refine ⟨insertPerm ⟨i, hi⟩ σ, ?_, ?_⟩
      · rw [hσ1, hlist_insert σ ⟨i, hi⟩]
      · rw [hbool_sign, hσ2, sign_insertPerm]
    · -- Backward: every perm of Fin (r+1) appears in signedPerms (r+1)
      intro τ
      let i : Fin (r + 1) := τ.symm (Fin.last r)
      let τ' : Equiv.Perm (Fin (r + 1)) := τ * (insertShift i).symm
      have hfix : τ' (Fin.last r) = Fin.last r := by
        dsimp only [τ']
        rw [Equiv.Perm.mul_apply]
        have hs : (insertShift i).symm (Fin.last r) = i := by
          apply (insertShift i).injective
          rw [Equiv.apply_symm_apply]
          simp [insertShift]
        rw [hs, Equiv.apply_symm_apply]
      let σ : Equiv.Perm (Fin r) :=
        { toFun := fun k => (τ' k.castSucc).castPred (fun h => by
            have := τ'.injective (h.trans hfix.symm)
            exact Fin.castSucc_ne_last k this)
          invFun := fun k => (τ'.symm k.castSucc).castPred (fun h => by
            have h1 : k.castSucc = τ' (Fin.last r) := by rw [← h, Equiv.apply_symm_apply]
            exact Fin.castSucc_ne_last k (h1.trans hfix))
          left_inv := fun k => by
            apply Fin.castSucc_injective
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Equiv.symm_apply_apply]
          right_inv := fun k => by
            apply Fin.castSucc_injective
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred, Equiv.apply_symm_apply] }
      have hτ_eq : insertPerm i σ = τ := by
        have hext : Equiv.Perm.extendDomain σ (castSuccEquiv r) = τ' := by
          ext k
          by_cases hk : k = Fin.last r
          · subst hk
            rw [Equiv.Perm.extendDomain_apply_not_subtype σ (castSuccEquiv r) (by simp), hfix]
          · have hkeq : k = (castSuccEquiv r (k.castPred hk)).val := (Fin.castSucc_castPred k hk).symm
            conv_lhs => rw [hkeq]
            have hval := Equiv.Perm.extendDomain_apply_image σ (castSuccEquiv r) (k.castPred hk)
            rw [hval]
            have hcs : ∀ x : Fin r, (castSuccEquiv r x).val = x.castSucc := fun _ => rfl
            rw [hcs]
            simp only [σ, Equiv.coe_fn_mk, Fin.castSucc_castPred]
        dsimp only [insertPerm]
        rw [hext]
        ext x
        simp [τ']
      rw [hstep_eq, List.mem_flatMap]
      refine ⟨(List.ofFn (fun k : Fin r => (σ k).val), decide (Equiv.Perm.sign σ = -1)),
        ih_bwd σ, ?_⟩
      rw [List.mem_map]
      refine ⟨i.val, List.mem_range.mpr i.isLt, Prod.ext ?_ ?_⟩
      · rw [hlist_insert σ i, hτ_eq]
      · have hs : (if Bool.xor (decide (Equiv.Perm.sign σ = -1)) (decide ((r - i.val) % 2 = 1))
            then (-1 : ℤˣ) else 1) = Equiv.Perm.sign τ := by
          rw [hbool_sign, ← hτ_eq, sign_insertPerm]
          congr 1
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] at hs ⊢
        · cases hb : Bool.xor (decide (Equiv.Perm.sign σ = -1)) (decide ((r - i.val) % 2 = 1))
          · simp
          · simp [hb] at hs
        · cases hb : Bool.xor (decide (Equiv.Perm.sign σ = -1)) (decide ((r - i.val) % 2 = 1))
          · simp [hb] at hs
          · simp

/-- All length-`s` tuples with entries in `xs`. -/
private def tuplesListStep {α : Type*} (xs : List α) (_ : ℕ) (prev : List (List α)) : List (List α) :=
  prev.foldl (fun acc t => acc ++ xs.map (fun x => x :: t)) []

private def tuplesList {α : Type*} (s : ℕ) (xs : List α) : List (List α) :=
  Nat.rec [[]] (tuplesListStep xs) s

private lemma primrec_tuplesList {α : Type*} [Primcodable α] :
    Primrec₂ (tuplesList (α := α)) := by
  have hstep : Primrec₂ fun (xs : List α) (p : ℕ × List (List α)) =>
      tuplesListStep xs p.1 p.2 := by
    have hinner : Primrec₂ fun (a : List α × ℕ × List (List α))
        (sb : List (List α) × List α) =>
        sb.1 ++ a.1.map (fun x => x :: sb.2) :=
      Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_map (Primrec.fst.comp Primrec.fst)
          (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    exact Primrec.list_foldl (Primrec.snd.comp Primrec.snd) (Primrec.const []) hinner
  have hrec := Primrec.nat_rec (f := fun _ : List α => ([[]] : List (List α)))
    (Primrec.const [[]]) hstep
  exact (hrec.comp Primrec.snd Primrec.fst).of_eq fun _ => rfl

private lemma mem_tuplesList_iff {α : Type*} (s : ℕ) (xs : List α) (t : List α) :
    t ∈ tuplesList s xs ↔ t.length = s ∧ ∀ x ∈ t, x ∈ xs := by
  induction s generalizing t with
  | zero =>
    have h0 : tuplesList 0 xs = [[]] := rfl
    rw [h0, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | succ s ih =>
    change t ∈ tuplesListStep xs s (tuplesList s xs) ↔ _
    simp only [tuplesListStep, list_foldl_append_map, List.nil_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, x, hx, rfl⟩
      obtain ⟨hlen, hall⟩ := (ih u).mp hu
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hall y hy'
    · rintro ⟨hlen, hall⟩
      cases t with
      | nil => simp at hlen
      | cons x u =>
        refine ⟨u, (ih u).mpr ⟨by simpa using hlen, fun y hy => hall y (List.mem_cons_of_mem x hy)⟩,
          x, hall x List.mem_cons_self, rfl⟩

/-- Vector and matrix operations on `List ℤ` / `List (List ℤ)`. -/
private def getInt (v : List ℤ) (i : ℕ) : ℤ := (v[i]?).getD 0
private def getEntry (M : List (List ℤ)) (i j : ℕ) : ℤ := getInt ((M[i]?).getD []) j

private lemma primrec_getInt : Primrec₂ getInt :=
  Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const (0 : ℤ))

private lemma primrec_getEntry : Primrec fun t : List (List ℤ) × ℕ × ℕ => getEntry t.1 t.2.1 t.2.2 :=
  primrec_getInt.comp
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const []))
    (Primrec.snd.comp Primrec.snd)

private def dotVec (n : ℕ) (u v : List ℤ) : ℤ :=
  (List.range n).foldl (fun acc i => acc + getInt u i * getInt v i) 0

private lemma primrec_dotVec : Primrec fun t : ℕ × List ℤ × List ℤ => dotVec t.1 t.2.1 t.2.2 :=
  Primrec.list_foldl
    (h := fun (t : ℕ × List ℤ × List ℤ) (sb : ℤ × ℕ) => sb.1 + getInt t.2.1 sb.2 * getInt t.2.2 sb.2)
    (Primrec.list_range.comp Primrec.fst) (Primrec.const (0 : ℤ))
    (primrec_int_add.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_mul.comp
        (primrec_getInt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        (primrec_getInt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))))

private def subScaleVec (n : ℕ) (u : List ℤ) (c : ℤ) (v : List ℤ) : List ℤ :=
  (List.range n).map fun i => getInt u i - c * getInt v i

private lemma primrec_subScaleVec :
    Primrec fun t : ℕ × List ℤ × ℤ × List ℤ => subScaleVec t.1 t.2.1 t.2.2.1 t.2.2.2 :=
  Primrec.list_map
    (g := fun (t : ℕ × List ℤ × ℤ × List ℤ) (i : ℕ) => getInt t.2.1 i - t.2.2.1 * getInt t.2.2.2 i)
    (Primrec.list_range.comp Primrec.fst)
    (primrec_int_sub.comp
      (primrec_getInt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (primrec_int_mul.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (primrec_getInt.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          Primrec.snd)))

private def scaleVec (n : ℕ) (c : ℤ) (v : List ℤ) : List ℤ :=
  (List.range n).map fun i => c * getInt v i

private lemma primrec_scaleVec : Primrec fun t : ℕ × ℤ × List ℤ => scaleVec t.1 t.2.1 t.2.2 :=
  Primrec.list_map
    (g := fun (t : ℕ × ℤ × List ℤ) (i : ℕ) => t.2.1 * getInt t.2.2 i)
    (Primrec.list_range.comp Primrec.fst)
    (primrec_int_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (primrec_getInt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))

private def matMulVec (n : ℕ) (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  (List.range n).map fun i => dotVec n ((M[i]?).getD []) v

private lemma primrec_matMulVec :
    Primrec fun t : ℕ × List (List ℤ) × List ℤ => matMulVec t.1 t.2.1 t.2.2 :=
  Primrec.list_map
    (g := fun (t : ℕ × List (List ℤ) × List ℤ) (i : ℕ) => dotVec t.1 ((t.2.1[i]?).getD []) t.2.2)
    (Primrec.list_range.comp Primrec.fst)
    (primrec_dotVec.comp
      (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair
          (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
            (Primrec.const []))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))

private def matTranspose (n : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun i => (List.range n).map fun j => getEntry M j i

private lemma primrec_matTranspose : Primrec₂ matTranspose :=
  Primrec.list_map
    (g := fun (p : ℕ × List (List ℤ)) (i : ℕ) => (List.range p.1).map fun j => getEntry p.2 j i)
    (Primrec.list_range.comp Primrec.fst)
    (Primrec.list_map
      (g := fun (q : (ℕ × List (List ℤ)) × ℕ) (j : ℕ) => getEntry q.1.2 j q.2)
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (primrec_getEntry.comp
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))))

private def matMulEntry (n : ℕ) (A B : List (List ℤ)) (i j : ℕ) : ℤ :=
  (List.range n).foldl (fun acc k => acc + getEntry A i k * getEntry B k j) 0

private abbrev MatMulS := (((ℕ × List (List ℤ) × List (List ℤ)) × ℕ) × ℕ) × (ℤ × ℕ)

private lemma primrec_matMulEntry :
    Primrec fun q : ((ℕ × List (List ℤ) × List (List ℤ)) × ℕ) × ℕ =>
      matMulEntry q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2 := by
  have hp_q : Primrec fun s : MatMulS => s.1 := Primrec.fst
  have hp_qi : Primrec fun s : MatMulS => s.1.1 := Primrec.fst.comp hp_q
  have hp_t : Primrec fun s : MatMulS => s.1.1.1 := Primrec.fst.comp hp_qi
  have hp_AB : Primrec fun s : MatMulS => s.1.1.1.2 := Primrec.snd.comp hp_t
  have hp_A : Primrec fun s : MatMulS => s.1.1.1.2.1 := Primrec.fst.comp hp_AB
  have hp_B : Primrec fun s : MatMulS => s.1.1.1.2.2 := Primrec.snd.comp hp_AB
  have hp_i : Primrec fun s : MatMulS => s.1.1.2 := Primrec.snd.comp hp_qi
  have hp_j : Primrec fun s : MatMulS => s.1.2 := Primrec.snd.comp hp_q
  have hp_sb : Primrec fun s : MatMulS => s.2 := Primrec.snd
  have hp_acc : Primrec fun s : MatMulS => s.2.1 := Primrec.fst.comp hp_sb
  have hp_k : Primrec fun s : MatMulS => s.2.2 := Primrec.snd.comp hp_sb
  have h1 : Primrec fun s : MatMulS => getEntry s.1.1.1.2.1 s.1.1.2 s.2.2 :=
    (primrec_getEntry.comp (Primrec.pair hp_A (Primrec.pair hp_i hp_k))).of_eq fun _ => rfl
  have h2 : Primrec fun s : MatMulS => getEntry s.1.1.1.2.2 s.2.2 s.1.2 :=
    (primrec_getEntry.comp (Primrec.pair hp_B (Primrec.pair hp_k hp_j))).of_eq fun _ => rfl
  have hstep : Primrec fun s : MatMulS =>
      s.2.1 + getEntry s.1.1.1.2.1 s.1.1.2 s.2.2 * getEntry s.1.1.1.2.2 s.2.2 s.1.2 :=
    (primrec_int_add.comp hp_acc (primrec_int_mul.comp h1 h2)).of_eq fun _ => rfl
  have hrange : Primrec fun q : ((ℕ × List (List ℤ) × List (List ℤ)) × ℕ) × ℕ => List.range q.1.1.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact (Primrec.list_foldl
    (h := fun (q : ((ℕ × List (List ℤ) × List (List ℤ)) × ℕ) × ℕ) (sb : ℤ × ℕ) =>
      sb.1 + getEntry q.1.1.2.1 q.1.2 sb.2 * getEntry q.1.1.2.2 sb.2 q.2)
    hrange (Primrec.const (0 : ℤ)) hstep).of_eq fun _ => rfl

private def matMul (n : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun i =>
    (List.range n).map fun j => matMulEntry n A B i j

private lemma primrec_matMul :
    Primrec fun t : ℕ × List (List ℤ) × List (List ℤ) => matMul t.1 t.2.1 t.2.2 := by
  have hrow : Primrec fun q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ =>
      (List.range q.1.1).map fun j => matMulEntry q.1.1 q.1.2.1 q.1.2.2 q.2 j :=
    Primrec.list_map
      (g := fun (q : (ℕ × List (List ℤ) × List (List ℤ)) × ℕ) (j : ℕ) =>
        matMulEntry q.1.1 q.1.2.1 q.1.2.2 q.2 j)
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      primrec_matMulEntry
  exact (Primrec.list_map
    (g := fun (t : ℕ × List (List ℤ) × List (List ℤ)) (i : ℕ) =>
      (List.range t.1).map fun j => matMulEntry t.1 t.2.1 t.2.2 i j)
    (Primrec.list_range.comp Primrec.fst) hrow).of_eq fun _ => rfl

private def matFromCols (n : ℕ) (cols : List (List ℤ)) : List (List ℤ) :=
  matTranspose n cols

private def blockDiagMat (s r : ℕ) (U : List (List ℤ)) : List (List ℤ) :=
  (List.range (s + r)).map fun i =>
    (List.range (s + r)).map fun j =>
      if i < s then (if i = j then (1 : ℤ) else 0)
      else if j < s then 0 else getEntry U (i - s) (j - s)

private lemma primrec_blockDiagMat :
    Primrec fun t : ℕ × ℕ × List (List ℤ) => blockDiagMat t.1 t.2.1 t.2.2 := by
  have hn : Primrec fun t : ℕ × ℕ × List (List ℤ) => t.1 + t.2.1 :=
    Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  refine Primrec.list_map
    (g := fun (t : ℕ × ℕ × List (List ℤ)) (i : ℕ) =>
      (List.range (t.1 + t.2.1)).map fun j =>
        if i < t.1 then (if i = j then (1 : ℤ) else 0)
        else if j < t.1 then 0 else getEntry t.2.2 (i - t.1) (j - t.1))
    (Primrec.list_range.comp hn) ?_
  refine Primrec.list_map
    (g := fun (q : (ℕ × ℕ × List (List ℤ)) × ℕ) (j : ℕ) =>
      if q.2 < q.1.1 then (if q.2 = j then (1 : ℤ) else 0)
      else if j < q.1.1 then 0 else getEntry q.1.2.2 (q.2 - q.1.1) (j - q.1.1))
    (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
  exact Primrec.ite
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ)))
    (Primrec.ite
      (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const (0 : ℤ))
      (primrec_getEntry.comp
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair
            (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.nat_sub.comp Primrec.snd
              (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))

private def blockDiagZero (s r : ℕ) : List (List ℤ) :=
  (List.range (s + r)).map fun i =>
    (List.range (s + r)).map fun j =>
      if i < s then (if i = j then (1 : ℤ) else 0) else 0

private lemma primrec_blockDiagZero : Primrec₂ blockDiagZero := by
  have hn : Primrec fun p : ℕ × ℕ => p.1 + p.2 := Primrec.nat_add
  refine Primrec.list_map
    (g := fun (p : ℕ × ℕ) (i : ℕ) =>
      (List.range (p.1 + p.2)).map fun j => if i < p.1 then (if i = j then (1 : ℤ) else 0) else 0)
    (Primrec.list_range.comp hn) ?_
  refine Primrec.list_map
    (g := fun (q : (ℕ × ℕ) × ℕ) (j : ℕ) => if q.2 < q.1.1 then (if q.2 = j then (1 : ℤ) else 0) else 0)
    (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
  exact Primrec.ite
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ)))
    (Primrec.const (0 : ℤ))

private def detList (n : ℕ) (M : List (List ℤ)) : ℤ :=
  (signedPerms n).foldl (fun acc ps =>
    let term := (List.range n).foldl (fun prod i => prod * getEntry M ((ps.1[i]?).getD 0) i) 1
    if ps.2 = true then acc - term else acc + term) 0

private lemma primrec_detList : Primrec₂ detList := by
  have hterm : Primrec fun x : (ℕ × List (List ℤ)) × (ℤ × (List ℕ × Bool)) =>
      (List.range x.1.1).foldl (fun prod i => prod * getEntry x.1.2 ((x.2.2.1[i]?).getD 0) i) 1 :=
    Primrec.list_foldl
      (h := fun (x : (ℕ × List (List ℤ)) × (ℤ × (List ℕ × Bool))) (sb : ℤ × ℕ) =>
        sb.1 * getEntry x.1.2 ((x.2.2.1[sb.2]?).getD 0) sb.2)
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const (1 : ℤ))
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_getEntry.comp
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair
              (Primrec.option_getD.comp
                (Primrec.list_getElem?.comp
                  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
                  (Primrec.snd.comp Primrec.snd))
                (Primrec.const 0))
              (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.list_foldl
    (h := fun (a : ℕ × List (List ℤ)) (sb : ℤ × (List ℕ × Bool)) =>
      let term := (List.range a.1).foldl (fun prod i => prod * getEntry a.2 ((sb.2.1[i]?).getD 0) i) 1
      if sb.2.2 = true then sb.1 - term else sb.1 + term)
    (primrec_signedPerms.comp Primrec.fst) (Primrec.const (0 : ℤ))
    (Primrec.ite
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
      (primrec_int_sub.comp (Primrec.fst.comp Primrec.snd) hterm)
      (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) hterm))

/-- Bridge between `List` representations and `Fin n → ℤ` / `Matrix (Fin n) (Fin n) ℤ`. -/
private def toVec (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => getInt l i.val
private def ofVec {n : ℕ} (v : Fin n → ℤ) : List ℤ := List.ofFn v
private def toMat (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => getEntry M i.val j.val
private def ofMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => A i j

private lemma toVec_ofVec {n : ℕ} (v : Fin n → ℤ) : toVec n (ofVec v) = v := by
  funext i; simp [toVec, ofVec, getInt]

private lemma ofVec_toVec {n : ℕ} (l : List ℤ) (hl : l.length = n) :
    ofVec (toVec n l) = l := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · simp [ofVec, toVec, getInt, hk, List.getElem?_eq_getElem (hl ▸ hk)]
  · rw [List.getElem?_eq_none (by simp [ofVec]; omega),
      List.getElem?_eq_none (by omega)]

private lemma mem_vecs_iff_mem_cleanVecs (n : ℕ) (L : List (List ℤ)) (v : Fin n → ℤ) :
    v ∈ vecs n L ↔ ofVec v ∈ cleanVecs n L := by
  rw [(cleanVecs_props n L).2]
  constructor
  · rintro ⟨l, hl, hlen, hget⟩
    have heq : ofVec v = l := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < n
      · rw [ofVec, List.getElem?_ofFn, dif_pos hk, hget ⟨k, hk⟩]
      · rw [List.getElem?_eq_none (by simp [ofVec]; omega),
          List.getElem?_eq_none (by omega)]
    exact ⟨heq ▸ hl, by simp [ofVec]⟩
  · rintro ⟨hmem, _⟩
    exact ⟨ofVec v, hmem, by simp [ofVec], fun i => by simp [ofVec]⟩

private lemma toMat_ofMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    toMat n (ofMat A) = A := by
  ext i j; simp [toMat, ofMat, getEntry, getInt]

private lemma foldl_add_range (n : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc i => acc + f i) init =
      init + ∑ i : Fin n, f i.val := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.sum_univ_castSucc]
    simp [add_assoc]

private lemma foldl_mul_range (n : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc i => acc * f i) init =
      init * ∏ i : Fin n, f i.val := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Fin.prod_univ_castSucc]
    simp [mul_assoc]

private lemma dotVec_eq_dotProduct (n : ℕ) (u v : List ℤ) :
    dotVec n u v = toVec n u ⬝ᵥ toVec n v := by
  rw [dotVec, foldl_add_range, zero_add]
  rfl

private lemma toVec_subScaleVec (n : ℕ) (u : List ℤ) (c : ℤ) (v : List ℤ) :
    toVec n (subScaleVec n u c v) = toVec n u - c • toVec n v := by
  funext i; simp [toVec, subScaleVec, getInt]

private lemma toVec_scaleVec (n : ℕ) (c : ℤ) (v : List ℤ) :
    toVec n (scaleVec n c v) = c • toVec n v := by
  funext i; simp [toVec, scaleVec, getInt]

private lemma toVec_matMulVec (n : ℕ) (M : List (List ℤ)) (v : List ℤ) :
    toVec n (matMulVec n M v) = toMat n M *ᵥ toVec n v := by
  funext i
  simp only [toVec, matMulVec, getInt, List.getElem?_map, List.getElem?_range i.isLt,
    Option.map_some, Option.getD_some, dotVec_eq_dotProduct, Matrix.mulVec, dotProduct]
  rfl

private lemma toMat_matTranspose (n : ℕ) (M : List (List ℤ)) :
    toMat n (matTranspose n M) = (toMat n M)ᵀ := by
  ext i j
  simp [toMat, matTranspose, getEntry, getInt]

private lemma toMat_matMul (n : ℕ) (A B : List (List ℤ)) :
    toMat n (matMul n A B) = toMat n A * toMat n B := by
  ext i j
  simp only [toMat, matMul, matMulEntry, getEntry, getInt, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    foldl_add_range, zero_add, Matrix.mul_apply]

private lemma detList_eq_det (n : ℕ) (M : List (List ℤ)) :
    detList n M = (toMat n M).det := by
  let g : List ℕ × Bool → ℤ := fun ps =>
    (if ps.2 = true then (-1 : ℤ) else 1) *
      ∏ i : Fin n, getEntry M ((ps.1[i.val]?).getD 0) i.val
  have hfold : ∀ (L : List (List ℕ × Bool)) (init : ℤ),
      L.foldl (fun acc ps =>
        let term := (List.range n).foldl (fun prod i => prod * getEntry M ((ps.1[i]?).getD 0) i) 1
        if ps.2 = true then acc - term else acc + term) init =
      init + (L.map g).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons ps rest ih =>
      intro init
      rw [List.foldl_cons, ih, foldl_mul_range, one_mul, List.map_cons, List.sum_cons]
      dsimp only [g]
      cases ps.2 <;> simp <;> ring
  rw [detList, hfold, zero_add, Matrix.det_apply']
  obtain ⟨hnd, hfwd, hbwd⟩ := signedPerms_equiv n
  have hsum_eq : ((signedPerms n).map g).sum =
      ∑ ps ∈ (signedPerms n).toFinset, g ps := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum_eq]
  refine Finset.sum_bij'
    (fun ps hps => (hfwd ps (List.mem_toFinset.mp hps)).choose)
    (fun σ _ => (List.ofFn (fun k : Fin n => (σ k).val), decide (Equiv.Perm.sign σ = -1)))
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ _; exact List.mem_toFinset.mpr (hbwd σ)
  · rintro ⟨l, b⟩ hps
    have hspec := (hfwd (l, b) (List.mem_toFinset.mp hps)).choose_spec
    apply Prod.ext
    · exact hspec.1.symm
    · dsimp only
      have hs := hspec.2
      cases b
      · simp at hs; rw [← hs]; decide
      · simp at hs; rw [← hs]; decide
  · intro σ _
    have hmem : (List.ofFn (fun k : Fin n => (σ k).val), decide (Equiv.Perm.sign σ = -1)) ∈
        signedPerms n := hbwd σ
    have hspec := (hfwd _ hmem).choose_spec
    ext k
    have hget := congrArg (fun L => L[k.val]?) hspec.1
    simp only [List.getElem?_ofFn, dif_pos k.isLt, Option.some.injEq] at hget
    exact hget.symm
  · intro ps hps
    have hspec := (hfwd ps (List.mem_toFinset.mp hps)).choose_spec
    set σ := (hfwd ps (List.mem_toFinset.mp hps)).choose
    dsimp only [g]
    have hsgn : (if ps.2 = true then (-1 : ℤ) else 1) = (Equiv.Perm.sign σ : ℤ) := by
      rw [← hspec.2]
      cases ps.2 <;> simp
    rw [hsgn]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hget : (ps.1[i.val]?).getD 0 = (σ i).val := by
      rw [hspec.1, List.getElem?_ofFn, dif_pos i.isLt]; rfl
    rw [hget]
    rfl

private lemma toMat_blockDiagMat {n s r : ℕ} (hsr : s + r = n) (U : List (List ℤ)) (i j : Fin n) :
    toMat n (blockDiagMat s r U) i j =
      if i.val < s then (if i.val = j.val then (1 : ℤ) else 0)
      else if j.val < s then 0 else getEntry U (i.val - s) (j.val - s) := by
  have hi : i.val < s + r := by omega
  have hj : j.val < s + r := by omega
  simp only [toMat, blockDiagMat, getEntry, getInt, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]

private lemma toMat_blockDiagZero {n s r : ℕ} (hsr : s + r = n) (i j : Fin n) :
    toMat n (blockDiagZero s r) i j =
      if i.val < s then (if i.val = j.val then (1 : ℤ) else 0) else 0 := by
  have hi : i.val < s + r := by omega
  have hj : j.val < s + r := by omega
  simp only [toMat, blockDiagZero, getEntry, getInt, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]

private lemma det_toMat_blockDiagMat {n s r : ℕ} (hsr : s + r = n) (U : Matrix (Fin r) (Fin r) ℤ) :
    (toMat n (blockDiagMat s r (ofMat U))).det = U.det := by
  let D := toMat n (blockDiagMat s r (ofMat U))
  let e : Fin s ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr hsr)
  have hre : D.det = (D.submatrix e e).det := (Matrix.det_reindex_self e.symm D).symm
  rw [hre]
  have hblock : D.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin s) (Fin s) ℤ) 0 0 U := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, D]
        rw [toMat_blockDiagMat hsr]
        have hi : (e (Sum.inl i)).val = i.val := by simp [e]
        have hj : (e (Sum.inl j)).val = j.val := by simp [e]
        rw [hi, hj, if_pos i.isLt]
        by_cases hij : i = j
        · subst hij; simp
        · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          simp [hij, hv]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, D]
        rw [toMat_blockDiagMat hsr]
        have hi : (e (Sum.inl i)).val = i.val := by simp [e]
        have hj : (e (Sum.inr j)).val = s + j.val := by simp [e]
        rw [hi, hj, if_pos i.isLt, if_neg (by omega)]
    | inr i =>
      cases b with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, D]
        rw [toMat_blockDiagMat hsr]
        have hi : (e (Sum.inr i)).val = s + i.val := by simp [e]
        have hj : (e (Sum.inl j)).val = j.val := by simp [e]
        rw [hi, hj, if_neg (by omega), if_pos j.isLt]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, D]
        rw [toMat_blockDiagMat hsr]
        have hi : (e (Sum.inr i)).val = s + i.val := by simp [e]
        have hj : (e (Sum.inr j)).val = s + j.val := by simp [e]
        rw [hi, hj, if_neg (by omega), if_neg (by omega)]
        have hi' : s + i.val - s = i.val := by omega
        have hj' : s + j.val - s = j.val := by omega
        rw [hi', hj']
        exact congrFun (congrFun (toMat_ofMat U) i) j
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-! ### Part 2: Elementary surjectivity of `SL_r(ℤ) → SL_r(ZMod N)` -/

/-- Coprime-shift lemma: if `gcd(a₀, ..., a_{r+1}, N) = 1` with `N > 0`, we can shift `a` by
multiples of `N` to make `gcd(b₀, ..., b_{r+1}) = 1`. -/
private lemma exists_coprime_column_shift {r : ℕ} (a : Fin (r + 2) → ℤ) {N : ℕ} (_hN : 0 < N)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (N : ℤ) → ∃ i : Fin (r + 2), ¬ ((p : ℤ) ∣ a i)) :
    ∃ b : Fin (r + 2) → ℤ,
      (∀ i, (N : ℤ) ∣ b i - a i) ∧
      ∀ p : ℕ, p.Prime → ∃ i : Fin (r + 2), ¬ ((p : ℤ) ∣ b i) := by
  classical
  let g : ℕ := (Finset.univ.erase (0 : Fin (r + 2))).gcd fun i => (a i).natAbs
  by_cases hg0 : g = 0
  · -- All entries i ≠ 0 are 0, so every prime dividing N does not divide a 0!
    let b : Fin (r + 2) → ℤ := fun i => if i = 1 then a 1 + (N : ℤ) else a i
    refine ⟨b, fun i => ?_, fun p hp => ?_⟩
    · dsimp only [b]; split_ifs with hi
      · subst hi; exact ⟨1, by ring⟩
      · simp
    · by_cases hpN : (p : ℤ) ∣ (N : ℤ)
      · obtain ⟨i, hi⟩ := hcop p hp hpN
        have hi0 : i = 0 := by
          by_contra hne
          have hmem : i ∈ Finset.univ.erase (0 : Fin (r + 2)) := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
          have hd : g ∣ (a i).natAbs := Finset.gcd_dvd hmem
          rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
          exact hi (hd ▸ dvd_zero _)
        subst hi0
        exact ⟨0, by simpa [b] using hi⟩
      · refine ⟨1, ?_⟩
        have ha1 : a 1 = 0 := by
          have hmem : (1 : Fin (r + 2)) ∈ Finset.univ.erase 0 :=
            Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩
          have hd : g ∣ (a 1).natAbs := Finset.gcd_dvd hmem
          rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
          exact hd
        simpa [b, ha1] using hpN
  · -- g > 0: set P = product of primes dividing g that do not divide a 0, shift a 0 by N * P!
    let P : ℕ := ∏ p ∈ g.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ a 0)), p
    let b : Fin (r + 2) → ℤ := fun i => if i = 0 then a 0 + (N : ℤ) * (P : ℤ) else a i
    refine ⟨b, fun i => ?_, fun p hp => ?_⟩
    · dsimp only [b]; split_ifs with hi
      · subst hi; exact ⟨(P : ℤ), by ring⟩
      · simp
    · by_cases hpg : p ∣ g
      · refine ⟨0, ?_⟩
        simp only [b, ↓reduceIte]
        by_cases hpa0 : (p : ℤ) ∣ a 0
        · -- p ∣ a 0 and p ∣ g => p ∤ N (by hcop) and p ∤ P (not in filtered primeFactors)
          have hpN : ¬ (p : ℤ) ∣ (N : ℤ) := by
            intro hpN
            obtain ⟨i, hi⟩ := hcop p hp hpN
            by_cases hi0 : i = 0
            · exact hi (hi0 ▸ hpa0)
            · have hmem : i ∈ Finset.univ.erase (0 : Fin (r + 2)) :=
                Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
              have hd : p ∣ (a i).natAbs := hpg.trans (Finset.gcd_dvd hmem)
              exact hi (Int.natCast_dvd.mpr hd)
          have hpP : ¬ (p : ℤ) ∣ (P : ℤ) := by
            rw [Int.natCast_dvd_natCast]
            intro hdiv
            obtain ⟨q, hq_mem, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
            have hq_filt := Finset.mem_filter.mp hq_mem
            have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_filt.1
            have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
            exact hq_filt.2 (heq ▸ hpa0)
          intro hsum
          have hmul : (p : ℤ) ∣ (N : ℤ) * (P : ℤ) := (dvd_add_right hpa0).mp hsum
          rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hmul with h | h
          · exact hpN h
          · exact hpP h
        · -- p ∤ a 0 and p ∣ g => p ∣ P => p ∣ N * P => p ∤ a 0 + N * P
          have hp_mem : p ∈ g.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ a 0)) :=
            Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpg, hg0⟩, hpa0⟩
          have hpP : (p : ℤ) ∣ (P : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hp_mem)
          have hpNP : (p : ℤ) ∣ (N : ℤ) * (P : ℤ) := dvd_mul_of_dvd_right hpP _
          intro hsum
          exact hpa0 ((dvd_add_left hpNP).mp hsum)
      · -- p ∤ g => some i ≠ 0 has p ∤ a i
        by_contra hall
        push Not at hall
        apply hpg
        refine Finset.dvd_gcd fun i hi => ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hbi := hall i
        simp only [b, if_neg hi0] at hbi
        exact Int.natCast_dvd.mp hbi

/-- Euclidean `SL`-reduction: any unimodular column `b : Fin (r + 2) → ℤ` can be mapped to `e₀`
by an integer matrix `E` with `E.det = 1`. -/
private lemma exists_sl_mulVec_e0 {r : ℕ} (b : Fin (r + 2) → ℤ)
    (hcop : ∀ p : ℕ, p.Prime → ∃ i : Fin (r + 2), ¬ ((p : ℤ) ∣ b i)) :
    ∃ E : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ,
      E.det = 1 ∧ E *ᵥ b = Pi.single 0 1 := by
  classical
  -- Induct on the L1 norm ∑ i, (b i).natAbs
  suffices h : ∀ (S : ℕ) (b : Fin (r + 2) → ℤ),
      (∑ i : Fin (r + 2), (b i).natAbs) = S →
      (∀ p : ℕ, p.Prime → ∃ i : Fin (r + 2), ¬ ((p : ℤ) ∣ b i)) →
      ∃ E : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ, E.det = 1 ∧ E *ᵥ b = Pi.single 0 1 by
    exact h _ b rfl hcop
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro b hS hcop
    by_cases htwo : ∃ i j : Fin (r + 2), i ≠ j ∧ b i ≠ 0 ∧ b j ≠ 0
    · -- Pick i ≠ j with 0 < |b i| ≤ |b j| and apply a transvection reducing |b j|!
      rcases htwo with ⟨i₀, j₀, hne₀, hi₀, hj₀⟩
      obtain ⟨i, j, hne, hi, hj, hle⟩ :
          ∃ i j : Fin (r + 2), i ≠ j ∧ b i ≠ 0 ∧ b j ≠ 0 ∧ (b i).natAbs ≤ (b j).natAbs := by
        by_cases h : (b i₀).natAbs ≤ (b j₀).natAbs
        · exact ⟨i₀, j₀, hne₀, hi₀, hj₀, h⟩
        · exact ⟨j₀, i₀, hne₀.symm, hj₀, hi₀, le_of_not_ge h⟩
      let q : ℤ := if (0 < b j ↔ 0 < b i) then -1 else 1
      let T : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := Matrix.transvection j i q
      have hT_det : T.det = 1 := Matrix.det_transvection_of_ne j i hne.symm q
      let b' : Fin (r + 2) → ℤ := T *ᵥ b
      have hb'_j : b' j = b j + q * b i := by
        simp [b', T, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, zero_mul]
      have hb'_ne : ∀ a : Fin (r + 2), a ≠ j → b' a = b a := by
        intro a ha
        simp [b', T, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.mulVec, dotProduct, ha.symm]
      have hdec : (b' j).natAbs < (b j).natAbs := by
        rw [hb'_j]
        dsimp only [q]
        have hi_pos : 0 < (b i).natAbs := Int.natAbs_pos.mpr hi
        by_cases hbj : 0 < b j <;> by_cases hbi : 0 < b i
        · simp [hbj, hbi]; omega
        · have : b i < 0 := lt_of_le_of_ne (not_lt.mp hbi) hi
          simp [hbj, hbi]; omega
        · have : b j < 0 := lt_of_le_of_ne (not_lt.mp hbj) hj
          simp [hbj, hbi]; omega
        · have : b i < 0 := lt_of_le_of_ne (not_lt.mp hbi) hi
          have : b j < 0 := lt_of_le_of_ne (not_lt.mp hbj) hj
          simp [hbj, hbi]; omega
      have hS' : (∑ a : Fin (r + 2), (b' a).natAbs) < S := by
        rw [← hS]
        refine Finset.sum_lt_sum (fun a _ => ?_) ⟨j, Finset.mem_univ j, hdec⟩
        by_cases ha : a = j
        · exact ha ▸ hdec.le
        · rw [hb'_ne a ha]
      have hcop' : ∀ p : ℕ, p.Prime → ∃ a : Fin (r + 2), ¬ ((p : ℤ) ∣ b' a) := by
        intro p hp
        obtain ⟨a, ha⟩ := hcop p hp
        by_cases haj : a = j
        · rw [haj] at ha
          by_cases hpi : (p : ℤ) ∣ b i
          · refine ⟨j, fun hd => ha ?_⟩
            rw [hb'_j] at hd
            exact (dvd_add_left (dvd_mul_of_dvd_right hpi q)).mp hd
          · exact ⟨i, by rwa [hb'_ne i hne]⟩
        · exact ⟨a, by rwa [hb'_ne a haj]⟩
      obtain ⟨E₁, hE₁_det, hE₁_mul⟩ := ih _ hS' b' rfl hcop'
      refine ⟨E₁ * T, by rw [Matrix.det_mul, hE₁_det, hT_det, mul_one], ?_⟩
      rw [← Matrix.mulVec_mulVec]; exact hE₁_mul
    · -- At most one nonzero entry! Since hcop holds, that entry must be ±1!
      push Not at htwo
      have hex_nz : ∃ i₀ : Fin (r + 2), b i₀ ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := hcop 2 Nat.prime_two
        exact ⟨i₀, fun h0 => hi₀ (h0 ▸ dvd_zero _)⟩
      rcases hex_nz with ⟨i₀, hi₀⟩
      have hother : ∀ j : Fin (r + 2), j ≠ i₀ → b j = 0 := fun j hj =>
        htwo i₀ j hj.symm hi₀
      have hunit : (b i₀).natAbs = 1 := by
        by_contra hne1
        have hpos : 0 < (b i₀).natAbs := Int.natAbs_pos.mpr hi₀
        have hgt1 : 1 < (b i₀).natAbs := by omega
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : (b i₀).natAbs ≠ 1)
        obtain ⟨j, hj⟩ := hcop p hp
        by_cases hji : j = i₀
        · exact hj (hji ▸ Int.natCast_dvd.mpr hpd)
        · exact hj ((hother j hji) ▸ dvd_zero _)
      -- Helper: SL swap of two distinct coordinates (i, j): sends e_j to e_i and e_i to -e_j
      let swapSL (i j : Fin (r + 2)) : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
        Matrix.transvection i j 1 * Matrix.transvection j i (-1) * Matrix.transvection i j 1
      have hswap_det : ∀ i j : Fin (r + 2), i ≠ j → (swapSL i j).det = 1 := fun i j hij => by
        simp only [swapSL, Matrix.det_mul, Matrix.det_transvection_of_ne i j hij,
          Matrix.det_transvection_of_ne j i hij.symm, mul_one]
      have hswap_apply : ∀ (i j : Fin (r + 2)) (hij : i ≠ j) (x : Fin (r + 2) → ℤ),
          (swapSL i j *ᵥ x) i = x j ∧ (swapSL i j *ᵥ x) j = -x i ∧
            ∀ k, k ≠ i → k ≠ j → (swapSL i j *ᵥ x) k = x k := by
        intro i j hij x
        have hstep : ∀ (a b : Fin (r + 2)) (c : ℤ) (y : Fin (r + 2) → ℤ),
            (Matrix.transvection a b c *ᵥ y) a = y a + c * y b ∧
            ∀ k, k ≠ a → (Matrix.transvection a b c *ᵥ y) k = y k := fun a b c y =>
          ⟨by rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec]
              simp [Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, zero_mul],
           fun k hk => by
              rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec]
              simp [Matrix.mulVec, dotProduct, hk.symm]⟩
        dsimp only [swapSL]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        let y1 := Matrix.transvection i j 1 *ᵥ x
        let y2 := Matrix.transvection j i (-1) *ᵥ y1
        have hy1 := hstep i j 1 x
        have hy2 := hstep j i (-1) y1
        have hy3 := hstep i j 1 y2
        refine ⟨?_, ?_, fun k hki hkj => ?_⟩
        · change (Matrix.transvection i j 1 *ᵥ y2) i = x j
          rw [hy3.1]
          change (Matrix.transvection j i (-1) *ᵥ y1) i + 1 * (Matrix.transvection j i (-1) *ᵥ y1) j = x j
          rw [hy2.2 i hij, hy2.1]
          change (Matrix.transvection i j 1 *ᵥ x) i + 1 * ((Matrix.transvection i j 1 *ᵥ x) j + -1 * (Matrix.transvection i j 1 *ᵥ x) i) = x j
          rw [hy1.1, hy1.2 j hij.symm]; ring
        · change (Matrix.transvection i j 1 *ᵥ y2) j = -x i
          rw [hy3.2 j hij.symm]
          change (Matrix.transvection j i (-1) *ᵥ y1) j = -x i
          rw [hy2.1]
          change (Matrix.transvection i j 1 *ᵥ x) j + -1 * (Matrix.transvection i j 1 *ᵥ x) i = -x i
          rw [hy1.1, hy1.2 j hij.symm]; ring
        · change (Matrix.transvection i j 1 *ᵥ y2) k = x k
          rw [hy3.2 k hki]
          change (Matrix.transvection j i (-1) *ᵥ y1) k = x k
          rw [hy2.2 k hkj]
          exact hy1.2 k hki
      -- First move the nonzero entry to index 0
      obtain ⟨E₁, hE₁_det, hE₁_0, hE₁_other⟩ :
          ∃ E₁ : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ,
            E₁.det = 1 ∧ ((E₁ *ᵥ b) 0 = 1 ∨ (E₁ *ᵥ b) 0 = -1) ∧
            ∀ j : Fin (r + 2), j ≠ 0 → (E₁ *ᵥ b) j = 0 := by
        have hpm : b i₀ = 1 ∨ b i₀ = -1 := Int.natAbs_eq_iff.mp hunit
        by_cases hi0 : i₀ = 0
        · subst hi0
          exact ⟨1, Matrix.det_one, by simpa using hpm, fun j hj => by simpa using hother j hj⟩
        · refine ⟨swapSL 0 i₀, hswap_det 0 i₀ (Ne.symm hi0), ?_, ?_⟩
          · have hs := hswap_apply 0 i₀ (Ne.symm hi0) b
            rw [hs.1]; exact hpm
          · intro j hj
            have hs := hswap_apply 0 i₀ (Ne.symm hi0) b
            by_cases hji : j = i₀
            · rw [hji, hs.2.1, hother 0 (Ne.symm hi0), neg_zero]
            · rw [hs.2.2 j hj hji, hother j hji]
      -- If (E₁ *ᵥ b) 0 = -1, apply (swapSL 0 1) * (swapSL 0 1) which negates coords 0 and 1!
      have h01 : (0 : Fin (r + 2)) ≠ 1 := by simp
      rcases hE₁_0 with h1 | hm1
      · refine ⟨E₁, hE₁_det, ?_⟩
        funext j
        by_cases hj : j = 0
        · subst hj; simpa using h1
        · simpa [Pi.single_apply, hj] using hE₁_other j hj
      · let S2 := swapSL 0 1 * swapSL 0 1
        refine ⟨S2 * E₁, by simp [S2, Matrix.det_mul, hswap_det 0 1 h01, hE₁_det], ?_⟩
        rw [← Matrix.mulVec_mulVec]
        set y := E₁ *ᵥ b
        dsimp only [S2]
        rw [← Matrix.mulVec_mulVec]
        have h1 := hswap_apply 0 1 h01 y
        have h2 := hswap_apply 0 1 h01 (swapSL 0 1 *ᵥ y)
        funext j
        by_cases hj0 : j = 0
        · subst hj0; rw [h2.1, h1.2.1, hm1]; simp
        · by_cases hj1 : j = 1
          · subst hj1; rw [h2.2.1, h1.1, hE₁_other 1 h01.symm, neg_zero]; simp
          · rw [h2.2.2 j hj0 hj1, h1.2.2 j hj0 hj1, hE₁_other j hj0]; simp [hj0]

/-- Determinant congruence modulo `N`: if `A ≡ B (mod N)`, then `A.det ≡ B.det (mod N)`. -/
private lemma det_congr_mod {r : ℕ} {N : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ)
    (h : ∀ i j, (N : ℤ) ∣ A i j - B i j) : (N : ℤ) ∣ A.det - B.det := by
  let f : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  have hmap : A.map f = B.map f := by
    ext i j
    simp only [Matrix.map_apply, f, eq_intCast]
    have hd : (N : ℤ) ∣ A i j - B i j := h i j
    have hz : ((A i j - B i j : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hd
    rw [Int.cast_sub, sub_eq_zero] at hz
    exact hz
  have hdet : ((A.det - B.det : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    change f A.det = f B.det
    rw [RingHom.map_det f A, RingHom.map_det f B]
    exact congrArg Matrix.det hmap
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hdet

/-- Matrix product congruence modulo `N`. -/
private lemma mul_congr_mod {a b c : ℕ} {N : ℕ}
    (A₁ A₂ : Matrix (Fin a) (Fin b) ℤ) (B₁ B₂ : Matrix (Fin b) (Fin c) ℤ)
    (hA : ∀ i k, (N : ℤ) ∣ A₁ i k - A₂ i k) (hB : ∀ k j, (N : ℤ) ∣ B₁ k j - B₂ k j) :
    ∀ i j, (N : ℤ) ∣ (A₁ * B₁) i j - (A₂ * B₂) i j := by
  intro i j
  simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  have heq : A₁ i k * B₁ k j - A₂ i k * B₂ k j =
      (A₁ i k - A₂ i k) * B₁ k j + A₂ i k * (B₁ k j - B₂ k j) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left (hA i k) _) (dvd_mul_of_dvd_right (hB k j) _)

/-- Surjectivity of `SL_r(ℤ) → SL_r(ZMod N)` for every `r` and `N > 0`. -/
private lemma sl_surj_zmod : ∀ (r : ℕ) {N : ℕ}, 0 < N →
    ∀ U₀ : Matrix (Fin r) (Fin r) ℤ, (N : ℤ) ∣ U₀.det - 1 →
      ∃ U : Matrix (Fin r) (Fin r) ℤ, U.det = 1 ∧ ∀ i j, (N : ℤ) ∣ U i j - U₀ i j := by
  intro r
  induction r with
  | zero =>
    intro N _ U₀ _
    exact ⟨U₀, by simp, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro N hN U₀ hdet
    cases r with
    | zero =>
      refine ⟨1, Matrix.det_one, fun i j => ?_⟩
      fin_cases i; fin_cases j
      have h1 : U₀.det = U₀ 0 0 := by simp
      rw [h1] at hdet
      simpa using dvd_neg.mpr hdet
    | succ r =>
      -- Dimension is r + 2 ≥ 2!
      -- Step 1: col 0 of U₀ is coprime to N
      have hcop0 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (N : ℤ) →
          ∃ i : Fin (r + 2), ¬ ((p : ℤ) ∣ U₀ i 0) := by
        intro p hp hpN
        by_contra hall
        push Not at hall
        have hp_det : (p : ℤ) ∣ U₀.det := by
          rw [Matrix.det_apply']
          refine Finset.dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
          exact dvd_trans (hall (σ 0)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ 0))
        have hp1 : (p : ℤ) ∣ 1 := by
          have hsub : (p : ℤ) ∣ U₀.det - 1 := hpN.trans hdet
          have := dvd_sub hp_det hsub
          simpa using this
        have hle := Int.le_of_dvd zero_lt_one hp1
        have := hp.two_le
        omega
      -- Step 2: shift col 0 of U₀ by multiples of N to a unimodular column b
      obtain ⟨b, hb_congr, hb_cop⟩ := exists_coprime_column_shift (fun i => U₀ i 0) hN hcop0
      let U₁ : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := fun i j => if j = 0 then b i else U₀ i j
      have hU₁_congr : ∀ i j, (N : ℤ) ∣ U₁ i j - U₀ i j := fun i j => by
        dsimp only [U₁]; split_ifs with hj
        · subst hj; exact hb_congr i
        · simp
      have hU₁_det : (N : ℤ) ∣ U₁.det - 1 := by
        have h1 := det_congr_mod U₁ U₀ hU₁_congr
        have := dvd_add h1 hdet
        simpa using this
      -- Step 3: find E ∈ SL with E *ᵥ b = e₀
      obtain ⟨E, hE_det, hEb⟩ := exists_sl_mulVec_e0 b hb_cop
      let M₁ : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := E * U₁
      have hM₁_col0 : ∀ i : Fin (r + 2), M₁ i 0 = if i = 0 then 1 else 0 := by
        intro i
        have h := congrFun hEb i
        have hcol : M₁ i 0 = (E *ᵥ b) i := by
          dsimp only [M₁]
          rw [Matrix.mul_apply]
          simp only [U₁, ↓reduceIte]
          rfl
        rw [hcol, h, Pi.single_apply]
      -- Step 4: clear row 0 entries j ≠ 0 by right-multiplying with upper-triangular T (det = 1)
      let T : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := fun i j =>
        if i = j then 1 else if i = 0 then -M₁ 0 j else 0
      have hT_det : T.det = 1 := by
        have htri : T.BlockTriangular id := by
          intro i j hij
          have hne : i ≠ j := ne_of_gt hij
          have hi0 : i ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hij
          simp [T, hne, hi0]
        rw [Matrix.det_of_isUpperTriangular htri]
        refine Finset.prod_eq_one fun i _ => by simp [T]
      let M₂ : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := M₁ * T
      have hM₂_col0 : ∀ i : Fin (r + 2), M₂ i 0 = if i = 0 then 1 else 0 := by
        intro i
        dsimp only [M₂]
        rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (r + 2))]
        · simp [T, hM₁_col0 i]
        · intro k _ hk; simp [T, hk]
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      have hM₂_row0 : ∀ j : Fin (r + 2), M₂ 0 j = if j = 0 then 1 else 0 := by
        intro j
        by_cases hj : j = 0
        · subst hj; exact hM₂_col0 0
        · rw [if_neg hj]
          dsimp only [M₂]
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_add (0 : Fin (r + 2)) j (by exact Ne.symm hj)
            (fun k _ ⟨hk0, hkj⟩ => by simp [T, hk0, hkj])
            (fun h => absurd (Finset.mem_univ _) h)
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [T, Ne.symm hj, hM₁_col0 0]
      -- Step 5: extract (r+1)×(r+1) minor W₀ and show W₀.det = M₂.det ≡ 1 (mod N)
      let W₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := fun i j => M₂ i.succ j.succ
      have hW₀_det_eq : W₀.det = M₂.det := by
        symm
        rw [Matrix.det_succ_column_zero]
        rw [Finset.sum_eq_single (0 : Fin (r + 2))]
        · simp only [Fin.val_zero, pow_zero, one_mul, hM₂_col0 0, ↓reduceIte, one_mul]
          congr 1
        · intro i _ hi
          rw [hM₂_col0 i, if_neg hi, mul_zero, zero_mul]
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      have hW₀_det : (N : ℤ) ∣ W₀.det - 1 := by
        rw [hW₀_det_eq]
        have hM₂_det : M₂.det = U₁.det := by
          simp [M₂, M₁, Matrix.det_mul, hE_det, hT_det]
        rw [hM₂_det]; exact hU₁_det
      -- Step 6: lift W₀ to W ∈ SL_{r+1}(ℤ) via IH
      obtain ⟨W, hW_det, hW_congr⟩ := ih hN W₀ hW₀_det
      let M₃ : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ :=
        Fin.cases (fun j => if j = 0 then 1 else 0)
          (fun i => Fin.cases 0 (fun j => W i j))
      have hM₃_det : M₃.det = 1 := by
        rw [Matrix.det_succ_column_zero]
        rw [Finset.sum_eq_single (0 : Fin (r + 2))]
        · simp only [Fin.val_zero, pow_zero, one_mul]
          have h00 : M₃ 0 0 = 1 := rfl
          rw [h00, one_mul, Fin.succAbove_zero]
          have hsub : M₃.submatrix Fin.succ Fin.succ = W := by ext i j; rfl
          rw [hsub, hW_det]
        · intro i _ hi
          cases i using Fin.cases with
          | zero => exact absurd rfl hi
          | succ i' =>
            have h0 : M₃ i'.succ 0 = 0 := rfl
            rw [h0, mul_zero, zero_mul]
        · intro hnm; exact absurd (Finset.mem_univ _) hnm
      have hM₃_congr : ∀ i j, (N : ℤ) ∣ M₃ i j - M₂ i j := by
        intro i j
        cases i using Fin.cases with
        | zero =>
          have h1 : M₃ 0 j = if j = 0 then 1 else 0 := rfl
          rw [h1, hM₂_row0 j, sub_self]; exact dvd_zero _
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            have h1 : M₃ i'.succ 0 = 0 := rfl
            rw [h1, hM₂_col0 i'.succ, if_neg (Fin.succ_ne_zero i'), sub_self]; exact dvd_zero _
          | succ j' =>
            exact hW_congr i' j'
      -- Step 7: conjugate back via E.adjugate and T.adjugate!
      let U : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := E.adjugate * M₃ * T.adjugate
      have hEadj_det : E.adjugate.det = 1 := by rw [Matrix.det_adjugate, hE_det, one_pow]
      have hTadj_det : T.adjugate.det = 1 := by rw [Matrix.det_adjugate, hT_det, one_pow]
      have hEadj_mul : E.adjugate * E = 1 := by rw [Matrix.adjugate_mul, hE_det, one_smul]
      have hT_mul_adj : T * T.adjugate = 1 := by rw [Matrix.mul_adjugate, hT_det, one_smul]
      refine ⟨U, by simp [U, Matrix.det_mul, hEadj_det, hM₃_det, hTadj_det], fun i j => ?_⟩
      have hU_M₂ : E.adjugate * M₂ * T.adjugate = U₁ := by
        dsimp only [M₂, M₁]
        calc E.adjugate * (E * U₁ * T) * T.adjugate
            = (E.adjugate * E) * U₁ * (T * T.adjugate) := by simp [Matrix.mul_assoc]
          _ = U₁ := by rw [hEadj_mul, hT_mul_adj, Matrix.one_mul, Matrix.mul_one]
      have h1 : ∀ a b, (N : ℤ) ∣ (E.adjugate * M₃) a b - (E.adjugate * M₂) a b :=
        mul_congr_mod E.adjugate E.adjugate M₃ M₂ (fun _ _ => by simp) hM₃_congr
      have h2 : ∀ a b, (N : ℤ) ∣ U a b - U₁ a b := by
        rw [← hU_M₂]
        exact mul_congr_mod _ _ T.adjugate T.adjugate h1 (fun _ _ => by simp)
      have h3 := dvd_add (h2 i j) (hU₁_congr i j)
      simpa using h3

/-- Surjectivity onto `{Ū ∈ M_r(ZMod N) | det Ū = ±1}`: any matrix `U₀` with `det U₀ ≡ ±1 (mod N)`
lifts to an integer matrix `U` with `U.det = ±1` and `U ≡ U₀ (mod N)`. -/
private lemma exists_gl_lift_of_det_pm_one {r N : ℕ} (hN : 0 < N) (U₀ : Matrix (Fin r) (Fin r) ℤ)
    (hdet : (N : ℤ) ∣ U₀.det - 1 ∨ (N : ℤ) ∣ U₀.det + 1) :
    ∃ U : Matrix (Fin r) (Fin r) ℤ,
      (U.det = 1 ∨ U.det = -1) ∧ ∀ i j, (N : ℤ) ∣ U i j - U₀ i j := by
  rcases hdet with h1 | hm1
  · obtain ⟨U, hU, hc⟩ := sl_surj_zmod r hN U₀ h1
    exact ⟨U, Or.inl hU, hc⟩
  · cases r with
    | zero => exact ⟨U₀, Or.inl (by simp), fun i => Fin.elim0 i⟩
    | succ r =>
      let U₀' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := U₀.updateRow 0 (-U₀ 0)
      have hdet' : U₀'.det = -U₀.det := by
        have h := Matrix.det_updateRow_smul U₀ (0 : Fin (r + 1)) (-1 : ℤ) (U₀ 0)
        have heq : U₀.updateRow 0 (U₀ 0) = U₀ := Matrix.updateRow_eq_self U₀ 0
        rw [heq] at h
        simpa [U₀'] using h
      have h1' : (N : ℤ) ∣ U₀'.det - 1 := by
        rw [hdet']
        have := dvd_neg.mpr hm1
        have heq : -(U₀.det + 1) = -U₀.det - 1 := by ring
        rwa [heq] at this
      obtain ⟨V, hV_det, hV_congr⟩ := sl_surj_zmod (r + 1) hN U₀' h1'
      let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := V.updateRow 0 (-V 0)
      have hU_det : U.det = -1 := by
        have h := Matrix.det_updateRow_smul V (0 : Fin (r + 1)) (-1 : ℤ) (V 0)
        rw [Matrix.updateRow_eq_self V 0, hV_det] at h
        simpa [U] using h
      refine ⟨U, Or.inr hU_det, fun i j => ?_⟩
      by_cases hi : i = 0
      · subst hi
        have hc := hV_congr 0 j
        simp only [U₀', Matrix.updateRow_self, Pi.neg_apply] at hc
        have hneg := dvd_neg.mpr hc
        have heq : -(V 0 j - -U₀ 0 j) = U 0 j - U₀ 0 j := by
          simp only [U, Matrix.updateRow_self, Pi.neg_apply]; ring
        rwa [heq] at hneg
      · have hc := hV_congr i j
        simp only [U, U₀', Matrix.updateRow_ne hi] at hc ⊢
        exact hc

/-! ### Part 3: Root datum lattice decomposition and integral basis existence -/

private def ofInt {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ := fun i => (v i : ℚ)

private lemma ofInt_injective {n : ℕ} : Function.Injective (ofInt (n := n)) := by
  intro u v h
  funext i
  exact Int.cast_injective (congrFun h i)

private lemma ofInt_dotProduct {n : ℕ} (u v : Fin n → ℤ) :
    ofInt u ⬝ᵥ ofInt v = ((u ⬝ᵥ v : ℤ) : ℚ) := by
  simp [dotProduct, ofInt]

private lemma ofInt_sub_smul {n : ℕ} (u v : Fin n → ℤ) (c : ℤ) :
    ofInt (u - c • v) = ofInt u - (c : ℚ) • ofInt v := by
  funext i; simp [ofInt]

private lemma vecs_finite (n : ℕ) (L : List (List ℤ)) : (vecs n L).Finite := by
  have hsub : vecs n L ⊆ Set.range (fun l : {l // l ∈ L} => toVec n l.val) := by
    intro v hv
    rcases hv with ⟨l, hl, hlen, hget⟩
    refine ⟨⟨l, hl⟩, ?_⟩
    funext i
    simp [toVec, getInt, hget i]
  exact (Set.finite_range _).subset hsub

private lemma isRootDatum_dual {n : ℕ} {L_R L_C : List (List ℤ)}
    (h : IsRootDatum (n, L_R, L_C)) : IsRootDatum (n, L_C, L_R) := by
  classical
  rcases h with ⟨c, hbij, h2, hR, hC⟩
  let R := vecs n L_R
  let C := vecs n L_C
  let e : R ≃ C := hbij.equiv c
  let c' : (Fin n → ℤ) → (Fin n → ℤ) := fun y => if hy : y ∈ C then (e.symm ⟨y, hy⟩).val else 0
  have hc'_mem : ∀ y (hy : y ∈ C), c' y ∈ R := fun y hy => by
    simp only [c', dif_pos hy]; exact (e.symm ⟨y, hy⟩).2
  have hc'_c : ∀ x (hx : x ∈ R), c' (c x) = x := fun x hx => by
    have hcx : c x ∈ C := hbij.1 hx
    simp only [c', dif_pos hcx]
    have h1 : (⟨c x, hcx⟩ : C) = e ⟨x, hx⟩ := rfl
    rw [h1, e.symm_apply_apply]
  have hc_c' : ∀ y (hy : y ∈ C), c (c' y) = y := fun y hy => by
    simp only [c', dif_pos hy]
    have h1 := e.apply_symm_apply ⟨y, hy⟩
    exact congrArg Subtype.val h1
  refine ⟨c', ?_, ?_, ?_, ?_⟩
  · refine ⟨fun y hy => hc'_mem y hy, fun y₁ hy₁ y₂ hy₂ heq => ?_, fun x hx => ?_⟩
    · rw [← hc_c' y₁ hy₁, ← hc_c' y₂ hy₂, heq]
    · exact ⟨c x, hbij.1 hx, hc'_c x hx⟩
  · intro γ hγ
    have hα : c' γ ∈ R := hc'_mem γ hγ
    have h1 := h2 (c' γ) hα
    rw [hc_c' γ hγ, dotProduct_comm] at h1
    exact h1
  · intro γ hγ δ hδ
    have hα : c' γ ∈ R := hc'_mem γ hγ
    have hβ : c' δ ∈ R := hc'_mem δ hδ
    have h1 := hC (c' γ) hα (c' δ) hβ
    rw [hc_c' γ hγ, hc_c' δ hδ, dotProduct_comm (c' γ) δ] at h1
    exact h1
  · intro γ hγ δ hδ
    have hα : c' γ ∈ R := hc'_mem γ hγ
    have hβ : c' δ ∈ R := hc'_mem δ hδ
    have h1 := hR (c' γ) hα (c' δ) hβ
    rw [hc_c' γ hγ, dotProduct_comm (c' δ) γ] at h1
    exact h1

private def orthSubmodule {n : ℕ} (S : Set (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) where
  carrier := {x | ∀ y ∈ S, x ⬝ᵥ y = 0}
  zero_mem' := fun y _ => zero_dotProduct y
  add_mem' := fun ha hb y hy => by rw [add_dotProduct, ha y hy, hb y hy, add_zero]
  smul_mem' := fun c _ hx y hy => by rw [smul_dotProduct, hx y hy, smul_zero]

private def orthInt {n : ℕ} (S : Set (Fin n → ℤ)) : Submodule ℚ (Fin n → ℚ) where
  carrier := {x | ∀ y ∈ S, x ⬝ᵥ ofInt y = 0}
  zero_mem' := fun y _ => zero_dotProduct _
  add_mem' := fun ha hb y hy => by rw [add_dotProduct, ha y hy, hb y hy, add_zero]
  smul_mem' := fun c _ hx y hy => by rw [smul_dotProduct, hx y hy, smul_zero]

private lemma orthInt_eq_orthSubmodule {n : ℕ} (S : Set (Fin n → ℤ)) :
    orthInt S = orthSubmodule (ofInt '' S) := by
  ext x
  simp [orthInt, orthSubmodule]

/-- Orthogonal complement dimension identity over `ℚ^n`. -/
private lemma finrank_span_add_finrank_orth {n : ℕ} (S : Set (Fin n → ℚ)) :
    Module.finrank ℚ (Submodule.span ℚ S) + Module.finrank ℚ (orthSubmodule S) = n := by
  let U : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ S
  let Φ : (Fin n → ℚ) →ₗ[ℚ] Module.Dual ℚ U :=
    { toFun := fun x =>
        { toFun := fun u => x ⬝ᵥ u.val
          map_add' := fun u v => dotProduct_add x u.val v.val
          map_smul' := fun c u => by simp [dotProduct_smul] }
      map_add' := fun x y => by ext u; exact add_dotProduct x y u.val
      map_smul' := fun c x => by ext u; simp [smul_dotProduct] }
  have hker : LinearMap.ker Φ = orthSubmodule S := by
    ext x
    simp only [LinearMap.mem_ker, orthSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hx y hy
      have := LinearMap.congr_fun hx ⟨y, Submodule.subset_span hy⟩
      exact this
    · intro hx
      ext ⟨u, hu⟩
      change x ⬝ᵥ u = 0
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro y hy; exact hx y hy
      · exact dotProduct_zero x
      · intro a b _ _ ha hb; rw [dotProduct_add, ha, hb, add_zero]
      · intro c a _ ha; rw [dotProduct_smul, ha, smul_zero]
  have hsurj : Function.Surjective Φ := by
    intro φ
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    let proj : (Fin n → ℚ) →ₗ[ℚ] U := U.projectionOnto V hUV
    let ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ := φ.comp proj
    let x : Fin n → ℚ := fun i => ψ (Pi.single i 1)
    refine ⟨x, ?_⟩
    ext ⟨u, hu⟩
    change x ⬝ᵥ u = φ ⟨u, hu⟩
    have hu_sum : u = ∑ i : Fin n, u i • Pi.single i (1 : ℚ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    have hψu : ψ u = φ ⟨u, hu⟩ := by
      dsimp only [ψ, proj]
      rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hUV ⟨u, hu⟩]
    rw [← hψu]
    conv_rhs => rw [hu_sum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, x]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hrr := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fin_fun] at hrr
  exact hrr

/-- Key Weyl-group averaging theorem: for any root datum, `V_R ⊓ K_Q = ⊥` and `V_R ⊔ K_Q = ⊤`. -/
private lemma rootDatum_V_inter_K_eq_bot {n : ℕ} {L_R L_C : List (List ℤ)}
    (h : IsRootDatum (n, L_R, L_C)) :
    Submodule.span ℚ (ofInt '' vecs n L_R) ⊓ orthInt (vecs n L_C) = ⊥ := by
  classical
  let R := vecs n L_R
  let C := vecs n L_C
  let V_R : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (ofInt '' R)
  let K_Q : Submodule ℚ (Fin n → ℚ) := orthInt C
  change V_R ⊓ K_Q = ⊥
  rcases h with ⟨c, hbij, h2, hR, _⟩
  -- For each α ∈ R, define the reflection s_α on V_R
  let reflMap (α : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x => x - (x ⬝ᵥ ofInt (c α)) • ofInt α
      map_add' := fun x y => by simp [add_dotProduct, add_smul]; abel
      map_smul' := fun r x => by simp [smul_dotProduct, mul_smul, smul_sub] }
  have hrefl_invol : ∀ α ∈ R, ∀ x : Fin n → ℚ, reflMap α (reflMap α x) = x := by
    intro α hα x
    dsimp only [reflMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ofInt_dotProduct, h2 α hα]
    push_cast
    rw [sub_smul, sub_sub]
    have h1 : ((x ⬝ᵥ ofInt (c α)) • ofInt α + ((x ⬝ᵥ ofInt (c α)) • ofInt α -
        ((x ⬝ᵥ ofInt (c α)) * 2) • ofInt α)) = 0 := by
      funext i; simp; ring
    rw [h1, sub_zero]
  have hrefl_R : ∀ α ∈ R, ∀ β ∈ R, reflMap α (ofInt β) ∈ ofInt '' R := by
    intro α hα β hβ
    refine ⟨β - (β ⬝ᵥ c α) • α, hR α hα β hβ, ?_⟩
    rw [ofInt_sub_smul, ← ofInt_dotProduct]
    rfl
  have hrefl_V : ∀ α ∈ R, ∀ u : V_R, reflMap α u.val ∈ V_R := by
    intro α hα ⟨u, hu⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨β, hβ, rfl⟩
      exact Submodule.subset_span (hrefl_R α hα β hβ)
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [map_smul]; exact Submodule.smul_mem _ r ha
  let reflV (α : R) : V_R ≃ₗ[ℚ] V_R :=
    { toFun := fun u => ⟨reflMap α.val u.val, hrefl_V α.val α.2 u⟩
      invFun := fun u => ⟨reflMap α.val u.val, hrefl_V α.val α.2 u⟩
      map_add' := fun u v => Subtype.ext (map_add (reflMap α.val) u.val v.val)
      map_smul' := fun r u => Subtype.ext (map_smul (reflMap α.val) r u.val)
      left_inv := fun u => Subtype.ext (hrefl_invol α.val α.2 u.val)
      right_inv := fun u => Subtype.ext (hrefl_invol α.val α.2 u.val) }
  -- Define the Weyl subgroup W generated by {reflV α | α ∈ R}
  let W : Subgroup (V_R ≃ₗ[ℚ] V_R) := Subgroup.closure (Set.range reflV)
  -- Every w ∈ W preserves ofInt '' R
  have hW_pres : ∀ w ∈ W, ∀ (β : Fin n → ℤ) (hβ : β ∈ R),
      (w ⟨ofInt β, Submodule.subset_span ⟨β, hβ, rfl⟩⟩).val ∈ ofInt '' R := by
    intro w hw
    refine Subgroup.closure_induction
      (p := fun w _ => ∀ (β : Fin n → ℤ) (hβ : β ∈ R),
        (w ⟨ofInt β, Submodule.subset_span ⟨β, hβ, rfl⟩⟩).val ∈ ofInt '' R) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨α, rfl⟩ β hβ
      exact hrefl_R α.val α.2 β hβ
    · intro β hβ; exact ⟨β, hβ, rfl⟩
    · intro f g _ _ hf hg β hβ
      obtain ⟨γ, hγ, hγ_eq⟩ := hg β hβ
      have h1 : g ⟨ofInt β, Submodule.subset_span ⟨β, hβ, rfl⟩⟩ =
          ⟨ofInt γ, Submodule.subset_span ⟨γ, hγ, rfl⟩⟩ := Subtype.ext hγ_eq.symm
      change (f (g ⟨ofInt β, Submodule.subset_span ⟨β, hβ, rfl⟩⟩)).val ∈ ofInt '' R
      rw [h1]
      exact hf γ hγ
    · intro f _ hf β hβ
      -- Since f maps finite R into R injectively, f⁻¹ also maps R into R!
      have hfin : (ofInt '' R).Finite := (vecs_finite n L_R).image ofInt
      have : Finite (ofInt '' R) := hfin.to_subtype
      let fR : (ofInt '' R) → (ofInt '' R) := fun x =>
        ⟨(f ⟨x.val, Submodule.subset_span x.2⟩).val, by
          rcases x.2 with ⟨γ, hγ, hγe⟩
          have heq : (⟨x.val, Submodule.subset_span x.2⟩ : V_R) =
              ⟨ofInt γ, Submodule.subset_span ⟨γ, hγ, rfl⟩⟩ := Subtype.ext hγe.symm
          rw [heq]
          exact hf γ hγ⟩
      have hfR_inj : Function.Injective fR := by
        intro x₁ x₂ heq
        have hv : (f ⟨x₁.val, Submodule.subset_span x₁.2⟩).val =
            (f ⟨x₂.val, Submodule.subset_span x₂.2⟩).val := by
          simpa [fR] using congrArg Subtype.val heq
        have hVeq : (⟨x₁.val, Submodule.subset_span x₁.2⟩ : V_R) =
            ⟨x₂.val, Submodule.subset_span x₂.2⟩ := f.injective (Subtype.ext hv)
        exact Subtype.ext (congrArg (fun v : V_R => v.val) hVeq)
      have hfR_surj : Function.Surjective fR := Finite.surjective_of_injective hfR_inj
      obtain ⟨x, hx_eq⟩ := hfR_surj ⟨ofInt β, ⟨β, hβ, rfl⟩⟩
      have hfx : f ⟨x.val, Submodule.subset_span x.2⟩ =
          ⟨ofInt β, Submodule.subset_span ⟨β, hβ, rfl⟩⟩ :=
        Subtype.ext (by simpa [fR] using congrArg Subtype.val hx_eq)
      have hinv : f⁻¹ ⟨ofInt β, Submodule.subset_span ⟨β, hβ, rfl⟩⟩ =
          ⟨x.val, Submodule.subset_span x.2⟩ := by
        apply f.injective
        change f (f.symm _) = _
        rw [LinearEquiv.apply_symm_apply, hfx]
      rw [hinv]
      exact x.2
  -- Show W is finite by embedding W into (ofInt '' R → ofInt '' R)
  have hR_fin : (ofInt '' R).Finite := (vecs_finite n L_R).image ofInt
  have : Finite (ofInt '' R) := hR_fin.to_subtype
  have hW_inj : Function.Injective (fun (w : W) (x : ofInt '' R) =>
      (⟨(w.1 ⟨x.val, Submodule.subset_span x.2⟩).val, by
        rcases x.2 with ⟨β, hβ, hβe⟩
        have heq : (⟨x.val, Submodule.subset_span x.2⟩ : V_R) =
            ⟨ofInt β, Submodule.subset_span ⟨β, hβ, rfl⟩⟩ := Subtype.ext hβe.symm
        rw [heq]
        exact hW_pres w.1 w.2 β hβ⟩ : ofInt '' R)) := by
    intro w₁ w₂ heq
    apply Subtype.ext
    apply LinearEquiv.ext
    intro ⟨u, hu⟩
    apply Subtype.ext
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro x hx
      have := congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
      exact this
    · change (w₁.1 0).val = (w₂.1 0).val; simp
    · intro a b ha hb hfa hfb
      change (w₁.1 (⟨a, ha⟩ + ⟨b, hb⟩)).val = (w₂.1 (⟨a, ha⟩ + ⟨b, hb⟩)).val
      rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, hfa, hfb]
    · intro r a ha hfa
      change (w₁.1 (r • ⟨a, ha⟩)).val = (w₂.1 (r • ⟨a, ha⟩)).val
      rw [map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, hfa]
  have : Finite W := Finite.of_injective _ hW_inj
  let : Fintype W := Fintype.ofFinite W
  -- Define W-invariant positive definite bilinear form B on V_R
  let B (u v : V_R) : ℚ := ∑ w : W, (w.1 u).val ⬝ᵥ (w.1 v).val
  have hB_pos : ∀ u : V_R, u ≠ 0 → 0 < B u u := by
    intro u hu
    have hnonneg : ∀ w : W, 0 ≤ (w.1 u).val ⬝ᵥ (w.1 u).val := fun w => by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1_pos : 0 < ((1 : W).1 u).val ⬝ᵥ ((1 : W).1 u).val := by
      have hu_ne : u.val ≠ 0 := fun h0 => hu (Subtype.ext h0)
      have hex : ∃ i : Fin n, u.val i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu_ne (funext hall)
      rcases hex with ⟨i, hi⟩
      change 0 < ∑ j : Fin n, u.val j * u.val j
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    exact Finset.sum_pos' (fun w _ => hnonneg w) ⟨1, Finset.mem_univ 1, h1_pos⟩
  have hB_inv : ∀ (g : W) (u v : V_R), B (g.1 u) (g.1 v) = B u v := by
    intro g u v
    dsimp only [B]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun w => rfl
  have hB_add_right : ∀ u v₁ v₂ : V_R, B u (v₁ + v₂) = B u v₁ + B u v₂ := fun u v₁ v₂ => by
    simp only [B, map_add, Submodule.coe_add, dotProduct_add, Finset.sum_add_distrib]
  have hB_smul_right : ∀ (r : ℚ) (u v : V_R), B u (r • v) = r * B u v := fun r u v => by
    simp only [B, map_smul, SetLike.val_smul, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  -- Prove V_R ⊓ K_Q = ⊥
  rw [eq_bot_iff]
  rintro x ⟨hxV, hxK⟩
  rw [Submodule.mem_bot]
  by_contra hx0
  let u : V_R := ⟨x, hxV⟩
  have hu_ne : u ≠ 0 := fun h0 => hx0 (congrArg Subtype.val h0)
  have hBu_zero_R : ∀ α : R, B u ⟨ofInt α.val, Submodule.subset_span ⟨α.val, α.2, rfl⟩⟩ = 0 := by
    intro α
    let αV : V_R := ⟨ofInt α.val, Submodule.subset_span ⟨α.val, α.2, rfl⟩⟩
    let g : W := ⟨reflV α, Subgroup.subset_closure ⟨α, rfl⟩⟩
    have hgu : g.1 u = u := by
      apply Subtype.ext
      change x - (x ⬝ᵥ ofInt (c α.val)) • ofInt α.val = x
      have hdot0 : x ⬝ᵥ ofInt (c α.val) = 0 := hxK (c α.val) (hbij.1 α.2)
      rw [hdot0, zero_smul, sub_zero]
    have hgα : g.1 αV = -αV := by
      apply Subtype.ext
      change ofInt α.val - (ofInt α.val ⬝ᵥ ofInt (c α.val)) • ofInt α.val = -ofInt α.val
      rw [ofInt_dotProduct, h2 α.val α.2]
      funext i; simp; ring
    have h1 : B u αV = B (g.1 u) (g.1 αV) := (hB_inv g u αV).symm
    rw [hgu, hgα] at h1
    have hneg : B u (-αV) = -B u αV := by
      have := hB_smul_right (-1) u αV
      rw [show (-1 : ℚ) • αV = -αV from neg_one_smul ℚ αV] at this
      linarith
    rw [hneg] at h1
    linarith
  have hBu_all : ∀ v : V_R, B u v = 0 := by
    intro ⟨v, hv⟩
    refine Submodule.span_induction (p := fun y hy => B u ⟨y, hy⟩ = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨α, hα, rfl⟩; exact hBu_zero_R ⟨α, hα⟩
    · change B u 0 = 0
      have := hB_smul_right 0 u 0
      rw [zero_smul, zero_mul] at this
      exact this
    · intro a b ha hb hBa hBb
      change B u (⟨a, ha⟩ + ⟨b, hb⟩) = 0
      rw [hB_add_right, hBa, hBb, add_zero]
    · intro r a ha hBa
      change B u (r • ⟨a, ha⟩) = 0
      rw [hB_smul_right, hBa, mul_zero]
  exact ne_of_gt (hB_pos u hu_ne) (hBu_all u)

private lemma rootDatum_direct_sum {n : ℕ} {L_R L_C : List (List ℤ)}
    (h : IsRootDatum (n, L_R, L_C)) :
    Submodule.span ℚ (ofInt '' vecs n L_R) ⊓ orthInt (vecs n L_C) = ⊥ ∧
      Module.finrank ℚ (Submodule.span ℚ (ofInt '' vecs n L_R)) +
        Module.finrank ℚ (orthInt (vecs n L_C)) = n := by
  let R := vecs n L_R
  let C := vecs n L_C
  let V_R : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (ofInt '' R)
  let K_Q : Submodule ℚ (Fin n → ℚ) := orthInt C
  have hbot1 : V_R ⊓ K_Q = ⊥ := rootDatum_V_inter_K_eq_bot h
  let V_C : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (ofInt '' C)
  let K_R : Submodule ℚ (Fin n → ℚ) := orthInt R
  have hbot2 : V_C ⊓ K_R = ⊥ := rootDatum_V_inter_K_eq_bot (isRootDatum_dual h)
  have horth1 : Module.finrank ℚ V_R + Module.finrank ℚ K_R = n := by
    have h0 := finrank_span_add_finrank_orth (ofInt '' R)
    rw [show K_R = orthSubmodule (ofInt '' R) from orthInt_eq_orthSubmodule R]
    exact h0
  have horth2 : Module.finrank ℚ V_C + Module.finrank ℚ K_Q = n := by
    have h0 := finrank_span_add_finrank_orth (ofInt '' C)
    rw [show K_Q = orthSubmodule (ofInt '' C) from orthInt_eq_orthSubmodule C]
    exact h0
  have hle1 : Module.finrank ℚ V_R + Module.finrank ℚ K_Q ≤ n := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V_R K_Q
    rw [hbot1, finrank_bot, add_zero] at hsum
    rw [← hsum]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V_R ⊔ K_Q)
  have hle2 : Module.finrank ℚ V_C + Module.finrank ℚ K_R ≤ n := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V_C K_R
    rw [hbot2, finrank_bot, add_zero] at hsum
    rw [← hsum]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V_C ⊔ K_R)
  have heq : Module.finrank ℚ V_R + Module.finrank ℚ K_Q = n := by omega
  exact ⟨hbot1, heq⟩

/-- Existence of a root basis `b` in `R`, a `ℤ`-basis `k` of `K_Z = C⊥` with integer retraction `P`,
and full-rank column matrix `[b | k]`. -/
private lemma exists_rootDatum_basis {n : ℕ} {L_R L_C : List (List ℤ)}
    (h : IsRootDatum (n, L_R, L_C)) :
    let R := vecs n L_R
    let C := vecs n L_C
    let V_R : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (ofInt '' R)
    let s := Module.finrank ℚ V_R
    let r := n - s
    ∃ (b : Fin s → (Fin n → ℤ)) (k : Fin r → (Fin n → ℤ)) (P : Matrix (Fin r) (Fin n) ℤ),
      (∀ j, b j ∈ R) ∧
      (∀ j, ∀ y ∈ C, k j ⬝ᵥ y = 0) ∧
      (∀ i j : Fin r, (P *ᵥ k j) i = if i = j then 1 else 0) ∧
      (Matrix.of fun (i : Fin n) (j : Fin n) =>
        if hj : j.val < s then b ⟨j.val, hj⟩ i else k ⟨j.val - s, by omega⟩ i).det ≠ 0 := by
  classical
  intro R C V_R s r
  let K_Q : Submodule ℚ (Fin n → ℚ) := orthInt C
  obtain ⟨hinf, hdim⟩ := rootDatum_direct_sum h
  have hdim' : s + Module.finrank ℚ K_Q = n := hdim
  have hs_le : s ≤ n := by omega
  have hr_eq : Module.finrank ℚ K_Q = r := by dsimp only [r]; omega
  -- 1. Choose a ℚ-basis of V_R from ofInt '' R
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (ofInt '' R)
  have hI_fin : I.Finite := ((vecs_finite n L_R).image ofInt).subset hI_sub
  let : Fintype I := hI_fin.fintype
  have hI_card : Fintype.card I = s := by
    have := finrank_span_eq_card hI_li
    rw [Subtype.range_coe, hI_span] at this
    exact this.symm
  let eI : Fin s ≃ I := (Fintype.equivFinOfCardEq hI_card).symm
  have hb_ex : ∀ j : Fin s, ∃ v ∈ R, ofInt v = (eI j).val := fun j => hI_sub (eI j).2
  let b : Fin s → (Fin n → ℤ) := fun j => (hb_ex j).choose
  have hb_mem : ∀ j : Fin s, b j ∈ R := fun j => (hb_ex j).choose_spec.1
  have hb_eq : ∀ j : Fin s, ofInt (b j) = (eI j).val := fun j => (hb_ex j).choose_spec.2
  have hb_li : LinearIndependent ℚ (fun j : Fin s => ofInt (b j)) := by
    simp_rw [hb_eq]
    exact hI_li.comp eI eI.injective
  -- 2. Construct ℤ-basis k of K_Z and ℤ-linear retraction P
  let K_Z : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {x | ∀ y ∈ C, x ⬝ᵥ y = 0}
      zero_mem' := fun y _ => zero_dotProduct _
      add_mem' := fun ha hb y hy => by rw [add_dotProduct, ha y hy, hb y hy, add_zero]
      smul_mem' := fun c _ hx y hy => by rw [smul_dotProduct, hx y hy, smul_zero] }
  have : Module.Finite ℤ ((Fin n → ℤ) ⧸ K_Z) := Module.Finite.of_surjective K_Z.mkQ K_Z.mkQ_surjective
  have : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ K_Z) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a q haq
    rcases K_Z.mkQ_surjective q with ⟨x, rfl⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at haq
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      intro y hy
      have h1 : (a • x) ⬝ᵥ y = 0 := haq y hy
      rw [smul_dotProduct, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha
  have : Module.Free ℤ ((Fin n → ℤ) ⧸ K_Z) := Module.free_of_finite_type_torsion_free'
  -- Build a splitting section of K_Z.mkQ
  let bQ := Module.Free.chooseBasis ℤ ((Fin n → ℤ) ⧸ K_Z)
  let liftVec : Module.Free.ChooseBasisIndex ℤ ((Fin n → ℤ) ⧸ K_Z) → (Fin n → ℤ) :=
    fun i => (K_Z.mkQ_surjective (bQ i)).choose
  let sec : ((Fin n → ℤ) ⧸ K_Z) →ₗ[ℤ] (Fin n → ℤ) := bQ.constr ℤ liftVec
  have hsec : ∀ q, K_Z.mkQ (sec q) = q := by
    have hcomp : K_Z.mkQ.comp sec = LinearMap.id := by
      apply bQ.ext
      intro i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, sec, Module.Basis.constr_basis, liftVec]
      exact (K_Z.mkQ_surjective (bQ i)).choose_spec
    intro q
    exact LinearMap.congr_fun hcomp q
  let ret : (Fin n → ℤ) →ₗ[ℤ] K_Z :=
    { toFun := fun x => ⟨x - sec (K_Z.mkQ x), by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsec, sub_self]⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c x => Subtype.ext (by
        change c • x - sec (K_Z.mkQ (c • x)) = c • (x - sec (K_Z.mkQ x))
        rw [map_smul, map_smul, smul_sub]) }
  have hret_id : ∀ x : K_Z, ret x.val = x := by
    intro ⟨x, hx⟩
    apply Subtype.ext
    have h0 : K_Z.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero K_Z).mpr hx
    change x - sec (K_Z.mkQ x) = x
    rw [h0, map_zero, sub_zero]
  -- K_Z is finite and torsion-free over ℤ, hence free
  have : Module.Finite ℤ K_Z := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K_Z)
  have : Module.IsTorsionFree ℤ K_Z := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hax
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      apply Subtype.ext
      funext i
      have h1 : a * x.val i = 0 := congrFun (congrArg Subtype.val hax) i
      exact (mul_eq_zero.mp h1).resolve_left ha
  have : Module.Free ℤ K_Z := Module.free_of_finite_type_torsion_free'
  let bk := Module.Free.chooseBasis ℤ K_Z
  have : Fintype (Module.Free.ChooseBasisIndex ℤ K_Z) := Module.Free.ChooseBasisIndex.fintype ℤ K_Z
  let r' := Fintype.card (Module.Free.ChooseBasisIndex ℤ K_Z)
  let ek : Fin r' ≃ Module.Free.ChooseBasisIndex ℤ K_Z := (Fintype.equivFinOfCardEq rfl).symm
  let k' : Fin r' → (Fin n → ℤ) := fun j => (bk (ek j)).val
  let P' : Matrix (Fin r') (Fin n) ℤ := fun i j => bk.repr (ret (Pi.single j 1)) (ek i)
  have hP'_mul : ∀ i j : Fin r', (P' *ᵥ k' j) i = if i = j then 1 else 0 := by
    intro i j
    have hlin : (P' *ᵥ k' j) i = bk.repr (ret (k' j)) (ek i) := by
      have hexp : k' j = ∑ l : Fin n, (k' j l) • Pi.single l (1 : ℤ) := by
        funext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hexp, map_sum, map_sum]
      simp only [Matrix.mulVec, dotProduct, P', Finsupp.coe_finsetSum, Finset.sum_apply,
        map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [hlin]
    have hret_k : ret (k' j) = bk (ek j) := hret_id (bk (ek j))
    rw [hret_k, bk.repr_self, Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ek j ≠ ek i := fun h => hij (ek.injective h.symm)
      simp [hij, hne]
  -- Verify ofInt ∘ k' is a ℚ-basis of K_Q, hence r' = r!
  have hk'_li : LinearIndependent ℚ (fun j : Fin r' => ofInt (k' j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let P_Q : Matrix (Fin r') (Fin n) ℚ := P'.map (Int.castRingHom ℚ)
    have h1 := congrFun (congrArg (P_Q *ᵥ ·) hg) i
    rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec_sum] at h1
    simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hP_eval : ∀ j : Fin r', (P_Q *ᵥ ofInt (k' j)) i = if i = j then 1 else 0 := by
      intro j
      have hdot : (P_Q *ᵥ ofInt (k' j)) i = (((P' *ᵥ k' j) i : ℤ) : ℚ) := by
        simp [P_Q, Matrix.mulVec, dotProduct, ofInt]
      rw [hdot, hP'_mul i j]
      split_ifs <;> norm_num
    simp_rw [hP_eval] at h1
    simpa using h1
  have hk'_span : Submodule.span ℚ (Set.range fun j : Fin r' => ofInt (k' j)) = K_Q := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩ y hy
      rw [ofInt_dotProduct, (bk (ek j)).2 y hy, Int.cast_zero]
    · intro x hx
      let D : ℕ := ∏ i : Fin n, (x i).den
      have hD_pos : 0 < D := Finset.prod_pos fun i _ => (x i).pos
      let xZ : Fin n → ℤ := fun i => (x i).num * ((D / (x i).den : ℕ) : ℤ)
      have hxZ_eq : ofInt xZ = (D : ℚ) • x := by
        funext i
        have hdvd : (x i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hmul : ((D / (x i).den : ℕ) : ℚ) * ((x i).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        simp only [ofInt, xZ, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
        have hden_ne : ((x i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (x i).pos.ne'
        have hrat : ((x i).num : ℚ) = x i * ((x i).den : ℚ) := (Rat.mul_den_eq_num (x i)).symm
        calc ((x i).num : ℚ) * (D / (x i).den : ℕ)
            = x i * ((x i).den : ℚ) * (D / (x i).den : ℕ) := by rw [hrat]
          _ = x i * ((D / (x i).den : ℕ) * ((x i).den : ℚ)) := by ring
          _ = (D : ℚ) * x i := by rw [hmul]; ring
      have hxZ_K : xZ ∈ K_Z := by
        intro y hy
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_zero, ← ofInt_dotProduct, hxZ_eq, smul_dotProduct, hx y hy, smul_zero]
      have hxZ_in : ofInt xZ ∈ Submodule.span ℚ (Set.range fun j : Fin r' => ofInt (k' j)) := by
        have hrep := bk.sum_repr ⟨xZ, hxZ_K⟩
        have hval : xZ = ∑ j : Fin r', (bk.repr ⟨xZ, hxZ_K⟩ (ek j)) • k' j := by
          have h1 : xZ = ∑ i, (bk.repr ⟨xZ, hxZ_K⟩ i) • (bk i).val := by
            have hv := congrArg Subtype.val hrep
            rw [AddSubmonoidClass.coe_finsetSum] at hv
            simpa using hv.symm
          conv_lhs => rw [h1]
          exact (Fintype.sum_equiv ek _ _ fun j => rfl).symm
        rw [hval]
        have hof : ofInt (∑ j : Fin r', (bk.repr ⟨xZ, hxZ_K⟩ (ek j)) • k' j) =
            ∑ j : Fin r', ((bk.repr ⟨xZ, hxZ_K⟩ (ek j) : ℤ) : ℚ) • ofInt (k' j) := by
          funext i; simp [ofInt, Finset.sum_apply]
        rw [hof]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      have hx_eq : x = (D : ℚ)⁻¹ • ofInt xZ := by rw [hxZ_eq, inv_smul_smul₀ hD_ne]
      rw [hx_eq]
      exact Submodule.smul_mem _ _ hxZ_in
  have hr'_eq : r' = r := by
    have hfr := finrank_span_eq_card hk'_li
    rw [hk'_span, hr_eq, Fintype.card_fin] at hfr
    exact hfr.symm
  let k : Fin r → (Fin n → ℤ) := fun j => k' (Fin.cast hr'_eq.symm j)
  let P : Matrix (Fin r) (Fin n) ℤ := fun i j => P' (Fin.cast hr'_eq.symm i) j
  have hk_li : LinearIndependent ℚ (fun j : Fin r => ofInt (k j)) :=
    hk'_li.comp (Fin.cast hr'_eq.symm) (Fin.cast_injective _)
  have hk_span : Submodule.span ℚ (Set.range fun j : Fin r => ofInt (k j)) = K_Q := by
    rw [← hk'_span]
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr'_eq.symm j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨Fin.cast hr'_eq j, by simp [k]⟩
  have hP_mul : ∀ i j : Fin r, (P *ᵥ k j) i = if i = j then 1 else 0 := by
    intro i j
    have h1 := hP'_mul (Fin.cast hr'_eq.symm i) (Fin.cast hr'_eq.symm j)
    have hcast_eq : (Fin.cast hr'_eq.symm i = Fin.cast hr'_eq.symm j) ↔ i = j :=
      ⟨fun h => (Fin.cast_injective _) h, fun h => h ▸ rfl⟩
    simpa [P, k, Matrix.mulVec, dotProduct, hcast_eq] using h1
  refine ⟨b, k, P, hb_mem, fun j => (bk (ek (Fin.cast hr'_eq.symm j))).2, hP_mul, ?_⟩
  -- Prove det B ≠ 0 because columns of B are linearly independent over ℚ!
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if hj : j.val < s then b ⟨j.val, hj⟩ i else k ⟨j.val - s, by omega⟩ i
  intro hdet0
  let B_Q : Matrix (Fin n) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
  have hBQ_det : B_Q.det = 0 := by
    rw [show B_Q.det = (Int.castRingHom ℚ) B.det from (RingHom.map_det (Int.castRingHom ℚ) B).symm,
      hdet0, map_zero]
  have hcols_li : LinearIndependent ℚ (fun j : Fin n => fun i : Fin n => B_Q i j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let uV : Fin n → ℚ := ∑ j : Fin s, g ⟨j.val, by omega⟩ • ofInt (b j)
    let uK : Fin n → ℚ := ∑ j : Fin r, g ⟨s + j.val, by have := j.isLt; dsimp only [r] at this; omega⟩ • ofInt (k j)
    have hsum : uV + uK = 0 := by
      rw [← hg]
      funext i
      simp only [uV, uK, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hsplit : (∑ j : Fin n, g j * B_Q i j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < s), g j * B_Q i j) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j.val < s), g j * B_Q i j) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      rw [hsplit]
      congr 1
      · refine Finset.sum_nbij
          (fun j : Fin s => (⟨j.val, by omega⟩ : Fin n))
          ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          have hlt : j.val < s := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; simp [B_Q, B, ofInt, j.isLt]
      · refine Finset.sum_nbij
          (fun j : Fin r => (⟨s + j.val, by have := j.isLt; dsimp only [r] at this; omega⟩ : Fin n))
          ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr (Nat.le_add_right s j.val)⟩
        · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro j hj
          have hge : s ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val - s, by have := j.isLt; dsimp only [r]; omega⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp; omega
        · intro j _
          have hnot : ¬ s + j.val < s := Nat.not_lt.mpr (Nat.le_add_right s j.val)
          simp [B_Q, B, ofInt, hnot]
    have huV_mem : uV ∈ V_R := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨b j, hb_mem j, rfl⟩)
    have huK_mem : uK ∈ K_Q := Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (by rw [← hk_span]; exact Submodule.subset_span ⟨j, rfl⟩)
    have huV_eq : uV = -uK := eq_neg_of_add_eq_zero_left hsum
    have huV_in_K : uV ∈ K_Q := huV_eq ▸ K_Q.neg_mem huK_mem
    have huV0 : uV = 0 := (Submodule.mem_bot ℚ).mp (hinf ▸ (⟨huV_mem, huV_in_K⟩ : uV ∈ V_R ⊓ K_Q))
    have huK0 : uK = 0 := by rw [huV0, zero_add] at hsum; exact hsum
    have hgV := (Fintype.linearIndependent_iff.mp hb_li) _ huV0
    have hgK := (Fintype.linearIndependent_iff.mp hk_li) _ huK0
    intro j
    by_cases hj : j.val < s
    · exact hgV ⟨j.val, hj⟩
    · have := hgK ⟨j.val - s, by dsimp only [r]; omega⟩
      have heq : (⟨s + (j.val - s), by omega⟩ : Fin n) = j := by ext; simp; omega
      rwa [heq] at this
  have hdet_ne : B_Q.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det B_Qᵀ).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hcols_li)).ne_zero
  exact hdet_ne hBQ_det

/-! ### Part 4: Primitive recursive certificates `checkRD`, `yes`, `no` and `Computable d` -/

private def matEqId (n : ℕ) (M : List (List ℤ)) : Bool :=
  listAll (fun i => listAll (fun j =>
    decide (getEntry M i j = if i = j then (1 : ℤ) else 0)) (List.range n)) (List.range n)

private def matEqScaleId (n : ℕ) (N : ℕ) (M : List (List ℤ)) : Bool :=
  listAll (fun i => listAll (fun j =>
    decide (getEntry M i j = if i = j then (N : ℤ) else 0)) (List.range n)) (List.range n)

private lemma primrec_matEqId : Primrec₂ matEqId :=
  primrec_listAll (Primrec.list_range.comp Primrec.fst)
    (primrec_listAll (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (primrec_decide_eq
        (primrec_getEntry.comp
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ)))))

private lemma primrec_matEqScaleId :
    Primrec fun t : ℕ × ℕ × List (List ℤ) => matEqScaleId t.1 t.2.1 t.2.2 :=
  primrec_listAll (Primrec.list_range.comp Primrec.fst)
    (primrec_listAll (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (primrec_decide_eq
        (primrec_getEntry.comp
          (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (primrec_int_ofNat.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.const (0 : ℤ)))))

private lemma matEqId_eq_true_iff (n : ℕ) (M : List (List ℤ)) :
    matEqId n M = true ↔ toMat n M = 1 := by
  simp only [matEqId, listAll_eq_true_iff, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h; ext i j
    have := h i.val i.isLt j.val j.isLt
    simp only [toMat, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simpa using this
    · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      simpa [hij, hv] using this
  · intro h i hi j hj
    have h1 := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
    simp only [toMat, Matrix.one_apply] at h1
    by_cases hij : i = j
    · subst hij; simpa using h1
    · have hf : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun hf => hij (congrArg Fin.val hf)
      simpa [hij, hf] using h1

private lemma matEqScaleId_eq_true_iff (n N : ℕ) (M : List (List ℤ)) :
    matEqScaleId n N M = true ↔ toMat n M = (N : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  simp only [matEqScaleId, listAll_eq_true_iff, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h; ext i j
    have := h i.val i.isLt j.val j.isLt
    simp only [toMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simpa using this
    · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      simpa [hij, hv] using this
  · intro h i hi j hj
    have h1 := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
    simp only [toMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1
    by_cases hij : i = j
    · subst hij; simpa using h1
    · have hf : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun hf => hij (congrArg Fin.val hf)
      simpa [hij, hf] using h1

private def checkRDPair (n : ℕ) (R C : List (List ℤ)) (p : List ℕ) (i j : ℕ) : Bool :=
  let r_i := (R[i]?).getD []
  let r_j := (R[j]?).getD []
  let c_i := (C[(p[i]?).getD 0]?).getD []
  let c_j := (C[(p[j]?).getD 0]?).getD []
  listMem (subScaleVec n r_j (dotVec n r_j c_i) r_i) R &&
    listMem (subScaleVec n c_j (dotVec n r_i c_j) c_i) C

private lemma primrec_checkRDPair :
    Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) =>
      checkRDPair x.1.1.1 x.1.1.2.1 x.1.1.2.2.1 x.1.1.2.2.2 x.1.2 x.2 := by
  have hn : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) => x.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hR : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) => x.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hC : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) => x.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hp : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) => x.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hi : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) => x.2 :=
    Primrec.snd
  have hr_i : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) =>
      (x.1.1.2.1[x.1.2]?).getD [] :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hR hi) (Primrec.const [])
  have hr_j : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) =>
      (x.1.1.2.1[x.2]?).getD [] :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp hR hj) (Primrec.const [])
  have hc_i : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) =>
      (x.1.1.2.2.1[(x.1.1.2.2.2[x.1.2]?).getD 0]?).getD [] :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hC
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp hp hi) (Primrec.const 0)))
      (Primrec.const [])
  have hc_j : Primrec fun x : (((ℕ × List (List ℤ) × List (List ℤ) × List ℕ) × ℕ) × ℕ) =>
      (x.1.1.2.2.1[(x.1.1.2.2.2[x.2]?).getD 0]?).getD [] :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hC
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp hp hj) (Primrec.const 0)))
      (Primrec.const [])
  have h1 := primrec_listMem.comp
    (primrec_subScaleVec.comp (Primrec.pair hn (Primrec.pair hr_j
      (Primrec.pair (primrec_dotVec.comp (Primrec.pair hn (Primrec.pair hr_j hc_i))) hr_i)))) hR
  have h2 := primrec_listMem.comp
    (primrec_subScaleVec.comp (Primrec.pair hn (Primrec.pair hc_j
      (Primrec.pair (primrec_dotVec.comp (Primrec.pair hn (Primrec.pair hr_i hc_j))) hc_i)))) hC
  exact Primrec.and.comp h1 h2

private def checkRDPerm (n : ℕ) (R C : List (List ℤ)) (p : List ℕ) : Bool :=
  let k := R.length
  listAll (fun i => decide (dotVec n ((R[i]?).getD []) ((C[(p[i]?).getD 0]?).getD []) = 2))
    (List.range k) &&
  listAll (fun i => listAll (fun j => checkRDPair n R C p i j) (List.range k)) (List.range k)

private lemma primrec_checkRDPerm :
    Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ =>
      checkRDPerm s.1 s.2.1 s.2.2.1 s.2.2.2 := by
  have hn : Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ => s.1 := Primrec.fst
  have hR : Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ => s.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hC : Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ => s.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ => s.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ => s.2.1.length :=
    Primrec.list_length.comp hR
  have h1 : Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ =>
      listAll (fun i => decide (dotVec s.1 ((s.2.1[i]?).getD []) ((s.2.2.1[(s.2.2.2[i]?).getD 0]?).getD []) = 2))
        (List.range s.2.1.length) :=
    primrec_listAll (Primrec.list_range.comp hk)
      (primrec_decide_eq
        (primrec_dotVec.comp
          (Primrec.pair (hn.comp Primrec.fst)
            (Primrec.pair
              (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hR.comp Primrec.fst) Primrec.snd)
                (Primrec.const []))
              (Primrec.option_getD.comp
                (Primrec.list_getElem?.comp (hC.comp Primrec.fst)
                  (Primrec.option_getD.comp (Primrec.list_getElem?.comp (hp.comp Primrec.fst) Primrec.snd)
                    (Primrec.const 0)))
                (Primrec.const [])))))
        (Primrec.const (2 : ℤ)))
  have h2 : Primrec fun s : ℕ × List (List ℤ) × List (List ℤ) × List ℕ =>
      listAll (fun i => listAll (fun j => checkRDPair s.1 s.2.1 s.2.2.1 s.2.2.2 i j)
        (List.range s.2.1.length)) (List.range s.2.1.length) :=
    primrec_listAll (Primrec.list_range.comp hk)
      (primrec_listAll (Primrec.list_range.comp (hk.comp Primrec.fst)) primrec_checkRDPair)
  exact Primrec.and.comp h1 h2

/-- Primitive recursive decision procedure for `IsRootDatum`. -/
private def checkRD (Ψ : Code) : Bool :=
  let n := Ψ.1
  let R := cleanVecs n Ψ.2.1
  let C := cleanVecs n Ψ.2.2
  let k := R.length
  decide (k = C.length) &&
    listAny (fun ps => checkRDPerm n R C ps.1) (signedPerms k)

private lemma primrec_checkRD : Primrec checkRD := by
  have hn : Primrec fun Ψ : Code => Ψ.1 := Primrec.fst
  have hR : Primrec fun Ψ : Code => cleanVecs Ψ.1 Ψ.2.1 :=
    primrec_cleanVecs.comp hn (Primrec.fst.comp Primrec.snd)
  have hC : Primrec fun Ψ : Code => cleanVecs Ψ.1 Ψ.2.2 :=
    primrec_cleanVecs.comp hn (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun Ψ : Code => (cleanVecs Ψ.1 Ψ.2.1).length :=
    Primrec.list_length.comp hR
  have h1 : Primrec fun Ψ : Code => decide ((cleanVecs Ψ.1 Ψ.2.1).length = (cleanVecs Ψ.1 Ψ.2.2).length) :=
    primrec_decide_eq hk (Primrec.list_length.comp hC)
  have hinner : Primrec fun a : Code × (List ℕ × Bool) =>
      checkRDPerm a.1.1 (cleanVecs a.1.1 a.1.2.1) (cleanVecs a.1.1 a.1.2.2) a.2.1 := by
    have ha1 : Primrec fun a : Code × (List ℕ × Bool) => a.1 := Primrec.fst
    have ha2 : Primrec fun a : Code × (List ℕ × Bool) => a.2.1 := Primrec.fst.comp Primrec.snd
    exact (primrec_checkRDPerm.comp
      (Primrec.pair (hn.comp ha1)
        (Primrec.pair (hR.comp ha1) (Primrec.pair (hC.comp ha1) ha2)))).of_eq fun _ => rfl
  have h2 : Primrec fun Ψ : Code =>
      listAny (fun ps => checkRDPerm Ψ.1 (cleanVecs Ψ.1 Ψ.2.1) (cleanVecs Ψ.1 Ψ.2.2) ps.1)
        (signedPerms (cleanVecs Ψ.1 Ψ.2.1).length) :=
    primrec_listAny (primrec_signedPerms.comp hk) hinner
  exact (Primrec.and.comp h1 h2).of_eq fun _ => rfl

private lemma checkRD_eq_true_iff (Ψ : Code) : checkRD Ψ = true ↔ IsRootDatum Ψ := by
  classical
  rcases Ψ with ⟨n, L_R, L_C⟩
  let R := cleanVecs n L_R
  let C := cleanVecs n L_C
  obtain ⟨hR_nd, hR_mem⟩ := cleanVecs_props n L_R
  obtain ⟨hC_nd, hC_mem⟩ := cleanVecs_props n L_C
  have hR_len : ∀ l ∈ R, l.length = n := fun l hl => (hR_mem l).mp hl |>.2
  have hC_len : ∀ l ∈ C, l.length = n := fun l hl => (hC_mem l).mp hl |>.2
  -- Bijections Fin R.length ≃ vecs n L_R and Fin C.length ≃ vecs n L_C
  have hr_mem_vecs : ∀ i : Fin R.length, toVec n (R[i.val]) ∈ vecs n L_R := fun i => by
    rw [mem_vecs_iff_mem_cleanVecs, ofVec_toVec _ (hR_len _ (List.getElem_mem i.isLt))]
    exact List.getElem_mem i.isLt
  have hc_mem_vecs : ∀ i : Fin C.length, toVec n (C[i.val]) ∈ vecs n L_C := fun i => by
    rw [mem_vecs_iff_mem_cleanVecs, ofVec_toVec _ (hC_len _ (List.getElem_mem i.isLt))]
    exact List.getElem_mem i.isLt
  let eR : Fin R.length ≃ vecs n L_R :=
    Equiv.ofBijective (fun i => ⟨toVec n (R[i.val]), hr_mem_vecs i⟩)
      ⟨fun i j h => by
          have hv : toVec n (R[i.val]) = toVec n (R[j.val]) := congrArg Subtype.val h
          have hl : R[i.val] = R[j.val] := by
            rw [← ofVec_toVec _ (hR_len _ (List.getElem_mem i.isLt)),
              ← ofVec_toVec _ (hR_len _ (List.getElem_mem j.isLt)), hv]
          exact Fin.ext ((List.Nodup.getElem_inj_iff hR_nd).mp hl),
       fun ⟨v, hv⟩ => by
          have hmem : ofVec v ∈ R := (mem_vecs_iff_mem_cleanVecs n L_R v).mp hv
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          exact ⟨⟨i, hi⟩, Subtype.ext (by dsimp only; rw [heq, toVec_ofVec])⟩⟩
  let eC : Fin C.length ≃ vecs n L_C :=
    Equiv.ofBijective (fun i => ⟨toVec n (C[i.val]), hc_mem_vecs i⟩)
      ⟨fun i j h => by
          have hv : toVec n (C[i.val]) = toVec n (C[j.val]) := congrArg Subtype.val h
          have hl : C[i.val] = C[j.val] := by
            rw [← ofVec_toVec _ (hC_len _ (List.getElem_mem i.isLt)),
              ← ofVec_toVec _ (hC_len _ (List.getElem_mem j.isLt)), hv]
          exact Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp hl),
       fun ⟨v, hv⟩ => by
          have hmem : ofVec v ∈ C := (mem_vecs_iff_mem_cleanVecs n L_C v).mp hv
          obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
          exact ⟨⟨i, hi⟩, Subtype.ext (by dsimp only; rw [heq, toVec_ofVec])⟩⟩
  simp only [checkRD, checkRDPerm, checkRDPair, Bool.and_eq_true, decide_eq_true_eq,
    listAny_eq_true_iff, listAll_eq_true_iff, List.mem_range, listMem_eq_true_iff]
  constructor
  · rintro ⟨hlen_eq, ps, hps_mem, ⟨hdot2, hrefl⟩⟩
    obtain ⟨σ, hσ_list, _⟩ := (signedPerms_equiv R.length).2.1 ps hps_mem
    let cFun : (Fin n → ℤ) → (Fin n → ℤ) := fun α =>
      if hα : α ∈ vecs n L_R then (eC (Fin.cast hlen_eq (σ (eR.symm ⟨α, hα⟩)))).val else 0
    have hgetR : ∀ i : Fin R.length, (R[i.val]?).getD [] = R[i.val] := fun i => by
      rw [List.getElem?_eq_getElem i.isLt]; rfl
    have hgetC : ∀ i : Fin R.length,
        (C[(ps.1[i.val]?).getD 0]?).getD [] = C[(σ i).val]'(hlen_eq ▸ (σ i).isLt) := fun i => by
      have hp : (ps.1[i.val]?).getD 0 = (σ i).val := by
        rw [hσ_list, List.getElem?_ofFn, dif_pos i.isLt]; rfl
      rw [hp, List.getElem?_eq_getElem (hlen_eq ▸ (σ i).isLt)]; rfl
    have hcFun_eR : ∀ i : Fin R.length, cFun (eR i).val = toVec n (C[(σ i).val]'(hlen_eq ▸ (σ i).isLt)) := by
      intro i
      simp only [cFun, dif_pos (eR i).2, eR.symm_apply_apply]
      rfl
    refine ⟨cFun, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun α hα => by simp only [cFun, dif_pos hα]; exact (eC _).2,
        fun α₁ hα₁ α₂ hα₂ heq => ?_, fun γ hγ => ?_⟩
      · simp only [cFun, dif_pos hα₁, dif_pos hα₂] at heq
        have h1 := eC.injective (Subtype.ext heq)
        have h2 : σ (eR.symm ⟨α₁, hα₁⟩) = σ (eR.symm ⟨α₂, hα₂⟩) :=
          Fin.ext (by simpa using congrArg Fin.val h1)
        exact congrArg Subtype.val (eR.symm.injective (σ.injective h2))
      · let j : Fin R.length := σ.symm (Fin.cast hlen_eq.symm (eC.symm ⟨γ, hγ⟩))
        refine ⟨(eR j).val, (eR j).2, ?_⟩
        simp only [cFun, dif_pos (eR j).2, eR.symm_apply_apply, j, Equiv.apply_symm_apply]
        have hcast : Fin.cast hlen_eq (Fin.cast hlen_eq.symm (eC.symm ⟨γ, hγ⟩)) = eC.symm ⟨γ, hγ⟩ := by
          ext; rfl
        rw [hcast, eC.apply_symm_apply]
    · intro α hα
      let i := eR.symm ⟨α, hα⟩
      have hα_eq : α = (eR i).val := (congrArg Subtype.val (eR.apply_symm_apply ⟨α, hα⟩)).symm
      rw [hα_eq, hcFun_eR i]
      have h1 := hdot2 i.val i.isLt
      rw [hgetR i, hgetC i, dotVec_eq_dotProduct] at h1
      exact h1
    · intro α hα β hβ
      let i := eR.symm ⟨α, hα⟩
      let j := eR.symm ⟨β, hβ⟩
      have hα_eq : α = (eR i).val := (congrArg Subtype.val (eR.apply_symm_apply ⟨α, hα⟩)).symm
      have hβ_eq : β = (eR j).val := (congrArg Subtype.val (eR.apply_symm_apply ⟨β, hβ⟩)).symm
      rw [hα_eq, hβ_eq, hcFun_eR i]
      have h1 := (hrefl i.val i.isLt j.val j.isLt).1
      rw [hgetR i, hgetR j, hgetC i, dotVec_eq_dotProduct] at h1
      rw [mem_vecs_iff_mem_cleanVecs]
      let ci := C[(σ i).val]'(hlen_eq ▸ (σ i).isLt)
      have hsub_eq : ofVec ((eR j).val - ((eR j).val ⬝ᵥ toVec n ci) • (eR i).val) =
          subScaleVec n R[j.val] (toVec n R[j.val] ⬝ᵥ toVec n ci) R[i.val] := by
        rw [← ofVec_toVec (n := n) (subScaleVec n R[j.val] (toVec n R[j.val] ⬝ᵥ toVec n ci) R[i.val])
          (by simp [subScaleVec]), toVec_subScaleVec]
        rfl
      exact hsub_eq ▸ h1
    · intro α hα β hβ
      let i := eR.symm ⟨α, hα⟩
      let j := eR.symm ⟨β, hβ⟩
      have hα_eq : α = (eR i).val := (congrArg Subtype.val (eR.apply_symm_apply ⟨α, hα⟩)).symm
      have hβ_eq : β = (eR j).val := (congrArg Subtype.val (eR.apply_symm_apply ⟨β, hβ⟩)).symm
      rw [hα_eq, hβ_eq, hcFun_eR i, hcFun_eR j]
      have h1 := (hrefl i.val i.isLt j.val j.isLt).2
      rw [hgetR i, hgetC i, hgetC j, dotVec_eq_dotProduct] at h1
      rw [mem_vecs_iff_mem_cleanVecs]
      let ci := C[(σ i).val]'(hlen_eq ▸ (σ i).isLt)
      let cj := C[(σ j).val]'(hlen_eq ▸ (σ j).isLt)
      have hsub_eq : ofVec (toVec n cj - ((eR i).val ⬝ᵥ toVec n cj) • toVec n ci) =
          subScaleVec n cj (toVec n R[i.val] ⬝ᵥ toVec n cj) ci := by
        rw [← ofVec_toVec (n := n) (subScaleVec n cj (toVec n R[i.val] ⬝ᵥ toVec n cj) ci)
          (by simp [subScaleVec]), toVec_subScaleVec]
        rfl
      exact hsub_eq ▸ h1
  · rintro ⟨cFun, hbij, h2, hR, hC⟩
    let ec : vecs n L_R ≃ vecs n L_C := hbij.equiv cFun
    have hlen_eq : R.length = C.length := by
      have h := Fintype.card_congr ((eR.trans ec).trans eC.symm)
      simpa using h
    let σ : Equiv.Perm (Fin R.length) :=
      ((eR.trans ec).trans eC.symm).trans (Fin.castOrderIso hlen_eq.symm).toEquiv
    let ps : List ℕ × Bool :=
      (List.ofFn (fun k : Fin R.length => (σ k).val), decide (Equiv.Perm.sign σ = -1))
    have hps_mem : ps ∈ signedPerms R.length := (signedPerms_equiv R.length).2.2 σ
    have hgetR : ∀ i (hi : i < R.length), (R[i]?).getD [] = R[i] := fun i hi => by
      rw [List.getElem?_eq_getElem hi]; rfl
    have hgetC : ∀ i (hi : i < R.length),
        (C[(ps.1[i]?).getD 0]?).getD [] = C[(σ ⟨i, hi⟩).val]'(hlen_eq ▸ (σ ⟨i, hi⟩).isLt) := fun i hi => by
      have hp : (ps.1[i]?).getD 0 = (σ ⟨i, hi⟩).val := by
        simp [ps, hi]
      rw [hp, List.getElem?_eq_getElem (hlen_eq ▸ (σ ⟨i, hi⟩).isLt)]; rfl
    have hc_eq : ∀ i (hi : i < R.length),
        toVec n (C[(σ ⟨i, hi⟩).val]'(hlen_eq ▸ (σ ⟨i, hi⟩).isLt)) = cFun (toVec n R[i]) := by
      intro i hi
      have h1 : (eC (Fin.cast hlen_eq (σ ⟨i, hi⟩))).val = (ec (eR ⟨i, hi⟩)).val := by
        dsimp only [σ]
        have hcast : Fin.cast hlen_eq ((Fin.castOrderIso hlen_eq.symm).toEquiv (eC.symm (ec (eR ⟨i, hi⟩)))) =
            eC.symm (ec (eR ⟨i, hi⟩)) := by ext; rfl
        change (eC (Fin.cast hlen_eq ((Fin.castOrderIso hlen_eq.symm).toEquiv (eC.symm (ec (eR ⟨i, hi⟩)))))).val = _
        rw [hcast, eC.apply_symm_apply]
      exact h1
    refine ⟨hlen_eq, ps, hps_mem, ?_, ?_⟩
    · intro i hi
      rw [hgetR i hi, hgetC i hi, dotVec_eq_dotProduct, hc_eq i hi]
      exact h2 (toVec n R[i]) (hr_mem_vecs ⟨i, hi⟩)
    · intro i hi j hj
      rw [hgetR i hi, hgetR j hj, hgetC i hi, hgetC j hj, dotVec_eq_dotProduct,
        dotVec_eq_dotProduct, hc_eq i hi, hc_eq j hj]
      constructor
      · have hm := hR (toVec n R[i]) (hr_mem_vecs ⟨i, hi⟩) (toVec n R[j]) (hr_mem_vecs ⟨j, hj⟩)
        rw [mem_vecs_iff_mem_cleanVecs] at hm
        have hsub : ofVec (toVec n R[j] - (toVec n R[j] ⬝ᵥ cFun (toVec n R[i])) • toVec n R[i]) =
            subScaleVec n R[j] (toVec n R[j] ⬝ᵥ cFun (toVec n R[i])) R[i] := by
          rw [← ofVec_toVec (n := n) (subScaleVec n R[j] (toVec n R[j] ⬝ᵥ cFun (toVec n R[i])) R[i])
            (by simp [subScaleVec]), toVec_subScaleVec]
        exact hsub ▸ hm
      · have hm := hC (toVec n R[i]) (hr_mem_vecs ⟨i, hi⟩) (toVec n R[j]) (hr_mem_vecs ⟨j, hj⟩)
        rw [mem_vecs_iff_mem_cleanVecs] at hm
        let ci := C[(σ ⟨i, hi⟩).val]'(hlen_eq ▸ (σ ⟨i, hi⟩).isLt)
        let cj := C[(σ ⟨j, hj⟩).val]'(hlen_eq ▸ (σ ⟨j, hj⟩).isLt)
        have hsub : ofVec (cFun (toVec n R[j]) - (toVec n R[i] ⬝ᵥ cFun (toVec n R[j])) • cFun (toVec n R[i])) =
            subScaleVec n cj (toVec n R[i] ⬝ᵥ cFun (toVec n R[j])) ci := by
          rw [← ofVec_toVec (n := n) (subScaleVec n cj (toVec n R[i] ⬝ᵥ cFun (toVec n R[j])) ci)
            (by simp [subScaleVec]), toVec_subScaleVec, hc_eq i hi, hc_eq j hj]
        exact hsub ▸ hm

private def matMapsAll (n : ℕ) (M src dst : List (List ℤ)) : Bool :=
  listAll (fun v => listMem (matMulVec n M v) dst) src

private abbrev MatMapsT := ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ)

private lemma primrec_matMapsAll :
    Primrec fun t : MatMapsT => matMapsAll t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have hsrc : Primrec fun t : MatMapsT => t.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec fun x : MatMapsT × List ℤ => x.1 := Primrec.fst
  have hv : Primrec fun x : MatMapsT × List ℤ => x.2 := Primrec.snd
  have hn : Primrec fun x : MatMapsT × List ℤ => x.1.1 := Primrec.fst.comp ht
  have hM : Primrec fun x : MatMapsT × List ℤ => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp ht)
  have hdst : Primrec fun x : MatMapsT × List ℤ => x.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hmv : Primrec fun x : MatMapsT × List ℤ => matMulVec x.1.1 x.1.2.1 x.2 :=
    (primrec_matMulVec.comp (Primrec.pair hn (Primrec.pair hM hv))).of_eq fun _ => rfl
  have hpred : Primrec fun x : MatMapsT × List ℤ => listMem (matMulVec x.1.1 x.1.2.1 x.2) x.1.2.2.2 :=
    (primrec_listMem.comp hmv hdst).of_eq fun _ => rfl
  exact (primrec_listAll
    (f := fun t : MatMapsT => t.2.2.1)
    (p := fun t v => listMem (matMulVec t.1 t.2.1 v) t.2.2.2)
    hsrc hpred).of_eq fun _ => rfl

/-- Positive semi-decider `yes`: verifies an explicit isomorphism pair `(A, C)` decoded from `t`. -/
private def yesCheck (p : Code × Code) (AC : List (List ℤ) × List (List ℤ)) : Bool :=
  let Ψ := p.1
  let Ψ₁ := p.2
  let n := Ψ.1
  let A := AC.1
  let C := AC.2
  let R := cleanVecs n Ψ.2.1
  let Cv := cleanVecs n Ψ.2.2
  let R₁ := cleanVecs n Ψ₁.2.1
  let C₁v := cleanVecs n Ψ₁.2.2
  let AT := matTranspose n A
  let CT := matTranspose n C
  decide (n = Ψ₁.1) &&
    matEqId n (matMul n A CT) &&
    matEqId n (matMul n CT A) &&
    matMapsAll n A R R₁ &&
    matMapsAll n CT R₁ R &&
    matMapsAll n C Cv C₁v &&
    matMapsAll n AT C₁v Cv

private def yes (p : Code × Code) (t : ℕ) : Bool :=
  match (Encodable.decode t : Option (List (List ℤ) × List (List ℤ))) with
  | none => false
  | some AC => yesCheck p AC

private abbrev YesX := (Code × Code) × (List (List ℤ) × List (List ℤ))

private lemma primrec_yes : Primrec₂ yes := by
  have hcheck : Primrec fun x : YesX => yesCheck x.1 x.2 := by
    have hp : Primrec fun x : YesX => x.1 := Primrec.fst
    have hAC : Primrec fun x : YesX => x.2 := Primrec.snd
    have hΨ : Primrec fun x : YesX => x.1.1 := Primrec.fst.comp hp
    have hΨ₁ : Primrec fun x : YesX => x.1.2 := Primrec.snd.comp hp
    have hn : Primrec fun x : YesX => x.1.1.1 := Primrec.fst.comp hΨ
    have hn₁ : Primrec fun x : YesX => x.1.2.1 := Primrec.fst.comp hΨ₁
    have hA : Primrec fun x : YesX => x.2.1 := Primrec.fst.comp hAC
    have hC : Primrec fun x : YesX => x.2.2 := Primrec.snd.comp hAC
    have hAT := primrec_matTranspose.comp hn hA
    have hCT := primrec_matTranspose.comp hn hC
    have hR := primrec_cleanVecs.comp hn (Primrec.fst.comp (Primrec.snd.comp hΨ))
    have hCv := primrec_cleanVecs.comp hn (Primrec.snd.comp (Primrec.snd.comp hΨ))
    have hR₁ := primrec_cleanVecs.comp hn (Primrec.fst.comp (Primrec.snd.comp hΨ₁))
    have hC₁v := primrec_cleanVecs.comp hn (Primrec.snd.comp (Primrec.snd.comp hΨ₁))
    have c1 := primrec_decide_eq hn hn₁
    have c2 := primrec_matEqId.comp hn (primrec_matMul.comp (Primrec.pair hn (Primrec.pair hA hCT)))
    have c3 := primrec_matEqId.comp hn (primrec_matMul.comp (Primrec.pair hn (Primrec.pair hCT hA)))
    have c4 := primrec_matMapsAll.comp (Primrec.pair hn (Primrec.pair hA (Primrec.pair hR hR₁)))
    have c5 := primrec_matMapsAll.comp (Primrec.pair hn (Primrec.pair hCT (Primrec.pair hR₁ hR)))
    have c6 := primrec_matMapsAll.comp (Primrec.pair hn (Primrec.pair hC (Primrec.pair hCv hC₁v)))
    have c7 := primrec_matMapsAll.comp (Primrec.pair hn (Primrec.pair hAT (Primrec.pair hC₁v hCv)))
    exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp c1 c2) c3) c4) c5) c6) c7).of_eq fun _ => rfl
  have hdec : Primrec fun q : (Code × Code) × ℕ =>
      (Encodable.decode q.2 : Option (List (List ℤ) × List (List ℤ))) :=
    Primrec.decode.comp Primrec.snd
  have hsome : Primrec₂ fun (q : (Code × Code) × ℕ) (AC : List (List ℤ) × List (List ℤ)) =>
      yesCheck q.1 AC :=
    (hcheck.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun ⟨_, _⟩ => rfl
  have hmain : Primrec fun q : (Code × Code) × ℕ => yes q.1 q.2 :=
    (Primrec.option_casesOn
      (o := fun q : (Code × Code) × ℕ => (Encodable.decode q.2 : Option (List (List ℤ) × List (List ℤ))))
      (f := fun _ => false)
      (g := fun q AC => yesCheck q.1 AC)
      hdec (Primrec.const false) hsome).of_eq fun ⟨p, t⟩ => by
        unfold yes; cases (Encodable.decode t : Option (List (List ℤ) × List (List ℤ))) <;> rfl
  exact hmain.of_eq fun ⟨_, _⟩ => rfl

private lemma yes_sound {Ψ Ψ₁ : Code} {t : ℕ} (h : yes (Ψ, Ψ₁) t = true) : Iso Ψ Ψ₁ := by
  unfold yes at h
  cases hd : (Encodable.decode t : Option (List (List ℤ) × List (List ℤ))) with
  | none => rw [hd] at h; simp at h
  | some AC =>
    rw [hd] at h
    rcases Ψ with ⟨n, L_R, L_C⟩
    rcases Ψ₁ with ⟨n₁, L_R₁, L_C₁⟩
    rcases AC with ⟨A_l, C_l⟩
    simp only [yesCheck, matMapsAll, Bool.and_eq_true, decide_eq_true_eq, matEqId_eq_true_iff,
      toMat_matMul, toMat_matTranspose, listAll_eq_true_iff, listMem_eq_true_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hn_eq, hACT⟩, hCTA⟩, hAR⟩, hCTR₁⟩, hCC⟩, hATC₁⟩
    subst hn_eq
    let A := toMat n A_l
    let C := toMat n C_l
    have hATC : Aᵀ * C = 1 := by
      have := congrArg Matrix.transpose hCTA
      simpa [Matrix.transpose_mul] using this
    have hCAT : C * Aᵀ = 1 := by
      have := congrArg Matrix.transpose hACT
      simpa [Matrix.transpose_mul] using this
    let φ : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun v => A *ᵥ v
        invFun := fun v => Cᵀ *ᵥ v
        map_add' := fun u v => Matrix.mulVec_add A u v
        map_smul' := fun r v => Matrix.mulVec_smul A r v
        left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hCTA, Matrix.one_mulVec]
        right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hACT, Matrix.one_mulVec] }
    let ψ : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun v => C *ᵥ v
        invFun := fun v => Aᵀ *ᵥ v
        map_add' := fun u v => Matrix.mulVec_add C u v
        map_smul' := fun r v => Matrix.mulVec_smul C r v
        left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hATC, Matrix.one_mulVec]
        right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hCAT, Matrix.one_mulVec] }
    refine ⟨rfl, φ, ψ, ?_, ?_, ?_⟩
    · ext v
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmem := hAR (ofVec u) ((mem_vecs_iff_mem_cleanVecs n L_R u).mp hu)
        rw [mem_vecs_iff_mem_cleanVecs]
        have heq : ofVec (φ u) = matMulVec n A_l (ofVec u) := by
          rw [← ofVec_toVec (n := n) (matMulVec n A_l (ofVec u)) (by simp [matMulVec]),
            toVec_matMulVec, toVec_ofVec]; rfl
        exact heq ▸ hmem
      · intro hv
        have hmem := hCTR₁ (ofVec v) ((mem_vecs_iff_mem_cleanVecs n L_R₁ v).mp hv)
        refine ⟨Cᵀ *ᵥ v, ?_, φ.apply_symm_apply v⟩
        rw [mem_vecs_iff_mem_cleanVecs]
        have heq : ofVec (Cᵀ *ᵥ v) = matMulVec n (matTranspose n C_l) (ofVec v) := by
          rw [← ofVec_toVec (n := n) (matMulVec n (matTranspose n C_l) (ofVec v)) (by simp [matMulVec]),
            toVec_matMulVec, toMat_matTranspose, toVec_ofVec]
        exact heq ▸ hmem
    · ext v
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmem := hCC (ofVec u) ((mem_vecs_iff_mem_cleanVecs n L_C u).mp hu)
        rw [mem_vecs_iff_mem_cleanVecs]
        have heq : ofVec (ψ u) = matMulVec n C_l (ofVec u) := by
          rw [← ofVec_toVec (n := n) (matMulVec n C_l (ofVec u)) (by simp [matMulVec]),
            toVec_matMulVec, toVec_ofVec]; rfl
        exact heq ▸ hmem
      · intro hv
        have hmem := hATC₁ (ofVec v) ((mem_vecs_iff_mem_cleanVecs n L_C₁ v).mp hv)
        refine ⟨Aᵀ *ᵥ v, ?_, ψ.apply_symm_apply v⟩
        rw [mem_vecs_iff_mem_cleanVecs]
        have heq : ofVec (Aᵀ *ᵥ v) = matMulVec n (matTranspose n A_l) (ofVec v) := by
          rw [← ofVec_toVec (n := n) (matMulVec n (matTranspose n A_l) (ofVec v)) (by simp [matMulVec]),
            toVec_matMulVec, toMat_matTranspose, toVec_ofVec]
        exact heq ▸ hmem
    · intro u v
      change u ⬝ᵥ v = (A *ᵥ u) ⬝ᵥ (C *ᵥ v)
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hATC,
        Matrix.one_mulVec]

private lemma yes_complete {Ψ Ψ₁ : Code} (h : Iso Ψ Ψ₁) : ∃ t : ℕ, yes (Ψ, Ψ₁) t = true := by
  rcases Ψ with ⟨n, L_R, L_C⟩
  rcases Ψ₁ with ⟨n₁, L_R₁, L_C₁⟩
  rcases h with ⟨hn_eq, φ, ψ, hφR, hψC, hpair⟩
  dsimp only at hn_eq
  subst hn_eq
  let A : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix' (φ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
  let C : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix' (ψ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
  let Ainv : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix' (φ.symm : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
  have hA_mul : ∀ v : Fin n → ℤ, A *ᵥ v = φ v := fun v =>
    LinearMap.toMatrix'_mulVec (φ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) v
  have hC_mul : ∀ v : Fin n → ℤ, C *ᵥ v = ψ v := fun v =>
    LinearMap.toMatrix'_mulVec (ψ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) v
  have hAAinv : A * Ainv = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, hA_mul, LinearMap.toMatrix'_mulVec]
    change φ (φ.symm (Pi.single j 1)) = 1 *ᵥ Pi.single j 1
    rw [φ.apply_symm_apply, Matrix.one_mulVec]
  have hATC : Aᵀ * C = 1 := by
    ext i j
    have h1 := hpair (Pi.single i 1) (Pi.single j 1)
    rw [← hA_mul, ← hC_mul, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec] at h1
    simpa [Matrix.one_apply, dotProduct, Pi.single_apply, Matrix.mulVec, eq_comm] using h1.symm
  have hCTA : Cᵀ * A = 1 := by
    have := congrArg Matrix.transpose hATC
    simpa [Matrix.transpose_mul] using this
  have hCT_eq : Cᵀ = Ainv := by
    calc Cᵀ = Cᵀ * 1 := (Matrix.mul_one _).symm
      _ = Cᵀ * (A * Ainv) := by rw [hAAinv]
      _ = (Cᵀ * A) * Ainv := by rw [Matrix.mul_assoc]
      _ = Ainv := by rw [hCTA, Matrix.one_mul]
  have hACT : A * Cᵀ = 1 := by rw [hCT_eq, hAAinv]
  have hCAT : C * Aᵀ = 1 := by
    have := congrArg Matrix.transpose hACT
    simpa [Matrix.transpose_mul] using this
  have hCT_inv : ∀ v, Cᵀ *ᵥ v = φ.symm v := fun v => by
    apply φ.injective
    rw [φ.apply_symm_apply, ← hA_mul, Matrix.mulVec_mulVec, hACT, Matrix.one_mulVec]
  have hAT_inv : ∀ v, Aᵀ *ᵥ v = ψ.symm v := fun v => by
    apply ψ.injective
    rw [ψ.apply_symm_apply, ← hC_mul, Matrix.mulVec_mulVec, hCAT, Matrix.one_mulVec]
  let AC : List (List ℤ) × List (List ℤ) := (ofMat A, ofMat C)
  refine ⟨Encodable.encode AC, ?_⟩
  simp only [yes, Encodable.encodek, yesCheck, matMapsAll, Bool.and_eq_true, decide_eq_true_eq,
    matEqId_eq_true_iff, toMat_matMul, toMat_matTranspose, toMat_ofMat, listAll_eq_true_iff,
    listMem_eq_true_iff, AC]
  refine ⟨⟨⟨⟨⟨⟨trivial, hACT⟩, hCTA⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro l hl
    have hlen : l.length = n := ((cleanVecs_props n L_R).2 l).mp hl |>.2
    have hvec : toVec n l ∈ vecs n L_R :=
      (mem_vecs_iff_mem_cleanVecs n L_R (toVec n l)).mpr (by rw [ofVec_toVec l hlen]; exact hl)
    have himg : φ (toVec n l) ∈ vecs n L_R₁ := hφR ▸ ⟨toVec n l, hvec, rfl⟩
    rw [mem_vecs_iff_mem_cleanVecs] at himg
    have heq : ofVec (φ (toVec n l)) = matMulVec n (ofMat A) l := by
      rw [← ofVec_toVec (n := n) (matMulVec n (ofMat A) l) (by simp [matMulVec]),
        toVec_matMulVec, toMat_ofMat, hA_mul]
    exact heq ▸ himg
  · intro l hl
    have hlen : l.length = n := ((cleanVecs_props n L_R₁).2 l).mp hl |>.2
    have hvec : toVec n l ∈ vecs n L_R₁ :=
      (mem_vecs_iff_mem_cleanVecs n L_R₁ (toVec n l)).mpr (by rw [ofVec_toVec l hlen]; exact hl)
    have hpre : φ.symm (toVec n l) ∈ vecs n L_R := by
      rw [← hφR] at hvec; rcases hvec with ⟨u, hu, he⟩; rw [← he, φ.symm_apply_apply]; exact hu
    rw [mem_vecs_iff_mem_cleanVecs] at hpre
    have heq : ofVec (φ.symm (toVec n l)) = matMulVec n (matTranspose n (ofMat C)) l := by
      rw [← ofVec_toVec (n := n) (matMulVec n (matTranspose n (ofMat C)) l) (by simp [matMulVec]),
        toVec_matMulVec, toMat_matTranspose, toMat_ofMat, hCT_inv]
    exact heq ▸ hpre
  · intro l hl
    have hlen : l.length = n := ((cleanVecs_props n L_C).2 l).mp hl |>.2
    have hvec : toVec n l ∈ vecs n L_C :=
      (mem_vecs_iff_mem_cleanVecs n L_C (toVec n l)).mpr (by rw [ofVec_toVec l hlen]; exact hl)
    have himg : ψ (toVec n l) ∈ vecs n L_C₁ := hψC ▸ ⟨toVec n l, hvec, rfl⟩
    rw [mem_vecs_iff_mem_cleanVecs] at himg
    have heq : ofVec (ψ (toVec n l)) = matMulVec n (ofMat C) l := by
      rw [← ofVec_toVec (n := n) (matMulVec n (ofMat C) l) (by simp [matMulVec]),
        toVec_matMulVec, toMat_ofMat, hC_mul]
    exact heq ▸ himg
  · intro l hl
    have hlen : l.length = n := ((cleanVecs_props n L_C₁).2 l).mp hl |>.2
    have hvec : toVec n l ∈ vecs n L_C₁ :=
      (mem_vecs_iff_mem_cleanVecs n L_C₁ (toVec n l)).mpr (by rw [ofVec_toVec l hlen]; exact hl)
    have hpre : ψ.symm (toVec n l) ∈ vecs n L_C := by
      rw [← hψC] at hvec; rcases hvec with ⟨u, hu, he⟩; rw [← he, ψ.symm_apply_apply]; exact hu
    rw [mem_vecs_iff_mem_cleanVecs] at hpre
    have heq : ofVec (ψ.symm (toVec n l)) = matMulVec n (matTranspose n (ofMat A)) l := by
      rw [← ofVec_toVec (n := n) (matMulVec n (matTranspose n (ofMat A)) l) (by simp [matMulVec]),
        toVec_matMulVec, toMat_matTranspose, toMat_ofMat, hAT_inv]
    exact heq ▸ hpre

/-- Certificate type for certifying non-isomorphism `¬ Iso Ψ Ψ₁`. -/
private abbrev NoCert :=
  (ℕ × ℕ) ×
  (List (List ℤ) × List (List ℤ) × List (List ℤ)) ×
  (List (List ℤ) × List (List ℤ) × List (List ℤ)) ×
  (ℕ × List (List ℤ))

private def matDvdNat (n N : ℕ) (M : List (List ℤ)) : Bool :=
  listAll (fun i => listAll (fun j => intDvdNat N (getEntry M i j)) (List.range n)) (List.range n)

private abbrev MatDvdT := ℕ × ℕ × List (List ℤ)

private lemma primrec_matDvdNat :
    Primrec fun t : MatDvdT => matDvdNat t.1 t.2.1 t.2.2 := by
  unfold matDvdNat
  have hn : Primrec fun t : MatDvdT => t.1 := Primrec.fst
  refine primrec_listAll
    (f := fun t : MatDvdT => List.range t.1)
    (p := fun t i => listAll (fun j => intDvdNat t.2.1 (getEntry t.2.2 i j)) (List.range t.1))
    (Primrec.list_range.comp hn) ?_
  refine primrec_listAll
    (f := fun q : MatDvdT × ℕ => List.range q.1.1)
    (p := fun q j => intDvdNat q.1.2.1 (getEntry q.1.2.2 q.2 j))
    (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
  have hx1 : Primrec fun x : (MatDvdT × ℕ) × ℕ => x.1 := Primrec.fst
  have ht : Primrec fun x : (MatDvdT × ℕ) × ℕ => x.1.1 := Primrec.fst.comp hx1
  have hN : Primrec fun x : (MatDvdT × ℕ) × ℕ => x.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp ht)
  have hM : Primrec fun x : (MatDvdT × ℕ) × ℕ => x.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp ht)
  have hi : Primrec fun x : (MatDvdT × ℕ) × ℕ => x.1.2 := Primrec.snd.comp hx1
  have hj : Primrec fun x : (MatDvdT × ℕ) × ℕ => x.2 := Primrec.snd
  exact (primrec_intDvdNat.comp hN
    (primrec_getEntry.comp (Primrec.pair hM (Primrec.pair hi hj)))).of_eq fun _ => rfl

private def matMapsScale (n N : ℕ) (M src dst : List (List ℤ)) : Bool :=
  listAll (fun α => listAny (fun α₁ => decide (matMulVec n M α = scaleVec n (N : ℤ) α₁)) dst) src

private abbrev MatScaleT := ℕ × ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ)

private lemma primrec_matMapsScale :
    Primrec fun t : MatScaleT => matMapsScale t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  unfold matMapsScale
  have hsrc : Primrec fun t : MatScaleT => t.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdst_q : Primrec fun q : MatScaleT × List ℤ => q.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  refine primrec_listAll
    (f := fun t : MatScaleT => t.2.2.2.1)
    (p := fun t α => listAny (fun α₁ => decide (matMulVec t.1 t.2.2.1 α = scaleVec t.1 (t.2.1 : ℤ) α₁)) t.2.2.2.2)
    hsrc ?_
  refine primrec_listAny
    (f := fun q : MatScaleT × List ℤ => q.1.2.2.2.2)
    (p := fun q α₁ => decide (matMulVec q.1.1 q.1.2.2.1 q.2 = scaleVec q.1.1 (q.1.2.1 : ℤ) α₁))
    hdst_q ?_
  have hx1 : Primrec fun x : (MatScaleT × List ℤ) × List ℤ => x.1 := Primrec.fst
  have ht : Primrec fun x : (MatScaleT × List ℤ) × List ℤ => x.1.1 := Primrec.fst.comp hx1
  have hn : Primrec fun x : (MatScaleT × List ℤ) × List ℤ => x.1.1.1 := Primrec.fst.comp ht
  have hN : Primrec fun x : (MatScaleT × List ℤ) × List ℤ => x.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp ht)
  have hM : Primrec fun x : (MatScaleT × List ℤ) × List ℤ => x.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hα : Primrec fun x : (MatScaleT × List ℤ) × List ℤ => x.1.2 := Primrec.snd.comp hx1
  have hα₁ : Primrec fun x : (MatScaleT × List ℤ) × List ℤ => x.2 := Primrec.snd
  have hlhs := primrec_matMulVec.comp (Primrec.pair hn (Primrec.pair hM hα))
  have hrhs := primrec_scaleVec.comp (Primrec.pair hn (Primrec.pair (primrec_int_ofNat.comp hN) hα₁))
  exact (primrec_decide_eq hlhs hrhs).of_eq fun _ => rfl

private def orthCheck (n : ℕ) (ks Cs : List (List ℤ)) : Bool :=
  listAll (fun v => decide (v.length = n) && listAll (fun y => decide (dotVec n v y = 0)) Cs) ks

private abbrev OrthT := ℕ × List (List ℤ) × List (List ℤ)

private lemma primrec_orthCheck :
    Primrec fun t : OrthT => orthCheck t.1 t.2.1 t.2.2 := by
  unfold orthCheck
  have hks : Primrec fun t : OrthT => t.2.1 := Primrec.fst.comp Primrec.snd
  refine primrec_listAll
    (f := fun t : OrthT => t.2.1)
    (p := fun t v => decide (v.length = t.1) && listAll (fun y => decide (dotVec t.1 v y = 0)) t.2.2)
    hks ?_
  have hq_n : Primrec fun q : OrthT × List ℤ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hq_Cs : Primrec fun q : OrthT × List ℤ => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hq_v : Primrec fun q : OrthT × List ℤ => q.2 := Primrec.snd
  refine (Primrec.and.comp (primrec_decide_eq (Primrec.list_length.comp hq_v) hq_n) ?_).of_eq fun _ => rfl
  refine primrec_listAll
    (f := fun q : OrthT × List ℤ => q.1.2.2)
    (p := fun q y => decide (dotVec q.1.1 q.2 y = 0))
    hq_Cs ?_
  exact (primrec_decide_eq
    (primrec_dotVec.comp (Primrec.pair (hq_n.comp Primrec.fst)
      (Primrec.pair (hq_v.comp Primrec.fst) Primrec.snd)))
    (Primrec.const (0 : ℤ))).of_eq fun _ => rfl

private def retractCheck (n r : ℕ) (P ks : List (List ℤ)) : Bool :=
  listAll (fun i => listAll (fun j =>
    decide (dotVec n ((P[i]?).getD []) ((ks[j]?).getD []) = if i = j then 1 else 0))
    (List.range r)) (List.range r)

private abbrev RetractT := ℕ × ℕ × List (List ℤ) × List (List ℤ)

private lemma primrec_retractCheck :
    Primrec fun t : RetractT => retractCheck t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  unfold retractCheck
  have hr : Primrec fun t : RetractT => t.2.1 := Primrec.fst.comp Primrec.snd
  refine primrec_listAll
    (f := fun t : RetractT => List.range t.2.1)
    (p := fun t i => listAll (fun j =>
      decide (dotVec t.1 ((t.2.2.1[i]?).getD []) ((t.2.2.2[j]?).getD []) = if i = j then 1 else 0))
      (List.range t.2.1))
    (Primrec.list_range.comp hr) ?_
  refine primrec_listAll
    (f := fun q : RetractT × ℕ => List.range q.1.2.1)
    (p := fun q j => decide (dotVec q.1.1 ((q.1.2.2.1[q.2]?).getD []) ((q.1.2.2.2[j]?).getD []) =
      if q.2 = j then (1 : ℤ) else 0))
    (Primrec.list_range.comp (hr.comp Primrec.fst)) ?_
  have hx1 : Primrec fun x : (RetractT × ℕ) × ℕ => x.1 := Primrec.fst
  have ht : Primrec fun x : (RetractT × ℕ) × ℕ => x.1.1 := Primrec.fst.comp hx1
  have hn : Primrec fun x : (RetractT × ℕ) × ℕ => x.1.1.1 := Primrec.fst.comp ht
  have hP : Primrec fun x : (RetractT × ℕ) × ℕ => x.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hks : Primrec fun x : (RetractT × ℕ) × ℕ => x.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht))
  have hi : Primrec fun x : (RetractT × ℕ) × ℕ => x.1.2 := Primrec.snd.comp hx1
  have hj : Primrec fun x : (RetractT × ℕ) × ℕ => x.2 := Primrec.snd
  have hPi := Primrec.option_getD.comp (Primrec.list_getElem?.comp hP hi) (Primrec.const [])
  have hkj := Primrec.option_getD.comp (Primrec.list_getElem?.comp hks hj) (Primrec.const [])
  exact (primrec_decide_eq
    (primrec_dotVec.comp (Primrec.pair hn (Primrec.pair hPi hkj)))
    (Primrec.ite (Primrec.eq.comp hi hj) (Primrec.const (1 : ℤ)) (Primrec.const (0 : ℤ)))).of_eq
    fun _ => rfl

/-- Check that a finite pair `(w, U₀)` passes all 5 criterion checks (a)–(e). -/
private def pairMatches (n s r N : ℕ) (R Cv R₁ C₁v k' Adj : List (List ℤ))
    (w U₀ : List (List ℤ)) : Bool :=
  let B₁ := matFromCols n (w ++ k')
  let B₁T := matTranspose n B₁
  let AdjT := matTranspose n Adj
  let D_U := blockDiagMat s r U₀
  let D_0 := blockDiagZero s r
  let M_U := matMul n (matMul n B₁ D_U) Adj
  let M_0 := matMul n (matMul n B₁ D_0) Adj
  let M_0T := matMul n (matMul n AdjT D_0) B₁T
  let detU := detList r U₀
  decide ((detList n B₁).natAbs = N) &&
    (intDvdNat N (detU - 1) || intDvdNat N (detU + 1)) &&
    matDvdNat n N M_U &&
    matMapsScale n N M_0 R R₁ &&
    matMapsScale n N M_0T C₁v Cv

private def noCertCheck (p : Code × Code) (cert : NoCert) : Bool :=
  let Ψ := p.1
  let Ψ₁ := p.2
  let n := Ψ.1
  let R := cleanVecs n Ψ.2.1
  let Cv := cleanVecs n Ψ.2.2
  let R₁ := cleanVecs n Ψ₁.2.1
  let C₁v := cleanVecs n Ψ₁.2.2
  let s := cert.1.1
  let s₁ := cert.1.2
  let r := n - s
  let r₁ := n - s₁
  let b := cert.2.1.1
  let k := cert.2.1.2.1
  let P := cert.2.1.2.2
  let b' := cert.2.2.1.1
  let k' := cert.2.2.1.2.1
  let P' := cert.2.2.1.2.2
  let N := cert.2.2.2.1
  let Adj := cert.2.2.2.2
  let B := matFromCols n (b ++ k)
  let B' := matFromCols n (b' ++ k')
  let valid :=
    decide (s ≤ n) && decide (s₁ ≤ n) &&
    decide (b.length = s) && listAll (fun v => listMem v R) b &&
    decide (k.length = r) && orthCheck n k Cv && retractCheck n r P k &&
    decide (0 < N) && decide ((detList n B).natAbs = N) && matEqScaleId n N (matMul n B Adj) &&
    decide (b'.length = s₁) && listAll (fun v => listMem v R₁) b' &&
    decide (k'.length = r₁) && orthCheck n k' C₁v && retractCheck n r₁ P' k' &&
    !(decide (detList n B' = 0))
  let valsN := (List.range N).map Int.ofNat
  let uMats := tuplesList r (tuplesList r valsN)
  let wTuples := tuplesList s R₁
  valid &&
    (!(decide (s = s₁)) || !(decide (R.length = R₁.length)) || !(decide (Cv.length = C₁v.length)) ||
      !(listAny (fun w => listAny (fun U₀ => pairMatches n s r N R Cv R₁ C₁v k' Adj w U₀) uMats) wTuples))

private def no (p : Code × Code) (t : ℕ) : Bool :=
  if p.1.1 ≠ p.2.1 then true
  else
    match (Encodable.decode t : Option NoCert) with
    | none => false
    | some cert => noCertCheck p cert

private abbrev PairCtx :=
  ((ℕ × ℕ × ℕ × ℕ) × (List (List ℤ) × List (List ℤ) × List (List ℤ) × List (List ℤ))) ×
    (List (List ℤ) × List (List ℤ))
private abbrev PairArg := PairCtx × (List (List ℤ) × List (List ℤ))

private lemma primrec_pairMatches :
    Primrec fun a : PairArg =>
      pairMatches a.1.1.1.1 a.1.1.1.2.1 a.1.1.1.2.2.1 a.1.1.1.2.2.2
        a.1.1.2.1 a.1.1.2.2.1 a.1.1.2.2.2.1 a.1.1.2.2.2.2
        a.1.2.1 a.1.2.2 a.2.1 a.2.2 := by
  have ha1 : Primrec fun a : PairArg => a.1 := Primrec.fst
  have ha11 : Primrec fun a : PairArg => a.1.1 := Primrec.fst.comp ha1
  have ha111 : Primrec fun a : PairArg => a.1.1.1 := Primrec.fst.comp ha11
  have ha112 : Primrec fun a : PairArg => a.1.1.2 := Primrec.snd.comp ha11
  have ha12 : Primrec fun a : PairArg => a.1.2 := Primrec.snd.comp ha1
  have ha2 : Primrec fun a : PairArg => a.2 := Primrec.snd
  have hn : Primrec fun a : PairArg => a.1.1.1.1 := Primrec.fst.comp ha111
  have hs : Primrec fun a : PairArg => a.1.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp ha111)
  have hr : Primrec fun a : PairArg => a.1.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha111))
  have hN : Primrec fun a : PairArg => a.1.1.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha111))
  have hR : Primrec fun a : PairArg => a.1.1.2.1 := Primrec.fst.comp ha112
  have hCv : Primrec fun a : PairArg => a.1.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp ha112)
  have hR₁ : Primrec fun a : PairArg => a.1.1.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha112))
  have hC₁v : Primrec fun a : PairArg => a.1.1.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha112))
  have hk' : Primrec fun a : PairArg => a.1.2.1 := Primrec.fst.comp ha12
  have hAdj : Primrec fun a : PairArg => a.1.2.2 := Primrec.snd.comp ha12
  have hw : Primrec fun a : PairArg => a.2.1 := Primrec.fst.comp ha2
  have hU₀ : Primrec fun a : PairArg => a.2.2 := Primrec.snd.comp ha2
  have hB₁ := primrec_matTranspose.comp hn (Primrec.list_append.comp hw hk')
  have hB₁T := primrec_matTranspose.comp hn hB₁
  have hAdjT := primrec_matTranspose.comp hn hAdj
  have hDU := primrec_blockDiagMat.comp (Primrec.pair hs (Primrec.pair hr hU₀))
  have hD0 := primrec_blockDiagZero.comp hs hr
  have hMU := primrec_matMul.comp (Primrec.pair hn (Primrec.pair
    (primrec_matMul.comp (Primrec.pair hn (Primrec.pair hB₁ hDU))) hAdj))
  have hM0 := primrec_matMul.comp (Primrec.pair hn (Primrec.pair
    (primrec_matMul.comp (Primrec.pair hn (Primrec.pair hB₁ hD0))) hAdj))
  have hM0T := primrec_matMul.comp (Primrec.pair hn (Primrec.pair
    (primrec_matMul.comp (Primrec.pair hn (Primrec.pair hAdjT hD0))) hB₁T))
  have hdetU := primrec_detList.comp hr hU₀
  have c1 := primrec_decide_eq (primrec_int_natAbs.comp (primrec_detList.comp hn hB₁)) hN
  have c2 := Primrec.or.comp
    (primrec_intDvdNat.comp hN (primrec_int_sub.comp hdetU (Primrec.const (1 : ℤ))))
    (primrec_intDvdNat.comp hN (primrec_int_add.comp hdetU (Primrec.const (1 : ℤ))))
  have c3 := primrec_matDvdNat.comp (Primrec.pair hn (Primrec.pair hN hMU))
  have c4 := primrec_matMapsScale.comp (Primrec.pair hn (Primrec.pair hN (Primrec.pair hM0 (Primrec.pair hR hR₁))))
  have c5 := primrec_matMapsScale.comp (Primrec.pair hn (Primrec.pair hN (Primrec.pair hM0T (Primrec.pair hC₁v hCv))))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) c3) c4) c5).of_eq
    fun _ => rfl

private abbrev NoArg := (Code × Code) × NoCert

private lemma primrec_no : Primrec₂ no := by
  have hcert : Primrec fun x : NoArg => noCertCheck x.1 x.2 := by
    have hp : Primrec fun x : NoArg => x.1 := Primrec.fst
    have hc : Primrec fun x : NoArg => x.2 := Primrec.snd
    have hΨ : Primrec fun x : NoArg => x.1.1 := Primrec.fst.comp hp
    have hΨ₁ : Primrec fun x : NoArg => x.1.2 := Primrec.snd.comp hp
    have hn : Primrec fun x : NoArg => x.1.1.1 := Primrec.fst.comp hΨ
    have hR := primrec_cleanVecs.comp hn (Primrec.fst.comp (Primrec.snd.comp hΨ))
    have hCv := primrec_cleanVecs.comp hn (Primrec.snd.comp (Primrec.snd.comp hΨ))
    have hR₁ := primrec_cleanVecs.comp hn (Primrec.fst.comp (Primrec.snd.comp hΨ₁))
    have hC₁v := primrec_cleanVecs.comp hn (Primrec.snd.comp (Primrec.snd.comp hΨ₁))
    have hs : Primrec fun x : NoArg => x.2.1.1 := Primrec.fst.comp (Primrec.fst.comp hc)
    have hs₁ : Primrec fun x : NoArg => x.2.1.2 := Primrec.snd.comp (Primrec.fst.comp hc)
    have hr := Primrec.nat_sub.comp hn hs
    have hr₁ := Primrec.nat_sub.comp hn hs₁
    have hc2 : Primrec fun x : NoArg => x.2.2 := Primrec.snd.comp hc
    have hc21 : Primrec fun x : NoArg => x.2.2.1 := Primrec.fst.comp hc2
    have hc22 : Primrec fun x : NoArg => x.2.2.2 := Primrec.snd.comp hc2
    have hc221 : Primrec fun x : NoArg => x.2.2.2.1 := Primrec.fst.comp hc22
    have hc222 : Primrec fun x : NoArg => x.2.2.2.2 := Primrec.snd.comp hc22
    have hb : Primrec fun x : NoArg => x.2.2.1.1 := Primrec.fst.comp hc21
    have hk : Primrec fun x : NoArg => x.2.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hc21)
    have hP : Primrec fun x : NoArg => x.2.2.1.2.2 := Primrec.snd.comp (Primrec.snd.comp hc21)
    have hb' : Primrec fun x : NoArg => x.2.2.2.1.1 := Primrec.fst.comp hc221
    have hk' : Primrec fun x : NoArg => x.2.2.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp hc221)
    have hP' : Primrec fun x : NoArg => x.2.2.2.1.2.2 := Primrec.snd.comp (Primrec.snd.comp hc221)
    have hN : Primrec fun x : NoArg => x.2.2.2.2.1 := Primrec.fst.comp hc222
    have hAdj : Primrec fun x : NoArg => x.2.2.2.2.2 := Primrec.snd.comp hc222
    have hB := primrec_matTranspose.comp hn (Primrec.list_append.comp hb hk)
    have hB' := primrec_matTranspose.comp hn (Primrec.list_append.comp hb' hk')
    have v1 := primrec_decide_le hs hn
    have v2 := primrec_decide_le hs₁ hn
    have v3 := primrec_decide_eq (Primrec.list_length.comp hb) hs
    have v4 := primrec_listAll
      (f := fun x : NoArg => x.2.2.1.1)
      (p := fun x v => listMem v (cleanVecs x.1.1.1 x.1.1.2.1))
      hb
      ((primrec_listMem.comp Primrec.snd (hR.comp Primrec.fst)).of_eq fun _ => rfl)
    have v5 := primrec_decide_eq (Primrec.list_length.comp hk) hr
    have v6 := primrec_orthCheck.comp (Primrec.pair hn (Primrec.pair hk hCv))
    have v7 := primrec_retractCheck.comp (Primrec.pair hn (Primrec.pair hr (Primrec.pair hP hk)))
    have v8 := primrec_decide_lt (Primrec.const 0) hN
    have v9 := primrec_decide_eq (primrec_int_natAbs.comp (primrec_detList.comp hn hB)) hN
    have v10 := primrec_matEqScaleId.comp (Primrec.pair hn (Primrec.pair hN
      (primrec_matMul.comp (Primrec.pair hn (Primrec.pair hB hAdj)))))
    have v11 := primrec_decide_eq (Primrec.list_length.comp hb') hs₁
    have v12 := primrec_listAll
      (f := fun x : NoArg => x.2.2.2.1.1)
      (p := fun x v => listMem v (cleanVecs x.1.1.1 x.1.2.2.1))
      hb'
      ((primrec_listMem.comp Primrec.snd (hR₁.comp Primrec.fst)).of_eq fun _ => rfl)
    have v13 := primrec_decide_eq (Primrec.list_length.comp hk') hr₁
    have v14 := primrec_orthCheck.comp (Primrec.pair hn (Primrec.pair hk' hC₁v))
    have v15 := primrec_retractCheck.comp (Primrec.pair hn (Primrec.pair hr₁ (Primrec.pair hP' hk')))
    have v16 := Primrec.not.comp (primrec_decide_eq (primrec_detList.comp hn hB') (Primrec.const (0 : ℤ)))
    have hvalid :=
      Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
          (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
            (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp v1 v2) v3) v4) v5) v6) v7) v8)
          v9) v10) v11) v12) v13) v14) v15) v16
    have hvalsN : Primrec fun x : NoArg => (List.range x.2.2.2.2.1).map Int.ofNat :=
      (Primrec.list_map (g := fun (_ : NoArg) (m : ℕ) => Int.ofNat m)
        (Primrec.list_range.comp hN) (primrec_int_ofNat.comp Primrec.snd)).of_eq fun _ => rfl
    have huMats := primrec_tuplesList.comp hr (primrec_tuplesList.comp hr hvalsN)
    have hwTuples := primrec_tuplesList.comp hs hR₁
    have hctx : Primrec fun x : NoArg =>
        (((x.1.1.1, x.2.1.1, x.1.1.1 - x.2.1.1, x.2.2.2.2.1),
          (cleanVecs x.1.1.1 x.1.1.2.1, cleanVecs x.1.1.1 x.1.1.2.2,
           cleanVecs x.1.1.1 x.1.2.2.1, cleanVecs x.1.1.1 x.1.2.2.2)),
         (x.2.2.2.1.2.1, x.2.2.2.2.2)) :=
      (Primrec.pair
        (Primrec.pair (Primrec.pair hn (Primrec.pair hs (Primrec.pair hr hN)))
          (Primrec.pair hR (Primrec.pair hCv (Primrec.pair hR₁ hC₁v))))
        (Primrec.pair hk' hAdj)).of_eq fun _ => rfl
    have hpm : Primrec fun y : (NoArg × List (List ℤ)) × List (List ℤ) =>
        pairMatches y.1.1.1.1.1 y.1.1.2.1.1 (y.1.1.1.1.1 - y.1.1.2.1.1) y.1.1.2.2.2.2.1
          (cleanVecs y.1.1.1.1.1 y.1.1.1.1.2.1) (cleanVecs y.1.1.1.1.1 y.1.1.1.1.2.2)
          (cleanVecs y.1.1.1.1.1 y.1.1.1.2.2.1) (cleanVecs y.1.1.1.1.1 y.1.1.1.2.2.2)
          y.1.1.2.2.2.1.2.1 y.1.1.2.2.2.2.2 y.1.2 y.2 :=
      (primrec_pairMatches.comp
        (Primrec.pair (hctx.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq fun _ => rfl
    have hanyInner : Primrec fun q : NoArg × List (List ℤ) =>
        listAny (fun U₀ => pairMatches q.1.1.1.1 q.1.2.1.1 (q.1.1.1.1 - q.1.2.1.1) q.1.2.2.2.2.1
          (cleanVecs q.1.1.1.1 q.1.1.1.2.1) (cleanVecs q.1.1.1.1 q.1.1.1.2.2)
          (cleanVecs q.1.1.1.1 q.1.1.2.2.1) (cleanVecs q.1.1.1.1 q.1.1.2.2.2)
          q.1.2.2.2.1.2.1 q.1.2.2.2.2.2 q.2 U₀)
          (tuplesList (q.1.1.1.1 - q.1.2.1.1) (tuplesList (q.1.1.1.1 - q.1.2.1.1)
            ((List.range q.1.2.2.2.2.1).map Int.ofNat))) :=
      (primrec_listAny
        (f := fun q : NoArg × List (List ℤ) =>
          tuplesList (q.1.1.1.1 - q.1.2.1.1) (tuplesList (q.1.1.1.1 - q.1.2.1.1)
            ((List.range q.1.2.2.2.2.1).map Int.ofNat)))
        (p := fun q U₀ => pairMatches q.1.1.1.1 q.1.2.1.1 (q.1.1.1.1 - q.1.2.1.1) q.1.2.2.2.2.1
          (cleanVecs q.1.1.1.1 q.1.1.1.2.1) (cleanVecs q.1.1.1.1 q.1.1.1.2.2)
          (cleanVecs q.1.1.1.1 q.1.1.2.2.1) (cleanVecs q.1.1.1.1 q.1.1.2.2.2)
          q.1.2.2.2.1.2.1 q.1.2.2.2.2.2 q.2 U₀)
        (huMats.comp Primrec.fst) hpm).of_eq fun _ => rfl
    have hany := primrec_listAny
      (f := fun x : NoArg => tuplesList x.2.1.1 (cleanVecs x.1.1.1 x.1.2.2.1))
      (p := fun x w => listAny (fun U₀ => pairMatches x.1.1.1 x.2.1.1 (x.1.1.1 - x.2.1.1) x.2.2.2.2.1
        (cleanVecs x.1.1.1 x.1.1.2.1) (cleanVecs x.1.1.1 x.1.1.2.2)
        (cleanVecs x.1.1.1 x.1.2.2.1) (cleanVecs x.1.1.1 x.1.2.2.2)
        x.2.2.2.1.2.1 x.2.2.2.2.2 w U₀)
        (tuplesList (x.1.1.1 - x.2.1.1) (tuplesList (x.1.1.1 - x.2.1.1)
          ((List.range x.2.2.2.2.1).map Int.ofNat))))
      hwTuples hanyInner
    have hfail := Primrec.or.comp
      (Primrec.or.comp
        (Primrec.or.comp
          (Primrec.not.comp (primrec_decide_eq hs hs₁))
          (Primrec.not.comp (primrec_decide_eq (Primrec.list_length.comp hR) (Primrec.list_length.comp hR₁))))
        (Primrec.not.comp (primrec_decide_eq (Primrec.list_length.comp hCv) (Primrec.list_length.comp hC₁v))))
      (Primrec.not.comp hany)
    exact (Primrec.and.comp hvalid hfail).of_eq fun x => by
      dsimp only [noCertCheck, matFromCols]; rfl
  have hneq : PrimrecPred fun x : (Code × Code) × ℕ => x.1.1.1 ≠ x.1.2.1 :=
    PrimrecPred.not (Primrec.eq.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  have hdec : Primrec fun q : (Code × Code) × ℕ => (Encodable.decode q.2 : Option NoCert) :=
    Primrec.decode.comp Primrec.snd
  have hsome : Primrec₂ fun (q : (Code × Code) × ℕ) (cert : NoCert) => noCertCheck q.1 cert :=
    (hcert.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq fun ⟨_, _⟩ => rfl
  have hopt : Primrec fun q : (Code × Code) × ℕ =>
      match (Encodable.decode q.2 : Option NoCert) with
      | none => false
      | some cert => noCertCheck q.1 cert :=
    (Primrec.option_casesOn
      (o := fun q : (Code × Code) × ℕ => (Encodable.decode q.2 : Option NoCert))
      (f := fun _ => false)
      (g := fun q cert => noCertCheck q.1 cert)
      hdec (Primrec.const false) hsome).of_eq fun ⟨p, t⟩ => by
        cases (Encodable.decode t : Option NoCert) <;> rfl
  have hmain : Primrec fun q : (Code × Code) × ℕ => no q.1 q.2 :=
    (Primrec.ite hneq (Primrec.const true) hopt).of_eq fun _ => rfl
  exact hmain.of_eq fun ⟨_, _⟩ => rfl

/-- Helper: column-block matrix helper for `toMat n (matFromCols n (w ++ k'))`. -/
private lemma toMat_matFromCols_append {n s r : ℕ} (_hsr : s + r = n)
    (w k : List (List ℤ)) (hw : w.length = s) :
    ∀ (i j : Fin n),
      toMat n (matFromCols n (w ++ k)) i j =
        if j.val < s then toVec n ((w[j.val]?).getD []) i
        else toVec n ((k[j.val - s]?).getD []) i := by
  intro i j
  simp only [toMat, matFromCols, matTranspose, getEntry, getInt, List.getElem?_map,
    List.getElem?_range i.isLt, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    toVec]
  by_cases hj : j.val < s
  · rw [if_pos hj, List.getElem?_append_left (hw ▸ hj)]
  · rw [if_neg hj, List.getElem?_append_right (by omega), hw]

/-- Soundness of `no`: if `IsRootDatum Ψ`, `IsRootDatum Ψ₁`, and `no (Ψ, Ψ₁) t = true`, then `¬ Iso Ψ Ψ₁`. -/
private lemma no_sound {Ψ Ψ₁ : Code} {t : ℕ} (hRD : IsRootDatum Ψ) (hRD₁ : IsRootDatum Ψ₁)
    (hno : no (Ψ, Ψ₁) t = true) : ¬ Iso Ψ Ψ₁ := by
  classical
  intro hiso
  rcases Ψ with ⟨n, L_R, L_C⟩
  rcases Ψ₁ with ⟨n₁, L_R₁, L_C₁⟩
  rcases hiso with ⟨hn_eq, φ, ψ, hφR, hψC, hpair⟩
  dsimp only at hn_eq
  subst hn_eq
  simp only [no, ne_eq, not_true_eq_false, ↓reduceIte] at hno
  cases hd : (Encodable.decode t : Option NoCert) with
  | none => rw [hd] at hno; simp at hno
  | some cert =>
    rw [hd] at hno
    rcases cert with ⟨⟨s, s₁⟩, ⟨b, k, P⟩, ⟨b', k', P'⟩, ⟨N, Adj⟩⟩
    let R := cleanVecs n L_R
    let Cv := cleanVecs n L_C
    let R₁ := cleanVecs n L_R₁
    let C₁v := cleanVecs n L_C₁
    let r := n - s
    let r₁ := n - s₁
    let B_l := matFromCols n (b ++ k)
    let B'_l := matFromCols n (b' ++ k')
    simp only [noCertCheck, orthCheck, retractCheck, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, listAll_eq_true_iff,
      listMem_eq_true_iff, List.mem_range, matEqScaleId_eq_true_iff, toMat_matMul,
      detList_eq_det] at hno
    rcases hno with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_le, hs₁_le⟩, hb_len⟩, hb_R⟩, hk_len⟩, hk_orth⟩, hPk⟩,
      hN_pos⟩, hB_det_N⟩, hB_Adj⟩, hb'_len⟩, hb'_R₁⟩, hk'_len⟩, hk'_orth⟩, hP'k'⟩, hB'_det_ne⟩,
      hfail⟩
    -- Establish finrank facts: s = finrank V_R, s₁ = finrank V_{R₁}
    let V_R : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (ofInt '' vecs n L_R)
    let K_Q : Submodule ℚ (Fin n → ℚ) := orthInt (vecs n L_C)
    let V_R₁ : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (ofInt '' vecs n L_R₁)
    let K₁_Q : Submodule ℚ (Fin n → ℚ) := orthInt (vecs n L_C₁)
    have hcols_indep : ∀ (s₀ : ℕ) (hs₀ : s₀ ≤ n) (b₀ k₀ : List (List ℤ))
        (hb₀_len : b₀.length = s₀) (hk₀_len : k₀.length = n - s₀)
        (hdet : (toMat n (matFromCols n (b₀ ++ k₀))).det ≠ 0),
        LinearIndependent ℚ (fun j : Fin s₀ => ofInt (toVec n ((b₀[j.val]?).getD []))) ∧
        LinearIndependent ℚ (fun j : Fin (n - s₀) => ofInt (toVec n ((k₀[j.val]?).getD []))) := by
      intro s₀ hs₀ b₀ k₀ hb₀_len hk₀_len hdet
      let M := toMat n (matFromCols n (b₀ ++ k₀))
      let M_Q : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)
      have hMQ_det : M_Q.det ≠ 0 := by
        rw [show M_Q.det = (Int.castRingHom ℚ) M.det from (RingHom.map_det (Int.castRingHom ℚ) M).symm]
        exact Int.cast_ne_zero.mpr hdet
      have hli_all : LinearIndependent ℚ (fun j : Fin n => fun i : Fin n => M_Q i j) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmul : M_Q *ᵥ g = 0 := by
          funext i; have hi := congrFun hg i
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
        have hg0 : g = 0 := by
          have h1 := congrArg ((M_Q.det⁻¹ • M_Q.adjugate) *ᵥ ·) hmul
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.adjugate_mul,
            smul_smul, inv_mul_cancel₀ hMQ_det, one_smul, Matrix.one_mulVec] at h1
          exact h1
        intro j; exact congrFun hg0 j
      have hcol_eq : ∀ j : Fin n, (fun i => M_Q i j) =
          if j.val < s₀ then ofInt (toVec n ((b₀[j.val]?).getD []))
          else ofInt (toVec n ((k₀[j.val - s₀]?).getD [])) := fun j => by
        funext i
        have h1 := toMat_matFromCols_append (Nat.add_sub_of_le hs₀) b₀ k₀ hb₀_len i j
        simp only [M_Q, M, Matrix.map_apply, eq_intCast, h1]
        split_ifs <;> rfl
      constructor
      · have hfun : (fun j : Fin s₀ => ofInt (toVec n ((b₀[j.val]?).getD []))) =
            (fun j : Fin n => fun i : Fin n => M_Q i j) ∘
              (fun j : Fin s₀ => (⟨j.val, by omega⟩ : Fin n)) := by
          funext j
          rw [Function.comp_apply, hcol_eq ⟨j.val, by omega⟩, if_pos j.isLt]
        rw [hfun]
        exact hli_all.comp _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      · have hfun : (fun j : Fin (n - s₀) => ofInt (toVec n ((k₀[j.val]?).getD []))) =
            (fun j : Fin n => fun i : Fin n => M_Q i j) ∘
              (fun j : Fin (n - s₀) => (⟨s₀ + j.val, by have := j.isLt; omega⟩ : Fin n)) := by
          funext j
          rw [Function.comp_apply, hcol_eq ⟨s₀ + j.val, by have := j.isLt; omega⟩,
            if_neg (Nat.not_lt.mpr (Nat.le_add_right s₀ j.val))]
          simp
        rw [hfun]
        exact hli_all.comp _ (fun a b h => Fin.ext (by
          have hv : s₀ + a.val = s₀ + b.val := by simpa using congrArg Fin.val h
          omega))
    have hB_det_ne : (toMat n B_l).det ≠ 0 := by
      intro h0; rw [h0, Int.natAbs_zero] at hB_det_N; omega
    obtain ⟨hb_li, hk_li⟩ := hcols_indep s hs_le b k hb_len hk_len hB_det_ne
    obtain ⟨hb'_li, hk'_li⟩ := hcols_indep s₁ hs₁_le b' k' hb'_len hk'_len hB'_det_ne
    have hdim : Module.finrank ℚ V_R + Module.finrank ℚ K_Q = n := (rootDatum_direct_sum hRD).2
    have hdim₁ : Module.finrank ℚ V_R₁ + Module.finrank ℚ K₁_Q = n := (rootDatum_direct_sum hRD₁).2
    -- Helper: s = finrank V_R and k spans K_Q
    have hs_and_k : s = Module.finrank ℚ V_R ∧
        Submodule.span ℚ (Set.range fun j : Fin s => ofInt (toVec n ((b[j.val]?).getD []))) = V_R ∧
        Submodule.span ℚ (Set.range fun j : Fin r => ofInt (toVec n ((k[j.val]?).getD []))) = K_Q := by
      have hb_sub : Submodule.span ℚ (Set.range fun j : Fin s => ofInt (toVec n ((b[j.val]?).getD []))) ≤ V_R := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        dsimp only
        have hj : j.val < b.length := by omega
        have hmem : b[j.val]'hj ∈ R := hb_R _ (List.getElem_mem hj)
        have hlen : (b[j.val]'hj).length = n := ((cleanVecs_props n L_R).2 _).mp hmem |>.2
        rw [List.getElem?_eq_getElem hj, Option.getD_some]
        exact Submodule.subset_span ⟨toVec n (b[j.val]'hj),
          (mem_vecs_iff_mem_cleanVecs n L_R _).mpr (by rw [ofVec_toVec _ hlen]; exact hmem), rfl⟩
      have hk_sub : Submodule.span ℚ (Set.range fun j : Fin r => ofInt (toVec n ((k[j.val]?).getD []))) ≤ K_Q := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩ y hy
        dsimp only
        have hj : j.val < k.length := by dsimp only [r] at *; omega
        rw [List.getElem?_eq_getElem hj, Option.getD_some, ofInt_dotProduct]
        have hmem_y : ofVec y ∈ Cv := (mem_vecs_iff_mem_cleanVecs n L_C y).mp hy
        have hdot0 := (hk_orth _ (List.getElem_mem hj)).2 (ofVec y) hmem_y
        rw [dotVec_eq_dotProduct, toVec_ofVec] at hdot0
        rw [hdot0, Int.cast_zero]
      have hs_le_V : s ≤ Module.finrank ℚ V_R := by
        have hfr := finrank_span_eq_card hb_li
        rw [Fintype.card_fin] at hfr
        exact hfr ▸ Submodule.finrank_mono hb_sub
      have hr_le_K : n - s ≤ Module.finrank ℚ K_Q := by
        have hfr := finrank_span_eq_card hk_li
        rw [Fintype.card_fin] at hfr
        exact hfr ▸ Submodule.finrank_mono hk_sub
      have hs_eq : s = Module.finrank ℚ V_R := by omega
      have hr_eq : n - s = Module.finrank ℚ K_Q := by omega
      refine ⟨hs_eq,
        Submodule.eq_of_le_of_finrank_eq hb_sub (by rw [finrank_span_eq_card hb_li, Fintype.card_fin, hs_eq]),
        Submodule.eq_of_le_of_finrank_eq hk_sub (by rw [finrank_span_eq_card hk_li, Fintype.card_fin, hr_eq])⟩
    have hs₁_and_k' : s₁ = Module.finrank ℚ V_R₁ ∧
        Submodule.span ℚ (Set.range fun j : Fin r₁ => ofInt (toVec n ((k'[j.val]?).getD []))) = K₁_Q := by
      have hb'_sub : Submodule.span ℚ (Set.range fun j : Fin s₁ => ofInt (toVec n ((b'[j.val]?).getD []))) ≤ V_R₁ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        dsimp only
        have hj : j.val < b'.length := by omega
        have hmem : b'[j.val]'hj ∈ R₁ := hb'_R₁ _ (List.getElem_mem hj)
        have hlen : (b'[j.val]'hj).length = n := ((cleanVecs_props n L_R₁).2 _).mp hmem |>.2
        rw [List.getElem?_eq_getElem hj, Option.getD_some]
        exact Submodule.subset_span ⟨toVec n (b'[j.val]'hj),
          (mem_vecs_iff_mem_cleanVecs n L_R₁ _).mpr (by rw [ofVec_toVec _ hlen]; exact hmem), rfl⟩
      have hk'_sub : Submodule.span ℚ (Set.range fun j : Fin r₁ => ofInt (toVec n ((k'[j.val]?).getD []))) ≤ K₁_Q := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩ y hy
        dsimp only
        have hj : j.val < k'.length := by dsimp only [r₁] at *; omega
        rw [List.getElem?_eq_getElem hj, Option.getD_some, ofInt_dotProduct]
        have hmem_y : ofVec y ∈ C₁v := (mem_vecs_iff_mem_cleanVecs n L_C₁ y).mp hy
        have hdot0 := (hk'_orth _ (List.getElem_mem hj)).2 (ofVec y) hmem_y
        rw [dotVec_eq_dotProduct, toVec_ofVec] at hdot0
        rw [hdot0, Int.cast_zero]
      have hs₁_le_V : s₁ ≤ Module.finrank ℚ V_R₁ := by
        have hfr := finrank_span_eq_card hb'_li
        rw [Fintype.card_fin] at hfr
        exact hfr ▸ Submodule.finrank_mono hb'_sub
      have hr₁_le_K : n - s₁ ≤ Module.finrank ℚ K₁_Q := by
        have hfr := finrank_span_eq_card hk'_li
        rw [Fintype.card_fin] at hfr
        exact hfr ▸ Submodule.finrank_mono hk'_sub
      have hs₁_eq : s₁ = Module.finrank ℚ V_R₁ := by omega
      have hr₁_eq : n - s₁ = Module.finrank ℚ K₁_Q := by omega
      exact ⟨hs₁_eq, Submodule.eq_of_le_of_finrank_eq hk'_sub
        (by rw [finrank_span_eq_card hk'_li, Fintype.card_fin, hr₁_eq])⟩
    -- Build matrices A, C ∈ GL_n(ℤ) from φ, ψ
    let A : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix' (φ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    let C : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix' (ψ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    let Ainv : Matrix (Fin n) (Fin n) ℤ := LinearMap.toMatrix' (φ.symm : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
    have hA_mul : ∀ v : Fin n → ℤ, A *ᵥ v = φ v := fun v =>
      LinearMap.toMatrix'_mulVec (φ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) v
    have hC_mul : ∀ v : Fin n → ℤ, C *ᵥ v = ψ v := fun v =>
      LinearMap.toMatrix'_mulVec (ψ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) v
    have hAAinv : A * Ainv = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro j
      rw [← Matrix.mulVec_mulVec, hA_mul, LinearMap.toMatrix'_mulVec]
      change φ (φ.symm (Pi.single j 1)) = 1 *ᵥ Pi.single j 1
      rw [φ.apply_symm_apply, Matrix.one_mulVec]
    have hATC : Aᵀ * C = 1 := by
      ext i j
      have h1 := hpair (Pi.single i 1) (Pi.single j 1)
      rw [← hA_mul, ← hC_mul, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec] at h1
      simpa [Matrix.one_apply, dotProduct, Pi.single_apply, Matrix.mulVec, eq_comm] using h1.symm
    have hCTA : Cᵀ * A = 1 := by
      have := congrArg Matrix.transpose hATC; simpa [Matrix.transpose_mul] using this
    have hCT_eq : Cᵀ = Ainv := by
      calc Cᵀ = Cᵀ * 1 := (Matrix.mul_one _).symm
        _ = Cᵀ * (A * Ainv) := by rw [hAAinv]
        _ = (Cᵀ * A) * Ainv := by rw [Matrix.mul_assoc]
        _ = Ainv := by rw [hCTA, Matrix.one_mul]
    have hACT : A * Cᵀ = 1 := by rw [hCT_eq, hAAinv]
    have hCAT : C * Aᵀ = 1 := by
      have := congrArg Matrix.transpose hACT; simpa [Matrix.transpose_mul] using this
    have hA_det_unit : A.det = 1 ∨ A.det = -1 := by
      have h1 : A.det * Cᵀ.det = 1 := by rw [← Matrix.det_mul, hACT, Matrix.det_one]
      exact Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨Cᵀ.det, h1⟩)
    -- Show s = s₁, |R| = |R₁|, |Cv| = |C₁v|
    have hs_eq_s₁ : s = s₁ := by
      let A_Q : Matrix (Fin n) (Fin n) ℚ := A.map (Int.castRingHom ℚ)
      let φ_Q : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) :=
        { toFun := fun x => A_Q *ᵥ x
          invFun := fun x => (Cᵀ.map (Int.castRingHom ℚ)) *ᵥ x
          map_add' := fun x y => Matrix.mulVec_add _ x y
          map_smul' := fun c x => Matrix.mulVec_smul _ c x
          left_inv := fun x => by
            dsimp only
            rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hCTA, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
          right_inv := fun x => by
            dsimp only
            rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hACT, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] }
      have hφ_ofInt : ∀ v : Fin n → ℤ, φ_Q (ofInt v) = ofInt (φ v) := fun v => by
        funext i; rw [← hA_mul v]; simp [φ_Q, A_Q, Matrix.mulVec, dotProduct, ofInt]
      have hmap : Submodule.map (φ_Q : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)) V_R = V_R₁ := by
        rw [Submodule.map_span]
        congr 1; ext y; simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          change ∃ x ∈ vecs n L_R₁, ofInt x = φ_Q (ofInt v)
          rw [hφ_ofInt]; exact ⟨φ v, hφR ▸ ⟨v, hv, rfl⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rw [← hφR] at hw; rcases hw with ⟨v, hv, rfl⟩
          exact ⟨ofInt v, ⟨v, hv, rfl⟩, hφ_ofInt v⟩
      have hfr := (Submodule.equivMapOfInjective (φ_Q : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
        φ_Q.injective V_R).finrank_eq
      rw [hmap] at hfr
      rw [hs_and_k.1, hs₁_and_k'.1, hfr]
    have hR_len_eq : R.length = R₁.length := by
      have hbij : Set.BijOn (fun l => ofVec (φ (toVec n l))) {l | l ∈ R} {l | l ∈ R₁} := by
        refine ⟨fun l hl => ?_, fun l₁ hl₁ l₂ hl₂ heq => ?_, fun l₁ hl₁ => ?_⟩
        · have hlen := ((cleanVecs_props n L_R).2 l).mp hl |>.2
          have hv : toVec n l ∈ vecs n L_R :=
            (mem_vecs_iff_mem_cleanVecs n L_R (toVec n l)).mpr (by rw [ofVec_toVec l hlen]; exact hl)
          exact (mem_vecs_iff_mem_cleanVecs n L_R₁ _).mp (hφR ▸ ⟨_, hv, rfl⟩)
        · have h1 := ((cleanVecs_props n L_R).2 l₁).mp hl₁ |>.2
          have h2 := ((cleanVecs_props n L_R).2 l₂).mp hl₂ |>.2
          have hv : φ (toVec n l₁) = φ (toVec n l₂) := by
            have := congrArg (toVec n) heq; simpa [toVec_ofVec] using this
          rw [← ofVec_toVec l₁ h1, ← ofVec_toVec l₂ h2, φ.injective hv]
        · have hlen := ((cleanVecs_props n L_R₁).2 l₁).mp hl₁ |>.2
          have hv : toVec n l₁ ∈ vecs n L_R₁ :=
            (mem_vecs_iff_mem_cleanVecs n L_R₁ (toVec n l₁)).mpr (by rw [ofVec_toVec l₁ hlen]; exact hl₁)
          rw [← hφR] at hv; rcases hv with ⟨u, hu, hu_eq⟩
          exact ⟨ofVec u, (mem_vecs_iff_mem_cleanVecs n L_R u).mp hu, by
            dsimp only; rw [toVec_ofVec, hu_eq, ofVec_toVec l₁ hlen]⟩
      have hc1 : R.toFinset.card = R.length := List.toFinset_card_of_nodup (cleanVecs_props n L_R).1
      have hc2 : R₁.toFinset.card = R₁.length := List.toFinset_card_of_nodup (cleanVecs_props n L_R₁).1
      rw [← hc1, ← hc2]
      refine Finset.card_bij (fun l _ => ofVec (φ (toVec n l))) ?_ ?_ ?_
      · intro l hl; exact List.mem_toFinset.mpr (hbij.1 (List.mem_toFinset.mp hl))
      · intro l₁ hl₁ l₂ hl₂ heq; exact hbij.2.1 (List.mem_toFinset.mp hl₁) (List.mem_toFinset.mp hl₂) heq
      · intro l₁ hl₁
        obtain ⟨l, hl, heq⟩ := hbij.2.2 (List.mem_toFinset.mp hl₁)
        exact ⟨l, List.mem_toFinset.mpr hl, heq⟩
    have hC_len_eq : Cv.length = C₁v.length := by
      have hbij : Set.BijOn (fun l => ofVec (ψ (toVec n l))) {l | l ∈ Cv} {l | l ∈ C₁v} := by
        refine ⟨fun l hl => ?_, fun l₁ hl₁ l₂ hl₂ heq => ?_, fun l₁ hl₁ => ?_⟩
        · have hlen := ((cleanVecs_props n L_C).2 l).mp hl |>.2
          have hv : toVec n l ∈ vecs n L_C :=
            (mem_vecs_iff_mem_cleanVecs n L_C (toVec n l)).mpr (by rw [ofVec_toVec l hlen]; exact hl)
          exact (mem_vecs_iff_mem_cleanVecs n L_C₁ _).mp (hψC ▸ ⟨_, hv, rfl⟩)
        · have h1 := ((cleanVecs_props n L_C).2 l₁).mp hl₁ |>.2
          have h2 := ((cleanVecs_props n L_C).2 l₂).mp hl₂ |>.2
          have hv : ψ (toVec n l₁) = ψ (toVec n l₂) := by
            have := congrArg (toVec n) heq; simpa [toVec_ofVec] using this
          rw [← ofVec_toVec l₁ h1, ← ofVec_toVec l₂ h2, ψ.injective hv]
        · have hlen := ((cleanVecs_props n L_C₁).2 l₁).mp hl₁ |>.2
          have hv : toVec n l₁ ∈ vecs n L_C₁ :=
            (mem_vecs_iff_mem_cleanVecs n L_C₁ (toVec n l₁)).mpr (by rw [ofVec_toVec l₁ hlen]; exact hl₁)
          rw [← hψC] at hv; rcases hv with ⟨u, hu, hu_eq⟩
          exact ⟨ofVec u, (mem_vecs_iff_mem_cleanVecs n L_C u).mp hu, by
            dsimp only; rw [toVec_ofVec, hu_eq, ofVec_toVec l₁ hlen]⟩
      have hc1 : Cv.toFinset.card = Cv.length := List.toFinset_card_of_nodup (cleanVecs_props n L_C).1
      have hc2 : C₁v.toFinset.card = C₁v.length := List.toFinset_card_of_nodup (cleanVecs_props n L_C₁).1
      rw [← hc1, ← hc2]
      refine Finset.card_bij (fun l _ => ofVec (ψ (toVec n l))) ?_ ?_ ?_
      · intro l hl; exact List.mem_toFinset.mpr (hbij.1 (List.mem_toFinset.mp hl))
      · intro l₁ hl₁ l₂ hl₂ heq; exact hbij.2.1 (List.mem_toFinset.mp hl₁) (List.mem_toFinset.mp hl₂) heq
      · intro l₁ hl₁
        obtain ⟨l, hl, heq⟩ := hbij.2.2 (List.mem_toFinset.mp hl₁)
        exact ⟨l, List.mem_toFinset.mpr hl, heq⟩
    -- So hfail reduces to: NO pair (w, U₀) in wTuples × uMats satisfies pairMatches!
    have hno_pair : ∀ w ∈ tuplesList s R₁,
        ∀ U₀ ∈ tuplesList r (tuplesList r ((List.range N).map Int.ofNat)),
          pairMatches n s r N R Cv R₁ C₁v k' Adj w U₀ = false := by
      rcases hfail with ((h | h) | h) | h
      · exact absurd hs_eq_s₁ h
      · exact absurd hR_len_eq h
      · exact absurd hC_len_eq h
      · intro w hw U₀ hU₀
        by_contra htrue
        have htrue' : pairMatches n s r N R Cv R₁ C₁v k' Adj w U₀ = true := by
          cases hb : pairMatches n s r N R Cv R₁ C₁v k' Adj w U₀ <;> simp_all
        have hany : listAny (fun w => listAny (fun U₀ =>
            pairMatches n s r N R Cv R₁ C₁v k' Adj w U₀)
            (tuplesList r (tuplesList r ((List.range N).map Int.ofNat)))) (tuplesList s R₁) = true := by
          rw [listAny_eq_true_iff]
          exact ⟨w, hw, (listAny_eq_true_iff _ _).mpr ⟨U₀, hU₀, htrue'⟩⟩
        rw [hany] at h; exact Bool.noConfusion h
    -- Construct the actual witness (w, U₀) from φ and derive pairMatches = true!
    subst hs_eq_s₁
    let w : List (List ℤ) := b.map fun l => ofVec (φ (toVec n l))
    have hw_mem : w ∈ tuplesList s R₁ := by
      rw [mem_tuplesList_iff]
      refine ⟨by simp [w, hb_len], fun x hx => ?_⟩
      rw [List.mem_map] at hx
      rcases hx with ⟨l, hl, rfl⟩
      have hlR : l ∈ R := hb_R l hl
      have hlen : l.length = n := ((cleanVecs_props n L_R).2 l).mp hlR |>.2
      have hv : toVec n l ∈ vecs n L_R :=
        (mem_vecs_iff_mem_cleanVecs n L_R (toVec n l)).mpr (by rw [ofVec_toVec l hlen]; exact hlR)
      exact (mem_vecs_iff_mem_cleanVecs n L_R₁ _).mp (hφR ▸ ⟨_, hv, rfl⟩)
    -- Express φ(k_j) in the ℤ-basis k' using retraction P'
    have hK_expand : ∀ (x : Fin n → ℤ), (∀ y ∈ vecs n L_C₁, x ⬝ᵥ y = 0) →
        x = ∑ i : Fin r, (toVec n ((P'[i.val]?).getD []) ⬝ᵥ x) • toVec n ((k'[i.val]?).getD []) := by
      intro x hx
      have hxQ : ofInt x ∈ K₁_Q := fun y hy => by rw [ofInt_dotProduct, hx y hy, Int.cast_zero]
      rw [← hs₁_and_k'.2, Submodule.mem_span_range_iff_exists_fun] at hxQ
      rcases hxQ with ⟨q, hq⟩
      have hq_eq : ∀ i : Fin r, q i = ((toVec n ((P'[i.val]?).getD []) ⬝ᵥ x : ℤ) : ℚ) := by
        intro i
        have hdot := congrArg (fun v : Fin n → ℚ => ofInt (toVec n ((P'[i.val]?).getD [])) ⬝ᵥ v) hq
        rw [dotProduct_sum, ofInt_dotProduct] at hdot
        have hterm : ∀ j : Fin r,
            ofInt (toVec n ((P'[i.val]?).getD [])) ⬝ᵥ (q j • ofInt (toVec n ((k'[j.val]?).getD []))) =
              if i = j then q j else 0 := by
          intro j
          rw [dotProduct_smul, smul_eq_mul, ofInt_dotProduct]
          have h1 := hP'k' i.val i.isLt j.val j.isLt
          rw [dotVec_eq_dotProduct] at h1
          rw [h1]
          by_cases hij : i = j
          · subst hij; simp
          · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
            simp [hij, hv]
        simp_rw [hterm] at hdot
        simpa using hdot
      apply ofInt_injective
      rw [← hq]
      funext t
      simp only [ofInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hq_eq,
        Int.cast_sum, Int.cast_mul]
      rfl
    have hK_expand_src : ∀ (x : Fin n → ℤ), (∀ y ∈ vecs n L_C, x ⬝ᵥ y = 0) →
        x = ∑ i : Fin r, (toVec n ((P[i.val]?).getD []) ⬝ᵥ x) • toVec n ((k[i.val]?).getD []) := by
      intro x hx
      have hxQ : ofInt x ∈ K_Q := fun y hy => by rw [ofInt_dotProduct, hx y hy, Int.cast_zero]
      rw [← hs_and_k.2.2, Submodule.mem_span_range_iff_exists_fun] at hxQ
      rcases hxQ with ⟨q, hq⟩
      have hq_eq : ∀ i : Fin r, q i = ((toVec n ((P[i.val]?).getD []) ⬝ᵥ x : ℤ) : ℚ) := by
        intro i
        have hdot := congrArg (fun v : Fin n → ℚ => ofInt (toVec n ((P[i.val]?).getD [])) ⬝ᵥ v) hq
        rw [dotProduct_sum, ofInt_dotProduct] at hdot
        have hterm : ∀ j : Fin r,
            ofInt (toVec n ((P[i.val]?).getD [])) ⬝ᵥ (q j • ofInt (toVec n ((k[j.val]?).getD []))) =
              if i = j then q j else 0 := by
          intro j
          rw [dotProduct_smul, smul_eq_mul, ofInt_dotProduct]
          have h1 := hPk i.val i.isLt j.val j.isLt
          rw [dotVec_eq_dotProduct] at h1
          rw [h1]
          by_cases hij : i = j
          · subst hij; simp
          · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
            simp [hij, hv]
        simp_rw [hterm] at hdot
        simpa using hdot
      apply ofInt_injective
      rw [← hq]
      funext t
      simp only [ofInt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hq_eq,
        Int.cast_sum, Int.cast_mul]
    let U : Matrix (Fin r) (Fin r) ℤ := fun i j =>
      toVec n ((P'[i.val]?).getD []) ⬝ᵥ φ (toVec n ((k[j.val]?).getD []))
    let V : Matrix (Fin r) (Fin r) ℤ := fun i j =>
      toVec n ((P[i.val]?).getD []) ⬝ᵥ φ.symm (toVec n ((k'[j.val]?).getD []))
    have hφ_k : ∀ j : Fin r,
        φ (toVec n ((k[j.val]?).getD [])) = ∑ i : Fin r, U i j • toVec n ((k'[i.val]?).getD []) := by
      intro j
      apply hK_expand
      intro y hy
      rw [← hψC] at hy; rcases hy with ⟨y₀, hy₀, rfl⟩
      rw [← hpair]
      have hj : j.val < k.length := by dsimp only [r] at *; omega
      rw [List.getElem?_eq_getElem hj, Option.getD_some]
      have hdot0 := (hk_orth _ (List.getElem_mem hj)).2 (ofVec y₀)
        ((mem_vecs_iff_mem_cleanVecs n L_C y₀).mp hy₀)
      rw [dotVec_eq_dotProduct, toVec_ofVec] at hdot0
      exact hdot0
    have hφ_inv_k' : ∀ j : Fin r,
        φ.symm (toVec n ((k'[j.val]?).getD [])) = ∑ i : Fin r, V i j • toVec n ((k[i.val]?).getD []) := by
      intro j
      apply hK_expand_src
      intro y hy
      have h1 := hpair (φ.symm (toVec n ((k'[j.val]?).getD []))) y
      rw [φ.apply_symm_apply] at h1
      rw [h1]
      have hy₁ : ψ y ∈ vecs n L_C₁ := hψC ▸ ⟨y, hy, rfl⟩
      have hj : j.val < k'.length := by dsimp only [r] at *; omega
      rw [List.getElem?_eq_getElem hj, Option.getD_some]
      have hdot0 := (hk'_orth _ (List.getElem_mem hj)).2 (ofVec (ψ y))
        ((mem_vecs_iff_mem_cleanVecs n L_C₁ _).mp hy₁)
      rw [dotVec_eq_dotProduct, toVec_ofVec] at hdot0
      exact hdot0
    have hUV : U * V = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 : toVec n ((k'[j.val]?).getD []) =
          ∑ t : Fin r, (∑ l : Fin r, U t l * V l j) • toVec n ((k'[t.val]?).getD []) := by
        calc toVec n ((k'[j.val]?).getD [])
            = φ (φ.symm (toVec n ((k'[j.val]?).getD []))) := (φ.apply_symm_apply _).symm
          _ = φ (∑ l : Fin r, V l j • toVec n ((k[l.val]?).getD [])) := by rw [hφ_inv_k' j]
          _ = ∑ l : Fin r, V l j • φ (toVec n ((k[l.val]?).getD [])) := by
                rw [map_sum]; refine Finset.sum_congr rfl fun l _ => map_smul φ _ _
          _ = ∑ l : Fin r, V l j • ∑ t : Fin r, U t l • toVec n ((k'[t.val]?).getD []) := by
                simp_rw [hφ_k]
          _ = ∑ t : Fin r, (∑ l : Fin r, U t l * V l j) • toVec n ((k'[t.val]?).getD []) := by
                funext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                  Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring
      have hdot := congrArg (fun v => toVec n ((P'[i.val]?).getD []) ⬝ᵥ v) h1
      rw [dotProduct_sum] at hdot
      have hPk_ij : ∀ a b : Fin r,
          toVec n ((P'[a.val]?).getD []) ⬝ᵥ toVec n ((k'[b.val]?).getD []) = if a = b then 1 else 0 := by
        intro a b
        have := hP'k' a.val a.isLt b.val b.isLt
        rw [dotVec_eq_dotProduct] at this
        by_cases hab : a = b
        · subst hab; simpa using this
        · have hv : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
          simpa [hab, hv] using this
      simp only [dotProduct_smul, smul_eq_mul, hPk_ij] at hdot
      simpa using hdot.symm
    have hU_det : U.det = 1 ∨ U.det = -1 := by
      have h1 : U.det * V.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
      exact Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨V.det, h1⟩)
    -- Reduce U mod N to get U₀ ∈ {0, ..., N-1}^{r × r}
    let U₀_mat : Matrix (Fin r) (Fin r) ℤ := fun i j => Int.ofNat ((U i j % (N : ℤ)).toNat)
    let U₀_l : List (List ℤ) := ofMat U₀_mat
    have hU₀_congr : ∀ i j : Fin r, (N : ℤ) ∣ U₀_mat i j - U i j := by
      intro i j
      have hN_posZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN_pos
      have hnn : 0 ≤ U i j % (N : ℤ) := Int.emod_nonneg _ hN_posZ.ne'
      have hval : U₀_mat i j = U i j % (N : ℤ) := Int.toNat_of_nonneg hnn
      rw [hval]
      refine ⟨-(U i j / (N : ℤ)), ?_⟩
      have := Int.mul_ediv_add_emod (U i j) (N : ℤ)
      linarith
    have hU₀_mem : U₀_l ∈ tuplesList r (tuplesList r ((List.range N).map Int.ofNat)) := by
      rw [mem_tuplesList_iff]
      refine ⟨by simp [U₀_l, ofMat], fun row hrow => ?_⟩
      simp only [U₀_l, ofMat, List.mem_ofFn] at hrow
      rcases hrow with ⟨i, rfl⟩
      rw [mem_tuplesList_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [List.mem_ofFn] at hx
      rcases hx with ⟨j, rfl⟩
      rw [List.mem_map]
      refine ⟨(U i j % (N : ℤ)).toNat, List.mem_range.mpr ?_, rfl⟩
      have hN_posZ : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN_pos
      have hlt : U i j % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN_posZ
      have hnn : 0 ≤ U i j % (N : ℤ) := Int.emod_nonneg _ hN_posZ.ne'
      omega
    -- Core matrix equation: A * B = B₁ * blockDiag(I_s, U)
    let B := toMat n B_l
    let B₁_l := matFromCols n (w ++ k')
    let B₁ := toMat n B₁_l
    let D_U := toMat n (blockDiagMat s r (ofMat U))
    let D_U₀ := toMat n (blockDiagMat s r U₀_l)
    let D_0 := toMat n (blockDiagZero s r)
    have hAB : A * B = B₁ * D_U := by
      ext i j
      have hcolB : (fun t => B t j) =
          if j.val < s then toVec n ((b[j.val]?).getD [])
          else toVec n ((k[j.val - s]?).getD []) := funext fun t => by
        dsimp only [B]
        rw [toMat_matFromCols_append (Nat.add_sub_of_le hs_le) b k hb_len t j]
        split_ifs <;> rfl
      have hLHS : (A * B) i j = (A *ᵥ (fun t => B t j)) i := rfl
      rw [hLHS, hA_mul, hcolB]
      have hw_len : w.length = s := by simp [w, hb_len]
      have hsr : s + r = n := Nat.add_sub_of_le hs_le
      by_cases hj : j.val < s
      · rw [if_pos hj]
        have hDU_col : ∀ t : Fin n, D_U t j = if t = j then 1 else 0 := fun t => by
          dsimp only [D_U]
          rw [toMat_blockDiagMat hsr]
          by_cases ht : t.val < s
          · rw [if_pos ht]
            by_cases htj : t = j
            · subst htj; simp
            · have hv : t.val ≠ j.val := fun hv => htj (Fin.ext hv)
              simp [htj, hv]
          · rw [if_neg ht, if_pos hj, if_neg (fun (htj : t = j) => ht (htj ▸ hj))]
        rw [Matrix.mul_apply]
        simp_rw [hDU_col]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hB₁_j := toMat_matFromCols_append hsr w k' hw_len i j
        rw [if_pos hj] at hB₁_j
        dsimp only [B₁, B₁_l]
        rw [hB₁_j]
        have hw_get : (w[j.val]?).getD [] = ofVec (φ (toVec n ((b[j.val]?).getD []))) := by
          simp only [w, List.getElem?_map, List.getElem?_eq_getElem (hb_len ▸ hj),
            Option.map_some, Option.getD_some]
        rw [hw_get, toVec_ofVec]
      · rw [if_neg hj]
        let j' : Fin r := ⟨j.val - s, by dsimp only [r]; omega⟩
        rw [hφ_k j']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Matrix.mul_apply]
        have hDU_col : ∀ t : Fin n, D_U t j =
            if ht : t.val < s then 0 else U ⟨t.val - s, by dsimp only [r]; omega⟩ j' := fun t => by
          dsimp only [D_U]
          rw [toMat_blockDiagMat hsr]
          by_cases ht : t.val < s
          · rw [if_pos ht, dif_pos ht, if_neg (by omega)]
          · rw [if_neg ht, dif_neg ht, if_neg hj]
            exact congrFun (congrFun (toMat_ofMat U) ⟨t.val - s, by dsimp only [r]; omega⟩) j'
        simp_rw [hDU_col]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun t : Fin n => ¬ t.val < s))]
        · refine Finset.sum_nbij
            (fun l : Fin r => (⟨s + l.val, by have := l.isLt; dsimp only [r] at this; omega⟩ : Fin n))
            ?_ ?_ ?_ ?_
          · intro l _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mpr (Nat.le_add_right s l.val)⟩
          · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro t ht
            have hge : s ≤ t.val := not_lt.mp (Finset.mem_filter.mp ht).2
            refine ⟨⟨t.val - s, by have := t.isLt; dsimp only [r]; omega⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp; omega
          · intro l _
            have hnot : ¬ s + l.val < s := Nat.not_lt.mpr (Nat.le_add_right s l.val)
            rw [dif_neg hnot]
            have hB₁_t := toMat_matFromCols_append hsr w k' hw_len i ⟨s + l.val, by have := l.isLt; dsimp only [r] at this; omega⟩
            rw [if_neg hnot] at hB₁_t
            dsimp only [B₁, B₁_l]
            rw [hB₁_t]
            have hsub : (⟨s + l.val - s, by have := l.isLt; dsimp only [r] at this; omega⟩ : Fin r) = l := by ext; simp
            rw [hsub]
            simp [mul_comm]
        · intro t _ hnt
          have hlt : t.val < s := by
            by_contra hnot; exact hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hnot⟩)
          rw [dif_pos hlt, mul_zero]
    -- Show Adj * B = N • 1 (over ℚ, right inverse implies left inverse!)
    have hAdj_B : toMat n Adj * B = (N : ℤ) • 1 := by
      let B_Q : Matrix (Fin n) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
      let Adj_Q : Matrix (Fin n) (Fin n) ℚ := (toMat n Adj).map (Int.castRingHom ℚ)
      have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have hBQ_det : B_Q.det ≠ 0 := by
        rw [show B_Q.det = (Int.castRingHom ℚ) B.det from (RingHom.map_det (Int.castRingHom ℚ) B).symm]
        exact Int.cast_ne_zero.mpr hB_det_ne
      let Binv : Matrix (Fin n) (Fin n) ℚ := B_Q.det⁻¹ • B_Q.adjugate
      have hL : Binv * B_Q = 1 := by
        dsimp only [Binv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hBQ_det, one_smul]
      have h1 : B_Q * ((N : ℚ)⁻¹ • Adj_Q) = 1 := by
        rw [Matrix.mul_smul, ← Matrix.map_mul, hB_Adj]
        ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, eq_intCast]
        by_cases hij : i = j <;> simp [hij, inv_mul_cancel₀ hN_ne]
      have heq_inv : (N : ℚ)⁻¹ • Adj_Q = Binv := by
        calc (N : ℚ)⁻¹ • Adj_Q = 1 * ((N : ℚ)⁻¹ • Adj_Q) := (Matrix.one_mul _).symm
          _ = (Binv * B_Q) * ((N : ℚ)⁻¹ • Adj_Q) := by rw [hL]
          _ = Binv * (B_Q * ((N : ℚ)⁻¹ • Adj_Q)) := Matrix.mul_assoc _ _ _
          _ = Binv := by rw [h1, Matrix.mul_one]
      have h2 : ((N : ℚ)⁻¹ • Adj_Q) * B_Q = 1 := by rw [heq_inv, hL]
      ext i j
      apply Int.cast_injective (α := ℚ)
      have h3 := congrFun (congrFun h2 i) j
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Matrix.map_mul] at h3
      have h4 := congrArg ((N : ℚ) * ·) h3
      rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at h4
      simpa [Matrix.one_apply] using h4
    -- Show pairMatches = true for (w, U₀_l), contradicting hno_pair!
    have hmatch : pairMatches n s r N R Cv R₁ C₁v k' Adj w U₀_l = true := by
      simp only [pairMatches, matDvdNat, matMapsScale, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, intDvdNat_eq_true_iff, detList_eq_det, listAll_eq_true_iff,
        listAny_eq_true_iff, List.mem_range]
      have hDU_det : D_U.det = U.det := det_toMat_blockDiagMat (Nat.add_sub_of_le hs_le) U
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · -- (a) |det B₁| = N
        have hd : A.det * B.det = B₁.det * U.det := by
          rw [← Matrix.det_mul, hAB, Matrix.det_mul, hDU_det]
        have hnat := congrArg Int.natAbs hd
        rw [Int.natAbs_mul, Int.natAbs_mul] at hnat
        have hA1 : A.det.natAbs = 1 := by rcases hA_det_unit with h | h <;> simp [h]
        have hU1 : U.det.natAbs = 1 := by rcases hU_det with h | h <;> simp [h]
        rw [hA1, hU1, one_mul, mul_one, hB_det_N] at hnat
        exact hnat.symm
      · -- (b) N ∣ det U₀ ± 1
        have hc : (N : ℤ) ∣ (toMat r U₀_l).det - U.det := by
          rw [show toMat r U₀_l = U₀_mat from toMat_ofMat U₀_mat]
          exact det_congr_mod U₀_mat U hU₀_congr
        rcases hU_det with h1 | hm1
        · left; rwa [h1] at hc
        · right; rw [hm1] at hc; simpa [sub_neg_eq_add] using hc
      · -- (c) N ∣ (B₁ * D_U₀ * Adj) i j
        intro i hi j hj
        have hN_A : (N : ℤ) • A = B₁ * D_U * toMat n Adj := by
          calc (N : ℤ) • A = A * ((N : ℤ) • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
            _ = A * (B * toMat n Adj) := by rw [← hB_Adj]
            _ = (A * B) * toMat n Adj := by rw [Matrix.mul_assoc]
            _ = B₁ * D_U * toMat n Adj := by rw [hAB]
        have hD_congr : ∀ a b : Fin n, (N : ℤ) ∣ D_U₀ a b - D_U a b := by
          intro a b
          have hsr : s + r = n := Nat.add_sub_of_le hs_le
          dsimp only [D_U₀, D_U]
          rw [toMat_blockDiagMat hsr, toMat_blockDiagMat hsr]
          by_cases ha : a.val < s
          · rw [if_pos ha, if_pos ha, sub_self]; exact dvd_zero _
          · rw [if_neg ha, if_neg ha]
            by_cases hb : b.val < s
            · rw [if_pos hb, if_pos hb, sub_self]; exact dvd_zero _
            · rw [if_neg hb, if_neg hb]
              have h1 : getEntry U₀_l (a.val - s) (b.val - s) = U₀_mat ⟨a.val - s, by dsimp only [r]; omega⟩ ⟨b.val - s, by dsimp only [r]; omega⟩ :=
                congrFun (congrFun (toMat_ofMat U₀_mat) ⟨a.val - s, by dsimp only [r]; omega⟩) ⟨b.val - s, by dsimp only [r]; omega⟩
              have h2 : getEntry (ofMat U) (a.val - s) (b.val - s) = U ⟨a.val - s, by dsimp only [r]; omega⟩ ⟨b.val - s, by dsimp only [r]; omega⟩ :=
                congrFun (congrFun (toMat_ofMat U) ⟨a.val - s, by dsimp only [r]; omega⟩) ⟨b.val - s, by dsimp only [r]; omega⟩
              rw [h1, h2]
              exact hU₀_congr _ _
        have h1 := mul_congr_mod B₁ B₁ D_U₀ D_U (fun _ _ => by simp) hD_congr
        have h2 := mul_congr_mod _ _ (toMat n Adj) (toMat n Adj) h1 (fun _ _ => by simp)
        have hdiff := h2 ⟨i, hi⟩ ⟨j, hj⟩
        have hdiv : (N : ℤ) ∣ (B₁ * D_U * toMat n Adj) ⟨i, hi⟩ ⟨j, hj⟩ := by
          rw [← hN_A]; exact dvd_mul_right (N : ℤ) _
        have hsum := dvd_add hdiff hdiv
        simp only [sub_add_cancel] at hsum
        have hent : getEntry (matMul n (matMul n B₁_l (blockDiagMat s r U₀_l)) Adj) i j =
            (B₁ * D_U₀ * toMat n Adj) ⟨i, hi⟩ ⟨j, hj⟩ := by
          dsimp only [B₁, D_U₀]
          rw [← toMat_matMul, ← toMat_matMul]
          rfl
        rwa [hent]
      · -- (d) ∀ α ∈ R, ∃ α₁ ∈ R₁, M_0 *ᵥ α = N • α₁
        intro α hα
        have hα_len : α.length = n := ((cleanVecs_props n L_R).2 α).mp hα |>.2
        have hα_vec : toVec n α ∈ vecs n L_R :=
          (mem_vecs_iff_mem_cleanVecs n L_R (toVec n α)).mpr (by rw [ofVec_toVec α hα_len]; exact hα)
        refine ⟨ofVec (φ (toVec n α)),
          (mem_vecs_iff_mem_cleanVecs n L_R₁ _).mp (hφR ▸ ⟨_, hα_vec, rfl⟩), ?_⟩
        -- Show Adj *ᵥ α has last r coords = 0
        have hAdj_last0 : ∀ t : Fin n, ¬ t.val < s → (toMat n Adj *ᵥ toVec n α) t = 0 := by
          intro t ht
          have hmem : ofInt (toVec n α) ∈ V_R := Submodule.subset_span ⟨_, hα_vec, rfl⟩
          rw [← hs_and_k.2.1, Submodule.mem_span_range_iff_exists_fun] at hmem
          rcases hmem with ⟨q, hq⟩
          let qExt : Fin n → ℚ := fun j => if hj : j.val < s then q ⟨j.val, hj⟩ else 0
          have hBq : (B.map (Int.castRingHom ℚ)) *ᵥ qExt = ofInt (toVec n α) := by
            funext i
            rw [← hq]
            simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin n => j.val < s))]
            · refine (Finset.sum_nbij
                (fun j : Fin s => (⟨j.val, by omega⟩ : Fin n))
                ?_ ?_ ?_ ?_).symm
              · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
              · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
              · intro j hj
                have hlt := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro j _
                have h1 := toMat_matFromCols_append (Nat.add_sub_of_le hs_le) b k hb_len i ⟨j.val, by omega⟩
                simp only [B, B_l, Matrix.map_apply, eq_intCast, h1, j.isLt, ↓reduceIte, ↓reduceDIte, qExt, ofInt]
                ring
            · intro j _ hnj
              have hnot : ¬ j.val < s := fun hlt => hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
              simp [qExt, hnot]
          apply Int.cast_injective (α := ℚ)
          rw [Int.cast_zero]
          have h1 : (((toMat n Adj *ᵥ toVec n α) t : ℤ) : ℚ) =
              ((toMat n Adj).map (Int.castRingHom ℚ) *ᵥ ofInt (toVec n α)) t := by
            simp [Matrix.mulVec, dotProduct, ofInt]
          rw [h1, ← hBq, Matrix.mulVec_mulVec, ← Matrix.map_mul, hAdj_B]
          have hmap : (((N : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.castRingHom ℚ)) =
              (N : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
            ext a b
            simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_intCast]
            split_ifs <;> simp
          rw [hmap, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
          simp [qExt, ht]
        have hD0_eq : D_0 *ᵥ (toMat n Adj *ᵥ toVec n α) = D_U *ᵥ (toMat n Adj *ᵥ toVec n α) := by
          have hsr : s + r = n := Nat.add_sub_of_le hs_le
          funext i
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < s
          · congr 1
            dsimp only [D_0, D_U]
            rw [toMat_blockDiagZero hsr, toMat_blockDiagMat hsr]
            by_cases hi : i.val < s
            · rw [if_pos hi, if_pos hi]
            · rw [if_neg hi, if_neg hi, if_pos hj]
          · change D_0 i j * (toMat n Adj *ᵥ toVec n α) j = D_U i j * (toMat n Adj *ᵥ toVec n α) j
            rw [hAdj_last0 j hj, mul_zero, mul_zero]
        have hvec_eq : toVec n (matMulVec n (matMul n (matMul n B₁_l (blockDiagZero s r)) Adj) α) =
            toVec n (scaleVec n (N : ℤ) (ofVec (φ (toVec n α)))) := by
          rw [toVec_matMulVec, toMat_matMul, toMat_matMul, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hD0_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          have hN_A : B₁ * D_U * toMat n Adj = (N : ℤ) • A := by
            calc B₁ * D_U * toMat n Adj = (A * B) * toMat n Adj := by rw [← hAB]
              _ = A * (B * toMat n Adj) := Matrix.mul_assoc _ _ _
              _ = A * ((N : ℤ) • 1) := by rw [hB_Adj]
              _ = (N : ℤ) • A := by rw [Matrix.mul_smul, Matrix.mul_one]
          rw [hN_A, Matrix.smul_mulVec, hA_mul, toVec_scaleVec, toVec_ofVec]
        rw [← ofVec_toVec (n := n) (matMulVec n (matMul n (matMul n B₁_l (blockDiagZero s r)) Adj) α) (by simp [matMulVec]),
          ← ofVec_toVec (n := n) (scaleVec n (N : ℤ) (ofVec (φ (toVec n α)))) (by simp [scaleVec]), hvec_eq]
      · -- (e) ∀ β₁ ∈ C₁v, ∃ β ∈ Cv, M_0T *ᵥ β₁ = N • β
        intro β₁ hβ₁
        have hβ₁_len : β₁.length = n := ((cleanVecs_props n L_C₁).2 β₁).mp hβ₁ |>.2
        have hβ₁_vec : toVec n β₁ ∈ vecs n L_C₁ :=
          (mem_vecs_iff_mem_cleanVecs n L_C₁ (toVec n β₁)).mpr (by rw [ofVec_toVec β₁ hβ₁_len]; exact hβ₁)
        have hAT_mem : Aᵀ *ᵥ toVec n β₁ ∈ vecs n L_C := by
          rw [← hψC] at hβ₁_vec
          rcases hβ₁_vec with ⟨u, hu, hu_eq⟩
          have heq : Aᵀ *ᵥ toVec n β₁ = u := by
            rw [← hu_eq, ← hC_mul, Matrix.mulVec_mulVec, hATC, Matrix.one_mulVec]
          exact heq ▸ hu
        refine ⟨ofVec (Aᵀ *ᵥ toVec n β₁), (mem_vecs_iff_mem_cleanVecs n L_C _).mp hAT_mem, ?_⟩
        -- Show B₁ᵀ *ᵥ β₁ has last r coords = 0
        have hB₁T_last0 : ∀ t : Fin n, ¬ t.val < s → (B₁ᵀ *ᵥ toVec n β₁) t = 0 := by
          intro t ht
          have hw_len : w.length = s := by simp [w, hb_len]
          have hsr : s + r = n := Nat.add_sub_of_le hs_le
          have hcol : (fun i => B₁ i t) = toVec n ((k'[t.val - s]?).getD []) := funext fun i => by
            have := toMat_matFromCols_append hsr w k' hw_len i t
            rwa [if_neg ht] at this
          have hdot : (B₁ᵀ *ᵥ toVec n β₁) t = toVec n ((k'[t.val - s]?).getD []) ⬝ᵥ toVec n β₁ := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun i _ => by rw [congrFun hcol i]
          rw [hdot, List.getElem?_eq_getElem (by omega : t.val - s < k'.length), Option.getD_some]
          have h0 := (hk'_orth _ (List.getElem_mem (by omega : t.val - s < k'.length))).2 β₁ hβ₁
          rwa [dotVec_eq_dotProduct] at h0
        have hD0_eq : D_0 *ᵥ (B₁ᵀ *ᵥ toVec n β₁) = D_Uᵀ *ᵥ (B₁ᵀ *ᵥ toVec n β₁) := by
          have hsr : s + r = n := Nat.add_sub_of_le hs_le
          funext i
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < s
          · congr 1
            dsimp only [D_0, D_U]
            rw [Matrix.transpose_apply, toMat_blockDiagZero hsr, toMat_blockDiagMat hsr]
            by_cases hi : i.val < s
            · rw [if_pos hi, if_pos hj]
              by_cases hij : i.val = j.val
              · rw [if_pos hij, if_pos hij.symm]
              · rw [if_neg hij, if_neg (Ne.symm hij)]
            · rw [if_neg hi, if_pos hj, if_neg (by omega)]
          · change D_0 i j * (B₁ᵀ *ᵥ toVec n β₁) j = D_Uᵀ i j * (B₁ᵀ *ᵥ toVec n β₁) j
            rw [hB₁T_last0 j hj, mul_zero, mul_zero]
        have hvec_eq : toVec n (matMulVec n (matMul n (matMul n (matTranspose n Adj) (blockDiagZero s r))
              (matTranspose n B₁_l)) β₁) =
            toVec n (scaleVec n (N : ℤ) (ofVec (Aᵀ *ᵥ toVec n β₁))) := by
          rw [toVec_matMulVec, toMat_matMul, toMat_matMul, toMat_matTranspose, toMat_matTranspose,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD0_eq, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
          have hN_AT : (toMat n Adj)ᵀ * D_Uᵀ * B₁ᵀ = (N : ℤ) • Aᵀ := by
            have hN_A : B₁ * D_U * toMat n Adj = (N : ℤ) • A := by
              calc B₁ * D_U * toMat n Adj = (A * B) * toMat n Adj := by rw [← hAB]
                _ = A * (B * toMat n Adj) := Matrix.mul_assoc _ _ _
                _ = A * ((N : ℤ) • 1) := by rw [hB_Adj]
                _ = (N : ℤ) • A := by rw [Matrix.mul_smul, Matrix.mul_one]
            have ht := congrArg Matrix.transpose hN_A
            simp only [Matrix.transpose_mul, Matrix.transpose_smul, ← Matrix.mul_assoc] at ht
            exact ht
          rw [hN_AT, Matrix.smul_mulVec, toVec_scaleVec, toVec_ofVec]
        rw [← ofVec_toVec (n := n) (matMulVec n (matMul n (matMul n (matTranspose n Adj) (blockDiagZero s r))
              (matTranspose n B₁_l)) β₁) (by simp [matMulVec]),
          ← ofVec_toVec (n := n) (scaleVec n (N : ℤ) (ofVec (Aᵀ *ᵥ toVec n β₁))) (by simp [scaleVec]), hvec_eq]
    exact absurd hmatch (by rw [hno_pair w hw_mem U₀_l hU₀_mem]; decide)

/-- Completeness of `no`: if `IsRootDatum Ψ`, `IsRootDatum Ψ₁`, and `¬ Iso Ψ Ψ₁`, then
there exists `t : ℕ` with `no (Ψ, Ψ₁) t = true`. -/
private lemma no_complete {Ψ Ψ₁ : Code} (hRD : IsRootDatum Ψ) (hRD₁ : IsRootDatum Ψ₁)
    (hnot : ¬ Iso Ψ Ψ₁) : ∃ t : ℕ, no (Ψ, Ψ₁) t = true := by
  classical
  rcases Ψ with ⟨n, L_R, L_C⟩
  rcases Ψ₁ with ⟨n₁, L_R₁, L_C₁⟩
  by_cases hn_eq : n = n₁
  · subst hn_eq
    obtain ⟨b_fn, k_fn, P_mat, hb_mem, hk_orth, hPk, hB_det⟩ := exists_rootDatum_basis hRD
    obtain ⟨b'_fn, k'_fn, P'_mat, hb'_mem, hk'_orth, hP'k', hB'_det⟩ := exists_rootDatum_basis hRD₁
    let s := Module.finrank ℚ (Submodule.span ℚ (ofInt '' vecs n L_R))
    let s₁ := Module.finrank ℚ (Submodule.span ℚ (ofInt '' vecs n L_R₁))
    let r := n - s
    let r₁ := n - s₁
    have hs_le : s ≤ n := by
      have := (rootDatum_direct_sum hRD).2; omega
    have hs₁_le : s₁ ≤ n := by
      have := (rootDatum_direct_sum hRD₁).2; omega
    let b : List (List ℤ) := List.ofFn fun j : Fin s => ofVec (b_fn j)
    let k : List (List ℤ) := List.ofFn fun j : Fin r => ofVec (k_fn j)
    let P : List (List ℤ) := List.ofFn fun i : Fin r => List.ofFn fun j : Fin n => P_mat i j
    let b' : List (List ℤ) := List.ofFn fun j : Fin s₁ => ofVec (b'_fn j)
    let k' : List (List ℤ) := List.ofFn fun j : Fin r₁ => ofVec (k'_fn j)
    let P' : List (List ℤ) := List.ofFn fun i : Fin r₁ => List.ofFn fun j : Fin n => P'_mat i j
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      if hj : j.val < s then b_fn ⟨j.val, hj⟩ i else k_fn ⟨j.val - s, by omega⟩ i
    let B' : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      if hj : j.val < s₁ then b'_fn ⟨j.val, hj⟩ i else k'_fn ⟨j.val - s₁, by omega⟩ i
    let N : ℕ := B.det.natAbs
    have hN_pos : 0 < N := Int.natAbs_pos.mpr hB_det
    let sgn : ℤ := if 0 ≤ B.det then 1 else -1
    have hsgn_det : sgn * B.det = (N : ℤ) := by
      dsimp only [sgn, N]
      by_cases h : 0 ≤ B.det
      · rw [if_pos h, one_mul, Int.natAbs_of_nonneg h]
      · rw [if_neg h]; omega
    let Adj_mat : Matrix (Fin n) (Fin n) ℤ := sgn • B.adjugate
    let Adj : List (List ℤ) := ofMat Adj_mat
    have hB_eq : toMat n (matFromCols n (b ++ k)) = B := by
      ext i j
      rw [toMat_matFromCols_append (Nat.add_sub_of_le hs_le) b k (by simp [b])]
      by_cases hj : j.val < s
      · rw [if_pos hj]; simp [B, hj, b, toVec_ofVec]
      · rw [if_neg hj]
        have hj' : j.val - s < r := by dsimp only [r]; omega
        simp [B, hj, k, hj', toVec_ofVec]
    have hB'_eq : toMat n (matFromCols n (b' ++ k')) = B' := by
      ext i j
      rw [toMat_matFromCols_append (Nat.add_sub_of_le hs₁_le) b' k' (by simp [b'])]
      by_cases hj : j.val < s₁
      · rw [if_pos hj]; simp [B', hj, b', toVec_ofVec]
      · rw [if_neg hj]
        have hj' : j.val - s₁ < r₁ := by dsimp only [r₁]; omega
        simp [B', hj, k', hj', toVec_ofVec]
    have hB_Adj : B * Adj_mat = (N : ℤ) • 1 := by
      dsimp only [Adj_mat]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hsgn_det]
    have hAdj_B : Adj_mat * B = (N : ℤ) • 1 := by
      dsimp only [Adj_mat]
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hsgn_det]
    let cert : NoCert := ((s, s₁), (b, k, P), (b', k', P'), (N, Adj))
    refine ⟨Encodable.encode cert, ?_⟩
    simp only [no, ne_eq, not_true_eq_false, ↓reduceIte, Encodable.encodek, noCertCheck,
      orthCheck, retractCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, listAll_eq_true_iff, listMem_eq_true_iff,
      List.mem_range, matEqScaleId_eq_true_iff, toMat_matMul, detList_eq_det, hB_eq, hB'_eq,
      toMat_ofMat, Adj, cert]
    have hvalid :
        (((((((((((((((s ≤ n ∧ s₁ ≤ n) ∧ b.length = s) ∧
          ∀ x ∈ b, x ∈ cleanVecs n L_R) ∧ k.length = r) ∧
          ∀ x ∈ k, x.length = n ∧ ∀ y ∈ cleanVecs n L_C, dotVec n x y = 0) ∧
          ∀ i < r, ∀ j < r, dotVec n ((P[i]?).getD []) ((k[j]?).getD []) = if i = j then 1 else 0) ∧
          0 < N) ∧ B.det.natAbs = N) ∧ B * Adj_mat = (N : ℤ) • 1) ∧
          b'.length = s₁) ∧ ∀ x ∈ b', x ∈ cleanVecs n L_R₁) ∧ k'.length = r₁) ∧
          ∀ x ∈ k', x.length = n ∧ ∀ y ∈ cleanVecs n L_C₁, dotVec n x y = 0) ∧
          ∀ i < r₁, ∀ j < r₁, dotVec n ((P'[i]?).getD []) ((k'[j]?).getD []) = if i = j then 1 else 0) ∧
          B'.det ≠ 0) := by
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_le, hs₁_le⟩, by simp [b]⟩, ?_⟩, by simp [k]⟩, ?_⟩, ?_⟩,
        hN_pos⟩, rfl⟩, hB_Adj⟩, by simp [b']⟩, ?_⟩, by simp [k']⟩, ?_⟩, ?_⟩, hB'_det⟩
      · intro x hx; simp only [b, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
        exact (mem_vecs_iff_mem_cleanVecs n L_R _).mp (hb_mem j)
      · intro x hx; simp only [k, List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
        refine ⟨by simp [ofVec], fun y hy => ?_⟩
        have hlen := ((cleanVecs_props n L_C).2 y).mp hy |>.2
        rw [dotVec_eq_dotProduct, toVec_ofVec]
        exact hk_orth j (toVec n y)
          ((mem_vecs_iff_mem_cleanVecs n L_C (toVec n y)).mpr (by rw [ofVec_toVec y hlen]; exact hy))
      · intro i hi j hj
        have hP_get : (P[i]?).getD [] = List.ofFn fun t : Fin n => P_mat ⟨i, hi⟩ t := by
          simp [P, hi]
        have hk_get : (k[j]?).getD [] = ofVec (k_fn ⟨j, hj⟩) := by simp [k, hj]
        rw [hP_get, hk_get, dotVec_eq_dotProduct, toVec_ofVec]
        have hdot : toVec n (List.ofFn fun t : Fin n => P_mat ⟨i, hi⟩ t) ⬝ᵥ k_fn ⟨j, hj⟩ =
            (P_mat *ᵥ k_fn ⟨j, hj⟩) ⟨i, hi⟩ := by
          simp [toVec, getInt, Matrix.mulVec, dotProduct]
        rw [hdot, hPk ⟨i, hi⟩ ⟨j, hj⟩]
        by_cases hij : i = j
        · subst hij; simp
        · have hf : (⟨i, hi⟩ : Fin r) ≠ ⟨j, hj⟩ := fun hf => hij (congrArg Fin.val hf)
          simp [hij, hf]
      · intro x hx; simp only [b', List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
        exact (mem_vecs_iff_mem_cleanVecs n L_R₁ _).mp (hb'_mem j)
      · intro x hx; simp only [k', List.mem_ofFn] at hx; rcases hx with ⟨j, rfl⟩
        refine ⟨by simp [ofVec], fun y hy => ?_⟩
        have hlen := ((cleanVecs_props n L_C₁).2 y).mp hy |>.2
        rw [dotVec_eq_dotProduct, toVec_ofVec]
        exact hk'_orth j (toVec n y)
          ((mem_vecs_iff_mem_cleanVecs n L_C₁ (toVec n y)).mpr (by rw [ofVec_toVec y hlen]; exact hy))
      · intro i hi j hj
        have hP_get : (P'[i]?).getD [] = List.ofFn fun t : Fin n => P'_mat ⟨i, hi⟩ t := by
          simp [P', hi]
        have hk_get : (k'[j]?).getD [] = ofVec (k'_fn ⟨j, hj⟩) := by simp [k', hj]
        rw [hP_get, hk_get, dotVec_eq_dotProduct, toVec_ofVec]
        have hdot : toVec n (List.ofFn fun t : Fin n => P'_mat ⟨i, hi⟩ t) ⬝ᵥ k'_fn ⟨j, hj⟩ =
            (P'_mat *ᵥ k'_fn ⟨j, hj⟩) ⟨i, hi⟩ := by
          simp [toVec, getInt, Matrix.mulVec, dotProduct]
        rw [hdot, hP'k' ⟨i, hi⟩ ⟨j, hj⟩]
        by_cases hij : i = j
        · subst hij; simp
        · have hf : (⟨i, hi⟩ : Fin r₁) ≠ ⟨j, hj⟩ := fun hf => hij (congrArg Fin.val hf)
          simp [hij, hf]
    refine ⟨hvalid, ?_⟩
    by_cases h1 : s ≠ s₁
    · exact Or.inl (Or.inl (Or.inl h1))
    push Not at h1
    by_cases h2 : (cleanVecs n L_R).length ≠ (cleanVecs n L_R₁).length
    · exact Or.inl (Or.inl (Or.inr h2))
    push Not at h2
    by_cases h3 : (cleanVecs n L_C).length ≠ (cleanVecs n L_C₁).length
    · exact Or.inl (Or.inr h3)
    push Not at h3
    right
    -- Show listAny = false: if ANY (w, U₀) satisfies pairMatches, we construct Iso Ψ Ψ₁!
    by_contra htrue
    have htrue' : listAny (fun w => listAny (fun U₀ =>
        pairMatches n s r N (cleanVecs n L_R) (cleanVecs n L_C) (cleanVecs n L_R₁) (cleanVecs n L_C₁)
          k' (ofMat Adj_mat) w U₀)
        (tuplesList r (tuplesList r ((List.range N).map Int.ofNat))))
        (tuplesList s (cleanVecs n L_R₁)) = true :=
      Bool.eq_true_of_not_eq_false htrue
    rw [listAny_eq_true_iff] at htrue'
    rcases htrue' with ⟨w, hw_mem, hU_ex⟩
    rw [listAny_eq_true_iff] at hU_ex
    rcases hU_ex with ⟨U₀_l, hU₀_mem, hpm⟩
    simp only [pairMatches, matDvdNat, matMapsScale, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, intDvdNat_eq_true_iff, detList_eq_det, listAll_eq_true_iff,
      listAny_eq_true_iff, List.mem_range] at hpm
    rcases hpm with ⟨⟨⟨⟨hB₁_det, hU₀_det⟩, hM_U_dvd⟩, hR_map⟩, hC₁_map⟩
    -- Lift U₀ to U ∈ GL_r(ℤ) using Part 2!
    let U₀ := toMat r U₀_l
    obtain ⟨U, hU_det, hU_congr⟩ := exists_gl_lift_of_det_pm_one hN_pos U₀ hU₀_det
    let B₁_l := matFromCols n (w ++ k')
    let B₁ := toMat n B₁_l
    let D_U := toMat n (blockDiagMat s r (ofMat U))
    let D_U₀ := toMat n (blockDiagMat s r U₀_l)
    let D_0 := toMat n (blockDiagZero s r)
    have hsr : s + r = n := Nat.add_sub_of_le hs_le
    -- Every entry of M := B₁ * D_U * Adj_mat is divisible by N
    let M : Matrix (Fin n) (Fin n) ℤ := B₁ * D_U * Adj_mat
    have hM_dvd : ∀ i j : Fin n, (N : ℤ) ∣ M i j := by
      intro i j
      have hD_congr : ∀ a b : Fin n, (N : ℤ) ∣ D_U a b - D_U₀ a b := fun a b => by
        dsimp only [D_U, D_U₀]
        rw [toMat_blockDiagMat hsr, toMat_blockDiagMat hsr]
        by_cases ha : a.val < s
        · rw [if_pos ha, if_pos ha, sub_self]; exact dvd_zero _
        · rw [if_neg ha, if_neg ha]
          by_cases hb : b.val < s
          · rw [if_pos hb, if_pos hb, sub_self]; exact dvd_zero _
          · rw [if_neg hb, if_neg hb]
            have h1 : getEntry (ofMat U) (a.val - s) (b.val - s) =
                U ⟨a.val - s, by dsimp only [r]; omega⟩ ⟨b.val - s, by dsimp only [r]; omega⟩ :=
              congrFun (congrFun (toMat_ofMat U) ⟨a.val - s, by dsimp only [r]; omega⟩) ⟨b.val - s, by dsimp only [r]; omega⟩
            rw [h1]
            exact hU_congr ⟨a.val - s, by dsimp only [r]; omega⟩ ⟨b.val - s, by dsimp only [r]; omega⟩
      have h1 := mul_congr_mod B₁ B₁ D_U D_U₀ (fun _ _ => by simp) hD_congr
      have h2 := mul_congr_mod _ _ Adj_mat Adj_mat h1 (fun _ _ => by simp)
      have hdiff := h2 i j
      have hdiv0 : (N : ℤ) ∣ (B₁ * D_U₀ * Adj_mat) i j := by
        have h0 := hM_U_dvd i.val i.isLt j.val j.isLt
        have hent : getEntry (matMul n (matMul n B₁_l (blockDiagMat s r U₀_l)) (ofMat Adj_mat)) i.val j.val =
            (B₁ * D_U₀ * Adj_mat) i j := by
          conv_rhs => dsimp only [B₁, D_U₀]; rw [← toMat_ofMat Adj_mat, ← toMat_matMul, ← toMat_matMul]
          rfl
        rwa [← hent]
      have hsum := dvd_add hdiff hdiv0
      simpa [M] using hsum
    -- Define integer matrix A := M / N
    let A : Matrix (Fin n) (Fin n) ℤ := fun i j => M i j / (N : ℤ)
    have hNA : (N : ℤ) • A = M := by
      ext i j
      dsimp only [A]
      exact Int.mul_ediv_cancel' (hM_dvd i j)
    have hAB : A * B = B₁ * D_U := by
      have h1 : (N : ℤ) • (A * B) = (N : ℤ) • (B₁ * D_U) := by
        calc (N : ℤ) • (A * B) = ((N : ℤ) • A) * B := (Matrix.smul_mul _ _ _).symm
          _ = B₁ * D_U * (Adj_mat * B) := by rw [hNA]; dsimp only [M]; rw [Matrix.mul_assoc]
          _ = B₁ * D_U * ((N : ℤ) • 1) := by rw [hAdj_B]
          _ = (N : ℤ) • (B₁ * D_U) := by rw [Matrix.mul_smul, Matrix.mul_one]
      ext i j
      have h2 := congrFun (congrFun h1 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at h2
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN_pos.ne') h2
    -- Compute det D_U = U.det, hence A.det = ±1!
    have hDU_det : D_U.det = U.det := det_toMat_blockDiagMat hsr U
    have hA_det_pm : A.det = 1 ∨ A.det = -1 := by
      have hd : A.det * B.det = B₁.det * U.det := by
        rw [← Matrix.det_mul, hAB, Matrix.det_mul, hDU_det]
      have hnat := congrArg Int.natAbs hd
      rw [Int.natAbs_mul, Int.natAbs_mul, hB₁_det] at hnat
      have hU1 : U.det.natAbs = 1 := by rcases hU_det with h | h <;> simp [h]
      rw [hU1, mul_one] at hnat
      have hA1 : A.det.natAbs = 1 := Nat.eq_of_mul_eq_mul_right hN_pos (by simpa [N] using hnat)
      exact Int.natAbs_eq_iff.mp hA1
    have hA_det_sq : A.det * A.det = 1 := by rcases hA_det_pm with h | h <;> simp [h]
    -- Construct φ, ψ : ℤ^n ≃ₗ[ℤ] ℤ^n from A and (Aᵀ)⁻¹
    let Ainv : Matrix (Fin n) (Fin n) ℤ := A.det • A.adjugate
    have hAAinv : A * Ainv = 1 := by
      dsimp only [Ainv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hA_det_sq, one_smul]
    have hAinvA : Ainv * A = 1 := by
      dsimp only [Ainv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hA_det_sq, one_smul]
    let φ : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun v => A *ᵥ v
        invFun := fun v => Ainv *ᵥ v
        map_add' := fun u v => Matrix.mulVec_add A u v
        map_smul' := fun c v => Matrix.mulVec_smul A c v
        left_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec]
        right_inv := fun v => by dsimp only; rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec] }
    let ψ : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun v => Ainvᵀ *ᵥ v
        invFun := fun v => Aᵀ *ᵥ v
        map_add' := fun u v => Matrix.mulVec_add _ u v
        map_smul' := fun c v => Matrix.mulVec_smul _ c v
        left_inv := fun v => by
          dsimp only
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAinvA, Matrix.transpose_one, Matrix.one_mulVec]
        right_inv := fun v => by
          dsimp only
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAAinv, Matrix.transpose_one, Matrix.one_mulVec] }
    -- Prove φ '' R = R₁ and ψ '' C = C₁, contradicting hnot!
    have hV_span : Submodule.span ℚ (Set.range fun j : Fin s => ofInt (b_fn j)) =
        Submodule.span ℚ (ofInt '' vecs n L_R) := by
      let B_Q : Matrix (Fin n) (Fin n) ℚ := B.map (Int.castRingHom ℚ)
      have hBQ_det : B_Q.det ≠ 0 := by
        rw [show B_Q.det = (Int.castRingHom ℚ) B.det from (RingHom.map_det (Int.castRingHom ℚ) B).symm]
        exact Int.cast_ne_zero.mpr hB_det
      have hli_B : LinearIndependent ℚ (fun j : Fin n => fun i : Fin n => B_Q i j) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmul : B_Q *ᵥ g = 0 := by
          funext i; have hi := congrFun hg i
          simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi
        have hg0 : g = 0 := by
          have h1 := congrArg ((B_Q.det⁻¹ • B_Q.adjugate) *ᵥ ·) hmul
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.adjugate_mul,
            smul_smul, inv_mul_cancel₀ hBQ_det, one_smul, Matrix.one_mulVec] at h1
          exact h1
        intro j; exact congrFun hg0 j
      have hb_li : LinearIndependent ℚ (fun j : Fin s => ofInt (b_fn j)) := by
        have hfun : (fun j : Fin s => ofInt (b_fn j)) =
            (fun j : Fin n => fun i : Fin n => B_Q i j) ∘
              (fun j : Fin s => (⟨j.val, by omega⟩ : Fin n)) := by
          funext j i
          simp [B_Q, B, j.isLt, ofInt]
        rw [hfun]
        exact hli_B.comp _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨b_fn j, hb_mem j, rfl⟩
      · rw [finrank_span_eq_card hb_li, Fintype.card_fin]
    have hφ_maps : ∀ v ∈ vecs n L_R, φ v ∈ vecs n L_R₁ := by
      intro v hv
      have hAdj_last0 : ∀ t : Fin n, ¬ t.val < s → (Adj_mat *ᵥ v) t = 0 := by
        intro t ht
        have hmem : ofInt v ∈ Submodule.span ℚ (Set.range fun j : Fin s => ofInt (b_fn j)) := by
          rw [hV_span]; exact Submodule.subset_span ⟨v, hv, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        rcases hmem with ⟨q, hq⟩
        let qExt : Fin n → ℚ := fun j => if hj : j.val < s then q ⟨j.val, hj⟩ else 0
        have hBq : (B.map (Int.castRingHom ℚ)) *ᵥ qExt = ofInt v := by
          funext i; rw [← hq]
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin n => j.val < s))]
          · refine (Finset.sum_nbij
              (fun j : Fin s => (⟨j.val, by omega⟩ : Fin n))
              ?_ ?_ ?_ ?_).symm
            · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              have hlt := (Finset.mem_filter.mp hj).2
              exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro j _; simp [B, j.isLt, qExt, ofInt]; ring
          · intro j _ hnj
            have hnot : ¬ j.val < s := fun hlt => hnj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
            simp [qExt, hnot]
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_zero]
        have h1 : (((Adj_mat *ᵥ v) t : ℤ) : ℚ) =
            (Adj_mat.map (Int.castRingHom ℚ) *ᵥ ofInt v) t := by
          simp [Matrix.mulVec, dotProduct, ofInt]
        rw [h1, ← hBq, Matrix.mulVec_mulVec, ← Matrix.map_mul, hAdj_B]
        have hmap : (((N : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).map (Int.castRingHom ℚ)) =
            (N : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
          ext a b
          simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_intCast]
          split_ifs <;> simp
        rw [hmap, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        simp [qExt, ht]
      have hD0_eq : D_U *ᵥ (Adj_mat *ᵥ v) = D_0 *ᵥ (Adj_mat *ᵥ v) := by
        funext i
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < s
        · congr 1
          dsimp only [D_0, D_U]
          rw [toMat_blockDiagMat hsr, toMat_blockDiagZero hsr]
          by_cases hi : i.val < s
          · rw [if_pos hi, if_pos hi]
          · rw [if_neg hi, if_neg hi, if_pos hj]
        · change D_U i j * (Adj_mat *ᵥ v) j = D_0 i j * (Adj_mat *ᵥ v) j
          rw [hAdj_last0 j hj, mul_zero, mul_zero]
      obtain ⟨α₁, hα₁_mem, hα₁_eq⟩ := hR_map (ofVec v) ((mem_vecs_iff_mem_cleanVecs n L_R v).mp hv)
      have hα₁_len := ((cleanVecs_props n L_R₁).2 α₁).mp hα₁_mem |>.2
      have hvec_eq : (N : ℤ) • (A *ᵥ v) = (N : ℤ) • toVec n α₁ := by
        have h1 := congrArg (toVec n) hα₁_eq
        rw [toVec_matMulVec, toMat_matMul, toMat_matMul, toMat_ofMat, toVec_ofVec,
          toVec_scaleVec] at h1
        calc (N : ℤ) • (A *ᵥ v) = ((N : ℤ) • A) *ᵥ v := (Matrix.smul_mulVec _ _ _).symm
          _ = B₁ *ᵥ (D_U *ᵥ (Adj_mat *ᵥ v)) := by
                rw [hNA]; dsimp only [M]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = B₁ *ᵥ (D_0 *ᵥ (Adj_mat *ᵥ v)) := by rw [hD0_eq]
          _ = (B₁ * D_0 * Adj_mat) *ᵥ v := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = (N : ℤ) • toVec n α₁ := h1
      have hAv : A *ᵥ v = toVec n α₁ := by
        funext i
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN_pos.ne') (congrFun hvec_eq i)
      change A *ᵥ v ∈ vecs n L_R₁
      rw [hAv, mem_vecs_iff_mem_cleanVecs, ofVec_toVec α₁ hα₁_len]
      exact hα₁_mem
    have hAT_maps : ∀ v ∈ vecs n L_C₁, Aᵀ *ᵥ v ∈ vecs n L_C := by
      intro v hv
      have hB₁T_last0 : ∀ t : Fin n, ¬ t.val < s → (B₁ᵀ *ᵥ v) t = 0 := by
        intro t ht
        have hw_len : w.length = s := ((mem_tuplesList_iff s _ w).mp hw_mem).1
        have ht' : t.val - s < r₁ := by dsimp only [r₁]; omega
        have hcol : (fun i => B₁ i t) = k'_fn ⟨t.val - s, ht'⟩ := funext fun i => by
          have h1 := toMat_matFromCols_append hsr w k' hw_len i t
          rw [if_neg ht] at h1
          dsimp only [B₁, B₁_l]
          rw [h1]
          have hget : (k'[t.val - s]?).getD [] = ofVec (k'_fn ⟨t.val - s, ht'⟩) := by
            simp [k', ht']
          rw [hget, toVec_ofVec]
        have hdot : (B₁ᵀ *ᵥ v) t = k'_fn ⟨t.val - s, ht'⟩ ⬝ᵥ v := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun i _ => by rw [congrFun hcol i]
        rw [hdot]
        exact hk'_orth ⟨t.val - s, ht'⟩ v hv
      have hD0_eq : D_Uᵀ *ᵥ (B₁ᵀ *ᵥ v) = D_0 *ᵥ (B₁ᵀ *ᵥ v) := by
        funext i
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < s
        · congr 1
          dsimp only [D_0, D_U]
          rw [Matrix.transpose_apply, toMat_blockDiagMat hsr, toMat_blockDiagZero hsr]
          by_cases hi : i.val < s
          · simp [hi, hj, eq_comm]
          · have hne : j.val ≠ i.val := by omega
            simp [hi, hj, hne]
        · change D_Uᵀ i j * (B₁ᵀ *ᵥ v) j = D_0 i j * (B₁ᵀ *ᵥ v) j
          rw [hB₁T_last0 j hj, mul_zero, mul_zero]
      obtain ⟨β, hβ_mem, hβ_eq⟩ := hC₁_map (ofVec v) ((mem_vecs_iff_mem_cleanVecs n L_C₁ v).mp hv)
      have hβ_len := ((cleanVecs_props n L_C).2 β).mp hβ_mem |>.2
      have hvec_eq : (N : ℤ) • (Aᵀ *ᵥ v) = (N : ℤ) • toVec n β := by
        have h1 := congrArg (toVec n) hβ_eq
        rw [toVec_matMulVec, toMat_matMul, toMat_matMul, toMat_matTranspose, toMat_matTranspose,
          toMat_ofMat, toVec_ofVec, toVec_scaleVec] at h1
        have hNAT : (N : ℤ) • Aᵀ = Adj_matᵀ * D_Uᵀ * B₁ᵀ := by
          have ht := congrArg Matrix.transpose hNA
          simp only [M, Matrix.transpose_smul, Matrix.transpose_mul, ← Matrix.mul_assoc] at ht
          exact ht
        calc (N : ℤ) • (Aᵀ *ᵥ v) = ((N : ℤ) • Aᵀ) *ᵥ v := (Matrix.smul_mulVec _ _ _).symm
          _ = Adj_matᵀ *ᵥ (D_Uᵀ *ᵥ (B₁ᵀ *ᵥ v)) := by
                rw [hNAT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = Adj_matᵀ *ᵥ (D_0 *ᵥ (B₁ᵀ *ᵥ v)) := by rw [hD0_eq]
          _ = (Adj_matᵀ * D_0 * B₁ᵀ) *ᵥ v := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = (N : ℤ) • toVec n β := h1
      have hATv : Aᵀ *ᵥ v = toVec n β := by
        funext i
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN_pos.ne') (congrFun hvec_eq i)
      rw [hATv, mem_vecs_iff_mem_cleanVecs, ofVec_toVec β hβ_len]
      exact hβ_mem
    -- Upgrade injections between equal-size finite sets to bijections!
    have hfin_eq_image : ∀ (L₁ L₂ : List (List ℤ)) (e : (Fin n → ℤ) ≃ (Fin n → ℤ)),
        (cleanVecs n L₁).length = (cleanVecs n L₂).length →
        (∀ v ∈ vecs n L₁, e v ∈ vecs n L₂) →
        e '' vecs n L₁ = vecs n L₂ := by
      intro L₁ L₂ e hlen_e hmaps
      let S₁ : Finset (Fin n → ℤ) := (cleanVecs n L₁).toFinset.image (toVec n)
      let S₂ : Finset (Fin n → ℤ) := (cleanVecs n L₂).toFinset.image (toVec n)
      have hS₁ : ∀ v, v ∈ S₁ ↔ v ∈ vecs n L₁ := fun v => by
        simp only [S₁, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨l, hl, rfl⟩
          have hl_len := ((cleanVecs_props n L₁).2 l).mp hl |>.2
          exact (mem_vecs_iff_mem_cleanVecs n L₁ (toVec n l)).mpr (by rw [ofVec_toVec l hl_len]; exact hl)
        · intro hv; exact ⟨ofVec v, (mem_vecs_iff_mem_cleanVecs n L₁ v).mp hv, toVec_ofVec v⟩
      have hS₂ : ∀ v, v ∈ S₂ ↔ v ∈ vecs n L₂ := fun v => by
        simp only [S₂, Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨l, hl, rfl⟩
          have hl_len := ((cleanVecs_props n L₂).2 l).mp hl |>.2
          exact (mem_vecs_iff_mem_cleanVecs n L₂ (toVec n l)).mpr (by rw [ofVec_toVec l hl_len]; exact hl)
        · intro hv; exact ⟨ofVec v, (mem_vecs_iff_mem_cleanVecs n L₂ v).mp hv, toVec_ofVec v⟩
      have hcard_S₁ : S₁.card = (cleanVecs n L₁).length := by
        rw [Finset.card_image_of_injOn]
        · exact List.toFinset_card_of_nodup (cleanVecs_props n L₁).1
        · intro l₁ hl₁ l₂ hl₂ heq
          have h1 := ((cleanVecs_props n L₁).2 l₁).mp (List.mem_toFinset.mp hl₁) |>.2
          have h2 := ((cleanVecs_props n L₁).2 l₂).mp (List.mem_toFinset.mp hl₂) |>.2
          rw [← ofVec_toVec l₁ h1, ← ofVec_toVec l₂ h2, heq]
      have hcard_S₂ : S₂.card = (cleanVecs n L₂).length := by
        rw [Finset.card_image_of_injOn]
        · exact List.toFinset_card_of_nodup (cleanVecs_props n L₂).1
        · intro l₁ hl₁ l₂ hl₂ heq
          have h1 := ((cleanVecs_props n L₂).2 l₁).mp (List.mem_toFinset.mp hl₁) |>.2
          have h2 := ((cleanVecs_props n L₂).2 l₂).mp (List.mem_toFinset.mp hl₂) |>.2
          rw [← ofVec_toVec l₁ h1, ← ofVec_toVec l₂ h2, heq]
      have hsub : S₁.image e ⊆ S₂ := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        exact (hS₂ _).mpr (hmaps v ((hS₁ v).mp hv))
      have heq_fin : S₁.image e = S₂ := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ e.injective, hcard_S₁, hcard_S₂, hlen_e])
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩; exact hmaps v hv
      · intro hw
        have hw' : w ∈ S₁.image e := heq_fin ▸ (hS₂ w).mpr hw
        rcases Finset.mem_image.mp hw' with ⟨v, hv, rfl⟩
        exact ⟨v, (hS₁ v).mp hv, rfl⟩
    have hφR_eq : φ '' vecs n L_R = vecs n L_R₁ :=
      hfin_eq_image L_R L_R₁ φ.toEquiv h2 hφ_maps
    have hψC_eq : ψ '' vecs n L_C = vecs n L_C₁ := by
      have hinv := hfin_eq_image L_C₁ L_C ψ.symm.toEquiv h3.symm hAT_maps
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [← hinv] at hv
        rcases hv with ⟨u, hu, hu_eq⟩
        have h1 : ψ v = u := by rw [← hu_eq]; exact ψ.apply_symm_apply u
        exact h1 ▸ hu
      · intro hw
        have hpre : ψ.symm w ∈ vecs n L_C := hinv ▸ ⟨w, hw, rfl⟩
        exact ⟨ψ.symm w, hpre, ψ.apply_symm_apply w⟩
    apply hnot
    refine ⟨rfl, φ, ψ, hφR_eq, hψC_eq, fun u v => ?_⟩
    change u ⬝ᵥ v = (A *ᵥ u) ⬝ᵥ (Ainvᵀ *ᵥ v)
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, hAinvA, Matrix.transpose_one, Matrix.one_mulVec]
  · exact ⟨0, by simp [no, hn_eq]⟩

/-! ### Total `Computable d` via Kleene minimization (`Partrec.rfind`) -/

private def stepFn (p : Code × Code) (t : ℕ) : Bool :=
  !(checkRD p.1 && checkRD p.2) || yes p t || no p t

private lemma primrec_stepFn : Primrec₂ stepFn :=
  (Primrec.or.comp
    (Primrec.or.comp
      (Primrec.not.comp (Primrec.and.comp
        (primrec_checkRD.comp (Primrec.fst.comp Primrec.fst))
        (primrec_checkRD.comp (Primrec.snd.comp Primrec.fst))))
      primrec_yes)
    primrec_no).of_eq fun ⟨_, _⟩ => rfl

private lemma exists_stepFn_true (p : Code × Code) : ∃ t : ℕ, stepFn p t = true := by
  by_cases hgood : (checkRD p.1 && checkRD p.2) = true
  · have hgood' : IsRootDatum p.1 ∧ IsRootDatum p.2 := by
      rw [Bool.and_eq_true] at hgood
      exact ⟨(checkRD_eq_true_iff p.1).mp hgood.1, (checkRD_eq_true_iff p.2).mp hgood.2⟩
    by_cases hiso : Iso p.1 p.2
    · obtain ⟨t, ht⟩ := yes_complete hiso
      exact ⟨t, by simp [stepFn, ht]⟩
    · obtain ⟨t, ht⟩ := no_complete hgood'.1 hgood'.2 hiso
      exact ⟨t, by simp [stepFn, ht]⟩
  · refine ⟨0, ?_⟩
    have hf : (checkRD p.1 && checkRD p.2) = false := by
      cases hb : checkRD p.1 && checkRD p.2 <;> simp_all
    simp [stepFn, hf]

private noncomputable def findWitness (p : Code × Code) : ℕ :=
  Nat.find (exists_stepFn_true p)

private lemma computable_findWitness : Computable findWitness := by
  let f (p : Code × Code) : ℕ →. Bool := fun t => Part.some (stepFn p t)
  have hpart : Partrec fun p : Code × Code => Nat.rfind (f p) :=
    Partrec.rfind primrec_stepFn.to_comp.partrec
  refine hpart.of_eq fun p => ?_
  change Nat.rfind (f p) = Part.some (findWitness p)
  rw [Part.eq_some_iff, Nat.mem_rfind]
  refine ⟨?_, fun {m} hm => ?_⟩
  · exact Part.mem_some_iff.mpr (Nat.find_spec (exists_stepFn_true p)).symm
  · have hne : stepFn p m ≠ true := Nat.find_min (exists_stepFn_true p) hm
    have hf : stepFn p m = false := by cases hb : stepFn p m <;> simp_all
    exact Part.mem_some_iff.mpr hf.symm

private noncomputable def decider (p : Code × Code) : Bool :=
  (checkRD p.1 && checkRD p.2) && yes p (findWitness p)

private lemma computable_decider : Computable decider := by
  have h1 : Computable fun p : Code × Code => checkRD p.1 && checkRD p.2 :=
    (Primrec.and.comp (primrec_checkRD.comp Primrec.fst)
      (primrec_checkRD.comp Primrec.snd)).to_comp
  have h2 : Computable fun p : Code × Code => yes p (findWitness p) :=
    primrec_yes.to_comp.comp Computable.id computable_findWitness
  exact (Primrec.and.to_comp.comp h1 h2).of_eq fun _ => rfl

private theorem main_proof : type_of% @OMA.S_mo_256508.main := by
  refine ⟨decider, computable_decider, fun Ψ Ψ₁ hRD hRD₁ => ?_⟩
  have hgood : (checkRD Ψ && checkRD Ψ₁) = true := by
    rw [Bool.and_eq_true]
    exact ⟨(checkRD_eq_true_iff Ψ).mpr hRD, (checkRD_eq_true_iff Ψ₁).mpr hRD₁⟩
  simp only [decider, hgood, Bool.true_and]
  constructor
  · intro hyes
    exact yes_sound hyes
  · intro hiso
    have hspec : stepFn (Ψ, Ψ₁) (findWitness (Ψ, Ψ₁)) = true :=
      Nat.find_spec (exists_stepFn_true (Ψ, Ψ₁))
    simp only [stepFn, hgood, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hspec
    rcases hspec with hyes | hno
    · exact hyes
    · exact absurd hiso (no_sound hRD hRD₁ hno)

end MO256508

theorem OMA.solution : type_of% @OMA.S_mo_256508.main :=
  MO256508.main_proof
