import OMAStatements.S_mo_258340
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Defs

namespace OMA_mo_258340

open OMA.S_mo_258340

-- Helper: enumOp is monotone in B
private lemma enumOp_mono (e : Nat.Partrec.Code) {B₁ B₂ : Set ℕ} (h : B₁ ⊆ B₂) :
    enumOp e B₁ ⊆ enumOp e B₂ := by
  rintro n ⟨s, D, hs, hD⟩
  exact ⟨s, D, hs, fun m hm => h (hD m hm)⟩

-- Helper: build a Nat.Partrec.Code from a Partrec predicate
private lemma exists_enumOp_of_partrec {P : ℕ → List ℕ → Prop}
    (hP : ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ n (D : List ℕ), (f (Nat.pair n (Encodable.encode D))).Dom ↔ P n D) :
    ∃ e : Nat.Partrec.Code, ∀ (B : Set ℕ) (n : ℕ),
      n ∈ enumOp e B ↔ ∃ D : List ℕ, P n D ∧ ∀ m ∈ D, m ∈ B := by
  obtain ⟨f, hf, hdom⟩ := hP
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨e, fun B n => ?_⟩
  constructor
  · rintro ⟨s, D, hs, hD⟩
    refine ⟨D, (hdom n D).mp ?_, hD⟩
    rw [← he]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
    exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_complete.mpr ⟨s, hy⟩⟩
  · rintro ⟨D, hPD, hD⟩
    have hdom' : (e.eval (Nat.pair n (Encodable.encode D))).Dom := by
      rw [he]; exact (hdom n D).mpr hPD
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom'
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    exact ⟨s, D, Option.isSome_iff_exists.mpr ⟨y, hs⟩, hD⟩

-- Helper: build a Partrec function from a Computable Bool predicate
private lemma partrec_of_computable_bool {p : ℕ → Bool} (hp : Computable p) :
    ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ x, (f x).Dom ↔ p x = true := by
  refine ⟨fun x => Nat.rfind (fun _ => Part.some (p x)),
    Partrec.rfind (hp.comp Computable.fst).partrec, fun x => ?_⟩
  erw [Nat.rfind_dom]
  simp only [Part.some_dom, Part.mem_some_iff, implies_true, and_true, exists_const]
  exact eq_comm

-- Helper: Primrec for `Option.getD`
private lemma primrec_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).getD (g a)) := by
  have h : (fun a => (f a).getD (g a)) = fun a => Option.casesOn (f a) (g a) id := by
    funext a; cases f a <;> rfl
  rw [h]
  exact Primrec.option_casesOn hf hg Primrec.snd

-- Helper: Primrec for `Option.isSome`
private lemma primrec_option_isSome {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} (hf : Primrec f) :
    Primrec (fun a => (f a).isSome) := by
  have h : (fun a => (f a).isSome) = fun a => Option.casesOn (f a) false (fun _ => true) := by
    funext a; cases f a <;> rfl
  rw [h]
  exact Primrec.option_casesOn hf (Primrec.const false) (Primrec.const true)

-- Helper: Primrec for `Bool.and`
private lemma primrec_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a && g a) := by
  have h : (fun a => f a && g a) = fun a => bif f a then g a else false := by
    funext a; cases f a <;> rfl
  rw [h]
  exact Primrec.cond hf hg (Primrec.const false)

-- Helper: Primrec for `List.all`
private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : (fun a => (f a).all (p a)) = fun a => (f a).foldl (fun acc b => acc && p a b) true := by
    funext a
    have hfold : ∀ (l : List β) (init : Bool), l.foldl (fun acc b => acc && p a b) init = (init && l.all (p a)) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons b bs ih =>
        intro init
        simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
    rw [hfold, Bool.true_and]
  rw [h]
  exact Primrec.list_foldl hf (Primrec.const true)
    (show Primrec₂ (fun a (q : Bool × β) => q.1 && p a q.2) from
      primrec_and (Primrec.fst.comp Primrec.snd) (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

-- Helper: Primrec for `List.any` / membership in `List ℕ`
private lemma primrec_list_mem {α : Type*} [Primcodable α]
    {f : α → ℕ} {g : α → List ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a ∈ g a)) := by
  have h : (fun a => decide (f a ∈ g a)) = fun a => (g a).foldl (fun acc k => acc || decide (f a = k)) false := by
    funext a
    have hfold : ∀ (l : List ℕ) (init : Bool),
        l.foldl (fun acc k => acc || decide (f a = k)) init = (init || decide (f a ∈ l)) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons k ks ih =>
        intro init
        rw [List.foldl_cons, ih]
        cases init <;> by_cases h1 : f a = k <;> by_cases h2 : f a ∈ ks <;> simp [h1, h2]
    rw [hfold, Bool.false_or]
  rw [h]
  have hor : Primrec (fun p : Bool × Bool => p.1 || p.2) := by
    have : (fun p : Bool × Bool => p.1 || p.2) = fun p => bif p.1 then true else p.2 := by
      funext ⟨a, b⟩; cases a <;> rfl
    rw [this]
    exact Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd
  exact Primrec.list_foldl hg (Primrec.const false)
    (show Primrec₂ (fun a (p : Bool × ℕ) => p.1 || decide (f a = p.2)) from
      hor.comp ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.beq.comp (hf.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))

-- Helper: Primrec for `e.evaln s x`
private lemma primrec_evaln_isSome (e : Nat.Partrec.Code) :
    Primrec (fun p : ℕ × ℕ => (e.evaln p.1 p.2).isSome) :=
  primrec_option_isSome (Nat.Partrec.Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const e)).pair Primrec.snd))

-- Part 1a: EnumLe reflexivity
private lemma enumLe_refl (A : Set ℕ) : EnumLe A A := by
  let p : ℕ → Bool := fun x => decide (x.unpair.2 = Encodable.encode [x.unpair.1])
  have hp : Primrec p := by
    have h1 : Primrec (fun x : ℕ => x.unpair.2) := Primrec.snd.comp Primrec.unpair
    have h2 : Primrec (fun x : ℕ => Encodable.encode [x.unpair.1]) :=
      Primrec.encode.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const []))
    exact Primrec.beq.comp h1 h2
  obtain ⟨f, hf, hdom⟩ := partrec_of_computable_bool hp.to_comp
  obtain ⟨e, he⟩ := exists_enumOp_of_partrec (P := fun n D => D = [n]) ⟨f, hf, fun n D => by
    rw [hdom]
    simp only [p, Nat.unpair_pair, decide_eq_true_eq, Encodable.encode_inj]⟩
  refine ⟨e, ?_⟩
  ext n
  rw [he A n]
  constructor
  · intro hn; exact ⟨[n], rfl, fun m hm => by simp at hm; subst hm; exact hn⟩
  · rintro ⟨D, rfl, hD⟩; exact hD n (by simp)

-- Part 1b: EnumLe transitivity
private lemma enumLe_trans (A B C : Set ℕ) (hAB : EnumLe A B) (hBC : EnumLe B C) :
    EnumLe A C := by
  obtain ⟨e1, rfl⟩ := hAB
  obtain ⟨e2, rfl⟩ := hBC
  let check : ℕ × ℕ → Bool := fun xw =>
    let x := xw.1
    let w := xw.2
    let n := x.unpair.1
    let D := (Encodable.decode (α := List ℕ) x.unpair.2).getD []
    let s1 := w.unpair.1
    let rest := w.unpair.2
    let pairs := (Encodable.decode (α := List (ℕ × ℕ × List ℕ)) rest).getD []
    let D1 := pairs.map Prod.fst
    (e1.evaln s1 (Nat.pair n (Encodable.encode D1))).isSome &&
    pairs.all (fun t =>
      (e2.evaln t.2.1 (Nat.pair t.1 (Encodable.encode t.2.2))).isSome &&
      t.2.2.all (fun k => decide (k ∈ D)))
  have hcheck : Primrec check := by
    have hn : Primrec (fun xw : ℕ × ℕ => xw.1.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
    have hD : Primrec (fun xw : ℕ × ℕ => (Encodable.decode (α := List ℕ) xw.1.unpair.2).getD []) :=
      primrec_option_getD (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))) (Primrec.const [])
    have hs1 : Primrec (fun xw : ℕ × ℕ => xw.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    have hpairs : Primrec (fun xw : ℕ × ℕ => (Encodable.decode (α := List (ℕ × ℕ × List ℕ)) xw.2.unpair.2).getD []) :=
      primrec_option_getD (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) (Primrec.const [])
    have hD1 : Primrec (fun xw : ℕ × ℕ => ((Encodable.decode (α := List (ℕ × ℕ × List ℕ)) xw.2.unpair.2).getD []).map Prod.fst) :=
      Primrec.list_map hpairs (Primrec.fst.comp Primrec.snd)
    have h1 : Primrec (fun xw : ℕ × ℕ =>
        (e1.evaln xw.2.unpair.1 (Nat.pair xw.1.unpair.1 (Encodable.encode
          (((Encodable.decode (α := List (ℕ × ℕ × List ℕ)) xw.2.unpair.2).getD []).map Prod.fst)))).isSome) :=
      (primrec_evaln_isSome e1).comp (hs1.pair (Primrec.encode.comp (hn.pair (Primrec.encode.comp hD1))))
    have h2 : Primrec (fun xw : ℕ × ℕ =>
        ((Encodable.decode (α := List (ℕ × ℕ × List ℕ)) xw.2.unpair.2).getD []).all (fun t =>
          (e2.evaln t.2.1 (Nat.pair t.1 (Encodable.encode t.2.2))).isSome &&
          t.2.2.all (fun k => decide (k ∈ (Encodable.decode (α := List ℕ) xw.1.unpair.2).getD [])))) := by
      refine primrec_list_all hpairs ?_
      refine primrec_and ?_ ?_
      · exact (primrec_evaln_isSome e2).comp
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
            (Primrec.encode.comp ((Primrec.fst.comp Primrec.snd).pair
              (Primrec.encode.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
      · refine primrec_list_all (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
        exact primrec_list_mem Primrec.snd (hD.comp (Primrec.fst.comp Primrec.fst))
    exact primrec_and h1 h2
  let f : ℕ →. ℕ := fun x => Nat.rfind (fun w => Part.some (check (x, w)))
  have hf : Partrec f := Partrec.rfind hcheck.to_comp.partrec
  have hP : ∃ f : ℕ →. ℕ, Partrec f ∧ ∀ n (D : List ℕ),
      (f (Nat.pair n (Encodable.encode D))).Dom ↔
      ∃ (s1 : ℕ) (D1 : List ℕ),
        (e1.evaln s1 (Nat.pair n (Encodable.encode D1))).isSome ∧
        ∀ m ∈ D1, ∃ (s2 : ℕ) (D2 : List ℕ),
          (e2.evaln s2 (Nat.pair m (Encodable.encode D2))).isSome ∧ ∀ k ∈ D2, k ∈ D := by
    refine ⟨f, hf, fun n D => ?_⟩
    dsimp only [f]
    erw [Nat.rfind_dom]
    simp only [Part.some_dom, Part.mem_some_iff, implies_true, and_true]
    constructor
    · rintro ⟨w, hw⟩
      dsimp only [check] at hw
      simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some] at hw
      symm at hw
      rw [Bool.and_eq_true, List.all_eq_true] at hw
      rcases hw with ⟨he1, hall⟩
      set pairs := (Encodable.decode (α := List (ℕ × ℕ × List ℕ)) w.unpair.2).getD []
      refine ⟨w.unpair.1, pairs.map Prod.fst, he1, fun m hm => ?_⟩
      rw [List.mem_map] at hm
      obtain ⟨t, ht, rfl⟩ := hm
      have hpair := hall t ht
      rw [Bool.and_eq_true, List.all_eq_true] at hpair
      exact ⟨t.2.1, t.2.2, hpair.1, fun k hk => of_decide_eq_true (hpair.2 k hk)⟩
    · rintro ⟨s1, D1, he1, hD1⟩
      have hbuild : ∀ l : List ℕ, (∀ m ∈ l, ∃ (s2 : ℕ) (D2 : List ℕ),
          (e2.evaln s2 (Nat.pair m (Encodable.encode D2))).isSome ∧ ∀ k ∈ D2, k ∈ D) →
          ∃ ps : List (ℕ × ℕ × List ℕ), ps.map Prod.fst = l ∧
            ∀ t ∈ ps, (e2.evaln t.2.1 (Nat.pair t.1 (Encodable.encode t.2.2))).isSome ∧
              ∀ k ∈ t.2.2, k ∈ D := by
        intro l
        induction l with
        | nil => intro _; exact ⟨[], rfl, by simp⟩
        | cons a tl ih =>
          intro h
          obtain ⟨s2, D2, hs2, hD2⟩ := h a List.mem_cons_self
          obtain ⟨ps, hmap, hps⟩ := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
          refine ⟨(a, s2, D2) :: ps, by simp [hmap], fun t ht => ?_⟩
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact ⟨hs2, hD2⟩
          · exact hps t ht
      obtain ⟨pairs, hmap, hpairs⟩ := hbuild D1 hD1
      refine ⟨Nat.pair s1 (Encodable.encode pairs), ?_⟩
      dsimp only [check]
      simp only [Nat.unpair_pair, Encodable.encodek, Option.getD_some, hmap]
      symm
      rw [Bool.and_eq_true, List.all_eq_true]
      refine ⟨he1, fun t ht => ?_⟩
      rw [Bool.and_eq_true, List.all_eq_true]
      exact ⟨(hpairs t ht).1, fun k hk => decide_eq_true ((hpairs t ht).2 k hk)⟩
  obtain ⟨e, he⟩ := exists_enumOp_of_partrec hP
  refine ⟨e, ?_⟩
  ext n
  rw [he C n]
  constructor
  · rintro ⟨s1, D1, he1, hD1⟩
    have hcollect : ∀ l : List ℕ, (∀ m ∈ l, ∃ (s2 : ℕ) (D2 : List ℕ),
        (e2.evaln s2 (Nat.pair m (Encodable.encode D2))).isSome ∧ ∀ k ∈ D2, k ∈ C) →
        ∃ D : List ℕ, (∀ k ∈ D, k ∈ C) ∧
          ∀ m ∈ l, ∃ (s2 : ℕ) (D2 : List ℕ),
            (e2.evaln s2 (Nat.pair m (Encodable.encode D2))).isSome ∧ ∀ k ∈ D2, k ∈ D := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], by simp, by simp⟩
      | cons a tl ih =>
        intro h
        obtain ⟨s2, D2, hs2, hD2⟩ := h a List.mem_cons_self
        obtain ⟨Dtl, hDtlC, hDtl⟩ := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
        refine ⟨D2 ++ Dtl, fun k hk => ?_, fun m hm => ?_⟩
        · rw [List.mem_append] at hk
          exact hk.elim (hD2 k) (hDtlC k)
        · simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact ⟨s2, D2, hs2, fun k hk => List.mem_append_left _ hk⟩
          · obtain ⟨s', D', hs', hD'⟩ := hDtl m hm
            exact ⟨s', D', hs', fun k hk => List.mem_append_right _ (hD' k hk)⟩
    obtain ⟨D, hDC, hD⟩ := hcollect D1 hD1
    exact ⟨D, ⟨s1, D1, he1, hD⟩, hDC⟩
  · rintro ⟨D, ⟨s1, D1, he1, hD1⟩, hDC⟩
    refine ⟨s1, D1, he1, fun m hm => ?_⟩
    obtain ⟨s2, D2, hs2, hD2⟩ := hD1 m hm
    exact ⟨s2, D2, hs2, fun k hk => hDC k (hD2 k hk)⟩

-- Part 1c: eJoin is the exact least upper bound
private lemma enumLe_eJoin_left (A B : Set ℕ) : EnumLe A (eJoin A B) := by
  let p : ℕ → Bool := fun x => decide (x.unpair.2 = Encodable.encode [2 * x.unpair.1])
  have hp : Primrec p := by
    have h1 : Primrec (fun x : ℕ => x.unpair.2) := Primrec.snd.comp Primrec.unpair
    have h2 : Primrec (fun x : ℕ => Encodable.encode [2 * x.unpair.1]) :=
      Primrec.encode.comp (Primrec.list_cons.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.unpair)) (Primrec.const []))
    exact Primrec.beq.comp h1 h2
  obtain ⟨f, hf, hdom⟩ := partrec_of_computable_bool hp.to_comp
  obtain ⟨e, he⟩ := exists_enumOp_of_partrec (P := fun n D => D = [2 * n]) ⟨f, hf, fun n D => by
    rw [hdom]
    simp only [p, Nat.unpair_pair, decide_eq_true_eq, Encodable.encode_inj]⟩
  refine ⟨e, ?_⟩
  ext n
  rw [he (eJoin A B) n]
  constructor
  · intro hn
    refine ⟨[2 * n], rfl, fun m hm => ?_⟩
    simp at hm; subst hm
    left; exact ⟨by omega, by simpa using hn⟩
  · rintro ⟨D, rfl, hD⟩
    have hmem := hD (2 * n) (by simp)
    rcases hmem with ⟨_, h⟩ | ⟨hodd, _⟩
    · simpa using h
    · omega

private lemma enumLe_eJoin_right (A B : Set ℕ) : EnumLe B (eJoin A B) := by
  let p : ℕ → Bool := fun x => decide (x.unpair.2 = Encodable.encode [2 * x.unpair.1 + 1])
  have hp : Primrec p := by
    have h1 : Primrec (fun x : ℕ => x.unpair.2) := Primrec.snd.comp Primrec.unpair
    have h2 : Primrec (fun x : ℕ => Encodable.encode [2 * x.unpair.1 + 1]) :=
      Primrec.encode.comp (Primrec.list_cons.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.unpair)))
        (Primrec.const []))
    exact Primrec.beq.comp h1 h2
  obtain ⟨f, hf, hdom⟩ := partrec_of_computable_bool hp.to_comp
  obtain ⟨e, he⟩ := exists_enumOp_of_partrec (P := fun n D => D = [2 * n + 1]) ⟨f, hf, fun n D => by
    rw [hdom]
    simp only [p, Nat.unpair_pair, decide_eq_true_eq, Encodable.encode_inj]⟩
  refine ⟨e, ?_⟩
  ext n
  rw [he (eJoin A B) n]
  constructor
  · intro hn
    refine ⟨[2 * n + 1], rfl, fun m hm => ?_⟩
    simp at hm; subst hm
    right
    refine ⟨by omega, ?_⟩
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    exact hn
  · rintro ⟨D, rfl, hD⟩
    have hmem := hD (2 * n + 1) (by simp)
    rcases hmem with ⟨heven, _⟩ | ⟨_, h⟩
    · omega
    · have hdiv : (2 * n + 1) / 2 = n := by omega
      rw [hdiv] at h
      exact h

private lemma enumLe_eJoin_lub (A B C : Set ℕ) (hA : EnumLe A C) (hB : EnumLe B C) :
    EnumLe (eJoin A B) C := by
  obtain ⟨eA, rfl⟩ := hA
  obtain ⟨eB, rfl⟩ := hB
  let check : ℕ × ℕ → Bool := fun xw =>
    let k := xw.1.unpair.1
    let d := xw.1.unpair.2
    let s := xw.2
    if k % 2 = 0 then (eA.evaln s (Nat.pair (k / 2) d)).isSome
    else (eB.evaln s (Nat.pair (k / 2) d)).isSome
  have hcheck : Primrec check := by
    have hk : Primrec (fun xw : ℕ × ℕ => xw.1.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
    have hd : Primrec (fun xw : ℕ × ℕ => xw.1.unpair.2) := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
    have hs : Primrec (fun xw : ℕ × ℕ => xw.2) := Primrec.snd
    have hmod : Primrec (fun xw : ℕ × ℕ => decide (xw.1.unpair.1 % 2 = 0)) :=
      Primrec.beq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)
    have hdiv : Primrec (fun xw : ℕ × ℕ => xw.1.unpair.1 / 2) :=
      Primrec.nat_div.comp hk (Primrec.const 2)
    have hA' : Primrec (fun xw : ℕ × ℕ => (eA.evaln xw.2 (Nat.pair (xw.1.unpair.1 / 2) xw.1.unpair.2)).isSome) :=
      (primrec_evaln_isSome eA).comp (hs.pair (Primrec.encode.comp (hdiv.pair hd)))
    have hB' : Primrec (fun xw : ℕ × ℕ => (eB.evaln xw.2 (Nat.pair (xw.1.unpair.1 / 2) xw.1.unpair.2)).isSome) :=
      (primrec_evaln_isSome eB).comp (hs.pair (Primrec.encode.comp (hdiv.pair hd)))
    exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0)) hA' hB'
  let f : ℕ →. ℕ := fun x => Nat.rfind (fun s => Part.some (check (x, s)))
  have hf : Partrec f := Partrec.rfind hcheck.to_comp.partrec
  obtain ⟨e, he⟩ := exists_enumOp_of_partrec
    (P := fun k D => (k % 2 = 0 ∧ ∃ s, (eA.evaln s (Nat.pair (k / 2) (Encodable.encode D))).isSome) ∨
                     (k % 2 = 1 ∧ ∃ s, (eB.evaln s (Nat.pair (k / 2) (Encodable.encode D))).isSome))
    ⟨f, hf, fun k D => by
      dsimp only [f]
      erw [Nat.rfind_dom]
      simp only [Part.some_dom, Part.mem_some_iff, implies_true, and_true, check, Nat.unpair_pair]
      by_cases h0 : k % 2 = 0
      · have h1 : k % 2 ≠ 1 := by omega
        simp [h0, h1]
      · have h1 : k % 2 = 1 := by omega
        simp [h0, h1]⟩
  refine ⟨e, ?_⟩
  ext k
  rw [he C k]
  constructor
  · rintro (⟨h0, s, D, hs, hD⟩ | ⟨h1, s, D, hs, hD⟩)
    · exact ⟨D, Or.inl ⟨h0, s, hs⟩, hD⟩
    · exact ⟨D, Or.inr ⟨h1, s, hs⟩, hD⟩
  · rintro ⟨D, (⟨h0, s, hs⟩ | ⟨h1, s, hs⟩), hD⟩
    · exact Or.inl ⟨h0, s, D, hs, hD⟩
    · exact Or.inr ⟨h1, s, D, hs, hD⟩

-- Part 1d: EnumInv TotalDeg, TotalDeg ∅, BorelSet TotalDeg
private lemma enumInv_totalDeg : EnumInv TotalDeg := by
  intro A B hAB
  constructor
  · rintro ⟨C, hAC, hC⟩
    exact ⟨C, ⟨enumLe_trans B A C hAB.2 hAC.1, enumLe_trans C A B hAC.2 hAB.1⟩, hC⟩
  · rintro ⟨C, hBC, hC⟩
    exact ⟨C, ⟨enumLe_trans A B C hAB.1 hBC.1, enumLe_trans C B A hBC.2 hAB.2⟩, hC⟩

private lemma totalDeg_empty : TotalDeg ∅ := by
  refine ⟨∅, ⟨enumLe_refl ∅, enumLe_refl ∅⟩, ?_⟩
  -- ∅ᶜ = Set.univ ≤_e ∅: accept D = [] for every n
  let p : ℕ → Bool := fun x => decide (x.unpair.2 = Encodable.encode ([] : List ℕ))
  have hp : Primrec p :=
    Primrec.beq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const (Encodable.encode ([] : List ℕ)))
  obtain ⟨f, hf, hdom⟩ := partrec_of_computable_bool hp.to_comp
  obtain ⟨e, he⟩ := exists_enumOp_of_partrec (P := fun _ D => D = []) ⟨f, hf, fun n D => by
    rw [hdom]; simp only [p, Nat.unpair_pair, decide_eq_true_eq, Encodable.encode_inj]⟩
  refine ⟨e, ?_⟩
  ext n
  rw [he ∅ n]
  simp

-- BorelSet closure helpers
private lemma borelSet_univ : BorelSet Set.univ := by
  have h : (Set.univ : Set (Set ℕ)) = ⋃ i : ℕ, if i = 0 then {A | 0 ∈ A} else ({A | 0 ∈ A})ᶜ := by
    ext A; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    by_cases h0 : 0 ∈ A
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨1, by simpa using h0⟩
  rw [h]
  apply BorelSet.iUnion
  intro i
  split_ifs
  · exact BorelSet.basic 0
  · exact BorelSet.compl (BorelSet.basic 0)

private lemma borelSet_empty : BorelSet ∅ := by
  rw [← Set.compl_univ]
  exact BorelSet.compl borelSet_univ

private lemma borelSet_iInter {f : ℕ → Set (Set ℕ)} (hf : ∀ i, BorelSet (f i)) :
    BorelSet (⋂ i, f i) := by
  have h : (⋂ i, f i) = (⋃ i, (f i)ᶜ)ᶜ := by ext A; simp
  rw [h]
  exact BorelSet.compl (BorelSet.iUnion (fun i => BorelSet.compl (hf i)))

private lemma borelSet_inter {S₁ S₂ : Set (Set ℕ)} (h1 : BorelSet S₁) (h2 : BorelSet S₂) :
    BorelSet (S₁ ∩ S₂) := by
  have h : S₁ ∩ S₂ = ⋂ i : ℕ, if i = 0 then S₁ else S₂ := by
    ext A; simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨ha1, ha2⟩ i; split_ifs <;> assumption
    · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  rw [h]
  exact borelSet_iInter (fun i => by split_ifs <;> assumption)

private lemma borelSet_union {S₁ S₂ : Set (Set ℕ)} (h1 : BorelSet S₁) (h2 : BorelSet S₂) :
    BorelSet (S₁ ∪ S₂) := by
  have h : S₁ ∪ S₂ = (S₁ᶜ ∩ S₂ᶜ)ᶜ := by ext A; simp; tauto
  rw [h]
  exact BorelSet.compl (borelSet_inter (BorelSet.compl h1) (BorelSet.compl h2))

private lemma borelSet_list_subset (D : List ℕ) :
    BorelSet { A : Set ℕ | ∀ m ∈ D, m ∈ A } := by
  induction D with
  | nil =>
    have : { A : Set ℕ | ∀ m ∈ ([] : List ℕ), m ∈ A } = Set.univ := by ext A; simp
    rw [this]; exact borelSet_univ
  | cons a tl ih =>
    have : { A : Set ℕ | ∀ m ∈ a :: tl, m ∈ A } = { A : Set ℕ | a ∈ A } ∩ { A : Set ℕ | ∀ m ∈ tl, m ∈ A } := by
      ext A; simp
    rw [this]
    exact borelSet_inter (BorelSet.basic a) ih

private lemma borelSet_enumOp_mem (e : Nat.Partrec.Code) (n : ℕ) :
    BorelSet { A : Set ℕ | n ∈ enumOp e A } := by
  have h : { A : Set ℕ | n ∈ enumOp e A } =
      ⋃ w : ℕ,
        match Encodable.decode (α := List ℕ) w.unpair.2 with
        | some D => if (e.evaln w.unpair.1 (Nat.pair n (Encodable.encode D))).isSome
                    then { A : Set ℕ | ∀ m ∈ D, m ∈ A } else ∅
        | none => ∅ := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, enumOp]
    constructor
    · rintro ⟨s, D, hs, hD⟩
      refine ⟨Nat.pair s (Encodable.encode D), ?_⟩
      simp only [Nat.unpair_pair, Encodable.encodek, hs, ↓reduceIte, Set.mem_setOf_eq]
      exact hD
    · rintro ⟨w, hw⟩
      cases hdec : Encodable.decode (α := List ℕ) w.unpair.2 with
      | none => rw [hdec] at hw; exact absurd hw (Set.notMem_empty _)
      | some D =>
        rw [hdec] at hw
        by_cases hs : (e.evaln w.unpair.1 (Nat.pair n (Encodable.encode D))).isSome
        · simp only [hs, ↓reduceIte, Set.mem_setOf_eq] at hw
          exact ⟨w.unpair.1, D, hs, hw⟩
        · simp only [hs, ↓reduceIte] at hw
          exact absurd hw (Set.notMem_empty _)
  rw [h]
  apply BorelSet.iUnion
  intro w
  cases Encodable.decode (α := List ℕ) w.unpair.2 with
  | none => exact borelSet_empty
  | some D =>
    dsimp only
    split_ifs
    · exact borelSet_list_subset D
    · exact borelSet_empty

private lemma borelSet_enumOp_comp_mem (e1 e2 : Nat.Partrec.Code) (n : ℕ) :
    BorelSet { A : Set ℕ | n ∈ enumOp e1 (enumOp e2 A) } := by
  have h : { A : Set ℕ | n ∈ enumOp e1 (enumOp e2 A) } =
      ⋃ w : ℕ,
        match Encodable.decode (α := List ℕ) w.unpair.2 with
        | some D => if (e1.evaln w.unpair.1 (Nat.pair n (Encodable.encode D))).isSome
                    then { A : Set ℕ | ∀ m ∈ D, m ∈ enumOp e2 A } else ∅
        | none => ∅ := by
    ext A
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, enumOp]
    constructor
    · rintro ⟨s, D, hs, hD⟩
      refine ⟨Nat.pair s (Encodable.encode D), ?_⟩
      simp only [Nat.unpair_pair, Encodable.encodek, hs, ↓reduceIte, Set.mem_setOf_eq]
      exact hD
    · rintro ⟨w, hw⟩
      cases hdec : Encodable.decode (α := List ℕ) w.unpair.2 with
      | none => rw [hdec] at hw; exact absurd hw (Set.notMem_empty _)
      | some D =>
        rw [hdec] at hw
        by_cases hs : (e1.evaln w.unpair.1 (Nat.pair n (Encodable.encode D))).isSome
        · simp only [hs, ↓reduceIte, Set.mem_setOf_eq] at hw
          exact ⟨w.unpair.1, D, hs, hw⟩
        · simp only [hs, ↓reduceIte] at hw
          exact absurd hw (Set.notMem_empty _)
  rw [h]
  apply BorelSet.iUnion
  intro w
  cases Encodable.decode (α := List ℕ) w.unpair.2 with
  | none => exact borelSet_empty
  | some D =>
    dsimp only
    split_ifs
    · clear ‹_›
      induction D with
      | nil =>
        have : { A : Set ℕ | ∀ m ∈ ([] : List ℕ), m ∈ enumOp e2 A } = Set.univ := by ext A; simp
        rw [this]; exact borelSet_univ
      | cons a tl ih =>
        have : { A : Set ℕ | ∀ m ∈ a :: tl, m ∈ enumOp e2 A } =
            { A : Set ℕ | a ∈ enumOp e2 A } ∩ { A : Set ℕ | ∀ m ∈ tl, m ∈ enumOp e2 A } := by
          ext A; simp
        rw [this]
        exact borelSet_inter (borelSet_enumOp_mem e2 a) ih
    · exact borelSet_empty

private lemma borelSet_iff {P Q : Set (Set ℕ)} (hP : BorelSet P) (hQ : BorelSet Q) :
    BorelSet { A : Set ℕ | A ∈ P ↔ A ∈ Q } := by
  have h : { A : Set ℕ | A ∈ P ↔ A ∈ Q } = (P ∩ Q) ∪ (Pᶜ ∩ Qᶜ) := by
    ext A; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  rw [h]
  exact borelSet_union (borelSet_inter hP hQ) (borelSet_inter (BorelSet.compl hP) (BorelSet.compl hQ))

private lemma borelSet_totalDeg : BorelSet TotalDeg := by
  have hchar : TotalDeg =
      ⋃ w : ℕ,
        match Encodable.decode (α := Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code) w with
        | some (e1, e2, e3) =>
            (⋂ n : ℕ, { A : Set ℕ | n ∈ A ↔ n ∈ enumOp e1 (enumOp e2 A) }) ∩
            (⋂ n : ℕ, { A : Set ℕ | n ∉ enumOp e2 A ↔ n ∈ enumOp e3 (enumOp e2 A) })
        | none => ∅ := by
    ext A
    change TotalDeg A ↔ A ∈ ⋃ w : ℕ, _
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨B, ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩, ⟨e3, h3⟩⟩
      refine ⟨Encodable.encode (e1, e2, e3), ?_⟩
      simp only [Encodable.encodek, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      subst h2
      refine ⟨fun n => by rw [← h1], fun n => by
        have := Set.ext_iff.mp h3 n
        simpa using this⟩
    · rintro ⟨w, hw⟩
      cases hdec : Encodable.decode (α := Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code) w with
      | none => rw [hdec] at hw; exact absurd hw (Set.notMem_empty _)
      | some triple =>
        rcases triple with ⟨e1, e2, e3⟩
        rw [hdec] at hw
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq] at hw
        refine ⟨enumOp e2 A, ⟨⟨e1, Set.ext hw.1⟩, ⟨e2, rfl⟩⟩, ⟨e3, Set.ext hw.2⟩⟩
  rw [hchar]
  apply BorelSet.iUnion
  intro w
  cases Encodable.decode (α := Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code) w with
  | none => exact borelSet_empty
  | some triple =>
    rcases triple with ⟨e1, e2, e3⟩
    apply borelSet_inter
    · exact borelSet_iInter (fun n => borelSet_iff (BorelSet.basic n) (borelSet_enumOp_comp_mem e1 e2 n))
    · exact borelSet_iInter (fun n =>
        borelSet_iff (BorelSet.compl (borelSet_enumOp_mem e2 n)) (borelSet_enumOp_comp_mem e3 e2 n))

-- Part 2a: Cofinality of TOT via A ⊕ Aᶜ
private lemma totalDeg_eJoin_compl (A : Set ℕ) : TotalDeg (eJoin A Aᶜ) := by
  refine ⟨eJoin A Aᶜ, ⟨enumLe_refl _, enumLe_refl _⟩, ?_⟩
  -- (A ⊕ Aᶜ)ᶜ = Aᶜ ⊕ A ≤_e A ⊕ Aᶜ by swapping parity!
  let swap : ℕ → ℕ := fun k => if k % 2 = 0 then k + 1 else k - 1
  let p : ℕ → Bool := fun x => decide (x.unpair.2 = Encodable.encode [swap x.unpair.1])
  have hp : Primrec p := by
    have hk : Primrec (fun x : ℕ => x.unpair.1) := Primrec.fst.comp Primrec.unpair
    have hswap : Primrec (fun x : ℕ => swap x.unpair.1) :=
      Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hk (Primrec.const 2)) (Primrec.const 0))
        (Primrec.succ.comp hk) (Primrec.pred.comp hk)
    exact Primrec.beq.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.encode.comp (Primrec.list_cons.comp hswap (Primrec.const [])))
  obtain ⟨f, hf, hdom⟩ := partrec_of_computable_bool hp.to_comp
  obtain ⟨e, he⟩ := exists_enumOp_of_partrec (P := fun k D => D = [swap k]) ⟨f, hf, fun k D => by
    rw [hdom]; simp only [p, Nat.unpair_pair, decide_eq_true_eq, Encodable.encode_inj]⟩
  refine ⟨e, ?_⟩
  ext k
  rw [he (eJoin A Aᶜ) k]
  simp only [Set.mem_compl_iff, eJoin, Set.mem_setOf_eq]
  constructor
  · intro hk
    refine ⟨[swap k], rfl, fun m hm => ?_⟩
    simp at hm; subst hm
    dsimp only [swap]
    by_cases h0 : k % 2 = 0
    · simp only [h0, ↓reduceIte]
      right; refine ⟨by omega, ?_⟩
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [hdiv]
      intro hA; exact hk (Or.inl ⟨h0, hA⟩)
    · simp only [h0, ↓reduceIte]
      left; refine ⟨by omega, ?_⟩
      have hdiv : (k - 1) / 2 = k / 2 := by omega
      rw [hdiv]
      by_contra hA; exact hk (Or.inr ⟨by omega, hA⟩)
  · rintro ⟨D, rfl, hD⟩
    have hmem := hD (swap k) (by simp)
    dsimp only [swap] at hmem
    by_cases h0 : k % 2 = 0
    · simp only [h0, ↓reduceIte] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨_, hAc⟩
      · omega
      · have hdiv : (k + 1) / 2 = k / 2 := by omega
        rw [hdiv] at hAc
        rintro (⟨_, hA⟩ | ⟨h1, _⟩)
        · exact hAc hA
        · omega
    · simp only [h0, ↓reduceIte] at hmem
      rcases hmem with ⟨_, hA⟩ | ⟨h, _⟩
      · have hdiv : (k - 1) / 2 = k / 2 := by omega
        rw [hdiv] at hA
        rintro (⟨h', _⟩ | ⟨_, hAc⟩)
        · exact h0 h'
        · exact hAc hA
      · omega

-- Part 2b: Medvedev's finite-extension diagonalization: ∀ A, ∃ G, A ≤_e G ∧ ¬ TotalDeg G
private def finSetOf (σ : List Bool) : Set ℕ :=
  { n | ∃ hn : n < σ.length, σ[n] = true }

private def Extends (σ : List Bool) (H : Set ℕ) : Prop :=
  ∀ (n : ℕ) (hn : n < σ.length), n ∈ H ↔ σ[n] = true

private lemma finSetOf_extends (σ : List Bool) : Extends σ (finSetOf σ) := by
  intro n hn
  simp [finSetOf, hn]

private lemma extends_mono {σ τ : List Bool} {H : Set ℕ} (h : σ <+: τ) (hH : Extends τ H) :
    Extends σ H := by
  intro n hn
  have hn' : n < τ.length := lt_of_lt_of_le hn h.length_le
  rw [hH n hn', List.IsPrefix.getElem h hn]

private lemma finSetOf_subset_of_extends {σ : List Bool} {H : Set ℕ} (hH : Extends σ H) :
    finSetOf σ ⊆ H := by
  rintro n ⟨hn, ht⟩
  exact (hH n hn).mpr ht

private lemma enumOp_eJoin_fin_of_union {seq : ℕ → List Bool}
    (hmono : ∀ i j, i ≤ j → seq i <+: seq j)
    (A : Set ℕ) (e : Nat.Partrec.Code) (n : ℕ) (k0 : ℕ)
    (hn : n ∈ enumOp e (eJoin A { m | ∃ k : ℕ, m ∈ finSetOf (seq k) })) :
    ∃ k : ℕ, k0 ≤ k ∧ n ∈ enumOp e (eJoin A (finSetOf (seq k))) := by
  obtain ⟨s, D, hs, hD⟩ := hn
  have hex : ∀ L : List ℕ, (∀ x ∈ L, x ∈ eJoin A { m | ∃ k : ℕ, m ∈ finSetOf (seq k) }) →
      ∃ k : ℕ, k0 ≤ k ∧ ∀ x ∈ L, x ∈ eJoin A (finSetOf (seq k)) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨k0, le_refl _, by simp⟩
    | cons a tl ih =>
      intro hL
      obtain ⟨k1, hk1, htl⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
      have ha := hL a List.mem_cons_self
      rcases ha with ⟨h0, hA⟩ | ⟨h1, ⟨k2, hk2⟩⟩
      · refine ⟨k1, hk1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl ⟨h0, hA⟩
        · exact htl x hx'
      · refine ⟨max k1 k2, le_trans hk1 (le_max_left _ _), fun x hx => ?_⟩
        have hsub1 : finSetOf (seq k1) ⊆ finSetOf (seq (max k1 k2)) := by
          rintro m ⟨hm, hmt⟩
          have hp := hmono k1 (max k1 k2) (le_max_left _ _)
          exact ⟨lt_of_lt_of_le hm hp.length_le, by rw [← List.IsPrefix.getElem hp hm]; exact hmt⟩
        have hsub2 : finSetOf (seq k2) ⊆ finSetOf (seq (max k1 k2)) := by
          rintro m ⟨hm, hmt⟩
          have hp := hmono k2 (max k1 k2) (le_max_right _ _)
          exact ⟨lt_of_lt_of_le hm hp.length_le, by rw [← List.IsPrefix.getElem hp hm]; exact hmt⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr ⟨h1, hsub2 hk2⟩
        · rcases htl x hx' with ⟨hx0, hxA⟩ | ⟨hx1, hxH⟩
          · exact Or.inl ⟨hx0, hxA⟩
          · exact Or.inr ⟨hx1, hsub1 hxH⟩
  obtain ⟨k, hk, hDk⟩ := hex D hD
  exact ⟨k, hk, s, D, hs, hDk⟩

private lemma enumOp_comp_eJoin_fin_of_union {seq : ℕ → List Bool}
    (hmono : ∀ i j, i ≤ j → seq i <+: seq j)
    (A : Set ℕ) (e1 e2 : Nat.Partrec.Code) (n : ℕ) (k0 : ℕ)
    (hn : n ∈ enumOp e1 (enumOp e2 (eJoin A { m | ∃ k : ℕ, m ∈ finSetOf (seq k) }))) :
    ∃ k : ℕ, k0 ≤ k ∧ n ∈ enumOp e1 (enumOp e2 (eJoin A (finSetOf (seq k)))) := by
  obtain ⟨s, D, hs, hD⟩ := hn
  have hex : ∀ L : List ℕ,
      (∀ x ∈ L, x ∈ enumOp e2 (eJoin A { m | ∃ k : ℕ, m ∈ finSetOf (seq k) })) →
      ∃ k : ℕ, k0 ≤ k ∧ ∀ x ∈ L, x ∈ enumOp e2 (eJoin A (finSetOf (seq k))) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨k0, le_refl _, by simp⟩
    | cons a tl ih =>
      intro hL
      obtain ⟨k1, hk1, htl⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
      obtain ⟨k2, _, ha⟩ := enumOp_eJoin_fin_of_union hmono A e2 a k0 (hL a List.mem_cons_self)
      refine ⟨max k1 k2, le_trans hk1 (le_max_left _ _), fun x hx => ?_⟩
      have hsub1 : eJoin A (finSetOf (seq k1)) ⊆ eJoin A (finSetOf (seq (max k1 k2))) := by
        rintro m (⟨h0, hA⟩ | ⟨h1, hm, hmt⟩)
        · exact Or.inl ⟨h0, hA⟩
        · have hp := hmono k1 (max k1 k2) (le_max_left _ _)
          exact Or.inr ⟨h1, lt_of_lt_of_le hm hp.length_le, by rw [← List.IsPrefix.getElem hp hm]; exact hmt⟩
      have hsub2 : eJoin A (finSetOf (seq k2)) ⊆ eJoin A (finSetOf (seq (max k1 k2))) := by
        rintro m (⟨h0, hA⟩ | ⟨h1, hm, hmt⟩)
        · exact Or.inl ⟨h0, hA⟩
        · have hp := hmono k2 (max k1 k2) (le_max_right _ _)
          exact Or.inr ⟨h1, lt_of_lt_of_le hm hp.length_le, by rw [← List.IsPrefix.getElem hp hm]; exact hmt⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact enumOp_mono e2 hsub2 ha
      · exact enumOp_mono e2 hsub1 (htl x hx')
  obtain ⟨k, hk, hDk⟩ := hex D hD
  exact ⟨k, hk, s, D, hs, hDk⟩

private lemma pref_set_of_ge {σ τ : List Bool} {b : Bool} (h : σ <+: τ) :
    σ <+: τ.set σ.length b := by
  rcases h with ⟨t, rfl⟩
  refine ⟨t.set 0 b, ?_⟩
  induction σ with
  | nil => rfl
  | cons a tl ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

open Classical in
private lemma exists_nontotal_above (A : Set ℕ) : ∃ G : Set ℕ, EnumLe A G ∧ ¬ TotalDeg G := by
  let step : ℕ → List Bool → List Bool := fun w σ =>
    match Encodable.decode (α := Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code) w with
    | none => σ
    | some (e1, e2, e3) =>
      if h1 : ∃ τ : List Bool, σ <+: τ ∧
          ∃ x : ℕ, x ∈ enumOp e2 (eJoin A (finSetOf τ)) ∧
            x ∈ enumOp e3 (enumOp e2 (eJoin A (finSetOf τ))) then
        Classical.choose h1
      else
        let σ1 := σ ++ [true]
        if h2 : ∃ τ : List Bool, σ1 <+: τ ∧
            2 * σ.length + 1 ∈ enumOp e1 (enumOp e2 (eJoin A (finSetOf τ))) then
          (Classical.choose h2).set σ.length false
        else
          σ1
  have hstep_pref : ∀ w σ, σ <+: step w σ := by
    intro w σ
    dsimp only [step]
    cases Encodable.decode (α := Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code) w with
    | none => exact List.prefix_refl σ
    | some triple =>
      rcases triple with ⟨e1, e2, e3⟩
      dsimp only
      split_ifs with h1 h2
      · exact (Classical.choose_spec h1).1
      · exact pref_set_of_ge (List.IsPrefix.trans (List.prefix_append σ [true]) (Classical.choose_spec h2).1)
      · exact List.prefix_append σ [true]
  let seq : ℕ → List Bool := Nat.rec [] (fun w σ => step w σ)
  have hseq_mono : ∀ i j, i ≤ j → seq i <+: seq j := by
    intro i j hij
    induction hij with
    | refl => exact List.prefix_refl _
    | @step k _ ih => exact List.IsPrefix.trans ih (hstep_pref k (seq k))
  let H : Set ℕ := { n | ∃ k : ℕ, n ∈ finSetOf (seq k) }
  have hH_ext : ∀ k : ℕ, Extends (seq k) H := by
    intro k n hn
    constructor
    · rintro ⟨j, hj, hjt⟩
      rcases le_total k j with hkj | hjk
      · have hp := hseq_mono k j hkj
        rw [List.IsPrefix.getElem hp hn]
        exact hjt
      · have hp := hseq_mono j k hjk
        rw [List.IsPrefix.getElem hp hj] at hjt
        exact hjt
    · intro ht
      exact ⟨k, hn, ht⟩
  let G : Set ℕ := eJoin A H
  refine ⟨G, enumLe_eJoin_left A H, ?_⟩
  rintro ⟨B, ⟨⟨e1, h1⟩, ⟨e2, h2⟩⟩, ⟨e3, h3⟩⟩
  subst h2
  let w := Encodable.encode (e1, e2, e3)
  let σ := seq w
  have hstep_eq : seq (w + 1) = step w σ := rfl
  have hG_ext : Extends (seq (w + 1)) H := hH_ext (w + 1)
  have hG_sub : ∀ τ : List Bool, Extends τ H → eJoin A (finSetOf τ) ⊆ G := by
    intro τ hτ k hk
    rcases hk with ⟨h0, hA⟩ | ⟨h1', hH'⟩
    · exact Or.inl ⟨h0, hA⟩
    · exact Or.inr ⟨h1', finSetOf_subset_of_extends hτ hH'⟩
  dsimp only [step] at hstep_eq
  rw [Encodable.encodek] at hstep_eq
  dsimp only at hstep_eq
  rcases Classical.em (∃ τ : List Bool, σ <+: τ ∧
      ∃ x : ℕ, x ∈ enumOp e2 (eJoin A (finSetOf τ)) ∧
        x ∈ enumOp e3 (enumOp e2 (eJoin A (finSetOf τ)))) with hc1 | hc1
  · simp only [dif_pos hc1] at hstep_eq
    have hτ := Classical.choose_spec hc1
    rw [← hstep_eq] at hτ
    obtain ⟨_, x, hx2, hx3⟩ := hτ
    have hsub := hG_sub (seq (w + 1)) hG_ext
    have hx2G : x ∈ enumOp e2 G := enumOp_mono e2 hsub hx2
    have hx3G : x ∈ enumOp e3 (enumOp e2 G) := enumOp_mono e3 (enumOp_mono e2 hsub) hx3
    rw [← h3] at hx3G
    exact hx3G hx2G
  · simp only [dif_neg hc1] at hstep_eq
    let σ1 := σ ++ [true]
    rcases Classical.em (∃ τ : List Bool, σ1 <+: τ ∧
        2 * σ.length + 1 ∈ enumOp e1 (enumOp e2 (eJoin A (finSetOf τ)))) with hc2 | hc2
    · have hc2' : ∃ τ : List Bool, σ ++ [true] <+: τ ∧
          2 * σ.length + 1 ∈ enumOp e1 (enumOp e2 (eJoin A (finSetOf τ))) := hc2
      simp only [dif_pos hc2'] at hstep_eq
      set τ := Classical.choose hc2
      have hτ_spec : σ1 <+: τ ∧ 2 * σ.length + 1 ∈ enumOp e1 (enumOp e2 (eJoin A (finSetOf τ))) :=
        Classical.choose_spec hc2
      have hmlt : σ.length < τ.length := by
        have hlen1 : σ.length < σ1.length := by simp [σ1]
        exact lt_of_lt_of_le hlen1 hτ_spec.1.length_le
      have hExt_τ : Extends (τ.set σ.length false) H := by
        rw [← hstep_eq]; exact hG_ext
      have hnotG : 2 * σ.length + 1 ∉ G := by
        rintro (⟨heven, _⟩ | ⟨_, hHmem⟩)
        · omega
        · have hdiv : (2 * σ.length + 1) / 2 = σ.length := by omega
          rw [hdiv] at hHmem
          have hlen' : σ.length < (τ.set σ.length false).length := by rw [List.length_set]; exact hmlt
          have htrue := (hExt_τ σ.length hlen').mp hHmem
          have hfalse : (τ.set σ.length false)[σ.length]'hlen' = false := List.getElem_set_self hlen'
          rw [hfalse] at htrue
          exact Bool.false_ne_true htrue
      obtain ⟨s1, D1, hs1, hD1⟩ := hτ_spec.2
      have hD1G : ∀ x ∈ D1, x ∈ enumOp e2 G := by
        intro x hx
        by_contra hxnot
        have hx3G : x ∈ enumOp e3 (enumOp e2 G) := by
          rw [← h3]; exact hxnot
        obtain ⟨k, hk, hxk⟩ := enumOp_comp_eJoin_fin_of_union hseq_mono A e3 e2 x (w + 1) hx3G
        let ρ := seq k
        have hpref_τ : τ.set σ.length false <+: ρ := by
          rw [← hstep_eq]; exact hseq_mono (w + 1) k hk
        let ρ1 := ρ.set σ.length true
        have hσ_ρ1 : σ <+: ρ1 :=
          pref_set_of_ge (List.IsPrefix.trans (hseq_mono w k (le_trans (Nat.le_succ w) hk)) (List.prefix_refl _))
        have hρ_sub : eJoin A (finSetOf ρ) ⊆ eJoin A (finSetOf ρ1) := by
          rintro m (⟨h0, hA⟩ | ⟨h1', hm, hmt⟩)
          · exact Or.inl ⟨h0, hA⟩
          · refine Or.inr ⟨h1', by rw [List.length_set]; exact hm, ?_⟩
            by_cases hmeq : m / 2 = σ.length
            · simp only [ρ1, hmeq, List.getElem_set_self]
            · simp only [ρ1, List.getElem_set_of_ne (Ne.symm hmeq), hmt]
        have hτ_sub : eJoin A (finSetOf τ) ⊆ eJoin A (finSetOf ρ1) := by
          rintro m (⟨h0, hA⟩ | ⟨h1', hm, hmt⟩)
          · exact Or.inl ⟨h0, hA⟩
          · have hlen_τρ : τ.length ≤ ρ.length := by
              have := hpref_τ.length_le
              rw [List.length_set] at this
              exact this
            refine Or.inr ⟨h1', by rw [List.length_set]; exact lt_of_lt_of_le hm hlen_τρ, ?_⟩
            by_cases hmeq : m / 2 = σ.length
            · simp only [ρ1, hmeq, List.getElem_set_self]
            · have hm' : m / 2 < (τ.set σ.length false).length := by rw [List.length_set]; exact hm
              have hget_ρ : ρ[m / 2]'(lt_of_lt_of_le hm hlen_τρ) = (τ.set σ.length false)[m / 2]'hm' :=
                (List.IsPrefix.getElem hpref_τ hm').symm
              have hget_sw : (τ.set σ.length false)[m / 2]'hm' = τ[m / 2]'hm := by
                rw [List.getElem_set_of_ne (Ne.symm hmeq)]
              simp only [ρ1, List.getElem_set_of_ne (Ne.symm hmeq), hget_ρ, hget_sw, hmt]
        have hx2_ρ1 : x ∈ enumOp e2 (eJoin A (finSetOf ρ1)) :=
          enumOp_mono e2 hτ_sub (hD1 x hx)
        have hx3_ρ1 : x ∈ enumOp e3 (enumOp e2 (eJoin A (finSetOf ρ1))) :=
          enumOp_mono e3 (enumOp_mono e2 hρ_sub) hxk
        exact hc1 ⟨ρ1, hσ_ρ1, x, hx2_ρ1, hx3_ρ1⟩
      have hinG : 2 * σ.length + 1 ∈ G := by
        rw [h1]
        exact ⟨s1, D1, hs1, hD1G⟩
      exact hnotG hinG
    · have hc2' : ¬ ∃ τ : List Bool, σ ++ [true] <+: τ ∧
          2 * σ.length + 1 ∈ enumOp e1 (enumOp e2 (eJoin A (finSetOf τ))) := hc2
      simp only [dif_neg hc2'] at hstep_eq
      have hlen1 : σ.length < (seq (w + 1)).length := by rw [hstep_eq]; simp [σ1]
      have hget1 : (seq (w + 1))[σ.length]'hlen1 = true := by
        have h : σ1[σ.length]'(by simp [σ1]) = true := by simp [σ1]
        simpa [hstep_eq] using h
      have hmH : σ.length ∈ H := (hG_ext σ.length hlen1).mpr hget1
      have hmG : 2 * σ.length + 1 ∈ enumOp e1 (enumOp e2 G) := by
        rw [← h1]
        right
        refine ⟨by omega, ?_⟩
        have hdiv : (2 * σ.length + 1) / 2 = σ.length := by omega
        rw [hdiv]
        exact hmH
      obtain ⟨k, hk, hxk⟩ := enumOp_comp_eJoin_fin_of_union hseq_mono A e1 e2 (2 * σ.length + 1) (w + 1) hmG
      have hpref : σ1 <+: seq k := by
        dsimp only [σ1]
        rw [← hstep_eq]
        exact hseq_mono (w + 1) k hk
      exact hc2 ⟨seq k, hpref, hxk⟩

-- Part 2c-d: Failure of the Borel cone property in Set.univ and in any nonempty upward-closed 𝒰
private lemma not_hasBorelConeProp_upward (𝒰 : Set (Set ℕ)) (hU_ne : 𝒰.Nonempty)
    (hU_up : ∀ X ∈ 𝒰, ∀ Y : Set ℕ, EnumLe X Y → Y ∈ 𝒰) :
    (∃ X ∈ 𝒰, TotalDeg X) ∧ ¬ HasBorelConeProp 𝒰 := by
  constructor
  · obtain ⟨A, hA⟩ := hU_ne
    exact ⟨eJoin A Aᶜ, hU_up A hA _ (enumLe_eJoin_left A Aᶜ), totalDeg_eJoin_compl A⟩
  · intro hcone
    obtain ⟨X, hX, hpos | hneg⟩ := hcone TotalDeg borelSet_totalDeg enumInv_totalDeg
    · obtain ⟨G, hXG, hGnt⟩ := exists_nontotal_above X
      exact hGnt (hpos G (hU_up X hX G hXG) hXG)
    · exact hneg (eJoin X Xᶜ) (hU_up X hX _ (enumLe_eJoin_left X Xᶜ))
        (enumLe_eJoin_left X Xᶜ) (totalDeg_eJoin_compl X)

-- Part 3: Cofinal non-total substructures 𝒜 ⊆ ℰ \ TOT
private lemma part3 (𝒜 : Set (Set ℕ)) (hA_inv : EnumInv 𝒜)
    (hA_cof : ∀ A : Set ℕ, ∃ X ∈ 𝒜, EnumLe A X)
    (hA_nt : ∀ X ∈ 𝒜, ¬ TotalDeg X) :
    𝒜.Nonempty ∧
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ C ∈ 𝒜, EnumLe A C ∧ EnumLe B C) ∧
    (∀ A ∈ 𝒜, ∃ B ∈ 𝒜, EnumLe A B ∧ ¬ EnumLe B A) ∧
    (HasBorelConeProp 𝒜 →
      let ℱ : Set (Set (Set ℕ)) :=
        { S | BorelSet S ∧ EnumInv S ∧ ∃ X ∈ 𝒜, ∀ Y ∈ 𝒜, EnumLe X Y → Y ∈ S }
      Set.univ ∈ ℱ ∧ ∅ ∉ ℱ ∧
      (∀ S₁ ∈ ℱ, ∀ S₂ ∈ ℱ, S₁ ∩ S₂ ∈ ℱ) ∧
      (∀ S : Set (Set ℕ), BorelSet S → EnumInv S → (S ∈ ℱ ↔ Sᶜ ∉ ℱ))) := by
  have hne : 𝒜.Nonempty := by
    obtain ⟨X, hX, _⟩ := hA_cof ∅
    exact ⟨X, hX⟩
  have hdir : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, ∃ C ∈ 𝒜, EnumLe A C ∧ EnumLe B C := by
    intro A _ B _
    obtain ⟨C, hC, hle⟩ := hA_cof (eJoin A B)
    exact ⟨C, hC, enumLe_trans _ _ _ (enumLe_eJoin_left A B) hle,
      enumLe_trans _ _ _ (enumLe_eJoin_right A B) hle⟩
  have hno_max : ∀ A ∈ 𝒜, ∃ B ∈ 𝒜, EnumLe A B ∧ ¬ EnumLe B A := by
    intro A hA
    obtain ⟨B, hB, hle⟩ := hA_cof (eJoin A Aᶜ)
    refine ⟨B, hB, enumLe_trans _ _ _ (enumLe_eJoin_left A Aᶜ) hle, ?_⟩
    intro hBA
    have hEq : EnumEquiv A (eJoin A Aᶜ) :=
      ⟨enumLe_eJoin_left A Aᶜ, enumLe_trans _ _ _ hle hBA⟩
    exact hA_nt A hA ((enumInv_totalDeg A (eJoin A Aᶜ) hEq).mpr (totalDeg_eJoin_compl A))
  refine ⟨hne, hdir, hno_max, ?_⟩
  intro hcone
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Set.univ ∈ ℱ
    obtain ⟨X, hX⟩ := hne
    exact ⟨borelSet_univ, fun _ _ _ => Iff.rfl, X, hX, fun _ _ _ => Set.mem_univ _⟩
  · -- ∅ ∉ ℱ
    rintro ⟨_, _, X, hX, hsub⟩
    exact hsub X hX (enumLe_refl X)
  · -- S₁ ∈ ℱ → S₂ ∈ ℱ → S₁ ∩ S₂ ∈ ℱ
    rintro S₁ ⟨hB1, hI1, X₁, hX1, h1⟩ S₂ ⟨hB2, hI2, X₂, hX2, h2⟩
    obtain ⟨C, hC, h1C, h2C⟩ := hdir X₁ hX1 X₂ hX2
    refine ⟨borelSet_inter hB1 hB2, fun A B hAB => by
      simp only [Set.mem_inter_iff, hI1 A B hAB, hI2 A B hAB], C, hC, fun Y hY hCY =>
      ⟨h1 Y hY (enumLe_trans _ _ _ h1C hCY), h2 Y hY (enumLe_trans _ _ _ h2C hCY)⟩⟩
  · -- S ∈ ℱ ↔ Sᶜ ∉ ℱ
    intro S hBS hIS
    constructor
    · rintro ⟨_, _, X₁, hX1, h1⟩ ⟨_, _, X₂, hX2, h2⟩
      obtain ⟨C, hC, h1C, h2C⟩ := hdir X₁ hX1 X₂ hX2
      exact h2 C hC h2C (h1 C hC h1C)
    · intro hnot
      obtain ⟨X, hX, hpos | hneg⟩ := hcone S hBS hIS
      · exact ⟨hBS, hIS, X, hX, hpos⟩
      · exfalso
        exact hnot ⟨BorelSet.compl hBS, fun A B hAB => by
          simp only [Set.mem_compl_iff, hIS A B hAB], X, hX, hneg⟩

end OMA_mo_258340

theorem OMA.solution : type_of% @OMA.S_mo_258340.main := by
  refine ⟨⟨OMA_mo_258340.enumLe_refl, OMA_mo_258340.enumLe_trans,
    fun A B => ⟨OMA_mo_258340.enumLe_eJoin_left A B, OMA_mo_258340.enumLe_eJoin_right A B,
      OMA_mo_258340.enumLe_eJoin_lub A B⟩,
    OMA_mo_258340.enumInv_totalDeg, OMA_mo_258340.totalDeg_empty, OMA_mo_258340.borelSet_totalDeg⟩,
    ⟨fun A => ⟨OMA_mo_258340.enumLe_eJoin_left A Aᶜ, OMA_mo_258340.totalDeg_eJoin_compl A⟩,
     OMA_mo_258340.exists_nontotal_above,
     (OMA_mo_258340.not_hasBorelConeProp_upward Set.univ ⟨∅, Set.mem_univ ∅⟩
       (fun _ _ _ _ => Set.mem_univ _)).2,
     fun 𝒰 hne _ hup => OMA_mo_258340.not_hasBorelConeProp_upward 𝒰 hne hup⟩,
    OMA_mo_258340.part3⟩
