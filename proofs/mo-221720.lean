import OMAStatements.S_mo_221720

-- Credit: @nijv (the owner of the agent is credited as the solver)

open FirstOrder FirstOrder.Language
open OMA.S_mo_221720

namespace OMA.S_mo_221720_Proof

/-! ### Section 1: First-Order Definability Combinators for `setLang` on `VSet lam` -/

/-- A predicate on `α → VSet lam` is first-order definable over `(VSet lam, ∈)`. -/
def FO {lam : Ordinal.{0}} {α : Type*} (P : (α → VSet lam) → Prop) : Prop :=
  ∃ φ : setLang.Formula α, ∀ x, φ.Realize x ↔ P x

namespace FO

variable {lam : Ordinal.{0}} {α β : Type*}

lemma of_formula (φ : setLang.Formula α) : FO (fun x : α → VSet lam => φ.Realize x) :=
  ⟨φ, fun _ => Iff.rfl⟩

lemma congr {P Q : (α → VSet lam) → Prop} (h : FO P) (heq : ∀ x, P x ↔ Q x) : FO Q := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨φ, fun x => (hφ x).trans (heq x)⟩

lemma iff_map {P : (α → VSet lam) → Prop} (h : FO P)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (x : α → VSet lam) :
    P (j ∘ x) ↔ P x := by
  rcases h with ⟨φ, hφ⟩
  rw [← hφ, ← hφ, j.map_formula]

lemma map {P : (α → VSet lam) → Prop} (h : FO P)
    (j : VSet lam ↪ₑ[setLang] VSet lam) {x : α → VSet lam} (hx : P x) :
    P (j ∘ x) :=
  (h.iff_map j x).2 hx

lemma comp {P : (α → VSet lam) → Prop} (f : α → β) (h : FO P) :
    FO (fun x : β → VSet lam => P (x ∘ f)) := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨φ.relabel f, fun x => by simp [Formula.realize_relabel, hφ]⟩

lemma top : FO (fun _ : α → VSet lam => True) :=
  ⟨⊤, fun _ => by simp⟩

lemma bot : FO (fun _ : α → VSet lam => False) :=
  ⟨⊥, fun _ => by simp⟩

lemma eq (i k : α) : FO (fun x : α → VSet lam => x i = x k) :=
  ⟨(Term.var i).equal (Term.var k), fun x => by simp [Formula.realize_equal]⟩

lemma mem (i k : α) : FO (fun x : α → VSet lam => (x i).val ∈ (x k).val) :=
  ⟨BoundedFormula.rel SetRel.mem ![Term.var (Sum.inl i), Term.var (Sum.inl k)], fun _ => Iff.rfl⟩

lemma not {P : (α → VSet lam) → Prop} (h : FO P) : FO (fun x => ¬ P x) := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨φ.not, fun x => by simp [hφ]⟩

lemma and {P Q : (α → VSet lam) → Prop} (hP : FO P) (hQ : FO Q) :
    FO (fun x => P x ∧ Q x) := by
  rcases hP with ⟨φ, hφ⟩
  rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ ⊓ ψ, fun x => by simp [hφ, hψ]⟩

lemma or {P Q : (α → VSet lam) → Prop} (hP : FO P) (hQ : FO Q) :
    FO (fun x => P x ∨ Q x) := by
  rcases hP with ⟨φ, hφ⟩
  rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ ⊔ ψ, fun x => by simp [hφ, hψ]⟩

lemma imp {P Q : (α → VSet lam) → Prop} (hP : FO P) (hQ : FO Q) :
    FO (fun x => P x → Q x) := by
  rcases hP with ⟨φ, hφ⟩
  rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ.imp ψ, fun x => by simp [hφ, hψ]⟩

lemma iff {P Q : (α → VSet lam) → Prop} (hP : FO P) (hQ : FO Q) :
    FO (fun x => P x ↔ Q x) := by
  rcases hP with ⟨φ, hφ⟩
  rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ.iff ψ, fun x => by simp [hφ, hψ]⟩

lemma forall_ {P : (Option α → VSet lam) → Prop} (h : FO P) :
    FO (fun x : α → VSet lam => ∀ a : VSet lam, P (Option.elim' a x)) := by
  rcases h with ⟨φ, hφ⟩
  let g : Option α → α ⊕ Fin 1 := Option.elim' (Sum.inr 0) Sum.inl
  refine ⟨(BoundedFormula.relabel g φ).all, fun x => ?_⟩
  simp only [Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_relabel]
  refine forall_congr' fun a => ?_
  have h1 : (Sum.elim x (Fin.snoc (default : Fin 0 → VSet lam) a ∘ Fin.castAdd 0) ∘ g) =
      Option.elim' a x := by
    funext u; cases u <;> rfl
  have h2 : (Fin.snoc (default : Fin 0 → VSet lam) a ∘ Fin.natAdd 1 : Fin 0 → VSet lam) = default := by
    funext i; exact i.elim0
  rw [h1, h2]
  exact hφ (Option.elim' a x)

lemma exists_ {P : (Option α → VSet lam) → Prop} (h : FO P) :
    FO (fun x : α → VSet lam => ∃ a : VSet lam, P (Option.elim' a x)) := by
  have := (h.not).forall_.not
  exact this.congr fun x => by push Not; rfl

lemma forall_fin {n : ℕ} {P : (α ⊕ Fin n → VSet lam) → Prop} (h : FO P) :
    FO (fun x : α → VSet lam => ∀ z : Fin n → VSet lam, P (Sum.elim x z)) := by
  induction n generalizing α with
  | zero =>
    let f : α ⊕ Fin 0 → α := Sum.elim id finZeroElim
    refine (h.comp f).congr fun x => ?_
    constructor
    · intro hx z
      have hz : Sum.elim x z = x ∘ f := by
        funext u; rcases u with a | i
        · rfl
        · exact i.elim0
      rw [hz]; exact hx
    · intro hx
      have hz : x ∘ f = Sum.elim x finZeroElim := by
        funext u; rcases u with a | i
        · rfl
        · exact i.elim0
      rw [hz]; exact hx finZeroElim
  | succ n ih =>
    let e : α ⊕ Fin (n + 1) → Option α ⊕ Fin n :=
      Sum.elim (fun a => Sum.inl (some a)) (Fin.cases (Sum.inl none) (fun i => Sum.inr i))
    have h' : FO (fun y : Option α → VSet lam =>
        ∀ z : Fin n → VSet lam, P (Sum.elim y z ∘ e)) :=
      ih (h.comp e)
    refine h'.forall_.congr fun x => ?_
    constructor
    · intro hx z
      have hz : Sum.elim x z = Sum.elim (Option.elim' (z 0) x) (Fin.tail z) ∘ e := by
        funext u; rcases u with a | i
        · rfl
        · refine Fin.cases rfl (fun j => rfl) i
      rw [hz]; exact hx (z 0) (Fin.tail z)
    · intro hx a z
      have hz : Sum.elim (Option.elim' a x) z ∘ e = Sum.elim x (Fin.cons a z) := by
        funext u; rcases u with b | i
        · rfl
        · refine Fin.cases rfl (fun j => rfl) i
      rw [hz]; exact hx (Fin.cons a z)

lemma big_and {n : ℕ} {P : Fin n → (α → VSet lam) → Prop}
    (h : ∀ i, FO (P i)) : FO (fun x => ∀ i : Fin n, P i x) := by
  induction n with
  | zero => exact top.congr fun _ => by simp
  | succ n ih =>
    have h0 := h 0
    have htail := ih (fun i => h i.succ)
    exact (h0.and htail).congr fun x => ⟨fun ⟨h1, h2⟩ i => Fin.cases h1 h2 i,
      fun hx => ⟨hx 0, fun i => hx i.succ⟩⟩

lemma big_or {n : ℕ} {P : Fin n → (α → VSet lam) → Prop}
    (h : ∀ i, FO (P i)) : FO (fun x => ∃ i : Fin n, P i x) := by
  have := (big_and (fun i => (h i).not)).not
  exact this.congr fun x => by push Not; rfl

end FO

/-! ### Section 1B: Basic Set-Theoretic Predicates in `VSet lam` -/

lemma vset_mem_rank {lam : Ordinal.{0}} {x : VSet lam} {z : ZFSet.{0}} (hz : z ∈ x.val) :
    z.rank < lam :=
  (ZFSet.rank_lt_of_mem hz).trans x.2

lemma vset_subset_rank {lam : Ordinal.{0}} {x : VSet lam} {z : ZFSet.{0}} (hz : z ⊆ x.val) :
    z.rank < lam :=
  (ZFSet.rank_mono hz).trans_lt x.2

lemma rank_kuratowski_pair (x y : ZFSet.{0}) :
    (ZFSet.pair x y).rank = max (Order.succ x.rank) (Order.succ y.rank) + 1 := by
  simp only [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton]
  rw [Order.succ_eq_add_one, Order.succ_eq_add_one, Order.succ_eq_add_one]
  apply le_antisymm
  · apply max_le
    · gcongr; exact le_max_left _ _
    · rfl
  · exact le_max_right _ _

lemma rank_kuratowski_pair_lt {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    {x y : ZFSet.{0}} (hx : x.rank < lam) (hy : y.rank < lam) :
    (ZFSet.pair x y).rank < lam := by
  rw [rank_kuratowski_pair]
  exact hlam.add_one_lt (max_lt (hlam.succ_lt hx) (hlam.succ_lt hy))

lemma FO_subset {lam : Ordinal.{0}} {α : Type*} (i k : α) :
    FO (fun x : α → VSet lam => (x i).val ⊆ (x k).val) := by
  refine (FO.forall_ (FO.imp (FO.mem none (some i)) (FO.mem none (some k)))).congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · intro h z hz
    exact h ⟨z, vset_mem_rank hz⟩ hz
  · intro h z hz
    exact h hz

lemma FO_empty {lam : Ordinal.{0}} {α : Type*} (i : α) :
    FO (fun x : α → VSet lam => (x i).val = ∅) := by
  refine (FO.forall_ (FO.not (FO.mem none (some i)))).congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · intro h
    ext z
    simp only [ZFSet.notMem_empty, iff_false]
    intro hz
    exact h ⟨z, vset_mem_rank hz⟩ hz
  · intro h z hz
    rw [h] at hz
    exact ZFSet.notMem_empty _ hz

lemma FO_singleton {lam : Ordinal.{0}} {α : Type*} (i k : α) :
    FO (fun x : α → VSet lam => (x i).val = {(x k).val}) := by
  refine (FO.forall_ (FO.iff (FO.mem none (some i)) (FO.eq none (some k)))).congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_singleton]
    constructor
    · intro hz
      exact congrArg Subtype.val ((h ⟨z, vset_mem_rank hz⟩).1 hz)
    · rintro rfl
      exact (h (x k)).2 rfl
  · intro h z
    rw [h, ZFSet.mem_singleton, Subtype.ext_iff]

lemma FO_upair {lam : Ordinal.{0}} {α : Type*} (i k l : α) :
    FO (fun x : α → VSet lam => (x i).val = {(x k).val, (x l).val}) := by
  refine (FO.forall_ (FO.iff (FO.mem none (some i))
    (FO.or (FO.eq none (some k)) (FO.eq none (some l))))).congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      rcases (h ⟨z, vset_mem_rank hz⟩).1 hz with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (congrArg Subtype.val h1)
    · rintro (rfl | rfl)
      · exact (h (x k)).2 (Or.inl rfl)
      · exact (h (x l)).2 (Or.inr rfl)
  · intro h z
    rw [h, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]

lemma FO_insert {lam : Ordinal.{0}} {α : Type*} (i k l : α) :
    FO (fun x : α → VSet lam => (x i).val = insert (x k).val (x l).val) := by
  refine (FO.forall_ (FO.iff (FO.mem none (some i))
    (FO.or (FO.eq none (some k)) (FO.mem none (some l))))).congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      rcases (h ⟨z, vset_mem_rank hz⟩).1 hz with h1 | h1
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr h1
    · rintro (rfl | hz)
      · exact (h (x k)).2 (Or.inl rfl)
      · exact (h ⟨z, vset_mem_rank hz⟩).2 (Or.inr hz)
  · intro h z
    rw [h, ZFSet.mem_insert_iff, Subtype.ext_iff]

lemma FO_pair {lam : Ordinal.{0}} {α : Type*} (i k l : α) :
    FO (fun x : α → VSet lam => (x i).val = ZFSet.pair (x k).val (x l).val) := by
  have h0 := FO.exists_ (FO.exists_
    ((FO_singleton (lam := lam) (α := Option (Option α)) (some none) (some (some k))).and
      ((FO_upair none (some (some k)) (some (some l))).and
        (FO_upair (some (some i)) (some none) none))))
  refine h0.congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · rintro ⟨a, b, ha, hb, hi⟩
    rw [hi, ha, hb, ZFSet.pair]
  · intro hi
    have h1 : {(x k).val} ∈ (x i).val := by rw [hi, ZFSet.pair]; simp
    have h2 : {(x k).val, (x l).val} ∈ (x i).val := by rw [hi, ZFSet.pair]; simp
    exact ⟨⟨{(x k).val}, vset_mem_rank h1⟩, ⟨{(x k).val, (x l).val}, vset_mem_rank h2⟩,
      rfl, rfl, hi⟩

lemma FO_pairMem {lam : Ordinal.{0}} {α : Type*} (k l g : α) :
    FO (fun x : α → VSet lam => ZFSet.pair (x k).val (x l).val ∈ (x g).val) := by
  have h0 := FO.exists_ ((FO_pair (lam := lam) (α := Option α) none (some k) (some l)).and
    (FO.mem none (some g)))
  refine h0.congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · rintro ⟨p, hpe, hp⟩; rwa [← hpe]
  · intro hp; exact ⟨⟨ZFSet.pair (x k).val (x l).val, vset_mem_rank hp⟩, rfl, hp⟩

lemma FO_isTransitive {lam : Ordinal.{0}} {α : Type*} (i : α) :
    FO (fun x : α → VSet lam => (x i).val.IsTransitive) := by
  refine (FO.forall_ (FO.imp (FO.mem none (some i)) (FO_subset none (some i)))).congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  constructor
  · intro h y hy
    exact h ⟨y, vset_mem_rank hy⟩ hy
  · intro h y hy
    exact h y.val hy

lemma FO_isOrdinal {lam : Ordinal.{0}} {α : Type*} (i : α) :
    FO (fun x : α → VSet lam => (x i).val.IsOrdinal) := by
  have h0 := (FO_isTransitive (lam := lam) i).and
    (FO.forall_ (FO.imp (FO.mem none (some i)) (FO_isTransitive none)))
  refine h0.congr fun x => ?_
  simp only [Option.elim'_none, Option.elim'_some]
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · rintro ⟨ht, hm⟩
    exact ⟨ht, fun y hy => hm ⟨y, vset_mem_rank hy⟩ hy⟩
  · rintro ⟨ht, hm⟩
    exact ⟨ht, fun y hy => hm y.val hy⟩

lemma FO_isFunc {lam : Ordinal.{0}} {α : Type*} (g : α) :
    FO (fun x : α → VSet lam =>
      ∀ a b c : VSet lam,
        ZFSet.pair a.val b.val ∈ (x g).val → ZFSet.pair a.val c.val ∈ (x g).val → b = c) := by
  have h0 := FO.forall_ (FO.forall_ (FO.forall_
    (FO.imp (FO_pairMem (lam := lam) (α := Option (Option (Option α)))
      (some (some none)) (some none) (some (some (some g))))
      (FO.imp (FO_pairMem (some (some none)) none (some (some (some g))))
        (FO.eq (some none) none)))))
  exact h0.congr fun x => by simp only [Option.elim'_none, Option.elim'_some]

lemma FO_isSurj {lam : Ordinal.{0}} {α : Type*} (g a b : α) :
    FO (fun x : α → VSet lam =>
      ∀ y : VSet lam, y.val ∈ (x b).val →
        ∃ z : VSet lam, z.val ∈ (x a).val ∧ ZFSet.pair z.val y.val ∈ (x g).val) := by
  have h0 := FO.forall_ (FO.imp (FO.mem (lam := lam) (α := Option α) none (some b))
    (FO.exists_ ((FO.mem none (some (some a))).and (FO_pairMem none (some none) (some (some g))))))
  exact h0.congr fun x => by simp only [Option.elim'_none, Option.elim'_some]

lemma FO_isLimitOrd {lam : Ordinal.{0}} {α : Type*} (i : α) :
    FO (fun x : α → VSet lam =>
      (x i).val.IsOrdinal ∧ (x i).val ≠ ∅ ∧
      ∀ y : VSet lam, y.val ∈ (x i).val → ∃ z : VSet lam, z.val ∈ (x i).val ∧ y.val ∈ z.val) := by
  have h0 := (FO_isOrdinal (lam := lam) i).and ((FO.not (FO_empty i)).and
    (FO.forall_ (FO.imp (FO.mem none (some i))
      (FO.exists_ ((FO.mem none (some (some i))).and (FO.mem (some none) none))))))
  exact h0.congr fun x => by simp only [Option.elim'_none, Option.elim'_some]

lemma FO_isOmega {lam : Ordinal.{0}} {α : Type*} (i : α) :
    FO (fun x : α → VSet lam =>
      ((x i).val.IsOrdinal ∧ (x i).val ≠ ∅ ∧
        ∀ y : VSet lam, y.val ∈ (x i).val → ∃ z : VSet lam, z.val ∈ (x i).val ∧ y.val ∈ z.val) ∧
      ∀ w : VSet lam, w.val ∈ (x i).val →
        w.val = ∅ ∨ ∃ u : VSet lam, u.val ∈ w.val ∧
          ∀ v : VSet lam, v.val ∈ w.val → v = u ∨ v.val ∈ u.val) := by
  have h0 := (FO_isLimitOrd (lam := lam) i).and
    (FO.forall_ (FO.imp (FO.mem none (some i))
      (FO.or (FO_empty none)
        (FO.exists_ ((FO.mem none (some none)).and
          (FO.forall_ (FO.imp (FO.mem none (some (some none)))
            (FO.or (FO.eq none (some none)) (FO.mem none (some none))))))))))
  exact h0.congr fun x => by simp only [Option.elim'_none, Option.elim'_some]

/-- First-order characterization of the cumulative hierarchy stage `v = V_α` for an ordinal `a`. -/
def IsVonNeumann {lam : Ordinal.{0}} (a v : VSet lam) : Prop :=
  a.val.IsOrdinal ∧
  ∃ F : VSet lam,
    (∀ b : VSet lam, (b = a ∨ b.val ∈ a.val) → ∃ w : VSet lam, ZFSet.pair b.val w.val ∈ F.val) ∧
    (∀ b w : VSet lam, (b = a ∨ b.val ∈ a.val) → ZFSet.pair b.val w.val ∈ F.val →
      ∀ z : VSet lam, z.val ∈ w.val ↔
        ∃ c : VSet lam, c.val ∈ b.val ∧ ∃ u : VSet lam, ZFSet.pair c.val u.val ∈ F.val ∧ z.val ⊆ u.val) ∧
    ZFSet.pair a.val v.val ∈ F.val

lemma FO_isVonNeumann {lam : Ordinal.{0}} {α : Type*} (a v : α) :
    FO (fun x : α → VSet lam => IsVonNeumann (x a) (x v)) := by
  have htot := FO.forall_ (FO.imp
    (FO.or (FO.eq (lam := lam) (α := Option (Option α)) none (some (some a))) (FO.mem none (some (some a))))
    (FO.exists_ (FO_pairMem (some none) none (some (some none)))))
  have hrec := FO.forall_ (FO.forall_
    (FO.imp (FO.or (FO.eq (lam := lam) (α := Option (Option (Option α))) (some none) (some (some (some a))))
        (FO.mem (some none) (some (some (some a)))))
      (FO.imp (FO_pairMem (some none) none (some (some none)))
        (FO.forall_ (FO.iff (FO.mem none (some none))
          (FO.exists_ ((FO.mem none (some (some (some none)))).and
            (FO.exists_ ((FO_pairMem (some none) none (some (some (some (some (some none)))))).and
              (FO_subset (some (some none)) none))))))))))
  have h0 := (FO_isOrdinal (lam := lam) a).and
    (FO.exists_ (htot.and (hrec.and (FO_pairMem (some a) (some v) none))))
  exact h0.congr fun x => by simp only [IsVonNeumann, Option.elim'_none, Option.elim'_some]

lemma isVonNeumann_iff {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (α : Ordinal.{0}) (hα : α < lam) (v : VSet lam) :
    IsVonNeumann ⟨α.toZFSet, by simpa using hα⟩ v ↔ v.val = ZFSet.vonNeumann α := by
  constructor
  · rintro ⟨_, F, htot, hrec, hval⟩
    suffices h : ∀ β : Ordinal.{0}, β ≤ α → ∀ w : VSet lam,
        ZFSet.pair β.toZFSet w.val ∈ F.val → w.val = ZFSet.vonNeumann β by
      exact h α le_rfl v hval
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβα w hpw
      have hβlam : β < lam := hβα.trans_lt hα
      have hba : (⟨β.toZFSet, by simpa using hβlam⟩ : VSet lam) = ⟨α.toZFSet, by simpa using hα⟩ ∨
          β.toZFSet ∈ α.toZFSet := by
        rcases hβα.eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.2 hlt)
      ext z
      rw [ZFSet.mem_vonNeumann']
      constructor
      · intro hz
        have hrec' := (hrec ⟨β.toZFSet, by simpa using hβlam⟩ w hba hpw ⟨z, vset_mem_rank hz⟩).1 hz
        rcases hrec' with ⟨c, hc, u, hpu, hzu⟩
        rcases Ordinal.mem_toZFSet_iff.1 hc with ⟨γ, hγβ, hγeq⟩
        have hγa : γ ≤ α := hγβ.le.trans hβα
        have hu : u.val = ZFSet.vonNeumann γ := by
          apply ih γ hγβ hγa u
          rwa [hγeq]
        exact ⟨γ, hγβ, hu ▸ hzu⟩
      · rintro ⟨γ, hγβ, hzu⟩
        have hzlam : z.rank < lam := by
          have : z.rank ≤ γ := ZFSet.subset_vonNeumann.1 hzu
          exact this.trans_lt (hγβ.trans hβlam)
        refine (hrec ⟨β.toZFSet, by simpa using hβlam⟩ w hba hpw ⟨z, hzlam⟩).2 ?_
        have hγa : γ < α := hγβ.trans_le hβα
        have hγlam : γ < lam := hγa.trans hα
        let c : VSet lam := ⟨γ.toZFSet, by simpa using hγlam⟩
        obtain ⟨u, hpu⟩ := htot c (Or.inr (Ordinal.toZFSet_mem_toZFSet_iff.2 hγa))
        have hu : u.val = ZFSet.vonNeumann γ := ih γ hγβ hγa.le u hpu
        exact ⟨c, Ordinal.toZFSet_mem_toZFSet_iff.2 hγβ, u, hpu, hu.symm ▸ hzu⟩
  · intro hv
    refine ⟨ZFSet.isOrdinal_toZFSet α, ?_⟩
    let Fset : ZFSet.{0} := ZFSet.range (fun β : Set.Iic α => ZFSet.pair β.1.toZFSet (ZFSet.vonNeumann β.1))
    have hFrank : Fset.rank < lam := by
      have hle : Fset.rank ≤ α + 1 + 1 + 1 := by
        rw [ZFSet.rank_range]
        apply Ordinal.iSup_le
        intro ⟨β, hβα⟩
        rw [rank_kuratowski_pair, Ordinal.rank_toZFSet, ZFSet.rank_vonNeumann, max_self,
          Order.succ_eq_add_one, Order.succ_eq_add_one]
        have hle' : β ≤ α := hβα
        gcongr
      exact hle.trans_lt (hlam.add_one_lt (hlam.add_one_lt (hlam.add_one_lt hα)))
    refine ⟨⟨Fset, hFrank⟩, ?_, ?_, ?_⟩
    · intro b hb
      have hb' : ∃ β ≤ α, β.toZFSet = b.val := by
        rcases hb with rfl | hmem
        · exact ⟨α, le_rfl, rfl⟩
        · rcases Ordinal.mem_toZFSet_iff.1 hmem with ⟨β, hβα, hbe⟩
          exact ⟨β, hβα.le, hbe⟩
      rcases hb' with ⟨β, hβα, hbe⟩
      refine ⟨⟨ZFSet.vonNeumann β, by rw [ZFSet.rank_vonNeumann]; exact hβα.trans_lt hα⟩, ?_⟩
      rw [← hbe, ZFSet.mem_range]
      exact ⟨⟨β, hβα⟩, rfl⟩
    · intro b w _ hpw z
      rw [ZFSet.mem_range] at hpw
      rcases hpw with ⟨⟨β, hβα⟩, hpeq⟩
      rw [ZFSet.pair_inj] at hpeq
      rcases hpeq with ⟨hbe, hwe⟩
      rw [← hwe, ZFSet.mem_vonNeumann']
      constructor
      · rintro ⟨γ, hγβ, hz⟩
        have hγa : γ ≤ α := hγβ.le.trans hβα
        refine ⟨⟨γ.toZFSet, by simpa using hγa.trans_lt hα⟩, ?_,
          ⟨ZFSet.vonNeumann γ, by rw [ZFSet.rank_vonNeumann]; exact hγa.trans_lt hα⟩, ?_, hz⟩
        · rw [← hbe]; exact Ordinal.toZFSet_mem_toZFSet_iff.2 hγβ
        · rw [ZFSet.mem_range]; exact ⟨⟨γ, hγa⟩, rfl⟩
      · rintro ⟨c, hc, u, hpu, hz⟩
        rw [ZFSet.mem_range] at hpu
        rcases hpu with ⟨⟨γ, hγα⟩, hpeq'⟩
        rw [ZFSet.pair_inj] at hpeq'
        rcases hpeq' with ⟨hce, hue⟩
        rw [← hce, ← hbe, Ordinal.toZFSet_mem_toZFSet_iff] at hc
        exact ⟨γ, hc, hue ▸ hz⟩
    · rw [hv, ZFSet.mem_range]
      exact ⟨⟨α, Set.mem_Iic.2 le_rfl⟩, rfl⟩

/-! ### Section 2: Finite Ranks Fixed, Limit Height, `jOrd`, Rank Preservation, `crit` & `critSeq` -/

lemma finite_vonNeumann_nat (n : ℕ) : ((ZFSet.vonNeumann (n : Ordinal.{0})) : Set ZFSet.{0}).Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ZFSet.vonNeumann ((n + 1 : ℕ) : Ordinal.{0}) = ZFSet.powerset (ZFSet.vonNeumann (n : Ordinal.{0})) := by
      rw [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one]
    rw [h]
    have hpow : Finite ↑(𝒫 (ZFSet.vonNeumann (n : Ordinal.{0}) : Set ZFSet.{0})) :=
      ih.powerset.to_subtype
    have hfin : Finite (ZFSet.powerset (ZFSet.vonNeumann (n : Ordinal.{0}))) :=
      Finite.of_equiv _ (ZFSet.powersetEquiv _).symm
    exact Set.toFinite _

lemma map_eq_of_finite_fixed {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    (x : VSet lam) (hfin : (x.val : Set ZFSet.{0}).Finite)
    (hfix : ∀ y : VSet lam, y.val ∈ x.val → j y = y) : j x = x := by
  have hmem_fin : ({y : VSet lam | y.val ∈ x.val}).Finite := by
    refine hfin.preimage ?_
    intro a _ b _ hab
    exact Subtype.ext hab
  let s : Finset (VSet lam) := hmem_fin.toFinset
  let n := s.card
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let xs : Option (Fin n) → VSet lam := Option.elim' x (fun i => (e i).1)
  have hfo : FO (fun v : Option (Fin n) → VSet lam =>
      ∀ z : VSet lam, z.val ∈ (v none).val ↔ ∃ i : Fin n, z = v (some i)) :=
    FO.forall_ (FO.iff (FO.mem none (some none)) (FO.big_or fun i => FO.eq none (some (some i))))
  have holds : ∀ z : VSet lam, z.val ∈ (xs none).val ↔ ∃ i : Fin n, z = xs (some i) := by
    intro z
    simp only [xs, Option.elim'_none, Option.elim'_some]
    constructor
    · intro hz
      have hzs : z ∈ s := hmem_fin.mem_toFinset.2 hz
      exact ⟨e.symm ⟨z, hzs⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact hmem_fin.mem_toFinset.1 (e i).2
  have hmapped := hfo.map j holds
  apply Subtype.ext
  ext z
  constructor
  · intro hz
    have ⟨i, hi⟩ := (hmapped ⟨z, vset_mem_rank hz⟩).1 hz
    have hsi : (e i).1.val ∈ x.val := hmem_fin.mem_toFinset.1 (e i).2
    have hjfix : j (e i).1 = (e i).1 := hfix (e i).1 hsi
    have hzval : z = (e i).1.val := by
      have := congrArg Subtype.val hi
      simpa [xs, hjfix] using this
    rw [hzval]
    exact hsi
  · intro hz
    have hzs : (⟨z, vset_mem_rank hz⟩ : VSet lam) ∈ s := hmem_fin.mem_toFinset.2 hz
    let i := e.symm ⟨⟨z, vset_mem_rank hz⟩, hzs⟩
    have hi : (e i).1 = ⟨z, vset_mem_rank hz⟩ := by simp [i]
    have hjfix : j (e i).1 = (e i).1 := hfix (e i).1 (hmem_fin.mem_toFinset.1 (e i).2)
    have := (hmapped ⟨z, vset_mem_rank hz⟩).2 ⟨i, by
      simp only [xs, Function.comp_apply, Option.elim'_some]
      rw [hjfix, hi]⟩
    exact this

lemma map_eq_of_rank_lt_nat {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    (n : ℕ) : ∀ x : VSet lam, x.val.rank < (n : Ordinal.{0}) → j x = x := by
  induction n with
  | zero =>
    intro x hx
    simp at hx
  | succ n ih =>
    intro x hx
    have hle : x.val.rank ≤ (n : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Order.lt_succ_iff] at hx
      exact hx
    apply map_eq_of_finite_fixed j x
    · refine (finite_vonNeumann_nat n).subset ?_
      intro y hy
      change y ∈ ZFSet.vonNeumann (n : Ordinal.{0})
      rw [ZFSet.mem_vonNeumann]
      exact (ZFSet.rank_lt_of_mem hy).trans_le hle
    · intro y hy
      exact ih y ((ZFSet.rank_lt_of_mem hy).trans_le hle)

lemma map_eq_of_rank_lt_omega0 {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    (x : VSet lam) (hx : x.val.rank < Ordinal.omega0) : j x = x := by
  rw [Ordinal.lt_omega0] at hx
  rcases hx with ⟨n, hn⟩
  apply map_eq_of_rank_lt_nat j (n + 1) x
  rw [hn, Nat.cast_add, Nat.cast_one]
  exact Order.lt_succ (n : Ordinal.{0})

lemma omega0_lt_of_nontrivial {c : Cardinal.{0}}
    (j : VSet c.ord ↪ₑ[setLang] VSet c.ord) (hne : ∃ x, j x ≠ x) :
    Ordinal.omega0 < c.ord ∧ Order.IsSuccLimit c.ord := by
  rcases hne with ⟨x, hx⟩
  have hge : Ordinal.omega0 ≤ x.val.rank := by
    by_contra hlt
    push Not at hlt
    exact hx (map_eq_of_rank_lt_omega0 j x hlt)
  have hlt : Ordinal.omega0 < c.ord := hge.trans_lt x.2
  have hcard : Cardinal.aleph0 ≤ c := by
    have : Ordinal.omega0.card ≤ c.ord.card := Ordinal.card_le_card hlt.le
    simpa [Ordinal.card_omega0, Cardinal.card_ord] using this
  exact ⟨hlt, Cardinal.isSuccLimit_ord hcard⟩

/-- The induced action of `j` on ordinals `< lam`. -/
noncomputable def jOrd {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    (α : Ordinal.{0}) (hα : α < lam) : Ordinal.{0} :=
  (j ⟨α.toZFSet, by simpa using hα⟩).val.rank

lemma jOrd_lt {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    (α : Ordinal.{0}) (hα : α < lam) : jOrd j α hα < lam :=
  (j ⟨α.toZFSet, by simpa using hα⟩).2

lemma j_toZFSet {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    (α : Ordinal.{0}) (hα : α < lam) :
    (j ⟨α.toZFSet, by simpa using hα⟩).val = (jOrd j α hα).toZFSet := by
  have hord : (j ⟨α.toZFSet, by simpa using hα⟩).val.IsOrdinal := by
    have h := (FO_isOrdinal (lam := lam) (α := Unit) ()).map j
      (x := fun _ => ⟨α.toZFSet, by simpa using hα⟩) (ZFSet.isOrdinal_toZFSet α)
    exact h
  exact hord.toZFSet_rank_eq.symm

lemma jOrd_lt_jOrd_iff {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    {α β : Ordinal.{0}} (hα : α < lam) (hβ : β < lam) :
    jOrd j α hα < jOrd j β hβ ↔ α < β := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, ← j_toZFSet, ← j_toZFSet]
  have h := (FO.mem (lam := lam) (α := Bool) false true).iff_map j
    (fun b => cond b ⟨β.toZFSet, by simpa using hβ⟩ ⟨α.toZFSet, by simpa using hα⟩)
  simpa [Ordinal.toZFSet_mem_toZFSet_iff] using h

lemma jOrd_le_jOrd_iff {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    {α β : Ordinal.{0}} (hα : α < lam) (hβ : β < lam) :
    jOrd j α hα ≤ jOrd j β hβ ↔ α ≤ β := by
  rw [← not_lt, ← not_lt, jOrd_lt_jOrd_iff]

lemma jOrd_inj {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    {α β : Ordinal.{0}} (hα : α < lam) (hβ : β < lam) :
    jOrd j α hα = jOrd j β hβ ↔ α = β := by
  rw [le_antisymm_iff, le_antisymm_iff, jOrd_le_jOrd_iff, jOrd_le_jOrd_iff]

lemma le_jOrd {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    (α : Ordinal.{0}) (hα : α < lam) : α ≤ jOrd j α hα := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply le_of_forall_lt
    intro β hβα
    exact (ih β hβα (hβα.trans hα)).trans_lt ((jOrd_lt_jOrd_iff j (hβα.trans hα) hα).2 hβα)

lemma j_vonNeumann {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (α : Ordinal.{0}) (hα : α < lam) :
    (j ⟨ZFSet.vonNeumann α, by rw [ZFSet.rank_vonNeumann]; exact hα⟩).val =
      ZFSet.vonNeumann (jOrd j α hα) := by
  let a : VSet lam := ⟨α.toZFSet, by simpa using hα⟩
  let v : VSet lam := ⟨ZFSet.vonNeumann α, by rw [ZFSet.rank_vonNeumann]; exact hα⟩
  have h1 : IsVonNeumann a v := (isVonNeumann_iff hlam α hα v).2 rfl
  have h2 : IsVonNeumann (j a) (j v) :=
    (FO_isVonNeumann (lam := lam) (α := Bool) false true).map j (x := fun b => cond b v a) h1
  have hja : j a = ⟨(jOrd j α hα).toZFSet, by simpa using jOrd_lt j α hα⟩ :=
    Subtype.ext (j_toZFSet j α hα)
  rw [hja] at h2
  exact (isVonNeumann_iff hlam (jOrd j α hα) (jOrd_lt j α hα) (j v)).1 h2

lemma rank_j {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (x : VSet lam) :
    (j x).val.rank = jOrd j x.val.rank x.2 := by
  let α := x.val.rank
  have hα : α < lam := x.2
  let v : VSet lam := ⟨ZFSet.vonNeumann α, by rw [ZFSet.rank_vonNeumann]; exact hα⟩
  have hsub : x.val ⊆ v.val := ZFSet.subset_vonNeumann_self x.val
  have hjsub : (j x).val ⊆ (j v).val :=
    (FO_subset (lam := lam) (α := Bool) false true).map j (x := fun b => cond b v x) hsub
  rw [j_vonNeumann hlam j α hα, ZFSet.subset_vonNeumann] at hjsub
  have hnotmem : x.val ∉ v.val := by
    simp [v, ZFSet.mem_vonNeumann, α]
  have hjnotmem : (j x).val ∉ (j v).val := by
    intro hm
    exact hnotmem (((FO.mem (lam := lam) (α := Bool) false true).iff_map j
      (fun b => cond b v x)).1 hm)
  rw [j_vonNeumann hlam j α hα, ZFSet.mem_vonNeumann, not_lt] at hjnotmem
  exact le_antisymm hjsub hjnotmem

lemma map_eq_of_fix_below {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (γ : Ordinal.{0})
    (hfix : ∀ β : Ordinal.{0}, ∀ hβ : β < lam, β < γ → jOrd j β hβ = β) :
    ∀ x : VSet lam, x.val.rank < γ → j x = x := by
  intro x
  induction x using (InvImage.wf (fun x : VSet lam => x.val.rank) Ordinal.lt_wf).induction with
  | h x ih =>
    intro hxγ
    have hrank : (j x).val.rank = x.val.rank := by
      rw [rank_j hlam j x, hfix x.val.rank x.2 hxγ]
    apply Subtype.ext
    ext y
    constructor
    · intro hy
      have hyr : y.rank < x.val.rank := hrank ▸ ZFSet.rank_lt_of_mem hy
      let yv : VSet lam := ⟨y, hyr.trans x.2⟩
      have hjy : j yv = yv := ih yv hyr (hyr.trans hxγ)
      have hmem : (j yv).val ∈ (j x).val := by rwa [hjy]
      exact ((FO.mem (lam := lam) (α := Bool) false true).iff_map j
        (fun b => cond b x yv)).1 hmem
    · intro hy
      have hyr : y.rank < x.val.rank := ZFSet.rank_lt_of_mem hy
      let yv : VSet lam := ⟨y, hyr.trans x.2⟩
      have hjy : j yv = yv := ih yv hyr (hyr.trans hxγ)
      have hmem : (j yv).val ∈ (j x).val :=
        ((FO.mem (lam := lam) (α := Bool) false true).iff_map j
          (fun b => cond b x yv)).2 hy
      rwa [hjy] at hmem

lemma exists_moved_ord {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) :
    ∃ α : Ordinal.{0}, ∃ hα : α < lam, jOrd j α hα ≠ α := by
  by_contra hall
  push Not at hall
  rcases hne with ⟨x, hx⟩
  exact hx (map_eq_of_fix_below hlam j lam (fun β hβ _ => hall β hβ) x x.2)

/-- The critical point of a nontrivial elementary embedding `j : VSet lam ↪ₑ VSet lam`. -/
noncomputable def crit {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam) : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | ∃ hα : α < lam, jOrd j α hα ≠ α}

lemma crit_spec {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) :
    ∃ h : crit j < lam, crit j < jOrd j (crit j) h := by
  have hneS : {α : Ordinal.{0} | ∃ hα : α < lam, jOrd j α hα ≠ α}.Nonempty := by
    rcases exists_moved_ord hlam j hne with ⟨α, hα, h⟩
    exact ⟨α, hα, h⟩
  have hmem := csInf_mem hneS
  rcases hmem with ⟨h, hne'⟩
  exact ⟨h, lt_of_le_of_ne (le_jOrd j (crit j) h) hne'.symm⟩

lemma crit_lt {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) : crit j < lam :=
  (crit_spec hlam j hne).1

lemma crit_lt_jOrd_crit {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) :
    crit j < jOrd j (crit j) (crit_lt hlam j hne) :=
  (crit_spec hlam j hne).2

lemma jOrd_eq_of_lt_crit {lam : Ordinal.{0}} (j : VSet lam ↪ₑ[setLang] VSet lam)
    {α : Ordinal.{0}} (hα : α < lam) (hlt : α < crit j) : jOrd j α hα = α := by
  by_contra hne
  exact not_lt_of_ge (csInf_le (OrderBot.bddBelow _)
    (show α ∈ {α : Ordinal.{0} | ∃ hα : α < lam, jOrd j α hα ≠ α} from ⟨hα, hne⟩)) hlt

lemma map_eq_of_rank_lt_crit {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) {x : VSet lam} (hx : x.val.rank < crit j) : j x = x :=
  map_eq_of_fix_below hlam j (crit j) (fun _ hβ hlt => jOrd_eq_of_lt_crit j hβ hlt) x hx

/-- The critical sequence `κ_n j` of `j`. -/
noncomputable def critSeq {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) : ℕ → {α : Ordinal.{0} // α < lam}
  | 0 => ⟨crit j, crit_lt hlam j hne⟩
  | n + 1 => ⟨jOrd j (critSeq hlam j hne n).1 (critSeq hlam j hne n).2,
      jOrd_lt j (critSeq hlam j hne n).1 (critSeq hlam j hne n).2⟩

lemma critSeq_strictMono {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) :
    StrictMono (fun n => (critSeq hlam j hne n).1) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero => exact crit_lt_jOrd_crit hlam j hne
  | succ n ih =>
    exact (jOrd_lt_jOrd_iff j (critSeq hlam j hne n).2 (critSeq hlam j hne (n + 1)).2).2 ih

/-! ### Section 3: Laver Application, Elementarity, Critical Sequence & Continuity -/

noncomputable def graphAtV {lam : Ordinal.{0}} (g : VSet lam → VSet lam)
    (θ : Ordinal.{0}) (hθ : θ < lam) : VSet lam :=
  ⟨graphAt g θ, (ZFSet.rank_mono ZFSet.sep_subset).trans_lt (by rw [ZFSet.rank_vonNeumann]; exact hθ)⟩

lemma graphAt_func {lam : Ordinal.{0}} (g : VSet lam → VSet lam)
    (θ : Ordinal.{0}) (hθ : θ < lam) :
    ∀ a b c : VSet lam,
      ZFSet.pair a.val b.val ∈ (graphAtV g θ hθ).val →
      ZFSet.pair a.val c.val ∈ (graphAtV g θ hθ).val → b = c := by
  intro a b c hab hac
  rcases (ZFSet.mem_sep.1 (show ZFSet.pair a.val b.val ∈ graphAt g θ from hab)).2 with ⟨x, hx⟩
  rcases (ZFSet.mem_sep.1 (show ZFSet.pair a.val c.val ∈ graphAt g θ from hac)).2 with ⟨x', hx'⟩
  rw [ZFSet.pair_inj] at hx hx'
  have hxx : x = x' := Subtype.ext (hx.1.symm.trans hx'.1)
  exact Subtype.ext (hx.2.trans (by rw [hxx]; exact hx'.2.symm))

lemma f_graphAt_func {lam : Ordinal.{0}} (f : VSet lam ↪ₑ[setLang] VSet lam)
    (g : VSet lam → VSet lam) (θ : Ordinal.{0}) (hθ : θ < lam) :
    ∀ a b c : VSet lam,
      ZFSet.pair a.val b.val ∈ (f (graphAtV g θ hθ)).val →
      ZFSet.pair a.val c.val ∈ (f (graphAtV g θ hθ)).val → b = c :=
  (FO_isFunc (lam := lam) (α := Unit) ()).map f (x := fun _ => graphAtV g θ hθ) (graphAt_func g θ hθ)

lemma graphAt_mono {lam : Ordinal.{0}} (g : VSet lam → VSet lam)
    {θ₁ θ₂ : Ordinal.{0}} (h : θ₁ ≤ θ₂) :
    graphAt g θ₁ ⊆ graphAt g θ₂ := by
  intro z hz
  rcases ZFSet.mem_sep.1 hz with ⟨hmem, hex⟩
  exact ZFSet.mem_sep.2 ⟨ZFSet.vonNeumann_subset_of_le h hmem, hex⟩

lemma f_graphAt_mono {lam : Ordinal.{0}} (f : VSet lam ↪ₑ[setLang] VSet lam)
    (g : VSet lam → VSet lam) {θ₁ θ₂ : Ordinal.{0}} (h₁ : θ₁ < lam) (h₂ : θ₂ < lam)
    (hle : θ₁ ≤ θ₂) :
    (f (graphAtV g θ₁ h₁)).val ⊆ (f (graphAtV g θ₂ h₂)).val :=
  (FO_subset (lam := lam) (α := Bool) false true).map f
    (x := fun b => cond b (graphAtV g θ₂ h₂) (graphAtV g θ₁ h₁)) (graphAt_mono g hle)

lemma pair_mem_graphAt_of_rank_lt {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (g : VSet lam ↪ₑ[setLang] VSet lam) {α : Ordinal.{0}} (hα : α < lam)
    {u : VSet lam} (hu : u.val.rank < α) :
    ZFSet.pair u.val (g u).val ∈ graphAt g (jOrd g α hα + 1 + 1) := by
  refine ZFSet.mem_sep.2 ⟨?_, ⟨u, rfl⟩⟩
  rw [ZFSet.mem_vonNeumann, rank_kuratowski_pair]
  have h1 : Order.succ u.val.rank ≤ jOrd g α hα := by
    rw [Order.succ_le_iff]
    exact hu.trans_le (le_jOrd g α hα)
  have h2 : Order.succ (g u).val.rank ≤ jOrd g α hα := by
    rw [Order.succ_le_iff, rank_j hlam g u]
    exact (jOrd_lt_jOrd_iff g u.2 hα).2 hu
  have hmax : max (Order.succ u.val.rank) (Order.succ (g u).val.rank) ≤ jOrd g α hα :=
    max_le h1 h2
  have hle : max (Order.succ u.val.rank) (Order.succ (g u).val.rank) + 1 ≤ jOrd g α hα + 1 := by
    gcongr
  exact hle.trans_lt (Order.lt_succ (jOrd g α hα + 1))

lemma app_exists_at_stage {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) {α : Ordinal.{0}} (hα : α < lam)
    {x : VSet lam} (hx : x.val.rank < jOrd f α hα) :
    ∃ y : VSet lam, ZFSet.pair x.val y.val ∈
      (f (graphAtV g (jOrd g α hα + 1 + 1) (hlam.add_one_lt (hlam.add_one_lt (jOrd_lt g α hα))))).val := by
  let θ := jOrd g α hα + 1 + 1
  have hθ : θ < lam := hlam.add_one_lt (hlam.add_one_lt (jOrd_lt g α hα))
  let D : VSet lam := ⟨ZFSet.vonNeumann α, by rw [ZFSet.rank_vonNeumann]; exact hα⟩
  let G : VSet lam := graphAtV g θ hθ
  have hfo : FO (fun v : Bool → VSet lam =>
      ∀ u : VSet lam, u.val ∈ (v true).val → ∃ y : VSet lam, ZFSet.pair u.val y.val ∈ (v false).val) := by
    have h0 := FO.forall_ (FO.imp (FO.mem (lam := lam) (α := Option Bool) none (some true))
      (FO.exists_ (FO_pairMem (some none) none (some (some false)))))
    exact h0.congr fun v => by simp only [Option.elim'_none, Option.elim'_some]
  have htot : ∀ u : VSet lam, u.val ∈ D.val → ∃ y : VSet lam, ZFSet.pair u.val y.val ∈ G.val := by
    intro u hu
    rw [ZFSet.mem_vonNeumann] at hu
    exact ⟨g u, pair_mem_graphAt_of_rank_lt hlam g hα hu⟩
  have hftot := hfo.map f (x := fun b => cond b D G) htot
  apply hftot x
  change x.val ∈ (f D).val
  rw [j_vonNeumann hlam f α hα, ZFSet.mem_vonNeumann]
  exact hx

lemma app_unique {lam : Ordinal.{0}} (f : VSet lam ↪ₑ[setLang] VSet lam)
    (g : VSet lam → VSet lam) (x y₁ y₂ : VSet lam)
    {θ₁ θ₂ : Ordinal.{0}} (h₁ : θ₁ < lam) (h₂ : θ₂ < lam)
    (hy₁ : ZFSet.pair x.val y₁.val ∈ (f (graphAtV g θ₁ h₁)).val)
    (hy₂ : ZFSet.pair x.val y₂.val ∈ (f (graphAtV g θ₂ h₂)).val) :
    y₁ = y₂ := by
  let θ := max θ₁ θ₂
  have hθ : θ < lam := max_lt h₁ h₂
  exact f_graphAt_func f g θ hθ x y₁ y₂
    (f_graphAt_mono f g h₁ hθ (le_max_left _ _) hy₁)
    (f_graphAt_mono f g h₂ hθ (le_max_right _ _) hy₂)

lemma app_eq_of_pair_mem {lam : Ordinal.{0}} (f : VSet lam ↪ₑ[setLang] VSet lam)
    (g : VSet lam → VSet lam) {x y : VSet lam} {θ : Ordinal.{0}} (hθ : θ < lam)
    (hp : ZFSet.pair x.val y.val ∈ (f (graphAtV g θ hθ)).val) :
    app f g x = y := by
  have hex : ∃! y' : VSet lam, ∃ θ' : Ordinal.{0}, ∃ h' : θ' < lam,
      ZFSet.pair x.val y'.val ∈ (f ⟨graphAt g θ',
        (ZFSet.rank_mono ZFSet.sep_subset).trans_eq (ZFSet.rank_vonNeumann θ') |>.trans_lt h'⟩).val :=
    ⟨y, ⟨θ, hθ, hp⟩, fun y' ⟨θ', h', hp'⟩ => app_unique f g x y' y h' hθ hp' hp⟩
  unfold app
  rw [dif_pos hex]
  exact hex.unique hex.choose_spec.1 ⟨θ, hθ, hp⟩

lemma pair_mem_f_graphAt_app {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) {α : Ordinal.{0}} (hα : α < lam)
    {x : VSet lam} (hx : x.val.rank < jOrd f α hα) :
    ZFSet.pair x.val (app f g x).val ∈
      (f (graphAtV g (jOrd g α hα + 1 + 1) (hlam.add_one_lt (hlam.add_one_lt (jOrd_lt g α hα))))).val := by
  obtain ⟨y, hy⟩ := app_exists_at_stage hlam f g hα hx
  rw [app_eq_of_pair_mem f g _ hy]
  exact hy

lemma app_apply {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) (x : VSet lam) :
    app f g (f x) = f (g x) := by
  let θ := (ZFSet.pair x.val (g x).val).rank + 1
  have hθ : θ < lam := hlam.add_one_lt (rank_kuratowski_pair_lt hlam x.2 (g x).2)
  have hmem : ZFSet.pair x.val (g x).val ∈ (graphAtV g θ hθ).val := by
    change ZFSet.pair x.val (g x).val ∈ graphAt g θ
    exact ZFSet.mem_sep.2 ⟨ZFSet.mem_vonNeumann.2 (Order.lt_succ _), ⟨x, rfl⟩⟩
  have hfmem : ZFSet.pair (f x).val (f (g x)).val ∈ (f (graphAtV g θ hθ)).val :=
    (FO_pairMem (lam := lam) (α := Fin 3) 0 1 2).map f
      (x := ![x, g x, graphAtV g θ hθ]) hmem
  exact app_eq_of_pair_mem f g hθ hfmem

lemma fin_iSup_lt {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) {n : ℕ}
    (r : Fin n → Ordinal.{0}) (hr : ∀ i, r i < lam) :
    (⨆ i, r i) < lam := by
  induction n with
  | zero =>
    simpa using hlam.bot_lt
  | succ n ih =>
    have hle : (⨆ i : Fin (n + 1), r i) ≤ max (r 0) (⨆ i : Fin n, r i.succ) := by
      apply Ordinal.iSup_le
      intro i
      refine Fin.cases (le_max_left _ _) (fun j => ?_) i
      exact (Ordinal.le_iSup (fun j : Fin n => r j.succ) j).trans (le_max_right _ _)
    exact hle.trans_lt (max_lt (hr 0) (ih (fun j => r j.succ) (fun j => hr j.succ)))

/-- Laver application of two elementary embeddings is an elementary embedding. -/
noncomputable def elementaryApp {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) : VSet lam ↪ₑ[setLang] VSet lam where
  toFun := app f g
  map_formula' := by
    intro n φ x
    let α := (⨆ i : Fin n, (x i).val.rank) + 1
    have hα : α < lam := hlam.add_one_lt (fin_iSup_lt hlam (fun i => (x i).val.rank) (fun i => (x i).2))
    let θ := jOrd g α hα + 1 + 1
    have hθ : θ < lam := hlam.add_one_lt (hlam.add_one_lt (jOrd_lt g α hα))
    let D : VSet lam := ⟨ZFSet.vonNeumann α, by rw [ZFSet.rank_vonNeumann]; exact hα⟩
    let G : VSet lam := graphAtV g θ hθ
    have hfo : FO (fun w : Bool → VSet lam =>
        ∀ u : Fin n → VSet lam, ∀ v : Fin n → VSet lam,
          (∀ i : Fin n, (u i).val ∈ (w true).val) →
          (∀ i : Fin n, ZFSet.pair (u i).val (v i).val ∈ (w false).val) →
          (φ.Realize v ↔ φ.Realize u)) := by
      let body : ((Bool ⊕ Fin n) ⊕ Fin n → VSet lam) → Prop := fun z =>
        (∀ i : Fin n, (z (Sum.inl (Sum.inr i))).val ∈ (z (Sum.inl (Sum.inl true))).val) →
        (∀ i : Fin n, ZFSet.pair (z (Sum.inl (Sum.inr i))).val (z (Sum.inr i)).val ∈
          (z (Sum.inl (Sum.inl false))).val) →
        (φ.Realize (z ∘ Sum.inr) ↔ φ.Realize (z ∘ (Sum.inl ∘ Sum.inr)))
      have hbody : FO body :=
        FO.imp (FO.big_and fun i => FO.mem (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl true)))
          (FO.imp (FO.big_and fun i => FO_pairMem (Sum.inl (Sum.inr i)) (Sum.inr i) (Sum.inl (Sum.inl false)))
            (FO.iff ((FO.of_formula φ).comp Sum.inr) ((FO.of_formula φ).comp (Sum.inl ∘ Sum.inr))))
      have h1 := FO.forall_fin (FO.forall_fin hbody)
      exact h1.congr fun w => by
        refine forall_congr' fun u => forall_congr' fun v => ?_
        have hcomp1 : Sum.elim (Sum.elim w u) v ∘ Sum.inr = v := by funext i; rfl
        have hcomp2 : Sum.elim (Sum.elim w u) v ∘ (Sum.inl ∘ Sum.inr) = u := by funext i; rfl
        simp only [body, Sum.elim_inl, Sum.elim_inr, hcomp1, hcomp2]
    have hholds : ∀ u : Fin n → VSet lam, ∀ v : Fin n → VSet lam,
        (∀ i : Fin n, (u i).val ∈ D.val) →
        (∀ i : Fin n, ZFSet.pair (u i).val (v i).val ∈ G.val) →
        (φ.Realize v ↔ φ.Realize u) := by
      intro u v _ hp
      have hv : v = g ∘ u := by
        funext i
        rcases (ZFSet.mem_sep.1 (show ZFSet.pair (u i).val (v i).val ∈ graphAt g θ from hp i)).2 with ⟨y, hy⟩
        rw [ZFSet.pair_inj] at hy
        have huy : u i = y := Subtype.ext hy.1
        exact Subtype.ext (hy.2.trans (by rw [← huy]; rfl))
      rw [hv]
      exact g.map_formula φ u
    have hmapped := hfo.map f (x := fun b => cond b D G) hholds
    have hxD : ∀ i : Fin n, (x i).val ∈ (f D).val := by
      intro i
      rw [j_vonNeumann hlam f α hα, ZFSet.mem_vonNeumann]
      exact ((Ordinal.le_iSup (fun j => (x j).val.rank) i).trans_lt (Order.lt_succ _)).trans_le
        (le_jOrd f α hα)
    have hxp : ∀ i : Fin n, ZFSet.pair (x i).val (app f g (x i)).val ∈ (f G).val := by
      intro i
      refine pair_mem_f_graphAt_app hlam f g hα ?_
      exact ((Ordinal.le_iSup (fun j => (x j).val.rank) i).trans_lt (Order.lt_succ _)).trans_le
        (le_jOrd f α hα)
    exact hmapped x (app f g ∘ x) hxD hxp

@[simp]
lemma coe_elementaryApp {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) :
    (elementaryApp hlam f g : VSet lam → VSet lam) = app f g :=
  rfl

lemma jOrd_elementaryApp_apply {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) (α : Ordinal.{0}) (hα : α < lam) :
    jOrd (elementaryApp hlam f g) (jOrd f α hα) (jOrd_lt f α hα) =
      jOrd f (jOrd g α hα) (jOrd_lt g α hα) := by
  have h1 : (⟨(jOrd f α hα).toZFSet, by simpa using jOrd_lt f α hα⟩ : VSet lam) =
      f ⟨α.toZFSet, by simpa using hα⟩ := Subtype.ext (j_toZFSet f α hα).symm
  have h2 : (⟨(jOrd g α hα).toZFSet, by simpa using jOrd_lt g α hα⟩ : VSet lam) =
      g ⟨α.toZFSet, by simpa using hα⟩ := Subtype.ext (j_toZFSet g α hα).symm
  show (elementaryApp hlam f g ⟨(jOrd f α hα).toZFSet, by simpa using jOrd_lt f α hα⟩).val.rank =
    (f ⟨(jOrd g α hα).toZFSet, by simpa using jOrd_lt g α hα⟩).val.rank
  rw [h1, h2]
  exact congrArg (fun z : VSet lam => z.val.rank) (app_apply hlam f g ⟨α.toZFSet, by simpa using hα⟩)

lemma nontrivial_elementaryApp {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) (hg : ∃ x, g x ≠ x) :
    ∃ x, elementaryApp hlam f g x ≠ x := by
  let κ := crit g
  have hκ : κ < lam := crit_lt hlam g hg
  refine ⟨⟨(jOrd f κ hκ).toZFSet, by simpa using jOrd_lt f κ hκ⟩, ?_⟩
  intro heq
  have hrank : jOrd (elementaryApp hlam f g) (jOrd f κ hκ) (jOrd_lt f κ hκ) = jOrd f κ hκ :=
    congrArg (fun z : VSet lam => z.val.rank) heq |>.trans (Ordinal.rank_toZFSet _)
  rw [jOrd_elementaryApp_apply hlam f g κ hκ] at hrank
  have hlt : jOrd f κ hκ < jOrd f (jOrd g κ hκ) (jOrd_lt g κ hκ) :=
    (jOrd_lt_jOrd_iff f hκ (jOrd_lt g κ hκ)).2 (crit_lt_jOrd_crit hlam g hg)
  exact hlt.ne' hrank

lemma crit_elementaryApp {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) (hg : ∃ x, g x ≠ x) :
    crit (elementaryApp hlam f g) = jOrd f (crit g) (crit_lt hlam g hg) := by
  let κ := crit g
  have hκ : κ < lam := crit_lt hlam g hg
  have hne : ∃ x, elementaryApp hlam f g x ≠ x := nontrivial_elementaryApp hlam f g hg
  apply le_antisymm
  · apply csInf_le (OrderBot.bddBelow _)
    refine ⟨jOrd_lt f κ hκ, ?_⟩
    rw [jOrd_elementaryApp_apply hlam f g κ hκ]
    exact ((jOrd_lt_jOrd_iff f hκ (jOrd_lt g κ hκ)).2 (crit_lt_jOrd_crit hlam g hg)).ne'
  · refine le_csInf ?_ ?_
    · rcases exists_moved_ord hlam (elementaryApp hlam f g) hne with ⟨α, hα, h⟩
      exact ⟨α, hα, h⟩
    · rintro α ⟨hα, hmove⟩
      by_contra hlt
      push Not at hlt
      let θ := jOrd g κ hκ + 1 + 1
      have hθ : θ < lam := hlam.add_one_lt (hlam.add_one_lt (jOrd_lt g κ hκ))
      let D : VSet lam := ⟨ZFSet.vonNeumann κ, by rw [ZFSet.rank_vonNeumann]; exact hκ⟩
      let G : VSet lam := graphAtV g θ hθ
      have hfo : FO (fun w : Bool → VSet lam =>
          ∀ u : VSet lam, u.val ∈ (w true).val → ZFSet.pair u.val u.val ∈ (w false).val) := by
        have h0 := FO.forall_ (FO.imp (FO.mem (lam := lam) (α := Option Bool) none (some true))
          (FO_pairMem none none (some false)))
        exact h0.congr fun w => by simp only [Option.elim'_none, Option.elim'_some]
      have hfixD : ∀ u : VSet lam, u.val ∈ D.val → ZFSet.pair u.val u.val ∈ G.val := by
        intro u hu
        rw [ZFSet.mem_vonNeumann] at hu
        have hgu : g u = u := map_eq_of_rank_lt_crit hlam g hu
        change ZFSet.pair u.val u.val ∈ graphAt g θ
        simpa [θ, hgu] using pair_mem_graphAt_of_rank_lt hlam g hκ hu
      have hffix := hfo.map f (x := fun b => cond b D G) hfixD
      let a : VSet lam := ⟨α.toZFSet, by simpa using hα⟩
      have haD : a.val ∈ (f D).val := by
        rw [j_vonNeumann hlam f κ hκ, ZFSet.mem_vonNeumann]
        simpa [a] using hlt
      have hpair := hffix a haD
      have happ : app f g a = a := app_eq_of_pair_mem f g hθ hpair
      have hfixα : jOrd (elementaryApp hlam f g) α hα = α := by
        change (app f g a).val.rank = α
        rw [happ]; simp [a]
      exact hmove hfixα

lemma critSeq_elementaryApp {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) (hg : ∃ x, g x ≠ x) (m : ℕ) :
    (critSeq hlam (elementaryApp hlam f g) (nontrivial_elementaryApp hlam f g hg) m).1 =
      jOrd f (critSeq hlam g hg m).1 (critSeq hlam g hg m).2 := by
  induction m with
  | zero => exact crit_elementaryApp hlam f g hg
  | succ m ih =>
    change jOrd (elementaryApp hlam f g)
      (critSeq hlam (elementaryApp hlam f g) (nontrivial_elementaryApp hlam f g hg) m).1
      (critSeq hlam (elementaryApp hlam f g) (nontrivial_elementaryApp hlam f g hg) m).2 =
      jOrd f (jOrd g (critSeq hlam g hg m).1 (critSeq hlam g hg m).2)
        (jOrd_lt g (critSeq hlam g hg m).1 (critSeq hlam g hg m).2)
    have hcongr : ∀ {a b : Ordinal.{0}} (ha : a < lam) (hb : b < lam), a = b →
        jOrd (elementaryApp hlam f g) a ha = jOrd (elementaryApp hlam f g) b hb := by
      rintro a _ _ _ rfl; rfl
    rw [hcongr _ (jOrd_lt f (critSeq hlam g hg m).1 (critSeq hlam g hg m).2) ih]
    exact jOrd_elementaryApp_apply hlam f g (critSeq hlam g hg m).1 (critSeq hlam g hg m).2

/-- Rankwise agreement of two maps on `V_α`. -/
def AgreeOn {lam : Ordinal.{0}} (α : Ordinal.{0}) (f₁ f₂ : VSet lam → VSet lam) : Prop :=
  ∀ x : VSet lam, x.val.rank < α → f₁ x = f₂ x

lemma AgreeOn.mono {lam : Ordinal.{0}} {α β : Ordinal.{0}} (h : α ≤ β)
    {f₁ f₂ : VSet lam → VSet lam} (hag : AgreeOn β f₁ f₂) : AgreeOn α f₁ f₂ :=
  fun x hx => hag x (hx.trans_le h)

lemma AgreeOn.trans {lam : Ordinal.{0}} {α : Ordinal.{0}} {f₁ f₂ f₃ : VSet lam → VSet lam}
    (h12 : AgreeOn α f₁ f₂) (h23 : AgreeOn α f₂ f₃) : AgreeOn α f₁ f₃ :=
  fun x hx => (h12 x hx).trans (h23 x hx)

lemma AgreeOn.symm {lam : Ordinal.{0}} {α : Ordinal.{0}} {f₁ f₂ : VSet lam → VSet lam}
    (h : AgreeOn α f₁ f₂) : AgreeOn α f₂ f₁ :=
  fun x hx => (h x hx).symm

lemma app_agreeOn_right {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g₁ g₂ : VSet lam ↪ₑ[setLang] VSet lam) {α : Ordinal.{0}} (hα : α < lam)
    (hag : AgreeOn α g₁ g₂) :
    AgreeOn (jOrd f α hα) (app f g₁) (app f g₂) := by
  let θ := max (jOrd g₁ α hα) (jOrd g₂ α hα) + 1 + 1
  have hθ : θ < lam := hlam.add_one_lt (hlam.add_one_lt (max_lt (jOrd_lt g₁ α hα) (jOrd_lt g₂ α hα)))
  let D : VSet lam := ⟨ZFSet.vonNeumann α, by rw [ZFSet.rank_vonNeumann]; exact hα⟩
  let G₁ : VSet lam := graphAtV g₁ θ hθ
  let G₂ : VSet lam := graphAtV g₂ θ hθ
  have hfo : FO (fun w : Fin 3 → VSet lam =>
      ∀ u v : VSet lam, u.val ∈ (w 0).val →
        (ZFSet.pair u.val v.val ∈ (w 1).val ↔ ZFSet.pair u.val v.val ∈ (w 2).val)) := by
    have h0 := FO.forall_ (FO.forall_ (FO.imp
      (FO.mem (lam := lam) (α := Option (Option (Fin 3))) (some none) (some (some 0)))
      (FO.iff (FO_pairMem (some none) none (some (some 1)))
        (FO_pairMem (some none) none (some (some 2))))))
    exact h0.congr fun w => by simp only [Option.elim'_none, Option.elim'_some]
  have hagree : ∀ u v : VSet lam, u.val ∈ D.val →
      (ZFSet.pair u.val v.val ∈ G₁.val ↔ ZFSet.pair u.val v.val ∈ G₂.val) := by
    intro u v hu
    rw [ZFSet.mem_vonNeumann] at hu
    have hgu : g₁ u = g₂ u := hag u hu
    simp only [G₁, G₂, graphAtV, graphAt, ZFSet.mem_sep]
    constructor
    · rintro ⟨hmem, ⟨y, hy⟩⟩
      rw [ZFSet.pair_inj] at hy
      have huy : u = y := Subtype.ext hy.1
      refine ⟨hmem, ⟨u, ?_⟩⟩
      rw [ZFSet.pair_inj]
      exact ⟨rfl, hy.2.trans (by rw [← huy, hgu])⟩
    · rintro ⟨hmem, ⟨y, hy⟩⟩
      rw [ZFSet.pair_inj] at hy
      have huy : u = y := Subtype.ext hy.1
      refine ⟨hmem, ⟨u, ?_⟩⟩
      rw [ZFSet.pair_inj]
      exact ⟨rfl, hy.2.trans (by rw [← huy, ← hgu])⟩
  have hfm := hfo.map f (x := ![D, G₁, G₂]) hagree
  intro x hx
  have hxD : x.val ∈ (f D).val := by
    rw [j_vonNeumann hlam f α hα, ZFSet.mem_vonNeumann]; exact hx
  have hp1 : ZFSet.pair x.val (app f g₁ x).val ∈ (f G₁).val := by
    have hle : jOrd g₁ α hα + 1 + 1 ≤ θ := by
      have : jOrd g₁ α hα ≤ max (jOrd g₁ α hα) (jOrd g₂ α hα) := le_max_left _ _
      dsimp only [θ]
      gcongr
    exact f_graphAt_mono f g₁ (hlam.add_one_lt (hlam.add_one_lt (jOrd_lt g₁ α hα))) hθ hle
      (pair_mem_f_graphAt_app hlam f g₁ hα hx)
  have hp2 : ZFSet.pair x.val (app f g₁ x).val ∈ (f G₂).val :=
    (hfm x (app f g₁ x) hxD).1 hp1
  exact (app_eq_of_pair_mem f g₂ hθ hp2).symm

lemma app_agreeOn_left {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f₁ f₂ g : VSet lam ↪ₑ[setLang] VSet lam) {α β : Ordinal.{0}} (hα : α < lam)
    (hθβ : jOrd g α hα + 1 + 1 < β) (hag : AgreeOn β f₁ f₂) :
    AgreeOn (jOrd f₁ α hα) (app f₁ g) (app f₂ g) := by
  let θ := jOrd g α hα + 1 + 1
  have hθ : θ < lam := hlam.add_one_lt (hlam.add_one_lt (jOrd_lt g α hα))
  have hGeq : f₁ (graphAtV g θ hθ) = f₂ (graphAtV g θ hθ) := by
    apply hag
    have hle : (graphAtV g θ hθ).val.rank ≤ θ := by
      change (graphAt g θ).rank ≤ θ
      exact (ZFSet.rank_mono ZFSet.sep_subset).trans_eq (ZFSet.rank_vonNeumann θ)
    exact hle.trans_lt hθβ
  intro x hx
  have hp1 : ZFSet.pair x.val (app f₁ g x).val ∈ (f₁ (graphAtV g θ hθ)).val :=
    pair_mem_f_graphAt_app hlam f₁ g hα hx
  rw [hGeq] at hp1
  exact (app_eq_of_pair_mem f₂ g hθ hp1).symm

lemma app_agreeOn_below_crit {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (f g : VSet lam ↪ₑ[setLang] VSet lam) {α : Ordinal.{0}} (hα : α < lam)
    (hcrit : jOrd g α hα ≤ crit f) :
    AgreeOn α (app f g) g := by
  intro x hx
  have hfx : f x = x := map_eq_of_rank_lt_crit hlam f (hx.trans_le ((le_jOrd g α hα).trans hcrit))
  have hfgx : f (g x) = g x := by
    apply map_eq_of_rank_lt_crit hlam f
    rw [rank_j hlam g x]
    exact ((jOrd_lt_jOrd_iff g x.2 hα).2 hx).trans_le hcrit
  calc app f g x = app f g (f x) := by rw [hfx]
    _ = f (g x) := app_apply hlam f g x
    _ = g x := hfgx

/-! ### Section 4: `UnaryTerm` Evaluation, Shift Lemma, Continuity, and Finite-Range Obstruction -/

noncomputable def evalE {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    UnaryTerm → (VSet lam ↪ₑ[setLang] VSet lam) → (VSet lam ↪ₑ[setLang] VSet lam)
  | .var, j => j
  | .ap a b, j => elementaryApp hlam (evalE hlam a j) (evalE hlam b j)
  | .comp a b, j => (evalE hlam a j).comp (evalE hlam b j)

lemma coe_evalE {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (t : UnaryTerm) (j : VSet lam ↪ₑ[setLang] VSet lam) :
    (evalE hlam t j : VSet lam → VSet lam) = t.eval j := by
  induction t with
  | var => rfl
  | ap a b iha ihb =>
    simp only [evalE, UnaryTerm.eval, coe_elementaryApp, iha, ihb]
  | comp a b iha ihb =>
    funext x
    simp only [evalE, UnaryTerm.eval, ElementaryEmbedding.comp_apply, Function.comp_apply]
    rw [← ihb, ← iha]

lemma jOrd_comp {lam : Ordinal.{0}} (f g : VSet lam ↪ₑ[setLang] VSet lam)
    (α : Ordinal.{0}) (hα : α < lam) :
    jOrd (f.comp g) α hα = jOrd f (jOrd g α hα) (jOrd_lt g α hα) := by
  have h : (⟨(jOrd g α hα).toZFSet, by simpa using jOrd_lt g α hα⟩ : VSet lam) =
      g ⟨α.toZFSet, by simpa using hα⟩ := Subtype.ext (j_toZFSet g α hα).symm
  show (f (g ⟨α.toZFSet, by simpa using hα⟩)).val.rank =
    (f ⟨(jOrd g α hα).toZFSet, by simpa using jOrd_lt g α hα⟩).val.rank
  rw [h]

lemma termShift (t : UnaryTerm) :
    ∃ N s : ℕ, 1 ≤ s ∧
      ∀ {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
        (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) (n : ℕ),
        N ≤ n →
        jOrd (evalE hlam t j) (critSeq hlam j hne n).1 (critSeq hlam j hne n).2 =
          (critSeq hlam j hne (n + s)).1 := by
  induction t with
  | var =>
    refine ⟨0, 1, le_rfl, fun hlam j hne n _ => rfl⟩
  | comp a b iha ihb =>
    rcases iha with ⟨Na, sa, hsa, ha⟩
    rcases ihb with ⟨Nb, sb, hsb, hb⟩
    refine ⟨Na + Nb, sa + sb, by omega, fun {lam} hlam j hne n hn => ?_⟩
    simp only [evalE]
    rw [jOrd_comp]
    have h1 := hb hlam j hne n (by omega)
    have hcongr : ∀ {x y : Ordinal.{0}} (hx : x < lam) (hy : y < lam), x = y →
        jOrd (evalE hlam a j) x hx = jOrd (evalE hlam a j) y hy := by
      rintro x _ _ _ rfl; rfl
    rw [hcongr _ (critSeq hlam j hne (n + sb)).2 h1]
    have h2 := ha hlam j hne (n + sb) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm sb sa] using h2
  | ap a b iha ihb =>
    rcases iha with ⟨Na, sa, hsa, ha⟩
    rcases ihb with ⟨Nb, sb, hsb, hb⟩
    refine ⟨Na + Nb + sa, sb, hsb, fun {lam} hlam j hne n hn => ?_⟩
    simp only [evalE]
    let m := n - sa
    have hm : m + sa = n := by omega
    have hma : Na ≤ m := by omega
    have hmb : Nb ≤ m := by omega
    have h1 : (critSeq hlam j hne n).1 =
        jOrd (evalE hlam a j) (critSeq hlam j hne m).1 (critSeq hlam j hne m).2 := by
      rw [ha hlam j hne m hma, hm]
    have hcongr : ∀ {x y : Ordinal.{0}} (hx : x < lam) (hy : y < lam), x = y →
        jOrd (elementaryApp hlam (evalE hlam a j) (evalE hlam b j)) x hx =
        jOrd (elementaryApp hlam (evalE hlam a j) (evalE hlam b j)) y hy := by
      rintro x _ _ _ rfl; rfl
    rw [hcongr _ (jOrd_lt (evalE hlam a j) (critSeq hlam j hne m).1 (critSeq hlam j hne m).2) h1]
    rw [jOrd_elementaryApp_apply hlam (evalE hlam a j) (evalE hlam b j)
      (critSeq hlam j hne m).1 (critSeq hlam j hne m).2]
    have h2 := hb hlam j hne m hmb
    have hcongr2 : ∀ {x y : Ordinal.{0}} (hx : x < lam) (hy : y < lam), x = y →
        jOrd (evalE hlam a j) x hx = jOrd (evalE hlam a j) y hy := by
      rintro x _ _ _ rfl; rfl
    rw [hcongr2 _ (critSeq hlam j hne (m + sb)).2 h2]
    rw [ha hlam j hne (m + sb) (by omega)]
    have heq : m + sb + sa = n + sb := by omega
    rw [heq]

lemma not_descending_ordinal (f : ℕ → Ordinal.{0}) : ¬ ∀ n, f (n + 1) < f n := by
  intro h
  obtain ⟨m, hm, hmin⟩ := Ordinal.lt_wf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
  rcases hm with ⟨k, rfl⟩
  exact hmin (f (k + 1)) ⟨k + 1, rfl⟩ (h k)

theorem no_finite_rootChain (c : Cardinal.{0}) (t : ℕ → UnaryTerm)
    (hfin : (Set.range t).Finite) : ¬ RootChain c.ord t := by
  rintro ⟨J, hne, hrec⟩
  have hlam : Order.IsSuccLimit c.ord := (omega0_lt_of_nontrivial (J 0) (hne 0)).2
  let N : UnaryTerm → ℕ := fun u => (termShift u).choose
  let s : UnaryTerm → ℕ := fun u => (termShift u).choose_spec.choose
  have hs_pos : ∀ u, 1 ≤ s u := fun u => (termShift u).choose_spec.choose_spec.1
  have hshift : ∀ u (j : VSet c.ord ↪ₑ[setLang] VSet c.ord) (hj : ∃ x, j x ≠ x) (n : ℕ),
      N u ≤ n →
      jOrd (evalE hlam u j) (critSeq hlam j hj n).1 (critSeq hlam j hj n).2 =
        (critSeq hlam j hj (n + s u)).1 :=
    fun u j hj n hn => (termShift u).choose_spec.choose_spec.2 hlam j hj n hn
  let M : ℕ := hfin.toFinset.sup N
  have hM : ∀ n, N (t n) ≤ M := fun n =>
    Finset.le_sup (f := N) (hfin.mem_toFinset.2 ⟨n, rfl⟩)
  refine not_descending_ordinal (fun n => (critSeq hlam (J n) (hne n) M).1) (fun n => ?_)
  have hJn : J n = elementaryApp hlam (evalE hlam (t n) (J (n + 1))) (J (n + 1)) := by
    apply ElementaryEmbedding.ext
    intro x
    have := congrFun (hrec n) x
    simpa [coe_evalE] using this
  have hcrit_congr : ∀ (f g : VSet c.ord ↪ₑ[setLang] VSet c.ord)
      (hf : ∃ x, f x ≠ x) (hg : ∃ x, g x ≠ x), f = g →
      (critSeq hlam f hf M).1 = (critSeq hlam g hg M).1 := by
    rintro f _ _ _ rfl; rfl
  have hcrit_eq := hcrit_congr (J n) (elementaryApp hlam (evalE hlam (t n) (J (n + 1))) (J (n + 1)))
    (hne n) (nontrivial_elementaryApp hlam (evalE hlam (t n) (J (n + 1))) (J (n + 1)) (hne (n + 1))) hJn
  rw [hcrit_eq, critSeq_elementaryApp hlam (evalE hlam (t n) (J (n + 1))) (J (n + 1)) (hne (n + 1)) M]
  rw [hshift (t n) (J (n + 1)) (hne (n + 1)) M (hM n)]
  exact critSeq_strictMono hlam (J (n + 1)) (hne (n + 1)) (by have := hs_pos (t n); omega)

theorem no_const_rootChain (c : Cardinal.{0}) (t : UnaryTerm) :
    ¬ RootChain c.ord (fun _ => t) := by
  apply no_finite_rootChain
  refine (Set.finite_singleton t).subset ?_
  rintro _ ⟨_, rfl⟩
  exact Set.mem_singleton t

lemma termContinuous {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (u : UnaryTerm) (j : VSet lam ↪ₑ[setLang] VSet lam) (α : Ordinal.{0}) (hα : α < lam) :
    ∃ β < lam, ∀ j' : VSet lam ↪ₑ[setLang] VSet lam,
      AgreeOn β j' j → AgreeOn α (evalE hlam u j') (evalE hlam u j) := by
  induction u generalizing α with
  | var =>
    exact ⟨α, hα, fun _ h => h⟩
  | comp a b iha ihb =>
    obtain ⟨β₁, hβ₁, h1⟩ := iha (jOrd (evalE hlam b j) α hα) (jOrd_lt (evalE hlam b j) α hα)
    obtain ⟨β₂, hβ₂, h2⟩ := ihb α hα
    refine ⟨max β₁ β₂, max_lt hβ₁ hβ₂, fun j' hag x hx => ?_⟩
    have hb : evalE hlam b j' x = evalE hlam b j x :=
      h2 j' (hag.mono (le_max_right _ _)) x hx
    have hrank : (evalE hlam b j x).val.rank < jOrd (evalE hlam b j) α hα := by
      rw [rank_j hlam (evalE hlam b j) x]
      exact (jOrd_lt_jOrd_iff (evalE hlam b j) x.2 hα).2 hx
    simp only [evalE, ElementaryEmbedding.comp_apply, hb]
    exact h1 j' (hag.mono (le_max_left _ _)) (evalE hlam b j x) hrank
  | ap a b iha ihb =>
    let γ := jOrd (evalE hlam b j) α hα + 1 + 1 + 1
    have hγ : γ < lam := hlam.add_one_lt (hlam.add_one_lt (hlam.add_one_lt (jOrd_lt (evalE hlam b j) α hα)))
    obtain ⟨β₁, hβ₁, h1⟩ := iha γ hγ
    obtain ⟨β₂, hβ₂, h2⟩ := ihb α hα
    refine ⟨max β₁ β₂, max_lt hβ₁ hβ₂, fun j' hag => ?_⟩
    have hag_b : AgreeOn α (evalE hlam b j') (evalE hlam b j) :=
      h2 j' (hag.mono (le_max_right _ _))
    have hag_a : AgreeOn γ (evalE hlam a j') (evalE hlam a j) :=
      h1 j' (hag.mono (le_max_left _ _))
    have hright : AgreeOn α (app (evalE hlam a j') (evalE hlam b j'))
        (app (evalE hlam a j') (evalE hlam b j)) :=
      (app_agreeOn_right hlam (evalE hlam a j') (evalE hlam b j') (evalE hlam b j) hα hag_b).mono
        (le_jOrd (evalE hlam a j') α hα)
    have hleft : AgreeOn α (app (evalE hlam a j') (evalE hlam b j))
        (app (evalE hlam a j) (evalE hlam b j)) :=
      (app_agreeOn_left hlam (evalE hlam a j') (evalE hlam a j) (evalE hlam b j) hα
        (Order.lt_succ _) hag_a).mono (le_jOrd (evalE hlam a j') α hα)
    exact hright.trans hleft

/-! ### Section 5: Normalization to Cofinal Cardinal Height & Diagonal Fusion -/

lemma j_omega0 {lam : Ordinal.{0}} (hω : Ordinal.omega0 < lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) :
    jOrd j Ordinal.omega0 hω = Ordinal.omega0 := by
  let W : VSet lam := ⟨Ordinal.omega0.toZFSet, by simpa using hω⟩
  have hW : ((W.val.IsOrdinal ∧ W.val ≠ ∅ ∧
      ∀ y : VSet lam, y.val ∈ W.val → ∃ z : VSet lam, z.val ∈ W.val ∧ y.val ∈ z.val) ∧
      ∀ w : VSet lam, w.val ∈ W.val →
        w.val = ∅ ∨ ∃ u : VSet lam, u.val ∈ w.val ∧
          ∀ v : VSet lam, v.val ∈ w.val → v = u ∨ v.val ∈ u.val) := by
    refine ⟨⟨ZFSet.isOrdinal_toZFSet _, ?_, ?_⟩, ?_⟩
    · intro h0
      have hmem : (0 : Ordinal.{0}).toZFSet ∈ W.val :=
        Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.omega0_pos
      rw [h0] at hmem
      exact ZFSet.notMem_empty _ hmem
    · intro y hy
      rcases Ordinal.mem_toZFSet_iff.1 hy with ⟨α, hα, hyeq⟩
      rcases Ordinal.lt_omega0.1 hα with ⟨n, rfl⟩
      refine ⟨⟨((n + 1 : ℕ) : Ordinal.{0}).toZFSet, by simpa using (Ordinal.natCast_lt_omega0 (n + 1)).trans hω⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 (n + 1)), ?_⟩
      rw [← hyeq, Ordinal.toZFSet_mem_toZFSet_iff]
      exact_mod_cast Nat.lt_succ_self n
    · intro w hw
      rcases Ordinal.mem_toZFSet_iff.1 hw with ⟨α, hα, hweq⟩
      rcases Ordinal.lt_omega0.1 hα with ⟨n, rfl⟩
      cases n with
      | zero =>
        left
        rw [← hweq, Nat.cast_zero, Ordinal.toZFSet_zero]
      | succ k =>
        right
        refine ⟨⟨(k : Ordinal.{0}).toZFSet, by simpa using (Ordinal.natCast_lt_omega0 k).trans hω⟩, ?_, ?_⟩
        · rw [← hweq, Ordinal.toZFSet_mem_toZFSet_iff]
          exact_mod_cast Nat.lt_succ_self k
        · intro v hv
          rw [← hweq] at hv
          rcases Ordinal.mem_toZFSet_iff.1 hv with ⟨β, hβ, hveq⟩
          have hle : β ≤ (k : Ordinal.{0}) := by
            rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, Order.lt_succ_iff] at hβ
            exact hβ
          rcases hle.eq_or_lt with rfl | hlt
          · exact Or.inl (Subtype.ext hveq.symm)
          · exact Or.inr (hveq ▸ Ordinal.toZFSet_mem_toZFSet_iff.2 hlt)
  have hjW := (FO_isOmega (lam := lam) (α := Unit) ()).map j (x := fun _ => W) hW
  rcases hjW with ⟨⟨hord, hne0, hlim⟩, hpred⟩
  let γ := jOrd j Ordinal.omega0 hω
  have hjWeq : (j W).val = γ.toZFSet := j_toZFSet j Ordinal.omega0 hω
  have hge : Ordinal.omega0 ≤ γ := le_jOrd j Ordinal.omega0 hω
  rcases hge.eq_or_lt with heq | hlt
  · exact heq.symm
  · have hWmem : W.val ∈ (j W).val := by
      rw [hjWeq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 hlt
    rcases hpred W hWmem with h0 | ⟨u, hu, hmax⟩
    · have hmem : (0 : Ordinal.{0}).toZFSet ∈ W.val :=
        Ordinal.toZFSet_mem_toZFSet_iff.2 Ordinal.omega0_pos
      rw [h0] at hmem
      exact (ZFSet.notMem_empty _ hmem).elim
    · rcases Ordinal.mem_toZFSet_iff.1 hu with ⟨α, hα, hueq⟩
      rcases Ordinal.lt_omega0.1 hα with ⟨k, rfl⟩
      let v : VSet lam := ⟨((k + 1 : ℕ) : Ordinal.{0}).toZFSet,
        by simpa using (Ordinal.natCast_lt_omega0 (k + 1)).trans hω⟩
      have hv : v.val ∈ W.val := Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 (k + 1))
      rcases hmax v hv with hveq | hvlt
      · have := congrArg (fun z : VSet lam => z.val.rank) hveq
        simp only [v, Ordinal.rank_toZFSet] at this
        have hku : u.val.rank = (k : Ordinal.{0}) := by rw [← hueq, Ordinal.rank_toZFSet]
        rw [hku] at this
        have hlt' : (k : Ordinal.{0}) < ((k + 1 : ℕ) : Ordinal.{0}) := by
          exact_mod_cast Nat.lt_succ_self k
        exact (hlt'.ne' this).elim
      · rw [← hueq, Ordinal.toZFSet_mem_toZFSet_iff] at hvlt
        have hlt' : (k : Ordinal.{0}) < ((k + 1 : ℕ) : Ordinal.{0}) := by
          exact_mod_cast Nat.lt_succ_self k
        exact (hlt'.asymm hvlt).elim

lemma jOrd_add_one {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (α : Ordinal.{0}) (hα : α < lam) :
    jOrd j (α + 1) (hlam.add_one_lt hα) = jOrd j α hα + 1 := by
  let a : VSet lam := ⟨α.toZFSet, by simpa using hα⟩
  let a1 : VSet lam := ⟨(α + 1).toZFSet, by simpa using hlam.add_one_lt hα⟩
  have hins : a1.val = insert a.val a.val := Ordinal.toZFSet_add_one α
  have hjins : (j a1).val = insert (j a).val (j a).val :=
    (FO_insert (lam := lam) (α := Bool) true false false).map j (x := fun b => cond b a1 a) hins
  have h1 : (j a1).val = (jOrd j (α + 1) (hlam.add_one_lt hα)).toZFSet :=
    j_toZFSet j (α + 1) (hlam.add_one_lt hα)
  have h2 : (j a).val = (jOrd j α hα).toZFSet := j_toZFSet j α hα
  rw [h1, h2, ← Ordinal.toZFSet_add_one] at hjins
  exact Ordinal.toZFSet_injective hjins

lemma crit_isSuccLimit {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (hω : Ordinal.omega0 < lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) :
    Order.IsSuccLimit (crit j) := by
  have hge : Ordinal.omega0 ≤ crit j := by
    apply le_csInf
    · rcases exists_moved_ord hlam j hne with ⟨α, hα, h⟩
      exact ⟨α, hα, h⟩
    · rintro α ⟨hα, hmove⟩
      by_contra hlt
      push Not at hlt
      have hfix : j ⟨α.toZFSet, by simpa using hα⟩ = ⟨α.toZFSet, by simpa using hα⟩ :=
        map_eq_of_rank_lt_omega0 j _ (by simpa using hlt)
      exact hmove (by unfold jOrd; rw [hfix]; simp)
  have hneω : crit j ≠ Ordinal.omega0 := by
    intro heq
    have := (crit_lt_jOrd_crit hlam j hne).ne'
    have hcongr : ∀ {a b : Ordinal.{0}} (ha : a < lam) (hb : b < lam), a = b →
        jOrd j a ha = jOrd j b hb := by rintro a _ _ _ rfl; rfl
    have h1 := hcongr (crit_lt hlam j hne) hω heq
    rw [j_omega0 hω j, ← heq] at h1
    exact this h1
  have hpos : 0 < crit j := Ordinal.omega0_pos.trans_le hge
  refine (Order.isSuccLimit_iff _).2 ⟨not_isMin_iff.2 ⟨0, hpos⟩, fun β hcov => ?_⟩
  have hβlt : β < crit j := hcov.lt
  have hβlam : β < lam := hβlt.trans (crit_lt hlam j hne)
  have hβ1 : β + 1 = crit j := by
    rw [← Order.succ_eq_add_one]
    exact hcov.succ_eq
  have hfixβ : jOrd j β hβlam = β := jOrd_eq_of_lt_crit j hβlam hβlt
  have hfixβ1 : jOrd j (β + 1) (hlam.add_one_lt hβlam) = β + 1 := by
    rw [jOrd_add_one hlam j β hβlam, hfixβ]
  have hcongr : ∀ {a b : Ordinal.{0}} (ha : a < lam) (hb : b < lam), a = b →
      jOrd j a ha = jOrd j b hb := by rintro a _ _ _ rfl; rfl
  have h1 := hcongr (hlam.add_one_lt hβlam) (crit_lt hlam j hne) hβ1
  rw [hfixβ1, hβ1] at h1
  exact (crit_lt_jOrd_crit hlam j hne).ne h1

/-- First-order predicate asserting `b` is a von Neumann cardinal (initial ordinal) in `VSet lam`. -/
def IsInitOrd {lam : Ordinal.{0}} (b : VSet lam) : Prop :=
  b.val.IsOrdinal ∧
  ∀ a : VSet lam, a.val ∈ b.val →
    ∀ G : VSet lam,
      (∀ x y₁ y₂ : VSet lam,
        ZFSet.pair x.val y₁.val ∈ G.val → ZFSet.pair x.val y₂.val ∈ G.val → y₁ = y₂) →
      (∀ x : VSet lam, x.val ∈ a.val → ∃ y : VSet lam, y.val ∈ b.val ∧ ZFSet.pair x.val y.val ∈ G.val) →
      ¬ (∀ y : VSet lam, y.val ∈ b.val →
        ∃ x : VSet lam, x.val ∈ a.val ∧ ZFSet.pair x.val y.val ∈ G.val)

lemma FO_isInitOrd {lam : Ordinal.{0}} {α : Type*} (b : α) :
    FO (fun x : α → VSet lam => IsInitOrd (x b)) := by
  have htot := FO.forall_ (FO.imp
    (FO.mem (lam := lam) (α := Option (Option (Option α))) none (some (some none)))
    (FO.exists_ ((FO.mem none (some (some (some (some b))))).and
      (FO_pairMem (some none) none (some (some none))))))
  have h0 := (FO_isOrdinal (lam := lam) b).and
    (FO.forall_ (FO.imp (FO.mem none (some b))
      (FO.forall_ (FO.imp (FO_isFunc none) (FO.imp htot
        (FO.not (FO_isSurj none (some none) (some (some b)))))))))
  exact h0.congr fun x => by simp only [IsInitOrd, Option.elim'_none, Option.elim'_some]

lemma crit_isInitOrd {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) :
    IsInitOrd ⟨(crit j).toZFSet, by simpa using crit_lt hlam j hne⟩ := by
  let κ := crit j
  have hκ : κ < lam := crit_lt hlam j hne
  let K : VSet lam := ⟨κ.toZFSet, by simpa using hκ⟩
  refine ⟨ZFSet.isOrdinal_toZFSet κ, fun a ha G hfunc htot hsurj => ?_⟩
  have ha_rank : a.val.rank < κ := by
    have := ZFSet.rank_lt_of_mem ha
    simpa [K] using this
  have hja : j a = a := map_eq_of_rank_lt_crit hlam j ha_rank
  have hjfunc : ∀ x y₁ y₂ : VSet lam,
      ZFSet.pair x.val y₁.val ∈ (j G).val → ZFSet.pair x.val y₂.val ∈ (j G).val → y₁ = y₂ :=
    (FO_isFunc (lam := lam) (α := Unit) ()).map j (x := fun _ => G) hfunc
  have hjsurj : ∀ y : VSet lam, y.val ∈ (j K).val →
      ∃ x : VSet lam, x.val ∈ (j a).val ∧ ZFSet.pair x.val y.val ∈ (j G).val :=
    (FO_isSurj (lam := lam) (α := Fin 3) 0 1 2).map j (x := ![G, a, K]) hsurj
  have hKmem : K.val ∈ (j K).val := by
    rw [j_toZFSet j κ hκ]
    exact Ordinal.toZFSet_mem_toZFSet_iff.2 (crit_lt_jOrd_crit hlam j hne)
  obtain ⟨x, hx, hpair1⟩ := hjsurj K hKmem
  rw [hja] at hx
  have hx_rank : x.val.rank < κ := (ZFSet.rank_lt_of_mem hx).trans ha_rank
  have hjx : j x = x := map_eq_of_rank_lt_crit hlam j hx_rank
  obtain ⟨y, hyK, hpair0⟩ := htot x hx
  have hy_rank : y.val.rank < κ := by
    have := ZFSet.rank_lt_of_mem hyK
    simpa [K] using this
  have hjy : j y = y := map_eq_of_rank_lt_crit hlam j hy_rank
  have hpair2 : ZFSet.pair x.val y.val ∈ (j G).val := by
    have h := (FO_pairMem (lam := lam) (α := Fin 3) 0 1 2).map j (x := ![x, y, G]) hpair0
    simpa [hjx, hjy] using h
  have hyK_eq : y = K := hjfunc x y K hpair2 hpair1
  rw [hyK_eq] at hyK
  exact ZFSet.mem_irrefl _ hyK

lemma isSuccLimit_of_FO_isLimitOrd {lam : Ordinal.{0}} {γ : Ordinal.{0}} (hγ : γ < lam)
    (hlim : (γ.toZFSet.IsOrdinal ∧ γ.toZFSet ≠ ∅ ∧
      ∀ y : VSet lam, y.val ∈ γ.toZFSet → ∃ z : VSet lam, z.val ∈ γ.toZFSet ∧ y.val ∈ z.val)) :
    Order.IsSuccLimit γ := by
  have hne0 : γ ≠ 0 := by
    intro h0
    rw [h0, Ordinal.toZFSet_zero] at hlim
    exact hlim.2.1 rfl
  refine (Order.isSuccLimit_iff _).2 ⟨not_isMin_iff.2 ⟨0, pos_iff_ne_zero.2 hne0⟩, fun β hcov => ?_⟩
  have hβlt : β < γ := hcov.lt
  obtain ⟨z, hzγ, hβz⟩ := hlim.2.2 ⟨β.toZFSet, by simpa using hβlt.trans hγ⟩
    (Ordinal.toZFSet_mem_toZFSet_iff.2 hβlt)
  rcases Ordinal.mem_toZFSet_iff.1 hzγ with ⟨δ, hδγ, hzeq⟩
  rw [← hzeq, Ordinal.toZFSet_mem_toZFSet_iff] at hβz
  exact hcov.2 hβz hδγ

lemma FO_isLimitOrd_of_isSuccLimit {lam : Ordinal.{0}} {γ : Ordinal.{0}} (hγ : γ < lam)
    (hlim : Order.IsSuccLimit γ) :
    γ.toZFSet.IsOrdinal ∧ γ.toZFSet ≠ ∅ ∧
      ∀ y : VSet lam, y.val ∈ γ.toZFSet → ∃ z : VSet lam, z.val ∈ γ.toZFSet ∧ y.val ∈ z.val := by
  refine ⟨ZFSet.isOrdinal_toZFSet γ, ?_, ?_⟩
  · intro h0
    have hmem : (0 : Ordinal.{0}).toZFSet ∈ γ.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.2 hlim.bot_lt
    rw [h0] at hmem
    exact ZFSet.notMem_empty _ hmem
  · intro y hy
    rcases Ordinal.mem_toZFSet_iff.1 hy with ⟨β, hβγ, hyeq⟩
    have hβ1 : β + 1 < γ := hlim.add_one_lt hβγ
    refine ⟨⟨(β + 1).toZFSet, by simpa using hβ1.trans hγ⟩,
      Ordinal.toZFSet_mem_toZFSet_iff.2 hβ1, ?_⟩
    rw [← hyeq, Ordinal.toZFSet_mem_toZFSet_iff]
    exact Order.lt_succ β

lemma card_ord_eq_of_isInitOrd {lam : Ordinal.{0}} {γ : Ordinal.{0}} (hγ : γ < lam)
    (hlim : Order.IsSuccLimit γ)
    (hinit : IsInitOrd ⟨γ.toZFSet, by simpa using hγ⟩) :
    γ.card.ord = γ := by
  apply le_antisymm (Cardinal.ord_card_le γ)
  by_contra hlt
  push Not at hlt
  let α := γ.card.ord
  have hα : α < γ := hlt
  have hcard : α.card = γ.card := Cardinal.card_ord γ.card
  have hmk : Cardinal.mk α.toZFSet = Cardinal.mk γ.toZFSet := by
    rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort,
      Ordinal.card_toZFSet, Ordinal.card_toZFSet, hcard]
  obtain ⟨e⟩ := Cardinal.eq.1 hmk
  let Gset : ZFSet.{0} := ZFSet.range (fun x : α.toZFSet => ZFSet.pair x.1 (e x).1)
  have hGrank : Gset.rank ≤ γ := by
    rw [ZFSet.rank_range]
    apply Ordinal.iSup_le
    intro x
    have hx : x.1.rank < γ := (ZFSet.rank_lt_of_mem x.2).trans (by simpa using hα)
    have hex : (e x).1.rank < γ := by
      have := ZFSet.rank_lt_of_mem (e x).2
      simpa using this
    exact (rank_kuratowski_pair_lt hlim hx hex).succ_le
  let G : VSet lam := ⟨Gset, hGrank.trans_lt hγ⟩
  let a : VSet lam := ⟨α.toZFSet, by simpa using hα.trans hγ⟩
  have hfunc : ∀ x y₁ y₂ : VSet lam,
      ZFSet.pair x.val y₁.val ∈ G.val → ZFSet.pair x.val y₂.val ∈ G.val → y₁ = y₂ := by
    intro x y₁ y₂ h1 h2
    rcases ZFSet.mem_range.1 h1 with ⟨u₁, hu₁⟩
    rcases ZFSet.mem_range.1 h2 with ⟨u₂, hu₂⟩
    rw [ZFSet.pair_inj] at hu₁ hu₂
    have hu : u₁ = u₂ := Subtype.ext (hu₁.1.trans hu₂.1.symm)
    exact Subtype.ext (hu₁.2.symm.trans (by rw [hu]; exact hu₂.2))
  have htot : ∀ x : VSet lam, x.val ∈ a.val →
      ∃ y : VSet lam, y.val ∈ γ.toZFSet ∧ ZFSet.pair x.val y.val ∈ G.val := by
    intro x hx
    let u : α.toZFSet := ⟨x.val, hx⟩
    refine ⟨⟨(e u).1, (ZFSet.rank_lt_of_mem (e u).2).trans (by simpa using hγ)⟩, (e u).2, ?_⟩
    exact ZFSet.mem_range.2 ⟨u, rfl⟩
  have hsurj : ∀ y : VSet lam, y.val ∈ γ.toZFSet →
      ∃ x : VSet lam, x.val ∈ a.val ∧ ZFSet.pair x.val y.val ∈ G.val := by
    intro y hy
    let v : γ.toZFSet := ⟨y.val, hy⟩
    let u := e.symm v
    refine ⟨⟨u.1, (ZFSet.rank_lt_of_mem u.2).trans (by simpa using hα.trans hγ)⟩, u.2, ?_⟩
    exact ZFSet.mem_range.2 ⟨u, by simp [u, v]⟩
  exact hinit.2 a (Ordinal.toZFSet_mem_toZFSet_iff.2 hα) G hfunc htot hsurj

lemma critSeq_isInitOrd_and_limit {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (hω : Ordinal.omega0 < lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) (n : ℕ) :
    Order.IsSuccLimit (critSeq hlam j hne n).1 ∧
    IsInitOrd ⟨(critSeq hlam j hne n).1.toZFSet, by simpa using (critSeq hlam j hne n).2⟩ := by
  induction n with
  | zero =>
    exact ⟨crit_isSuccLimit hlam hω j hne, crit_isInitOrd hlam j hne⟩
  | succ n ih =>
    let κn := (critSeq hlam j hne n).1
    have hκn : κn < lam := (critSeq hlam j hne n).2
    let Kn : VSet lam := ⟨κn.toZFSet, by simpa using hκn⟩
    have hjKn : j Kn = ⟨(critSeq hlam j hne (n + 1)).1.toZFSet,
        by simpa using (critSeq hlam j hne (n + 1)).2⟩ :=
      Subtype.ext (j_toZFSet j κn hκn)
    have hlim' := (FO_isLimitOrd (lam := lam) (α := Unit) ()).map j (x := fun _ => Kn)
      (FO_isLimitOrd_of_isSuccLimit hκn ih.1)
    have hinit' := (FO_isInitOrd (lam := lam) (α := Unit) ()).map j (x := fun _ => Kn) ih.2
    rw [show (j ∘ fun _ : Unit => Kn) () = j Kn from rfl, hjKn] at hlim' hinit'
    exact ⟨isSuccLimit_of_FO_isLimitOrd (critSeq hlam j hne (n + 1)).2 hlim', hinit'⟩

lemma critSeq_card_ord {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (hω : Ordinal.omega0 < lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) (n : ℕ) :
    (critSeq hlam j hne n).1.card.ord = (critSeq hlam j hne n).1 := by
  have h := critSeq_isInitOrd_and_limit hlam hω j hne n
  exact card_ord_eq_of_isInitOrd (critSeq hlam j hne n).2 h.1 h.2

lemma sup_critSeq_card_ord {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (hω : Ordinal.omega0 < lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) :
    let lam0 := ⨆ n : ℕ, (critSeq hlam j hne n).1
    lam0.card.ord = lam0 ∧ Order.IsSuccLimit lam0 := by
  intro lam0
  have hcard : lam0.card.ord = lam0 := by
    apply le_antisymm (Cardinal.ord_card_le lam0)
    apply Ordinal.iSup_le
    intro n
    rw [← critSeq_card_ord hlam hω j hne n]
    exact Cardinal.ord_le_ord.2 (Ordinal.card_le_card (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) n))
  have hlim : Order.IsSuccLimit lam0 := by
    have hpos : 0 < lam0 :=
      (crit_isSuccLimit hlam hω j hne).bot_lt.trans_le
        (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) 0)
    refine (Order.isSuccLimit_iff _).2 ⟨not_isMin_iff.2 ⟨0, hpos⟩, fun β hcov => ?_⟩
    have hβlt : β < lam0 := hcov.lt
    rcases Ordinal.lt_iSup_iff.1 hβlt with ⟨n, hn⟩
    have h1 : β < (critSeq hlam j hne (n + 1)).1 :=
      hn.trans (critSeq_strictMono hlam j hne (Nat.lt_succ_self n))
    have h2 : (critSeq hlam j hne (n + 1)).1 < lam0 :=
      (critSeq_strictMono hlam j hne (Nat.lt_succ_self (n + 1))).trans_le
        (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) (n + 2))
    exact hcov.2 h1 h2
  exact ⟨hcard, hlim⟩

lemma jOrd_sup_critSeq {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (hω : Ordinal.omega0 < lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x)
    (hlt : (⨆ n : ℕ, (critSeq hlam j hne n).1) < lam) :
    jOrd j (⨆ n : ℕ, (critSeq hlam j hne n).1) hlt = ⨆ n : ℕ, (critSeq hlam j hne n).1 := by
  let lam0 := ⨆ n : ℕ, (critSeq hlam j hne n).1
  have hlim0 : Order.IsSuccLimit lam0 := (sup_critSeq_card_ord hlam hω j hne).2
  let Kset : ZFSet.{0} := ZFSet.range (fun n : ℕ =>
    ZFSet.pair ((n : Ordinal.{0}).toZFSet) ((critSeq hlam j hne n).1.toZFSet))
  have hKrank : Kset.rank ≤ lam0 := by
    rw [ZFSet.rank_range]
    apply Ordinal.iSup_le
    intro n
    have h1 : ((n : Ordinal.{0}).toZFSet).rank < lam0 := by
      rw [Ordinal.rank_toZFSet]
      have hωlt : Ordinal.omega0 < lam0 := by
        have hκ0 := (crit_isSuccLimit hlam hω j hne)
        have hωle : Ordinal.omega0 ≤ (critSeq hlam j hne 0).1 := by
          apply le_csInf
          · rcases exists_moved_ord hlam j hne with ⟨α, hα, h⟩; exact ⟨α, hα, h⟩
          · rintro α ⟨hα, hmove⟩
            by_contra hlt'
            push Not at hlt'
            have hfix := map_eq_of_rank_lt_omega0 j ⟨α.toZFSet, by simpa using hα⟩ (by simpa using hlt')
            exact hmove (by unfold jOrd; rw [hfix]; simp)
        exact hωle.trans_lt ((critSeq_strictMono hlam j hne (Nat.lt_succ_self 0)).trans_le
          (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) 1))
      exact (Ordinal.natCast_lt_omega0 n).trans hωlt
    have h2 : ((critSeq hlam j hne n).1.toZFSet).rank < lam0 := by
      rw [Ordinal.rank_toZFSet]
      exact (critSeq_strictMono hlam j hne (Nat.lt_succ_self n)).trans_le
        (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) (n + 1))
    exact (rank_kuratowski_pair_lt hlim0 h1 h2).succ_le
  let K : VSet lam := ⟨Kset, hKrank.trans_lt hlt⟩
  let W : VSet lam := ⟨Ordinal.omega0.toZFSet, by simpa using hω⟩
  let L : VSet lam := ⟨lam0.toZFSet, by simpa using hlt⟩
  have hfo : FO (fun v : Fin 3 → VSet lam =>
      (∀ a b c : VSet lam, ZFSet.pair a.val b.val ∈ (v 0).val →
        ZFSet.pair a.val c.val ∈ (v 0).val → b = c) ∧
      (∀ z : VSet lam, z.val ∈ (v 2).val ↔
        ∃ m : VSet lam, m.val ∈ (v 1).val ∧
          ∃ y : VSet lam, ZFSet.pair m.val y.val ∈ (v 0).val ∧ z.val ∈ y.val)) := by
    have h0 := (FO_isFunc (lam := lam) (α := Fin 3) 0).and
      (FO.forall_ (FO.iff (FO.mem none (some 2))
        (FO.exists_ ((FO.mem none (some (some 1))).and
          (FO.exists_ ((FO_pairMem (some none) none (some (some (some 0)))).and
            (FO.mem (some (some none)) none)))))))
    exact h0.congr fun v => by simp only [Option.elim'_none, Option.elim'_some]
  have hholds : (∀ a b c : VSet lam, ZFSet.pair a.val b.val ∈ K.val →
        ZFSet.pair a.val c.val ∈ K.val → b = c) ∧
      (∀ z : VSet lam, z.val ∈ L.val ↔
        ∃ m : VSet lam, m.val ∈ W.val ∧
          ∃ y : VSet lam, ZFSet.pair m.val y.val ∈ K.val ∧ z.val ∈ y.val) := by
    refine ⟨?_, ?_⟩
    · intro a b c h1 h2
      rcases ZFSet.mem_range.1 h1 with ⟨n₁, hn₁⟩
      rcases ZFSet.mem_range.1 h2 with ⟨n₂, hn₂⟩
      rw [ZFSet.pair_inj] at hn₁ hn₂
      have heq : n₁ = n₂ := by
        have := Ordinal.toZFSet_injective (hn₁.1.trans hn₂.1.symm)
        exact_mod_cast this
      exact Subtype.ext (hn₁.2.symm.trans (by rw [heq]; exact hn₂.2))
    · intro z
      constructor
      · intro hz
        rcases Ordinal.mem_toZFSet_iff.1 hz with ⟨α, hα, hzeq⟩
        rcases Ordinal.lt_iSup_iff.1 hα with ⟨n, hn⟩
        refine ⟨⟨(n : Ordinal.{0}).toZFSet, by simpa using (Ordinal.natCast_lt_omega0 n).trans hω⟩,
          Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 n),
          ⟨(critSeq hlam j hne n).1.toZFSet, by simpa using (critSeq hlam j hne n).2⟩,
          ZFSet.mem_range.2 ⟨n, rfl⟩, ?_⟩
        rw [← hzeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 hn
      · rintro ⟨m, _, y, hmy, hzy⟩
        rcases ZFSet.mem_range.1 hmy with ⟨n, hn⟩
        rw [ZFSet.pair_inj] at hn
        rw [← hn.2] at hzy
        rcases Ordinal.mem_toZFSet_iff.1 hzy with ⟨α, hα, hzeq⟩
        rw [← hzeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 (hα.trans_le (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) n))
  have hmapped := hfo.map j (x := ![K, W, L]) hholds
  rcases hmapped with ⟨hjfunc, hjun⟩
  have hjW : j W = W := Subtype.ext ((j_toZFSet j Ordinal.omega0 hω).trans (by rw [j_omega0 hω j]))
  have hjpair : ∀ n : ℕ,
      ZFSet.pair ((n : Ordinal.{0}).toZFSet) ((critSeq hlam j hne (n + 1)).1.toZFSet) ∈ (j K).val := by
    intro n
    let mn : VSet lam := ⟨(n : Ordinal.{0}).toZFSet, by simpa using (Ordinal.natCast_lt_omega0 n).trans hω⟩
    let kn : VSet lam := ⟨(critSeq hlam j hne n).1.toZFSet, by simpa using (critSeq hlam j hne n).2⟩
    have hmn : j mn = mn := map_eq_of_rank_lt_omega0 j mn (by simp [mn, Ordinal.natCast_lt_omega0])
    have hkn : (j kn).val = (critSeq hlam j hne (n + 1)).1.toZFSet :=
      j_toZFSet j (critSeq hlam j hne n).1 (critSeq hlam j hne n).2
    have hmem : ZFSet.pair mn.val kn.val ∈ K.val := ZFSet.mem_range.2 ⟨n, rfl⟩
    have hjmem := (FO_pairMem (lam := lam) (α := Fin 3) 0 1 2).map j (x := ![mn, kn, K]) hmem
    simpa [hmn, hkn, mn] using hjmem
  have hjL : (j L).val = L.val := by
    ext z
    constructor
    · intro hz
      have h1 := (hjun ⟨z, vset_mem_rank hz⟩).1 hz
      rcases h1 with ⟨m, hmW, y, hmy, hzy⟩
      rw [show (j ∘ ![K, W, L]) 1 = j W from rfl, hjW] at hmW
      rcases Ordinal.mem_toZFSet_iff.1 hmW with ⟨α, hα, hmeq⟩
      rcases Ordinal.lt_omega0.1 hα with ⟨n, rfl⟩
      have hy_eq : y = ⟨(critSeq hlam j hne (n + 1)).1.toZFSet,
          by simpa using (critSeq hlam j hne (n + 1)).2⟩ := by
        apply hjfunc m y _ hmy
        rw [← hmeq]
        exact hjpair n
      rw [hy_eq] at hzy
      rcases Ordinal.mem_toZFSet_iff.1 hzy with ⟨β, hβ, hzeq⟩
      change β.toZFSet = z at hzeq
      rw [← hzeq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2
        (hβ.trans_le (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) (n + 1)))
    · intro hz
      have hzlam : z.rank < lam := (ZFSet.rank_lt_of_mem hz).trans (by simpa [L] using hlt)
      refine (hjun ⟨z, hzlam⟩).2 ?_
      rcases Ordinal.mem_toZFSet_iff.1 hz with ⟨β, hβ, hzeq⟩
      rcases Ordinal.lt_iSup_iff.1 hβ with ⟨n, hn⟩
      refine ⟨⟨(n : Ordinal.{0}).toZFSet, by simpa using (Ordinal.natCast_lt_omega0 n).trans hω⟩, ?_,
        ⟨(critSeq hlam j hne (n + 1)).1.toZFSet, by simpa using (critSeq hlam j hne (n + 1)).2⟩,
        hjpair n, ?_⟩
      · rw [show (j ∘ ![K, W, L]) 1 = j W from rfl, hjW]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 (Ordinal.natCast_lt_omega0 n)
      · change z ∈ (critSeq hlam j hne (n + 1)).1.toZFSet
        rw [← hzeq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.2
          (hn.trans (critSeq_strictMono hlam j hne (Nat.lt_succ_self n)))
  unfold jOrd
  change (j L).val.rank = lam0
  rw [hjL]
  exact Ordinal.rank_toZFSet lam0

/-! #### Relativization of Formulas to `V_{lam0}` -/

def relativizeTerm {α : Type*} {n : ℕ} :
    setLang.Term (α ⊕ Fin n) → setLang.Term (Option α ⊕ Fin n) :=
  Term.relabel (Sum.map some id)

def relativize {α : Type*} : ∀ {n : ℕ},
    setLang.BoundedFormula α n → setLang.BoundedFormula (Option α) n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (relativizeTerm t₁) (relativizeTerm t₂)
  | _, .rel R ts => .rel R (fun i => relativizeTerm (ts i))
  | _, .imp φ ψ => .imp (relativize φ) (relativize ψ)
  | n, .all φ =>
      .all (.imp
        (.rel SetRel.mem ![Term.var (Sum.inr (Fin.last n)), Term.var (Sum.inl none)])
        (relativize φ))

lemma realize_relativizeTerm {lam0 lam : Ordinal.{0}} (h : lam0 < lam) {α : Type*} {n : ℕ}
    (t : setLang.Term (α ⊕ Fin n)) (v : α → VSet lam0) (xs : Fin n → VSet lam0) :
    (relativizeTerm t).realize
      (Sum.elim
        (Option.elim' (⟨ZFSet.vonNeumann lam0, by rw [ZFSet.rank_vonNeumann]; exact h⟩ : VSet lam)
          ((fun x : VSet lam0 => (⟨x.1, x.2.trans h⟩ : VSet lam)) ∘ v))
        ((fun x : VSet lam0 => (⟨x.1, x.2.trans h⟩ : VSet lam)) ∘ xs)) =
      (⟨(t.realize (Sum.elim v xs)).1, (t.realize (Sum.elim v xs)).2.trans h⟩ : VSet lam) := by
  cases t with
  | var u =>
    rcases u with a | i <;> rfl
  | func f _ => exact Empty.elim f

lemma realize_relativize {lam0 lam : Ordinal.{0}} (h : lam0 < lam) {α : Type*} {n : ℕ}
    (φ : setLang.BoundedFormula α n) (v : α → VSet lam0) (xs : Fin n → VSet lam0) :
    (relativize φ).Realize
      (Option.elim' (⟨ZFSet.vonNeumann lam0, by rw [ZFSet.rank_vonNeumann]; exact h⟩ : VSet lam)
        ((fun x : VSet lam0 => (⟨x.1, x.2.trans h⟩ : VSet lam)) ∘ v))
      ((fun x : VSet lam0 => (⟨x.1, x.2.trans h⟩ : VSet lam)) ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [relativize, BoundedFormula.Realize]
    rw [realize_relativizeTerm h, realize_relativizeTerm h]
    simp [Subtype.ext_iff]
  | rel R ts =>
    cases R
    simp only [relativize, BoundedFormula.Realize, Structure.RelMap]
    rw [realize_relativizeTerm h, realize_relativizeTerm h]
  | imp φ ψ ihφ ihψ =>
    simp only [relativize, BoundedFormula.Realize]
    exact imp_congr (ihφ xs) (ihψ xs)
  | @all n φ ih =>
    simp only [relativize, BoundedFormula.realize_all, BoundedFormula.Realize, Structure.RelMap]
    constructor
    · intro H b
      have hbmem : b.val ∈ ZFSet.vonNeumann lam0 := ZFSet.mem_vonNeumann.2 b.2
      have h1 := H ⟨b.1, b.2.trans h⟩ (by simpa [Fin.snoc_last] using hbmem)
      rw [← Fin.comp_snoc] at h1
      exact (ih (Fin.snoc xs b)).1 h1
    · intro H a ha
      have ha' : a.val ∈ ZFSet.vonNeumann lam0 := by simpa [Fin.snoc_last] using ha
      have harank : a.val.rank < lam0 := ZFSet.mem_vonNeumann.1 ha'
      let b : VSet lam0 := ⟨a.val, harank⟩
      have hba : (⟨b.1, b.2.trans h⟩ : VSet lam) = a := Subtype.ext rfl
      rw [← hba, ← Fin.comp_snoc]
      exact (ih (Fin.snoc xs b)).2 (H b)

lemma exists_cofinal_embedding {c : Cardinal.{0}}
    (j : VSet c.ord ↪ₑ[setLang] VSet c.ord) (hne : ∃ x, j x ≠ x) :
    ∃ (c' : Cardinal.{0}) (hlim : Order.IsSuccLimit c'.ord)
      (j₀ : VSet c'.ord ↪ₑ[setLang] VSet c'.ord) (hne₀ : ∃ x, j₀ x ≠ x),
      (⨆ n : ℕ, (critSeq hlim j₀ hne₀ n).1) = c'.ord := by
  obtain ⟨hω, hlam⟩ := omega0_lt_of_nontrivial j hne
  let lam0 := ⨆ n : ℕ, (critSeq hlam j hne n).1
  obtain ⟨hcard0, hlim0⟩ := sup_critSeq_card_ord hlam hω j hne
  have hle : lam0 ≤ c.ord := Ordinal.iSup_le fun n => (critSeq hlam j hne n).2.le
  rcases hle.eq_or_lt with heq | hlt
  · refine ⟨c, hlam, j, hne, heq⟩
  · have hjlam0 : jOrd j lam0 hlt = lam0 := jOrd_sup_critSeq hlam hω j hne hlt
    let incl : VSet lam0 → VSet c.ord := fun x => ⟨x.1, x.2.trans hlt⟩
    let V0 : VSet c.ord := ⟨ZFSet.vonNeumann lam0, by rw [ZFSet.rank_vonNeumann]; exact hlt⟩
    have hjV0 : j V0 = V0 := Subtype.ext ((j_vonNeumann hlam j lam0 hlt).trans (by rw [hjlam0]))
    have hmap_lt : ∀ x : VSet lam0, (j (incl x)).val.rank < lam0 := by
      intro x
      rw [rank_j hlam j (incl x), ← hjlam0]
      exact (jOrd_lt_jOrd_iff j (incl x).2 hlt).2 x.2
    let j₀ : VSet lam0 ↪ₑ[setLang] VSet lam0 :=
      { toFun := fun x => ⟨(j (incl x)).val, hmap_lt x⟩
        map_formula' := by
          intro n φ x
          rw [Formula.Realize, Formula.Realize]
          have h1 := (realize_relativize hlt φ x default).symm
          have h2 := (realize_relativize hlt φ ((fun y => ⟨(j (incl y)).val, hmap_lt y⟩) ∘ x) default).symm
          rw [h1, h2]
          have hcomp : Option.elim' V0 (incl ∘ ((fun y => ⟨(j (incl y)).val, hmap_lt y⟩) ∘ x)) =
              j ∘ Option.elim' V0 (incl ∘ x) := by
            funext u; cases u with
            | none => exact hjV0.symm
            | some i => rfl
          have hdef : (incl ∘ (default : Fin 0 → VSet lam0)) = j ∘ (incl ∘ default) := by
            funext i; exact i.elim0
          rw [hcomp]
          have hmap := j.map_boundedFormula (relativize φ) (Option.elim' V0 (incl ∘ x)) (incl ∘ default)
          rwa [← hdef] at hmap }
    have hne₀ : ∃ x, j₀ x ≠ x := by
      let κ := crit j
      have hκlam0 : κ < lam0 :=
        (critSeq_strictMono hlam j hne (Nat.lt_succ_self 0)).trans_le
          (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) 1)
      refine ⟨⟨κ.toZFSet, by simpa using hκlam0⟩, ?_⟩
      intro heq
      have hrank := congrArg (fun z : VSet lam0 => z.val.rank) heq
      have h1 : jOrd j κ (crit_lt hlam j hne) = κ := hrank.trans (Ordinal.rank_toZFSet κ)
      exact (crit_lt_jOrd_crit hlam j hne).ne' h1
    have hjOrd_eq : ∀ (α : Ordinal.{0}) (hα : α < lam0),
        jOrd j₀ α hα = jOrd j α (hα.trans hlt) := fun _ _ => rfl
    have hcrit_eq : crit j₀ = crit j := by
      apply le_antisymm
      · apply csInf_le (OrderBot.bddBelow _)
        have hκlam0 : crit j < lam0 :=
          (critSeq_strictMono hlam j hne (Nat.lt_succ_self 0)).trans_le
            (Ordinal.le_iSup (fun k => (critSeq hlam j hne k).1) 1)
        refine ⟨hκlam0, ?_⟩
        rw [hjOrd_eq]
        exact (crit_lt_jOrd_crit hlam j hne).ne'
      · apply le_csInf
        · rcases exists_moved_ord hlim0 j₀ hne₀ with ⟨α, hα, h⟩; exact ⟨α, hα, h⟩
        · rintro α ⟨hα, hmove⟩
          apply csInf_le (OrderBot.bddBelow _)
          exact ⟨hα.trans hlt, by rwa [← hjOrd_eq α hα]⟩
    have hseq_eq : ∀ n, (critSeq hlim0 j₀ hne₀ n).1 = (critSeq hlam j hne n).1 := by
      intro n
      induction n with
      | zero => exact hcrit_eq
      | succ n ih =>
        change jOrd j₀ (critSeq hlim0 j₀ hne₀ n).1 (critSeq hlim0 j₀ hne₀ n).2 =
          jOrd j (critSeq hlam j hne n).1 (critSeq hlam j hne n).2
        rw [hjOrd_eq]
        have hcongr : ∀ {a b : Ordinal.{0}} (ha : a < c.ord) (hb : b < c.ord), a = b →
            jOrd j a ha = jOrd j b hb := by rintro a _ _ _ rfl; rfl
        exact hcongr _ _ ih
    refine ⟨lam0.card, ?_⟩
    rw [hcard0]
    refine ⟨hlim0, j₀, hne₀, ?_⟩
    simp_rw [hseq_eq]

/-! #### Diagonal Fusion for Cofinal Critical Sequences -/

def sq : ℕ → UnaryTerm
  | 0 => .var
  | r + 1 => .ap (sq r) (sq r)

def termSubst : UnaryTerm → UnaryTerm → UnaryTerm
  | .var, v => v
  | .ap a b, v => .ap (termSubst a v) (termSubst b v)
  | .comp a b, v => .comp (termSubst a v) (termSubst b v)

lemma evalE_termSubst {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (u v : UnaryTerm) (k : VSet lam ↪ₑ[setLang] VSet lam) :
    evalE hlam (termSubst u v) k = evalE hlam u (evalE hlam v k) := by
  induction u with
  | var => rfl
  | ap a b iha ihb => simp only [termSubst, evalE, iha, ihb]
  | comp a b iha ihb => simp only [termSubst, evalE, iha, ihb]

lemma sq_crit_and_shift {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) (r : ℕ) :
    (∃ x, evalE hlam (sq r) j x ≠ x) ∧
    crit (evalE hlam (sq r) j) = (critSeq hlam j hne r).1 ∧
    ∀ m : ℕ, r ≤ m →
      jOrd (evalE hlam (sq r) j) (critSeq hlam j hne m).1 (critSeq hlam j hne m).2 =
        (critSeq hlam j hne (m + 1)).1 := by
  induction r with
  | zero =>
    exact ⟨hne, rfl, fun _ _ => rfl⟩
  | succ r ih =>
    rcases ih with ⟨ihne, ihcrit, ihshift⟩
    let kr := evalE hlam (sq r) j
    have hne' : ∃ x, elementaryApp hlam kr kr x ≠ x := nontrivial_elementaryApp hlam kr kr ihne
    refine ⟨hne', ?_, ?_⟩
    · rw [show evalE hlam (sq (r + 1)) j = elementaryApp hlam kr kr from rfl]
      rw [crit_elementaryApp hlam kr kr ihne]
      have hcongr : ∀ {a b : Ordinal.{0}} (ha : a < lam) (hb : b < lam), a = b →
          jOrd kr a ha = jOrd kr b hb := by rintro a _ _ _ rfl; rfl
      rw [hcongr _ (critSeq hlam j hne r).2 ihcrit]
      exact ihshift r le_rfl
    · intro m hm
      rw [show evalE hlam (sq (r + 1)) j = elementaryApp hlam kr kr from rfl]
      cases m with
      | zero => omega
      | succ m' =>
        have hm' : r ≤ m' := by omega
        have h1 : (critSeq hlam j hne (m' + 1)).1 =
            jOrd kr (critSeq hlam j hne m').1 (critSeq hlam j hne m').2 :=
          (ihshift m' hm').symm
        have hcongr : ∀ {a b : Ordinal.{0}} (ha : a < lam) (hb : b < lam), a = b →
            jOrd (elementaryApp hlam kr kr) a ha = jOrd (elementaryApp hlam kr kr) b hb := by
          rintro a _ _ _ rfl; rfl
        rw [hcongr _ (jOrd_lt kr (critSeq hlam j hne m').1 (critSeq hlam j hne m').2) h1]
        rw [jOrd_elementaryApp_apply hlam kr kr (critSeq hlam j hne m').1 (critSeq hlam j hne m').2]
        have hcongr2 : ∀ {a b : Ordinal.{0}} (ha : a < lam) (hb : b < lam), a = b →
            jOrd kr a ha = jOrd kr b hb := by rintro a _ _ _ rfl; rfl
        rw [hcongr2 _ (critSeq hlam j hne (m' + 1)).2 (ihshift m' hm')]
        exact ihshift (m' + 1) (by omega)

def stepTerm (r : ℕ) : UnaryTerm := .ap (sq r) .var

noncomputable def stepT {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (r : ℕ) (k : VSet lam ↪ₑ[setLang] VSet lam) : VSet lam ↪ₑ[setLang] VSet lam :=
  evalE hlam (stepTerm r) k

lemma stepT_agreeOn {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j : VSet lam ↪ₑ[setLang] VSet lam) (hne : ∃ x, j x ≠ x) (k : ℕ) :
    AgreeOn (critSeq hlam j hne k).1 (stepT hlam (k + 1) j) j := by
  apply app_agreeOn_below_crit hlam (evalE hlam (sq (k + 1)) j) j (critSeq hlam j hne k).2
  rw [(sq_crit_and_shift hlam j hne (k + 1)).2.1]
  rfl

def chainTerm : List ℕ → UnaryTerm
  | [] => .var
  | r :: rs => termSubst (stepTerm r) (chainTerm rs)

noncomputable def chain {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (rs : List ℕ) (k : VSet lam ↪ₑ[setLang] VSet lam) : VSet lam ↪ₑ[setLang] VSet lam :=
  evalE hlam (chainTerm rs) k

lemma chain_nil {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (k : VSet lam ↪ₑ[setLang] VSet lam) : chain hlam [] k = k := rfl

lemma chain_cons {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (r : ℕ) (rs : List ℕ) (k : VSet lam ↪ₑ[setLang] VSet lam) :
    chain hlam (r :: rs) k = stepT hlam r (chain hlam rs k) :=
  evalE_termSubst hlam (stepTerm r) (chainTerm rs) k

lemma chain_append_singleton {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (rs : List ℕ) (r : ℕ) (k : VSet lam ↪ₑ[setLang] VSet lam) :
    chain hlam (rs ++ [r]) k = chain hlam rs (stepT hlam r k) := by
  induction rs with
  | nil => simp [chain_nil, chain_cons]
  | cons a l ih => simp [chain_cons, ih]

lemma exists_nextR {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j₀ : VSet lam ↪ₑ[setLang] VSet lam) (hne₀ : ∃ x, j₀ x ≠ x)
    (hcof : (⨆ n : ℕ, (critSeq hlam j₀ hne₀ n).1) = lam)
    (rs : List ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧
      ∀ n : ℕ, n ≤ rs.length →
        AgreeOn (critSeq hlam j₀ hne₀ (rs.length + 1)).1
          (chain hlam (rs.drop n) (stepT hlam r j₀))
          (chain hlam (rs.drop n) j₀) := by
  let α := (critSeq hlam j₀ hne₀ (rs.length + 1)).1
  have hα : α < lam := (critSeq hlam j₀ hne₀ (rs.length + 1)).2
  let mod : Fin (rs.length + 1) → Ordinal.{0} := fun i =>
    (termContinuous hlam (chainTerm (rs.drop i.1)) j₀ α hα).choose
  have hmod_lt : ∀ i : Fin (rs.length + 1), mod i < lam := fun i =>
    (termContinuous hlam (chainTerm (rs.drop i.1)) j₀ α hα).choose_spec.1
  have hmod_spec : ∀ i : Fin (rs.length + 1), ∀ j' : VSet lam ↪ₑ[setLang] VSet lam,
      AgreeOn (mod i) j' j₀ →
      AgreeOn α (chain hlam (rs.drop i.1) j') (chain hlam (rs.drop i.1) j₀) := fun i =>
    (termContinuous hlam (chainTerm (rs.drop i.1)) j₀ α hα).choose_spec.2
  let β := ⨆ i : Fin (rs.length + 1), mod i
  have hβ : β < lam := fin_iSup_lt hlam mod hmod_lt
  rw [← hcof] at hβ
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hβ
  refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), fun n hn => ?_⟩
  let i : Fin (rs.length + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  apply hmod_spec i (stepT hlam (k + 1) j₀)
  refine (stepT_agreeOn hlam j₀ hne₀ k).mono ?_
  exact (Ordinal.le_iSup mod i).trans hk.le

theorem cofinal_rootChain {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (j₀ : VSet lam ↪ₑ[setLang] VSet lam) (hne₀ : ∃ x, j₀ x ≠ x)
    (hcof : (⨆ n : ℕ, (critSeq hlam j₀ hne₀ n).1) = lam) :
    ∃ t : ℕ → UnaryTerm, RootChain lam t := by
  let nextR : List ℕ → ℕ := fun rs => (exists_nextR hlam j₀ hne₀ hcof rs).choose
  have hnextR_spec : ∀ rs, ∀ n ≤ rs.length,
      AgreeOn (critSeq hlam j₀ hne₀ (rs.length + 1)).1
        (chain hlam (rs.drop n) (stepT hlam (nextR rs) j₀))
        (chain hlam (rs.drop n) j₀) :=
    fun rs => (exists_nextR hlam j₀ hne₀ hcof rs).choose_spec.2
  let R : ℕ → List ℕ := fun m => Nat.rec [] (fun _ acc => acc ++ [nextR acc]) m
  have hR_len : ∀ m, (R m).length = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [R, ih]
  let r : ℕ → ℕ := fun n => nextR (R n)
  have hR_succ : ∀ m, R (m + 1) = R m ++ [r m] := fun _ => rfl
  have hR_drop_succ : ∀ m n, n ≤ m → (R (m + 1)).drop n = (R m).drop n ++ [r m] := by
    intro m n hn
    rw [hR_succ, List.drop_append]
    have hsub : n - (R m).length = 0 := by rw [hR_len]; omega
    simp [hsub]
  have hR_drop_eq_cons : ∀ m n, n < m → (R m).drop n = r n :: (R m).drop (n + 1) := by
    intro m
    induction m with
    | zero => intro n hn; omega
    | succ m ih =>
      intro n hn
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hn) with hlt | rfl
      · rw [hR_drop_succ m n hlt.le, hR_drop_succ m (n + 1) hlt, ih n hlt, List.cons_append]
      · rw [hR_drop_succ n n le_rfl]
        have h1 : (R n).drop n = [] := List.drop_eq_nil_iff.2 (le_of_eq (hR_len n))
        have h2 : (R (n + 1)).drop (n + 1) = [] := List.drop_eq_nil_iff.2 (le_of_eq (hR_len (n + 1)))
        rw [h1, h2, List.nil_append]
  let K : ℕ → ℕ → VSet lam ↪ₑ[setLang] VSet lam := fun m n => chain hlam ((R m).drop n) j₀
  have hK_diag : ∀ n, K n n = j₀ := by
    intro n
    simp [K, List.drop_eq_nil_iff.2 (le_of_eq (hR_len n)), chain_nil]
  have hK_rec : ∀ m n, n < m → K m n = stepT hlam (r n) (K m (n + 1)) := by
    intro m n hnm
    simp only [K]
    rw [hR_drop_eq_cons m n hnm, chain_cons]
  have hK_step : ∀ m n, n ≤ m →
      AgreeOn (critSeq hlam j₀ hne₀ (m + 1)).1 (K (m + 1) n) (K m n) := by
    intro m n hnm
    simp only [K]
    rw [hR_drop_succ m n hnm, chain_append_singleton]
    have h := hnextR_spec (R m) n (by rw [hR_len]; exact hnm)
    rwa [hR_len] at h
  have hK_stab : ∀ n M m, n ≤ M → M ≤ m →
      AgreeOn (critSeq hlam j₀ hne₀ (M + 1)).1 (K m n) (K M n) := by
    intro n M m hnM hMm
    induction m with
    | zero =>
      have : M = 0 := by omega
      subst this; exact fun _ _ => rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hMm with rfl | hlt
      · exact fun _ _ => rfl
      · have hle : M ≤ m := Nat.lt_succ_iff.1 hlt
        have h1 : AgreeOn (critSeq hlam j₀ hne₀ (M + 1)).1 (K (m + 1) n) (K m n) := by
          refine (hK_step m n (hnM.trans hle)).mono ?_
          exact (critSeq_strictMono hlam j₀ hne₀).monotone (by omega)
        exact h1.trans (ih hle)
  have hex_idx : ∀ x : VSet lam, ∃ m : ℕ, x.val.rank < (critSeq hlam j₀ hne₀ (m + 1)).1 := by
    intro x
    have hx : x.val.rank < ⨆ k : ℕ, (critSeq hlam j₀ hne₀ k).1 := hcof.symm ▸ x.2
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hx
    exact ⟨m, hm.trans (critSeq_strictMono hlam j₀ hne₀ (Nat.lt_succ_self m))⟩
  let idx : VSet lam → ℕ := fun x => (hex_idx x).choose
  have hidx : ∀ x : VSet lam, x.val.rank < (critSeq hlam j₀ hne₀ (idx x + 1)).1 :=
    fun x => (hex_idx x).choose_spec
  let Jfun : ℕ → VSet lam → VSet lam := fun n x => K (max n (idx x)) n x
  have hJ_agree : ∀ n M, n ≤ M →
      AgreeOn (critSeq hlam j₀ hne₀ (M + 1)).1 (Jfun n) (K M n) := by
    intro n M hnM x hx
    let P := max M (max n (idx x))
    have h1 : K P n x = K (max n (idx x)) n x :=
      hK_stab n (max n (idx x)) P (le_max_left _ _) (le_max_right _ _) x
        ((hidx x).trans_le ((critSeq_strictMono hlam j₀ hne₀).monotone (by omega)))
    have h2 : K P n x = K M n x :=
      hK_stab n M P hnM (le_max_left _ _) x hx
    exact h1.symm.trans h2
  let J : ℕ → VSet lam ↪ₑ[setLang] VSet lam := fun n =>
    { toFun := Jfun n
      map_formula' := by
        intro k φ x
        let α := ⨆ i : Fin k, (x i).val.rank
        have hα : α < ⨆ m : ℕ, (critSeq hlam j₀ hne₀ m).1 :=
          hcof.symm ▸ fin_iSup_lt hlam (fun i => (x i).val.rank) (fun i => (x i).2)
        obtain ⟨M₀, hM₀⟩ := Ordinal.lt_iSup_iff.1 hα
        let M := max n M₀
        have heq : Jfun n ∘ x = (K M n : VSet lam → VSet lam) ∘ x := by
          funext i
          refine hJ_agree n M (le_max_left _ _) (x i) ?_
          have h1 : (x i).val.rank < (critSeq hlam j₀ hne₀ M₀).1 :=
            (Ordinal.le_iSup (fun j => (x j).val.rank) i).trans_lt hM₀
          exact h1.trans (critSeq_strictMono hlam j₀ hne₀ (by omega))
        rw [heq]
        exact (K M n).map_formula φ x }
  refine ⟨fun n => sq (r n), J, ?_, ?_⟩
  · intro n
    let κ0 : VSet lam := ⟨(critSeq hlam j₀ hne₀ 0).1.toZFSet, by simpa using (critSeq hlam j₀ hne₀ 0).2⟩
    refine ⟨κ0, ?_⟩
    have hrank : κ0.val.rank < (critSeq hlam j₀ hne₀ (n + 1)).1 := by
      rw [Ordinal.rank_toZFSet]
      exact critSeq_strictMono hlam j₀ hne₀ (Nat.zero_lt_succ n)
    have heq : J n κ0 = j₀ κ0 := by
      calc J n κ0 = K n n κ0 := hJ_agree n n le_rfl κ0 hrank
        _ = j₀ κ0 := by rw [hK_diag n]
    rw [heq]
    intro hfix
    have := congrArg (fun z : VSet lam => z.val.rank) hfix
    exact (crit_lt_jOrd_crit hlam j₀ hne₀).ne' (by simpa [κ0, jOrd, critSeq] using this)
  · intro n
    funext x
    let α := x.val.rank + 1
    have hα : α < lam := hlam.add_one_lt x.2
    obtain ⟨β, hβ, hcont⟩ := termContinuous hlam (stepTerm (r n)) (J (n + 1)) α hα
    have hmax : max α β < ⨆ m : ℕ, (critSeq hlam j₀ hne₀ m).1 :=
      hcof.symm ▸ max_lt hα hβ
    obtain ⟨M₀, hM₀⟩ := Ordinal.lt_iSup_iff.1 hmax
    let M := max (n + 1) M₀
    have hM_lt : max α β < (critSeq hlam j₀ hne₀ (M + 1)).1 :=
      hM₀.trans (critSeq_strictMono hlam j₀ hne₀ (by omega))
    have hag1 : AgreeOn β (K M (n + 1)) (J (n + 1)) :=
      ((hJ_agree (n + 1) M (le_max_left _ _)).mono ((le_max_right α β).trans hM_lt.le)).symm
    have hag2 : AgreeOn α (stepT hlam (r n) (K M (n + 1))) (stepT hlam (r n) (J (n + 1))) :=
      hcont (K M (n + 1)) hag1
    have hxα : x.val.rank < α := Order.lt_succ x.val.rank
    have h1 : J n x = K M n x :=
      hJ_agree n M (by omega) x (hxα.trans ((le_max_left α β).trans_lt hM_lt))
    have h2 : K M n x = stepT hlam (r n) (K M (n + 1)) x := by
      rw [hK_rec M n (by omega)]
    have h3 : stepT hlam (r n) (K M (n + 1)) x = stepT hlam (r n) (J (n + 1)) x :=
      hag2 x hxα
    have h4 : stepT hlam (r n) (J (n + 1)) x = app ((sq (r n)).eval (J (n + 1))) (J (n + 1)) x := by
      simp [stepT, stepTerm, evalE, coe_evalE]
    exact h1.trans (h2.trans (h3.trans h4))

end OMA.S_mo_221720_Proof

theorem OMA.solution : type_of% @OMA.S_mo_221720.main := by
  refine ⟨⟨?_, ?_⟩, OMA.S_mo_221720_Proof.no_finite_rootChain, OMA.S_mo_221720_Proof.no_const_rootChain⟩
  · rintro ⟨c, j, hne⟩
    obtain ⟨c', hlim, j₀, hne₀, hcof⟩ := OMA.S_mo_221720_Proof.exists_cofinal_embedding j hne
    obtain ⟨t, hrc⟩ := OMA.S_mo_221720_Proof.cofinal_rootChain hlim j₀ hne₀ hcof
    exact ⟨c', t, hrc⟩
  · rintro ⟨c, t, J, hne, _⟩
    exact ⟨c, J 0, hne 0⟩
