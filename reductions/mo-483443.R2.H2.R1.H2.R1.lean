import OMAReductions.R_mo_483443_R2_H2_R1
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability

-- Reduction mo-483443.R2.H2.R1.H2.R1 of mo-483443.R2.H2.R1.H2
-- Eliminates the syntactic prenex formula construction (IsPrenex, quantifierBlocks = n,
-- 0 ∈ freeVarFinset, semantic equivalence to alternating `sep n`) and the n = 0 base case,
-- splitting the remaining proof for n = r + 1 into two clean model-theoretic milestones:
--   H1: Existence (via compactness) of a model X ⊨ L.completeTheory ℕ containing two
--       nonstandard S-nodes a, b of depth r + 1 with sep (r + 1) a and ¬ sep (r + 1) b.
--   H2: For any such nonstandard T_{r+1} / F_{r+1} pair a, b in X ⊨ L.completeTheory ℕ,
--       Duplicator wins both directions of the r-round block-alternating EF game g r.

namespace OMA.R_mo_483443_R2_H2_R1_H2_R1

open FirstOrder FirstOrder.Language OMA.S_mo_483443 OMA.R_mo_483443_R2 OMA.R_mo_483443_R2_H2_R1

abbrev L0 : FirstOrder.Language.{0, 0} :=
  ⟨fun | 2 => Unit | _ => Empty, fun | 1 => Bool | 2 => Unit | _ => Empty⟩

private def fP0 {α : Type} {k : ℕ} (t : L0.Term (α ⊕ Fin k)) : L0.BoundedFormula α k :=
  .rel (l := 1) true ![t]

private def fE0 {α : Type} {k : ℕ} (t₁ t₂ : L0.Term (α ⊕ Fin k)) : L0.BoundedFormula α k :=
  .rel (l := 2) () ![t₁, t₂]

private def fAnd0 {α : Type} {k : ℕ} (φ ψ : L0.BoundedFormula α k) : L0.BoundedFormula α k :=
  (φ.imp ψ.not).not

private def tAdd0 {α : Type} (t₁ t₂ : L0.Term α) : L0.Term α :=
  .func (l := 2) () ![t₁, t₂]

private def tScale0 {α : Type} : ℕ → L0.Term α → L0.Term α
  | 0, t => t
  | 1, t => t
  | m + 2, t => tAdd0 (tScale0 (m + 1) t) t

private def weakenTerm0 {α : Type} {k : ℕ} (t : L0.Term (α ⊕ Fin k)) :
    L0.Term (α ⊕ Fin (k + 1)) :=
  t.relabel (Sum.elim Sum.inl (fun i => Sum.inr i.castSucc))

private def bv0 {α : Type} {k : ℕ} (i : Fin k) : L0.Term (α ⊕ Fin k) :=
  .var (Sum.inr i)

private def fIsZero0 {α : Type} {k : ℕ} (t : L0.Term (α ⊕ Fin k)) : L0.BoundedFormula α k :=
  .equal (tAdd0 t t) t

private def fLt0 {α : Type} {k : ℕ} (t₁ t₂ : L0.Term (α ⊕ Fin k)) : L0.BoundedFormula α k :=
  .ex (fAnd0 (fIsZero0 (bv0 ⟨k, Nat.lt_succ_self k⟩)).not
    (.equal (tAdd0 (weakenTerm0 t₁) (bv0 ⟨k, Nat.lt_succ_self k⟩)) (weakenTerm0 t₂)))

def fGtNat0 (m : ℕ) : L0.BoundedFormula Empty 1 :=
  .ex (fAnd0
    (fAnd0 (fIsZero0 (bv0 1)).not
      (.all ((fIsZero0 (bv0 2)).not.imp
        (.ex (.equal (tAdd0 (weakenTerm0 (bv0 1)) (bv0 ⟨3, by omega⟩)) (weakenTerm0 (bv0 2)))))))
    (fLt0 (tScale0 (m + 1) (bv0 1)) (bv0 0)))

def sepOf {X : Type} (N : L0.Structure X) : ℕ → X → Prop :=
  Nat.rec (fun x => N.RelMap (n := 1) true ![x])
    (fun _ h x => ∀ y, N.RelMap (n := 2) () ![x, y] → ¬ h y)

def depOf {X : Type} (N : L0.Structure X) : ℕ → X → Prop :=
  Nat.rec (fun x => ∀ y, ¬ N.RelMap (n := 2) () ![x, y])
    (fun _ h x => (∀ y, N.RelMap (n := 2) () ![x, y] → h y) ∧ ∃ y, N.RelMap (n := 2) () ![x, y])

def isGoodM (M : L0.Structure ℕ) : Prop :=
  letI := M
  let S x := M.RelMap (n := 1) false ![x]
  let P x := M.RelMap (n := 1) true ![x]
  let E x y := M.RelMap (n := 2) () ![x, y]
  (∀ a : Fin 2 → ℕ, M.funMap (n := 2) () a = a 0 + a 1) ∧
  (∀ x y, E x y → S x ∧ S y) ∧
  (∀ x, P x → S x ∧ ∀ y, ¬ E x y) ∧
  (∀ x y z, E x z → E y z → x = y) ∧
  (∀ m x, S x → (m + 1).factorial < x → (m + 1) ∣ x ∧ ∀ y, S y → x < y → (m + 2) * x < y) ∧
  (∀ d, (∃ a, S a ∧ depOf M d a ∧ sepOf M d a) ∧ (∃ b, S b ∧ depOf M d b ∧ ¬ sepOf M d b)) ∧
  (∀ d c p, S p → depOf M (d + 1) p →
    (∃ f : Fin c → ℕ, f.Injective ∧ ∀ i, E p (f i) ∧ ¬ sepOf M d (f i)) ∧
    (¬ sepOf M (d + 1) p → ∃ f : Fin c → ℕ, f.Injective ∧ ∀ i, E p (f i) ∧ sepOf M d (f i)) ∧
    ∃ B, ∀ y, E p y → B < y →
      (∃ l : Fin c → ℕ, l.Injective ∧ ∀ i, E p (l i) ∧ ¬ sepOf M d (l i) ∧ l i < y) ∧
      (∃ r : Fin c → ℕ, r.Injective ∧ ∀ i, E p (r i) ∧ ¬ sepOf M d (r i) ∧ y < r i))

private def castBF0 {a b : ℕ} (h : a = b) (φ : L0.BoundedFormula (Fin 1) a) :
    L0.BoundedFormula (Fin 1) b := h ▸ φ

private lemma castBF0_isQF {a b : ℕ} (h : a = b) {φ : L0.BoundedFormula (Fin 1) a} (hφ : φ.IsQF) :
    (castBF0 h φ).IsQF := by subst h; exact hφ

private lemma castBF0_isPrenex {a b : ℕ} (h : a = b) {φ : L0.BoundedFormula (Fin 1) a} (hφ : φ.IsPrenex) :
    (castBF0 h φ).IsPrenex := by subst h; exact hφ

private lemma castBF0_freeVarFinset {a b : ℕ} (h : a = b) (φ : L0.BoundedFormula (Fin 1) a) :
    (castBF0 h φ).freeVarFinset = φ.freeVarFinset := by subst h; rfl

private lemma castBF0_imp {a b : ℕ} (h : a = b) (φ ψ : L0.BoundedFormula (Fin 1) a) :
    castBF0 h (φ.imp ψ) = (castBF0 h φ).imp (castBF0 h ψ) := by subst h; rfl

private lemma castBF0_fAnd {a b : ℕ} (h : a = b) (φ ψ : L0.BoundedFormula (Fin 1) a) :
    castBF0 h (fAnd0 φ ψ) = fAnd0 (castBF0 h φ) (castBF0 h ψ) := by subst h; rfl

private lemma castBF0_symm_self {a b : ℕ} (h : a = b) (φ : L0.BoundedFormula (Fin 1) a) :
    castBF0 h.symm (castBF0 h φ) = φ := by subst h; rfl

private lemma realize_castBF0 {X : Type} [L0.Structure X] {a b : ℕ} (h : a = b)
    (x : X) (φ : L0.BoundedFormula (Fin 1) a) (xs : Fin b → X) :
    (castBF0 h φ).Realize (fun _ => x) xs ↔
      φ.Realize (fun _ => x) (fun i => xs ⟨i.1, h ▸ i.2⟩) := by
  subst h; rfl

private def chainTerm0 {k : ℕ} : ℕ → L0.Term (Fin 1 ⊕ Fin k)
  | 0 => .var (Sum.inl 0)
  | j + 1 => if h : j < k then bv0 ⟨j, h⟩ else .var (Sum.inl 0)

private lemma add_step0 (j d : ℕ) : j + 1 + d = j + (d + 1) := by omega

private def sepMatrix0 (pos : Bool) (d j : ℕ) : L0.BoundedFormula (Fin 1) (j + d) :=
  match d with
  | 0 => if pos then fP0 (chainTerm0 j) else (fP0 (chainTerm0 j)).not
  | d' + 1 =>
      let rest : L0.BoundedFormula (Fin 1) (j + (d' + 1)) :=
        castBF0 (add_step0 j d') (sepMatrix0 (!pos) d' (j + 1))
      let eTerm := fE0 (chainTerm0 j) (chainTerm0 (j + 1))
      if pos then eTerm.imp rest else fAnd0 eTerm rest

private def wrapAlt0 : (pos : Bool) → (d : ℕ) → {j : ℕ} →
    L0.BoundedFormula (Fin 1) (j + d) → L0.BoundedFormula (Fin 1) j
  | _, 0, _, φ => φ
  | true, d' + 1, j, φ =>
      .all (wrapAlt0 false d' (j := j + 1) (castBF0 (add_step0 j d').symm φ))
  | false, d' + 1, j, φ =>
      .ex (wrapAlt0 true d' (j := j + 1) (castBF0 (add_step0 j d').symm φ))

private def prenexSep0 (n : ℕ) : L0.Formula (Fin 1) :=
  wrapAlt0 true n (j := 0) (sepMatrix0 true n 0)

private lemma sepMatrix0_isQF (pos : Bool) (d j : ℕ) : (sepMatrix0 pos d j).IsQF := by
  induction d generalizing pos j with
  | zero =>
      unfold sepMatrix0
      cases pos with
      | true => exact .of_isAtomic (.rel _ _)
      | false => exact .imp (.of_isAtomic (.rel _ _)) .falsum
  | succ d' ih =>
      unfold sepMatrix0
      have hrest := castBF0_isQF (add_step0 j d') (ih (!pos) (j + 1))
      have he : (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1))).IsQF :=
        .of_isAtomic (.rel _ _)
      cases pos with
      | true => exact .imp he hrest
      | false => exact .imp (.imp he (.imp hrest .falsum)) .falsum

private lemma wrapAlt0_isPrenex (pos : Bool) (d : ℕ) :
    ∀ {j : ℕ} {φ : L0.BoundedFormula (Fin 1) (j + d)},
      φ.IsPrenex → (wrapAlt0 pos d φ).IsPrenex := by
  induction d generalizing pos with
  | zero => intro _ _ h; exact h
  | succ d' ih =>
      intro j φ hφ
      cases pos with
      | true => exact .all (ih false (castBF0_isPrenex (add_step0 j d').symm hφ))
      | false => exact .ex (ih true (castBF0_isPrenex (add_step0 j d').symm hφ))

private lemma qb_qf0 {α : Type} {k : ℕ} {φ : L0.BoundedFormula α k}
    (h : φ.IsQF) (prev : Option Quantifier) : quantifierBlocks prev φ = 0 := by
  cases h with
  | falsum => rfl
  | of_isAtomic ha => cases ha with | equal _ _ => rfl | rel _ _ => rfl
  | imp h₁ _ =>
      cases h₁ with
      | falsum => rfl
      | of_isAtomic ha => cases ha with | equal _ _ => rfl | rel _ _ => rfl
      | imp _ _ => rfl

private lemma wrapAlt0_qb (pos : Bool) (d : ℕ) :
    ∀ {j : ℕ} {φ : L0.BoundedFormula (Fin 1) (j + d)}, φ.IsQF →
      quantifierBlocks (if pos then some .existential else some .universal) (wrapAlt0 pos d φ) = d ∧
      (d > 0 → quantifierBlocks none (wrapAlt0 pos d φ) = d) := by
  induction d generalizing pos with
  | zero => intro j φ hφ; exact ⟨qb_qf0 hφ _, fun h => absurd h (by omega)⟩
  | succ d' ih =>
      intro j φ hφ
      have hcast := castBF0_isQF (add_step0 j d').symm hφ
      cases pos with
      | true =>
          have hrec := (ih false hcast).1
          simp only [Bool.false_eq_true, ↓reduceIte] at hrec
          constructor <;> (try intro _) <;>
            (unfold wrapAlt0 quantifierBlocks; simp only [↓reduceIte, Option.some.injEq, reduceCtorEq, hrec]; omega)
      | false =>
          have hrec := (ih true hcast).1
          simp only [↓reduceIte] at hrec
          constructor
          · unfold wrapAlt0 quantifierBlocks
            show (if (some Quantifier.universal = some Quantifier.existential) then 0 else 1) +
              quantifierBlocks (some Quantifier.existential) _ = d' + 1
            simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, hrec]; omega
          · intro _
            unfold wrapAlt0 quantifierBlocks
            show (if (none = some Quantifier.existential) then 0 else 1) +
              quantifierBlocks (some Quantifier.existential) _ = d' + 1
            simp only [reduceCtorEq, ↓reduceIte, hrec]; omega

private lemma wrapAlt0_fv (pos : Bool) (d : ℕ) :
    ∀ {j : ℕ} (φ : L0.BoundedFormula (Fin 1) (j + d)),
      (wrapAlt0 pos d φ).freeVarFinset = φ.freeVarFinset := by
  induction d generalizing pos with
  | zero => intro _ _; rfl
  | succ d' ih =>
      intro j φ
      cases pos with
      | true =>
          unfold wrapAlt0
          change (wrapAlt0 false d' (j := j + 1) (castBF0 (add_step0 j d').symm φ)).freeVarFinset = φ.freeVarFinset
          rw [ih, castBF0_freeVarFinset]
      | false =>
          unfold wrapAlt0
          change ((wrapAlt0 true d' (j := j + 1) (castBF0 (add_step0 j d').symm φ)).freeVarFinset ∪ ∅) ∪ ∅ = φ.freeVarFinset
          rw [Finset.union_empty, Finset.union_empty, ih, castBF0_freeVarFinset]

private lemma realize_wrapAlt0_imp {X : Type} [L0.Structure X] (hX : Nonempty X) (m : ℕ) :
    ∀ (pos : Bool) {i : ℕ} (A B : L0.BoundedFormula (Fin 1) (i + m))
      (x : X) (ys : Fin i → X) (P : Prop)
      (_ : ∀ (zs : Fin (i + m) → X), (∀ t : Fin i, zs ⟨t.1, by omega⟩ = ys t) → (A.Realize (fun _ => x) zs ↔ P)),
      (wrapAlt0 pos m (j := i) (A.imp B)).Realize (fun _ => x) ys ↔
        (P → (wrapAlt0 pos m (j := i) B).Realize (fun _ => x) ys) := by
  induction m with
  | zero =>
      intro pos i A B x ys P hA
      simp only [wrapAlt0, BoundedFormula.realize_imp]
      rw [hA ys (fun _ => rfl)]
  | succ m' ih =>
      intro pos i A B x ys P hA
      cases pos with
      | true =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_all]
          have hstep : ∀ w : X,
              (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm (A.imp B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P → (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_imp]
            apply ih false _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]; exact ⟨fun h hp w => h w hp, fun h w hp => h hp w⟩
      | false =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_ex]
          have hstep : ∀ w : X,
              (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm (A.imp B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P → (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_imp]
            apply ih true _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]
          constructor
          · rintro ⟨w, hw⟩ hp; exact ⟨w, hw hp⟩
          · intro h
            by_cases hp : P
            · obtain ⟨w, hw⟩ := h hp; exact ⟨w, fun _ => hw⟩
            · obtain ⟨w₀⟩ := hX; exact ⟨w₀, fun h' => absurd h' hp⟩

private lemma realize_wrapAlt0_and {X : Type} [L0.Structure X] (hX : Nonempty X) (m : ℕ) :
    ∀ (pos : Bool) {i : ℕ} (A B : L0.BoundedFormula (Fin 1) (i + m))
      (x : X) (ys : Fin i → X) (P : Prop)
      (_ : ∀ (zs : Fin (i + m) → X), (∀ t : Fin i, zs ⟨t.1, by omega⟩ = ys t) → (A.Realize (fun _ => x) zs ↔ P)),
      (wrapAlt0 pos m (j := i) (fAnd0 A B)).Realize (fun _ => x) ys ↔
        (P ∧ (wrapAlt0 pos m (j := i) B).Realize (fun _ => x) ys) := by
  induction m with
  | zero =>
      intro pos i A B x ys P hA
      show (A.Realize (fun _ => x) ys → (B.Realize (fun _ => x) ys → False)) → False ↔ _
      rw [hA ys (fun _ => rfl)]; tauto
  | succ m' ih =>
      intro pos i A B x ys P hA
      cases pos with
      | true =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_all]
          have hstep : ∀ w : X,
              (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm (fAnd0 A B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P ∧ (wrapAlt0 false m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_fAnd]
            apply ih false _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]
          exact ⟨fun h => let ⟨w₀⟩ := hX; ⟨(h w₀).1, fun w => (h w).2⟩, fun ⟨hp, h⟩ w => ⟨hp, h w⟩⟩
      | false =>
          unfold wrapAlt0; simp only [BoundedFormula.realize_ex]
          have hstep : ∀ w : X,
              (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm (fAnd0 A B))).Realize (fun _ => x) (Fin.snoc ys w) ↔
                (P ∧ (wrapAlt0 true m' (j := i + 1) (castBF0 (add_step0 i m').symm B)).Realize (fun _ => x) (Fin.snoc ys w)) := by
            intro w; rw [castBF0_fAnd]
            apply ih true _ _ x (Fin.snoc ys w) P
            intro zs hzs; rw [realize_castBF0 (add_step0 i m').symm]; apply hA
            intro t; have ht := hzs t.castSucc
            simpa only [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ => X) w ys t] using ht
          simp only [hstep]
          exact ⟨fun ⟨w, hp, hw⟩ => ⟨hp, w, hw⟩, fun ⟨hp, w, hw⟩ => ⟨w, hp, hw⟩⟩

private lemma realize_chainTerm0_prefix {X : Type} [L0.Structure X] {i k : ℕ}
    (x : X) (ys : Fin i → X) (zs : Fin k → X)
    (hik : i ≤ k) (hzs : ∀ t : Fin i, zs ⟨t.1, lt_of_lt_of_le t.2 hik⟩ = ys t)
    (idx : ℕ) (hidx : idx ≤ i) :
    (chainTerm0 (k := k) idx).realize (Sum.elim (fun _ => x) zs) =
      (chainTerm0 (k := i) idx).realize (Sum.elim (fun _ => x) ys) := by
  cases idx with
  | zero => rfl
  | succ r =>
      have hr : r < i := by omega
      have hrk : r < k := lt_of_lt_of_le hr hik
      simp only [chainTerm0, dite_eq_left hr, dite_eq_left hrk, bv0]
      exact hzs ⟨r, hr⟩

private lemma realize_fE0_pair {X : Type} [S : L0.Structure X] {α : Type} {k : ℕ}
    (v : α → X) (xs : Fin k → X) (t₁ t₂ : L0.Term (α ⊕ Fin k)) :
    (fE0 t₁ t₂).Realize v xs ↔
      S.RelMap (n := 2) () ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  show S.RelMap (n := 2) () (fun i => (![t₁, t₂] i).realize (Sum.elim v xs)) ↔ _
  have hfun : (fun i : Fin 2 => (![t₁, t₂] i).realize (Sum.elim v xs)) =
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  rw [hfun]

private lemma realize_prenexSep0 {X : Type} [S : L0.Structure X] (hX : Nonempty X) (n : ℕ) (x : X) :
    (prenexSep0 n).Realize (fun _ => x) ↔ sepOf S n x := by
  have hgen : ∀ (d : ℕ) (pos : Bool) (j : ℕ) (xs : Fin j → X),
      (wrapAlt0 pos d (j := j) (sepMatrix0 pos d j)).Realize (fun _ => x) xs ↔
        (if pos then sepOf S d ((chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs))
         else ¬ sepOf S d ((chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs))) := by
    intro d
    induction d with
    | zero =>
        intro pos j xs
        have hfun : (fun i : Fin 1 => (![chainTerm0 (k := j) j] i).realize (Sum.elim (fun _ => x) xs)) =
            ![(chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs)] := by
          funext i; have := Subsingleton.elim i 0; subst this; rfl
        cases pos with
        | true =>
            show S.RelMap (n := 1) true (fun i => (![chainTerm0 j] i).realize _) ↔
              S.RelMap (n := 1) true ![(chainTerm0 j).realize _]
            rw [hfun]
        | false =>
            show ¬ S.RelMap (n := 1) true (fun i => (![chainTerm0 j] i).realize _) ↔
              ¬ S.RelMap (n := 1) true ![(chainTerm0 j).realize _]
            rw [hfun]
    | succ d' ih =>
        intro pos j xs
        cases pos with
        | true =>
            unfold wrapAlt0
            simp only [BoundedFormula.realize_all, ↓reduceIte]
            refine forall_congr' (fun z => ?_)
            have hlast : (chainTerm0 (k := j + 1) (j + 1)).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) = z := by
              simp only [chainTerm0, dite_eq_left (Nat.lt_succ_self j), bv0]
              exact Fin.snoc_last (α := fun _ => X) z xs
            have hprev : (chainTerm0 (k := j + 1) j).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) =
                (chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs) :=
              realize_chainTerm0_prefix x xs (Fin.snoc xs z) (Nat.le_succ j)
                (fun t => Fin.snoc_castSucc (α := fun _ => X) z xs t) j (Nat.le_refl j)
            have hstep : castBF0 (add_step0 j d').symm (sepMatrix0 true (d' + 1) j) =
                (castBF0 (add_step0 j d').symm (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1)))).imp
                  (sepMatrix0 false d' (j + 1)) := by
              show castBF0 (add_step0 j d').symm
                ((fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1))).imp
                  (castBF0 (add_step0 j d') (sepMatrix0 false d' (j + 1)))) = _
              rw [castBF0_imp, castBF0_symm_self]
            rw [hstep, realize_wrapAlt0_imp hX d' false _ _ x (Fin.snoc xs z)
              (S.RelMap (n := 2) () ![(chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs), z])]
            · have hrec := ih false (j + 1) (Fin.snoc xs z)
              simp only [Bool.false_eq_true, ↓reduceIte, hlast] at hrec; rw [hrec]; rfl
            · intro zs hzs
              rw [realize_castBF0 (add_step0 j d').symm, realize_fE0_pair]
              have h1 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) j (Nat.le_succ j)
              have h2 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) (j + 1) (Nat.le_refl (j + 1))
              rw [h1, h2, hprev, hlast]
        | false =>
            unfold wrapAlt0
            simp only [BoundedFormula.realize_ex, Bool.false_eq_true, ↓reduceIte]
            show (∃ z, _) ↔ ¬ ∀ z, S.RelMap (n := 2) () ![(chainTerm0 j).realize (Sum.elim (fun _ => x) xs), z] → ¬ sepOf S d' z
            push Not
            refine exists_congr (fun z => ?_)
            have hlast : (chainTerm0 (k := j + 1) (j + 1)).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) = z := by
              simp only [chainTerm0, dite_eq_left (Nat.lt_succ_self j), bv0]
              exact Fin.snoc_last (α := fun _ => X) z xs
            have hprev : (chainTerm0 (k := j + 1) j).realize (Sum.elim (fun _ => x) (Fin.snoc xs z)) =
                (chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs) :=
              realize_chainTerm0_prefix x xs (Fin.snoc xs z) (Nat.le_succ j)
                (fun t => Fin.snoc_castSucc (α := fun _ => X) z xs t) j (Nat.le_refl j)
            have hstep : castBF0 (add_step0 j d').symm (sepMatrix0 false (d' + 1) j) =
                fAnd0 (castBF0 (add_step0 j d').symm (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1))))
                  (sepMatrix0 true d' (j + 1)) := by
              show castBF0 (add_step0 j d').symm
                (fAnd0 (fE0 (chainTerm0 (k := j + (d' + 1)) j) (chainTerm0 (j + 1)))
                  (castBF0 (add_step0 j d') (sepMatrix0 true d' (j + 1)))) = _
              rw [castBF0_fAnd, castBF0_symm_self]
            rw [hstep, realize_wrapAlt0_and hX d' true _ _ x (Fin.snoc xs z)
              (S.RelMap (n := 2) () ![(chainTerm0 (k := j) j).realize (Sum.elim (fun _ => x) xs), z])]
            · have hrec := ih true (j + 1) (Fin.snoc xs z)
              simp only [↓reduceIte, hlast] at hrec; rw [hrec]
            · intro zs hzs
              rw [realize_castBF0 (add_step0 j d').symm, realize_fE0_pair]
              have h1 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) j (Nat.le_succ j)
              have h2 := realize_chainTerm0_prefix (k := j + (d' + 1)) x (Fin.snoc xs z)
                (fun i => zs ⟨i.1, (add_step0 j d').symm ▸ i.2⟩) (by omega) (fun t => hzs t) (j + 1) (Nat.le_refl (j + 1))
              rw [h1, h2, hprev, hlast]
  exact hgen n true 0 Fin.elim0

/-- Existence of a model `X ⊨ L0.completeTheory ℕ` containing two nonstandard `S`-nodes
`a, b` of depth `r + 1` with `sepOf N (r + 1) a` and `¬ sepOf N (r + 1) b`. -/
def H1 : Prop :=
  ∀ M : L0.Structure ℕ, isGoodM M →
    letI := M
    ∀ r, ∃ (X : Type) (N : L0.Structure X) (a b : X), letI := N
      X ⊨ L0.completeTheory ℕ ∧
      N.RelMap (n := 1) false ![a] ∧ N.RelMap (n := 1) false ![b] ∧
      depOf N (r + 1) a ∧ depOf N (r + 1) b ∧
      sepOf N (r + 1) a ∧ ¬ sepOf N (r + 1) b ∧
      (∀ m, (fGtNat0 m).Realize (@default (Empty → X) Unique.instInhabited) (Fin.snoc Fin.elim0 a)) ∧
      (∀ m, (fGtNat0 m).Realize (@default (Empty → X) Unique.instInhabited) (Fin.snoc Fin.elim0 b))

/-- For any model `X ⊨ L0.completeTheory ℕ` containing nonstandard `S`-nodes `a, b` of depth
`r + 1` with `sepOf N (r + 1) a` and `¬ sepOf N (r + 1) b`, Duplicator wins both directions of
the `r`-round block-alternating EF game `g r`. -/
def H2 : Prop :=
  ∀ M : L0.Structure ℕ, isGoodM M →
    letI := M
    ∀ r (X : Type) (N : L0.Structure X) (a b : X), letI := N
      X ⊨ L0.completeTheory ℕ →
      N.RelMap (n := 1) false ![a] → N.RelMap (n := 1) false ![b] →
      depOf N (r + 1) a → depOf N (r + 1) b →
      sepOf N (r + 1) a → ¬ sepOf N (r + 1) b →
      (∀ m, (fGtNat0 m).Realize (@default (Empty → X) Unique.instInhabited) (Fin.snoc Fin.elim0 a)) →
      (∀ m, (fGtNat0 m).Realize (@default (Empty → X) Unique.instInhabited) (Fin.snoc Fin.elim0 b)) →
      let g := Nat.rec (motive := fun _ => Bool → ∀ k, (Fin k → X) → (Fin k → X) → Prop)
        (fun _ k u v => (∀ t₁ t₂ : L0.Term (Fin 1 ⊕ Fin k), t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔ t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧ ∀ m (rl : L0.Relations m) (ts : Fin m → L0.Term (Fin 1 ⊕ Fin k)), N.RelMap rl (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔ N.RelMap rl (fun i => (ts i).realize (Sum.elim (fun _ => b) v)))
        (fun _ ih s k u v => if s then ∀ m (w : Fin m → X), ∃ z : Fin m → X, ih false (k + m) (Fin.append u z) (Fin.append v w) else ∀ m (z : Fin m → X), ∃ w : Fin m → X, ih true (k + m) (Fin.append u z) (Fin.append v w))
      g r true 0 Fin.elim0 Fin.elim0 ∧ g r false 0 Fin.elim0 Fin.elim0

theorem main : H1 → H2 → OMA.R_mo_483443_R2_H2_R1.H2 := by
  intro h1 h2 M
  letI := M
  intro S P E sep dep hadd hES hPL hup hgap hrt hpad n
  have hgood : isGoodM M := ⟨hadd, hES, hPL, hup, hgap, hrt, hpad⟩
  have hmem_fv : ∀ k, (0 : Fin 1) ∈ (prenexSep0 k).freeVarFinset := by
    intro k; unfold prenexSep0; rw [wrapAlt0_fv]
    cases k with
    | zero => simp [sepMatrix0, fP0, chainTerm0, BoundedFormula.freeVarFinset]
    | succ k' => simp [sepMatrix0, fE0, chainTerm0, BoundedFormula.freeVarFinset]
  have hpre : ∀ k, (prenexSep0 k).IsPrenex := fun k => wrapAlt0_isPrenex true k (sepMatrix0_isQF true k 0).isPrenex
  have hqb : ∀ k, quantifierBlocks none (prenexSep0 k) = k := fun k => by
    cases k with
    | zero => exact qb_qf0 (sepMatrix0_isQF true 0 0) none
    | succ k' => exact (wrapAlt0_qb true (k' + 1) (sepMatrix0_isQF true (k' + 1) 0)).2 (Nat.succ_pos k')
  cases n with
  | zero =>
      obtain ⟨⟨a, _, _, haP⟩, ⟨b, _, _, hbP⟩⟩ := hrt 0
      refine ⟨prenexSep0 0, ℕ, M, a, b, hmem_fv 0, hpre 0, hqb 0, ?_, ?_, ?_, fun _ h => by omega⟩
      · rw [Theory.model_iff]; intro ψ hψ; exact mem_completeTheory.mp hψ
      · exact (realize_prenexSep0 ⟨0⟩ 0 a).mpr haP
      · exact fun h => hbP ((realize_prenexSep0 ⟨0⟩ 0 b).mp h)
  | succ r =>
      obtain ⟨X, N, a, b, hmod, hSa, hSb, hDa, hDb, hTa, hFb, hGa, hGb⟩ := h1 M hgood r
      letI := N
      refine ⟨prenexSep0 (r + 1), X, N, a, b, hmem_fv (r + 1), hpre (r + 1), hqb (r + 1),
        hmod, (realize_prenexSep0 ⟨a⟩ (r + 1) a).mpr hTa,
        fun h => hFb ((realize_prenexSep0 ⟨a⟩ (r + 1) b).mp h),
        fun r' hr' => ?_⟩
      have heq : r' = r := by omega
      subst r'
      exact h2 M hgood r X N a b hmod hSa hSb hDa hDb hTa hFb hGa hGb

end OMA.R_mo_483443_R2_H2_R1_H2_R1
