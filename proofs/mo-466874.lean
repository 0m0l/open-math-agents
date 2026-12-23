import OMAStatements.S_mo_466874
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_466874

namespace OMA.P_mo_466874

universe u v

/-! ### Part 1: MSO types and Shelah composition -/

def qrank : {n m : ℕ} → Formula n m → ℕ
  | _, _, .equal _ _ => 0
  | _, _, .less _ _ => 0
  | _, _, .member _ _ => 0
  | _, _, .neg φ => qrank φ
  | _, _, .conj φ ψ => max (qrank φ) (qrank ψ)
  | _, _, .allElem φ => qrank φ + 1
  | _, _, .allSet φ => qrank φ + 1

def MSOType : ℕ → ℕ → ℕ → Type
  | 0, n, m => (Fin n → Fin n → Prop) × (Fin n → Fin n → Prop) × (Fin n → Fin m → Prop)
  | k + 1, n, m => MSOType k n m × Set (MSOType k (n + 1) m) × Set (MSOType k n (m + 1))

instance finiteMSOType : (k n m : ℕ) → Finite (MSOType k n m)
  | 0, n, m => by
    dsimp [MSOType]
    infer_instance
  | k + 1, n, m => by
    dsimp [MSOType]
    haveI := finiteMSOType k n m
    haveI := finiteMSOType k (n + 1) m
    haveI := finiteMSOType k n (m + 1)
    infer_instance

def msoType : (k : ℕ) → {A : Type u} → [LT A] → {n m : ℕ} →
    (Fin n → A) → (Fin m → Set A) → MSOType k n m
  | 0, _, _, _, _, elems, sets =>
    (fun i j => elems i = elems j, fun i j => elems i < elems j, fun i j => elems i ∈ sets j)
  | k + 1, A, _, _, _, elems, sets =>
    (msoType k elems sets,
     Set.range (fun x : A => msoType k (Fin.cases x elems) sets),
     Set.range (fun s : Set A => msoType k elems (Fin.cases s sets)))

lemma msoType_of_le {A B : Type u} [LT A] [LT B] {n m : ℕ}
    {eA : Fin n → A} {sA : Fin m → Set A} {eB : Fin n → B} {sB : Fin m → Set B}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : msoType k₂ eA sA = msoType k₂ eB sB) :
    msoType k₁ eA sA = msoType k₁ eB sB := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih (congrArg Prod.fst h)

lemma msoType_adequacy {A B : Type u} [LT A] [LT B] :
    ∀ {n m : ℕ} (φ : Formula n m) {k : ℕ}, qrank φ ≤ k →
    ∀ (eA : Fin n → A) (sA : Fin m → Set A) (eB : Fin n → B) (sB : Fin m → Set B),
      msoType k eA sA = msoType k eB sB → (φ.holds eA sA ↔ φ.holds eB sB)
  | _, _, .equal i j, k, _, eA, sA, eB, sB, h => by
    have h0 := msoType_of_le (Nat.zero_le k) h
    have heq := congrArg Prod.fst h0
    exact iff_of_eq (congrFun (congrFun heq i) j)
  | _, _, .less i j, k, _, eA, sA, eB, sB, h => by
    have h0 := msoType_of_le (Nat.zero_le k) h
    have hlt := congrArg (fun x => x.2.1) h0
    exact iff_of_eq (congrFun (congrFun hlt i) j)
  | _, _, .member i j, k, _, eA, sA, eB, sB, h => by
    have h0 := msoType_of_le (Nat.zero_le k) h
    have hmem := congrArg (fun x => x.2.2) h0
    exact iff_of_eq (congrFun (congrFun hmem i) j)
  | _, _, .neg φ, k, hk, eA, sA, eB, sB, h => by
    exact not_congr (msoType_adequacy φ hk eA sA eB sB h)
  | _, _, .conj φ ψ, k, hk, eA, sA, eB, sB, h => by
    have h1 := msoType_adequacy φ (le_trans (le_max_left _ _) hk) eA sA eB sB h
    have h2 := msoType_adequacy ψ (le_trans (le_max_right _ _) hk) eA sA eB sB h
    exact and_congr h1 h2
  | _, _, .allElem φ, k, hk, eA, sA, eB, sB, h => by
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ k' =>
      have hk' : qrank φ ≤ k' := Nat.le_of_succ_le_succ hk
      have hrange : Set.range (fun x : A => msoType k' (Fin.cases x eA) sA) =
          Set.range (fun y : B => msoType k' (Fin.cases y eB) sB) :=
        congrArg (fun p => p.2.1) h
      constructor
      · intro hA y
        have hy : msoType k' (Fin.cases y eB) sB ∈
            Set.range (fun x : A => msoType k' (Fin.cases x eA) sA) := by
          rw [hrange]; exact ⟨y, rfl⟩
        rcases hy with ⟨x, hx⟩
        exact (msoType_adequacy φ hk' (Fin.cases x eA) sA (Fin.cases y eB) sB hx).mp (hA x)
      · intro hB x
        have hx : msoType k' (Fin.cases x eA) sA ∈
            Set.range (fun y : B => msoType k' (Fin.cases y eB) sB) := by
          rw [← hrange]; exact ⟨x, rfl⟩
        rcases hx with ⟨y, hy⟩
        exact (msoType_adequacy φ hk' (Fin.cases x eA) sA (Fin.cases y eB) sB hy.symm).mpr (hB y)
  | _, _, .allSet φ, k, hk, eA, sA, eB, sB, h => by
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero _)
    | succ k' =>
      have hk' : qrank φ ≤ k' := Nat.le_of_succ_le_succ hk
      have hrange : Set.range (fun s : Set A => msoType k' eA (Fin.cases s sA)) =
          Set.range (fun t : Set B => msoType k' eB (Fin.cases t sB)) :=
        congrArg (fun p => p.2.2) h
      constructor
      · intro hA t
        have ht : msoType k' eB (Fin.cases t sB) ∈
            Set.range (fun s : Set A => msoType k' eA (Fin.cases s sA)) := by
          rw [hrange]; exact ⟨t, rfl⟩
        rcases ht with ⟨s, hs⟩
        exact (msoType_adequacy φ hk' eA (Fin.cases s sA) eB (Fin.cases t sB) hs).mp (hA s)
      · intro hB s
        have hs : msoType k' eA (Fin.cases s sA) ∈
            Set.range (fun t : Set B => msoType k' eB (Fin.cases t sB)) := by
          rw [← hrange]; exact ⟨s, rfl⟩
        rcases hs with ⟨t, ht⟩
        exact (msoType_adequacy φ hk' eA (Fin.cases s sA) eB (Fin.cases t sB) ht.symm).mpr (hB t)

lemma msoType_comp {A B : Type u} [LT A] [LT B] :
    ∀ (k : ℕ) {n₁ n₂ m : ℕ} (σ : Fin n₁ → Fin n₂)
      (eA : Fin n₂ → A) (sA : Fin m → Set A) (eB : Fin n₂ → B) (sB : Fin m → Set B),
      msoType k eA sA = msoType k eB sB →
      msoType k (eA ∘ σ) sA = msoType k (eB ∘ σ) sB
  | 0, _, _, _, σ, eA, sA, eB, sB, h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2) h
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i j; exact congrFun (congrFun h1 (σ i)) (σ j)
    · funext i j; exact congrFun (congrFun h2 (σ i)) (σ j)
    · funext i j; exact congrFun (congrFun h3 (σ i)) j
  | k + 1, _, _, _, σ, eA, sA, eB, sB, h => by
    refine Prod.ext (msoType_comp k σ eA sA eB sB (congrArg Prod.fst h)) (Prod.ext ?_ ?_)
    · have hr := congrArg (fun p => p.2.1) h
      dsimp only [msoType] at hr
      ext t
      constructor
      · rintro ⟨x, rfl⟩
        have hx : msoType k (Fin.cases x eA) sA ∈
            Set.range (fun y : B => msoType k (Fin.cases y eB) sB) := by
          rw [← hr]; exact ⟨x, rfl⟩
        rcases hx with ⟨y, hy⟩
        refine ⟨y, ?_⟩
        have hcomp := msoType_comp k (Fin.cases (0 : Fin _) (fun i => (σ i).succ))
          (Fin.cases x eA) sA (Fin.cases y eB) sB hy.symm
        convert hcomp.symm using 2 <;> (funext i; refine Fin.cases rfl (fun _ => rfl) i)
      · rintro ⟨y, rfl⟩
        have hy : msoType k (Fin.cases y eB) sB ∈
            Set.range (fun x : A => msoType k (Fin.cases x eA) sA) := by
          rw [hr]; exact ⟨y, rfl⟩
        rcases hy with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hcomp := msoType_comp k (Fin.cases (0 : Fin _) (fun i => (σ i).succ))
          (Fin.cases x eA) sA (Fin.cases y eB) sB hx
        convert hcomp using 2 <;> (funext i; refine Fin.cases rfl (fun _ => rfl) i)
    · have hr := congrArg (fun p => p.2.2) h
      dsimp only [msoType] at hr
      ext t
      constructor
      · rintro ⟨s, rfl⟩
        have hs : msoType k eA (Fin.cases s sA) ∈
            Set.range (fun u : Set B => msoType k eB (Fin.cases u sB)) := by
          rw [← hr]; exact ⟨s, rfl⟩
        rcases hs with ⟨u, hu⟩
        exact ⟨u, (msoType_comp k σ eA (Fin.cases s sA) eB (Fin.cases u sB) hu.symm).symm⟩
      · rintro ⟨u, rfl⟩
        have hu : msoType k eB (Fin.cases u sB) ∈
            Set.range (fun s : Set A => msoType k eA (Fin.cases s sA)) := by
          rw [hr]; exact ⟨u, rfl⟩
        rcases hu with ⟨s, hs⟩
        exact ⟨s, msoType_comp k σ eA (Fin.cases s sA) eB (Fin.cases u sB) hs⟩

lemma msoType_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B] (e : A ≃o B) :
    ∀ (k : ℕ) {n m : ℕ} (eA : Fin n → A) (sA : Fin m → Set A),
      msoType k (fun i => e (eA i)) (fun j => e.symm ⁻¹' sA j) = msoType k eA sA
  | 0, _, _, eA, sA => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i j; exact propext e.injective.eq_iff
    · funext i j; exact propext e.lt_iff_lt
    · funext i j; exact propext (by simp [msoType])
  | k + 1, _, _, eA, sA => by
    refine Prod.ext (msoType_orderIso e k eA sA) (Prod.ext ?_ ?_)
    · ext t
      constructor
      · rintro ⟨y, rfl⟩
        refine ⟨e.symm y, ?_⟩
        have h := msoType_orderIso e k (Fin.cases (e.symm y) eA) sA
        refine h.symm.trans (congrArg (fun f => msoType k f _) ?_)
        funext i; rcases i with ⟨_ | l, _⟩ <;> simp
      · rintro ⟨x, rfl⟩
        refine ⟨e x, ?_⟩
        have h := msoType_orderIso e k (Fin.cases x eA) sA
        refine (congrArg (fun f => msoType k f _) ?_).trans h
        funext i; rcases i with ⟨_ | l, _⟩ <;> rfl
    · ext t
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨e ⁻¹' u, ?_⟩
        have h := msoType_orderIso e k eA (Fin.cases (e ⁻¹' u) sA)
        refine h.symm.trans (congrArg (msoType k _) ?_)
        funext j; rcases j with ⟨_ | l, _⟩
        · ext y; simp
        · rfl
      · rintro ⟨s, rfl⟩
        refine ⟨e.symm ⁻¹' s, ?_⟩
        have h := msoType_orderIso e k eA (Fin.cases s sA)
        refine (congrArg (msoType k _) ?_).trans h
        funext j; rcases j with ⟨_ | l, _⟩ <;> rfl

lemma msoType_orderIso_zero {A : Type u} {B : Type v} [Preorder A] [Preorder B] (e : A ≃o B) (k : ℕ) :
    msoType k (A := A) Fin.elim0 Fin.elim0 = msoType k (A := B) Fin.elim0 Fin.elim0 := by
  have h := msoType_orderIso e k Fin.elim0 Fin.elim0
  have h1 : (fun i : Fin 0 => e (Fin.elim0 i)) = Fin.elim0 := by funext i; exact Fin.elim0 i
  have h2 : (fun j : Fin 0 => e.symm ⁻¹' (Fin.elim0 j)) = Fin.elim0 := by funext j; exact Fin.elim0 j
  rw [h1, h2] at h
  exact h.symm

structure LexSum (I : Type v) (A : I → Type u) where
  fst : I
  snd : A fst

def LexSum.lt {I : Type v} {A : I → Type u} [LT I] [∀ i, LT (A i)] :
    LexSum I A → LexSum I A → Prop
  | ⟨i, a⟩, ⟨j, b⟩ => i < j ∨ ∃ h : i = j, h ▸ a < b

instance {I : Type v} {A : I → Type u} [LT I] [∀ i, LT (A i)] : LT (LexSum I A) where
  lt := LexSum.lt

lemma LexSum.ext_iff {I : Type v} {A : I → Type u} {x y : LexSum I A} :
    x = y ↔ ∃ h : x.fst = y.fst, h ▸ x.snd = y.snd := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · cases x; cases y; rintro ⟨h1, h2⟩; dsimp only at h1 h2; subst h1; subst h2; rfl

noncomputable def sliceEquiv {I : Type v} [DecidableEq I] {n : ℕ} (idx : Fin n → I) (i : I) :
    Fin (Fintype.card {r : Fin n // idx r = i}) ≃ {r : Fin n // idx r = i} :=
  (Fintype.equivFin {r : Fin n // idx r = i}).symm

lemma cast_slice_eq {I : Type v} {A : I → Type u} {n : ℕ} {idx : Fin n → I} {i : I}
    (e : ∀ r : Fin n, A (idx r)) (x y : {r : Fin n // idx r = i}) (h : x = y) :
    x.2 ▸ e x.1 = y.2 ▸ e y.1 := by
  subst h; rfl

lemma msoType_lexSum {I : Type v} [LT I] [DecidableEq I] {A B : I → Type u} [∀ i, LT (A i)] [∀ i, LT (B i)] :
    ∀ (k : ℕ) {n m : ℕ}
      (idx : Fin n → I)
      (eA : ∀ r : Fin n, A (idx r)) (eB : ∀ r : Fin n, B (idx r))
      (sA : Fin m → Set (LexSum I A)) (sB : Fin m → Set (LexSum I B)),
      (∀ i : I,
        msoType k (fun t => (sliceEquiv idx i t).2 ▸ eA (sliceEquiv idx i t).1)
          (fun j => {a : A i | ⟨i, a⟩ ∈ sA j}) =
        msoType k (fun t => (sliceEquiv idx i t).2 ▸ eB (sliceEquiv idx i t).1)
          (fun j => {b : B i | ⟨i, b⟩ ∈ sB j})) →
      msoType k (fun r => (⟨idx r, eA r⟩ : LexSum I A)) sA =
      msoType k (fun r => (⟨idx r, eB r⟩ : LexSum I B)) sB
  | 0, _, _, idx, eA, eB, sA, sB, h => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext r₁ r₂
      apply propext
      dsimp only [msoType]
      rw [LexSum.ext_iff, LexSum.ext_iff]
      by_cases hij : idx r₁ = idx r₂
      · simp only [hij, exists_true_left]
        have hi := congrArg Prod.fst (h (idx r₂))
        let t₁ := (sliceEquiv idx (idx r₂)).symm ⟨r₁, hij⟩
        let t₂ := (sliceEquiv idx (idx r₂)).symm ⟨r₂, rfl⟩
        have h12 := congrFun (congrFun hi t₁) t₂
        dsimp only [msoType] at h12
        have hA1 : (sliceEquiv idx (idx r₂) t₁).2 ▸ eA (sliceEquiv idx (idx r₂) t₁).1 = hij ▸ eA r₁ :=
          cast_slice_eq eA _ ⟨r₁, hij⟩ (Equiv.apply_symm_apply _ _)
        have hA2 : (sliceEquiv idx (idx r₂) t₂).2 ▸ eA (sliceEquiv idx (idx r₂) t₂).1 = eA r₂ :=
          cast_slice_eq eA _ ⟨r₂, rfl⟩ (Equiv.apply_symm_apply _ _)
        have hB1 : (sliceEquiv idx (idx r₂) t₁).2 ▸ eB (sliceEquiv idx (idx r₂) t₁).1 = hij ▸ eB r₁ :=
          cast_slice_eq eB _ ⟨r₁, hij⟩ (Equiv.apply_symm_apply _ _)
        have hB2 : (sliceEquiv idx (idx r₂) t₂).2 ▸ eB (sliceEquiv idx (idx r₂) t₂).1 = eB r₂ :=
          cast_slice_eq eB _ ⟨r₂, rfl⟩ (Equiv.apply_symm_apply _ _)
        rw [hA1, hA2, hB1, hB2] at h12
        exact iff_of_eq h12
      · simp [hij]
    · funext r₁ r₂
      apply propext
      change (idx r₁ < idx r₂ ∨ ∃ h : idx r₁ = idx r₂, h ▸ eA r₁ < eA r₂) ↔
        (idx r₁ < idx r₂ ∨ ∃ h : idx r₁ = idx r₂, h ▸ eB r₁ < eB r₂)
      apply or_congr_right
      by_cases hij : idx r₁ = idx r₂
      · simp only [hij, exists_true_left]
        have hi := congrArg (fun p => p.2.1) (h (idx r₂))
        let t₁ := (sliceEquiv idx (idx r₂)).symm ⟨r₁, hij⟩
        let t₂ := (sliceEquiv idx (idx r₂)).symm ⟨r₂, rfl⟩
        have h12 := congrFun (congrFun hi t₁) t₂
        dsimp only [msoType] at h12
        have hA1 : (sliceEquiv idx (idx r₂) t₁).2 ▸ eA (sliceEquiv idx (idx r₂) t₁).1 = hij ▸ eA r₁ :=
          cast_slice_eq eA _ ⟨r₁, hij⟩ (Equiv.apply_symm_apply _ _)
        have hA2 : (sliceEquiv idx (idx r₂) t₂).2 ▸ eA (sliceEquiv idx (idx r₂) t₂).1 = eA r₂ :=
          cast_slice_eq eA _ ⟨r₂, rfl⟩ (Equiv.apply_symm_apply _ _)
        have hB1 : (sliceEquiv idx (idx r₂) t₁).2 ▸ eB (sliceEquiv idx (idx r₂) t₁).1 = hij ▸ eB r₁ :=
          cast_slice_eq eB _ ⟨r₁, hij⟩ (Equiv.apply_symm_apply _ _)
        have hB2 : (sliceEquiv idx (idx r₂) t₂).2 ▸ eB (sliceEquiv idx (idx r₂) t₂).1 = eB r₂ :=
          cast_slice_eq eB _ ⟨r₂, rfl⟩ (Equiv.apply_symm_apply _ _)
        rw [hA1, hA2, hB1, hB2] at h12
        exact iff_of_eq h12
      · simp [hij]
    · funext r j
      have hi := congrArg (fun p => p.2.2) (h (idx r))
      let t := (sliceEquiv idx (idx r)).symm ⟨r, rfl⟩
      have ht := congrFun (congrFun hi t) j
      dsimp only [msoType, Set.mem_setOf_eq] at ht ⊢
      have hA : (sliceEquiv idx (idx r) t).2 ▸ eA (sliceEquiv idx (idx r) t).1 = eA r :=
        cast_slice_eq eA _ ⟨r, rfl⟩ (Equiv.apply_symm_apply _ _)
      have hB : (sliceEquiv idx (idx r) t).2 ▸ eB (sliceEquiv idx (idx r) t).1 = eB r :=
        cast_slice_eq eB _ ⟨r, rfl⟩ (Equiv.apply_symm_apply _ _)
      rw [hA, hB] at ht
      exact ht
  | k + 1, n, m, idx, eA, eB, sA, sB, h => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact msoType_lexSum k idx eA eB sA sB (fun i => congrArg Prod.fst (h i))
    · ext target
      constructor
      · rintro ⟨⟨i₀, a₀⟩, rfl⟩
        have hr := congrArg (fun p => p.2.1) (h i₀)
        dsimp only [msoType] at hr
        have ha₀ : msoType k (Fin.cases a₀ (fun t => (sliceEquiv idx i₀ t).2 ▸ eA (sliceEquiv idx i₀ t).1))
            (fun j => {a : A i₀ | ⟨i₀, a⟩ ∈ sA j}) ∈
            Set.range (fun b : B i₀ =>
              msoType k (Fin.cases b (fun t => (sliceEquiv idx i₀ t).2 ▸ eB (sliceEquiv idx i₀ t).1))
                (fun j => {b : B i₀ | ⟨i₀, b⟩ ∈ sB j})) := by
          rw [← hr]; exact ⟨a₀, rfl⟩
        rcases ha₀ with ⟨b₀, hb₀⟩
        refine ⟨⟨i₀, b₀⟩, ?_⟩
        let idx' : Fin (n + 1) → I := Fin.cases i₀ idx
        let eA' : ∀ r : Fin (n + 1), A (idx' r) := Fin.cases a₀ eA
        let eB' : ∀ r : Fin (n + 1), B (idx' r) := Fin.cases b₀ eB
        have hstep := msoType_lexSum k idx' eA' eB' sA sB (fun i => by
          by_cases hi : i = i₀
          · subst hi
            let σ : Fin (Fintype.card {r : Fin (n + 1) // idx' r = i}) →
                Fin (Fintype.card {r : Fin n // idx r = i} + 1) := fun t =>
              match ht : (sliceEquiv idx' i t).1 with
              | ⟨0, _⟩ => 0
              | ⟨r + 1, hr'⟩ =>
                ((sliceEquiv idx i).symm ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, by
                  have h2 := (sliceEquiv idx' i t).2
                  rw [ht] at h2
                  exact h2⟩).succ
            have hcomp := msoType_comp k σ _ _ _ _ hb₀.symm
            convert hcomp using 2
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => rfl
              | succ r =>
                simp only [Fin.cases_succ]
                exact cast_slice_eq eA ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => rfl
              | succ r =>
                simp only [Fin.cases_succ]
                exact cast_slice_eq eB ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm
          · let σ : Fin (Fintype.card {r : Fin (n + 1) // idx' r = i}) →
                Fin (Fintype.card {r : Fin n // idx r = i}) := fun t =>
              match ht : (sliceEquiv idx' i t).1 with
              | ⟨0, _⟩ => absurd (by
                  have h2 := (sliceEquiv idx' i t).2
                  rw [ht] at h2
                  exact h2.symm) hi
              | ⟨r + 1, hr'⟩ =>
                (sliceEquiv idx i).symm ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, by
                  have h2 := (sliceEquiv idx' i t).2
                  rw [ht] at h2
                  exact h2⟩
            have hcomp := msoType_comp k σ _ _ _ _ (congrArg Prod.fst (h i))
            convert hcomp using 2
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => exact absurd hidx.symm hi
              | succ r =>
                exact cast_slice_eq eA ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => exact absurd hidx.symm hi
              | succ r =>
                exact cast_slice_eq eB ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm)
        convert hstep.symm using 2 <;> (funext r; refine Fin.cases rfl (fun _ => rfl) r)
      · rintro ⟨⟨i₀, b₀⟩, rfl⟩
        have hr := congrArg (fun p => p.2.1) (h i₀)
        dsimp only [msoType] at hr
        have hb₀ : msoType k (Fin.cases b₀ (fun t => (sliceEquiv idx i₀ t).2 ▸ eB (sliceEquiv idx i₀ t).1))
            (fun j => {b : B i₀ | ⟨i₀, b⟩ ∈ sB j}) ∈
            Set.range (fun a : A i₀ =>
              msoType k (Fin.cases a (fun t => (sliceEquiv idx i₀ t).2 ▸ eA (sliceEquiv idx i₀ t).1))
                (fun j => {a : A i₀ | ⟨i₀, a⟩ ∈ sA j})) := by
          rw [hr]; exact ⟨b₀, rfl⟩
        rcases hb₀ with ⟨a₀, ha₀⟩
        refine ⟨⟨i₀, a₀⟩, ?_⟩
        let idx' : Fin (n + 1) → I := Fin.cases i₀ idx
        let eA' : ∀ r : Fin (n + 1), A (idx' r) := Fin.cases a₀ eA
        let eB' : ∀ r : Fin (n + 1), B (idx' r) := Fin.cases b₀ eB
        have hstep := msoType_lexSum k idx' eA' eB' sA sB (fun i => by
          by_cases hi : i = i₀
          · subst hi
            let σ : Fin (Fintype.card {r : Fin (n + 1) // idx' r = i}) →
                Fin (Fintype.card {r : Fin n // idx r = i} + 1) := fun t =>
              match ht : (sliceEquiv idx' i t).1 with
              | ⟨0, _⟩ => 0
              | ⟨r + 1, hr'⟩ =>
                ((sliceEquiv idx i).symm ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, by
                  have h2 := (sliceEquiv idx' i t).2
                  rw [ht] at h2
                  exact h2⟩).succ
            have hcomp := msoType_comp k σ _ _ _ _ ha₀
            convert hcomp using 2
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => rfl
              | succ r =>
                simp only [Fin.cases_succ]
                exact cast_slice_eq eA ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => rfl
              | succ r =>
                simp only [Fin.cases_succ]
                exact cast_slice_eq eB ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm
          · let σ : Fin (Fintype.card {r : Fin (n + 1) // idx' r = i}) →
                Fin (Fintype.card {r : Fin n // idx r = i}) := fun t =>
              match ht : (sliceEquiv idx' i t).1 with
              | ⟨0, _⟩ => absurd (by
                  have h2 := (sliceEquiv idx' i t).2
                  rw [ht] at h2
                  exact h2.symm) hi
              | ⟨r + 1, hr'⟩ =>
                (sliceEquiv idx i).symm ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, by
                  have h2 := (sliceEquiv idx' i t).2
                  rw [ht] at h2
                  exact h2⟩
            have hcomp := msoType_comp k σ _ _ _ _ (congrArg Prod.fst (h i))
            convert hcomp using 2
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => exact absurd hidx.symm hi
              | succ r =>
                exact cast_slice_eq eA ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm
            · funext t
              dsimp [σ]
              generalize hval : sliceEquiv idx' i t = x
              rcases x with ⟨⟨r, hr'⟩, hidx⟩
              cases r with
              | zero => exact absurd hidx.symm hi
              | succ r =>
                exact cast_slice_eq eB ⟨⟨r, Nat.lt_of_succ_lt_succ hr'⟩, _⟩ _ (Equiv.apply_symm_apply _ _).symm)
        convert hstep using 2 <;> (funext r; refine Fin.cases rfl (fun _ => rfl) r)
    · ext target
      constructor
      · rintro ⟨S, rfl⟩
        have hchoose : ∀ i : I, ∃ T : Set (B i),
            msoType k (fun t => (sliceEquiv idx i t).2 ▸ eA (sliceEquiv idx i t).1)
              (Fin.cases {a : A i | ⟨i, a⟩ ∈ S} (fun j => {a : A i | ⟨i, a⟩ ∈ sA j})) =
            msoType k (fun t => (sliceEquiv idx i t).2 ▸ eB (sliceEquiv idx i t).1)
              (Fin.cases T (fun j => {b : B i | ⟨i, b⟩ ∈ sB j})) := by
          intro i
          have hr := congrArg (fun p => p.2.2) (h i)
          dsimp only [msoType] at hr
          have hmem : msoType k (fun t => (sliceEquiv idx i t).2 ▸ eA (sliceEquiv idx i t).1)
              (Fin.cases {a : A i | ⟨i, a⟩ ∈ S} (fun j => {a : A i | ⟨i, a⟩ ∈ sA j})) ∈
              Set.range (fun T : Set (B i) =>
                msoType k (fun t => (sliceEquiv idx i t).2 ▸ eB (sliceEquiv idx i t).1)
                  (Fin.cases T (fun j => {b : B i | ⟨i, b⟩ ∈ sB j}))) := by
            rw [← hr]; exact ⟨{a : A i | ⟨i, a⟩ ∈ S}, rfl⟩
          rcases hmem with ⟨T, hT⟩
          exact ⟨T, hT.symm⟩
        choose T hT using hchoose
        refine ⟨{x : LexSum I B | x.snd ∈ T x.fst}, ?_⟩
        have hstep := msoType_lexSum k idx eA eB (Fin.cases S sA)
          (Fin.cases {x : LexSum I B | x.snd ∈ T x.fst} sB) (fun i => by
            convert hT i using 2
            · funext j; refine Fin.cases rfl (fun _ => rfl) j
            · funext j; refine Fin.cases rfl (fun _ => rfl) j)
        exact hstep.symm
      · rintro ⟨T, rfl⟩
        have hchoose : ∀ i : I, ∃ S : Set (A i),
            msoType k (fun t => (sliceEquiv idx i t).2 ▸ eA (sliceEquiv idx i t).1)
              (Fin.cases S (fun j => {a : A i | ⟨i, a⟩ ∈ sA j})) =
            msoType k (fun t => (sliceEquiv idx i t).2 ▸ eB (sliceEquiv idx i t).1)
              (Fin.cases {b : B i | ⟨i, b⟩ ∈ T} (fun j => {b : B i | ⟨i, b⟩ ∈ sB j})) := by
          intro i
          have hr := congrArg (fun p => p.2.2) (h i)
          dsimp only [msoType] at hr
          have hmem : msoType k (fun t => (sliceEquiv idx i t).2 ▸ eB (sliceEquiv idx i t).1)
              (Fin.cases {b : B i | ⟨i, b⟩ ∈ T} (fun j => {b : B i | ⟨i, b⟩ ∈ sB j})) ∈
              Set.range (fun S : Set (A i) =>
                msoType k (fun t => (sliceEquiv idx i t).2 ▸ eA (sliceEquiv idx i t).1)
                  (Fin.cases S (fun j => {a : A i | ⟨i, a⟩ ∈ sA j}))) := by
            rw [hr]; exact ⟨{b : B i | ⟨i, b⟩ ∈ T}, rfl⟩
          rcases hmem with ⟨S, hS⟩
          exact ⟨S, hS⟩
        choose S hS using hchoose
        refine ⟨{x : LexSum I A | x.snd ∈ S x.fst}, ?_⟩
        have hstep := msoType_lexSum k idx eA eB
          (Fin.cases {x : LexSum I A | x.snd ∈ S x.fst} sA) (Fin.cases T sB) (fun i => by
            convert hS i using 2
            · funext j; refine Fin.cases rfl (fun _ => rfl) j
            · funext j; refine Fin.cases rfl (fun _ => rfl) j)
        exact hstep

lemma msoType_lexSum_zero {I : Type v} [LT I] [DecidableEq I] {A B : I → Type u}
    [∀ i, LT (A i)] [∀ i, LT (B i)] (k : ℕ)
    (h : ∀ i : I, msoType k (A := A i) Fin.elim0 Fin.elim0 =
      msoType k (A := B i) Fin.elim0 Fin.elim0) :
    msoType k (A := LexSum I A) Fin.elim0 Fin.elim0 =
    msoType k (A := LexSum I B) Fin.elim0 Fin.elim0 := by
  have h1 := msoType_lexSum (I := I) (A := A) (B := B) k (n := 0) (m := 0)
    Fin.elim0 (fun r => Fin.elim0 r) (fun r => Fin.elim0 r) Fin.elim0 Fin.elim0 (fun i => by
      have hi := msoType_comp k (n₁ := Fintype.card {r : Fin 0 // Fin.elim0 r = i}) (n₂ := 0)
        (fun t => Fin.elim0 (sliceEquiv Fin.elim0 i t).1)
        (Fin.elim0 : Fin 0 → A i) Fin.elim0 (Fin.elim0 : Fin 0 → B i) Fin.elim0 (h i)
      exact (congrArg₂ (msoType k) (by funext t; exact Fin.elim0 (sliceEquiv Fin.elim0 i t).1)
          (by funext j; exact Fin.elim0 j)).trans (hi.trans
        (congrArg₂ (msoType k) (by funext t; exact Fin.elim0 (sliceEquiv Fin.elim0 i t).1)
          (by funext j; exact Fin.elim0 j))))
  exact (congrArg₂ (msoType k) (by funext r; exact Fin.elim0 r) rfl).trans (h1.trans
    (congrArg₂ (msoType k) (by funext r; exact Fin.elim0 r) rfl))

/-! ### Order isomorphisms for ordinals -/

noncomputable def ordType (k : ℕ) (α : Ordinal.{u}) : MSOType k 0 0 :=
  msoType k (A := α.ToType) Fin.elim0 Fin.elim0

lemma ordType_eq_Iio (k : ℕ) (α : Ordinal.{u}) :
    ordType k α = msoType k (A := Set.Iio α) Fin.elim0 Fin.elim0 :=
  (msoType_orderIso_zero Ordinal.ToType.mk k).symm

instance lexSumPreorder {I : Type v} {A : I → Type u} [LinearOrder I] [∀ i, LinearOrder (A i)] :
    Preorder (LexSum I A) where
  le x y := x = y ∨ x < y
  lt x y := x < y
  le_refl x := Or.inl rfl
  le_trans := by
    rintro x y z (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · rcases x with ⟨i, a⟩
      rcases y with ⟨j, b⟩
      rcases z with ⟨l, c⟩
      right
      rcases h1 with hij | ⟨rfl, hab⟩
      · rcases h2 with hjl | ⟨rfl, _⟩
        · exact Or.inl (lt_trans hij hjl)
        · exact Or.inl hij
      · rcases h2 with hjl | ⟨rfl, hbc⟩
        · exact Or.inl hjl
        · exact Or.inr ⟨rfl, lt_trans hab hbc⟩
  lt_iff_le_not_ge := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (heq | hba)
      · cases heq
        rcases h with hlt | ⟨_, hlt⟩
        · exact lt_irrefl _ hlt
        · exact lt_irrefl _ hlt
      · rcases h with hij | ⟨rfl, hab⟩
        · rcases hba with hji | ⟨rfl, _⟩
          · exact lt_asymm hij hji
          · exact lt_irrefl _ hij
        · rcases hba with hji | ⟨_, hba'⟩
          · exact lt_irrefl _ hji
          · exact lt_asymm hab hba'
    · rintro ⟨heq | h, hnot⟩
      · exact absurd (Or.inl heq.symm) hnot
      · exact h

def twoFamily (α β : Ordinal.{u}) : Fin 2 → Type (u + 1)
  | ⟨0, _⟩ => Set.Iio α
  | ⟨1, _⟩ => Set.Iio β

noncomputable instance (α β : Ordinal.{u}) (i : Fin 2) : LinearOrder (twoFamily α β i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (LinearOrder (Set.Iio α))
  | ⟨1, _⟩ => inferInstanceAs (LinearOrder (Set.Iio β))

noncomputable def addIioOrderIso (α β : Ordinal.{u}) :
    LexSum (Fin 2) (twoFamily α β) ≃o Set.Iio (α + β) where
  toFun := fun
    | ⟨⟨0, _⟩, x⟩ => ⟨x.1, lt_of_lt_of_le (show x.1 < α from x.2) le_self_add⟩
    | ⟨⟨1, _⟩, y⟩ => ⟨α + y.1, (add_lt_add_iff_left α).mpr y.2⟩
  invFun z :=
    if h : z.1 < α then
      ⟨⟨0, by decide⟩, ⟨z.1, h⟩⟩
    else
      ⟨⟨1, by decide⟩, ⟨z.1 - α, by
        have hle : α ≤ z.1 := le_of_not_gt h
        exact (Ordinal.sub_lt_of_le hle).mpr z.2⟩⟩
  left_inv := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i, hi, x with
    | 0, _, x =>
      have hx : x.1 < α := x.2
      simp only [hx, ↓reduceDIte]
      rw [LexSum.ext_iff]
      exact ⟨rfl, rfl⟩
    | 1, _, y =>
      have hnot : ¬ (α + y.1 < α) := not_lt.mpr le_self_add
      simp only [hnot, ↓reduceDIte]
      rw [LexSum.ext_iff]
      refine ⟨rfl, Subtype.ext (Ordinal.add_sub_cancel α y.1)⟩
  right_inv := by
    rintro ⟨z, hz⟩
    by_cases h : z < α
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (Ordinal.add_sub_cancel_of_le (le_of_not_gt h))
  map_rel_iff' := by
    rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩
    match i, hi, x, j, hj, y with
    | 0, _, x, 0, _, y =>
      change x.1 ≤ y.1 ↔ _
      constructor
      · intro hxy
        rcases eq_or_lt_of_le hxy with h | h
        · exact Or.inl (by cases Subtype.ext h; rfl)
        · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · rintro (heq | hlt)
        · cases heq; exact le_rfl
        · rcases hlt with h0 | ⟨_, hxy⟩
          · exact absurd h0 (lt_irrefl _)
          · exact le_of_lt hxy
    | 0, _, x, 1, _, y =>
      change x.1 ≤ α + y.1 ↔ _
      have hle : x.1 ≤ α + y.1 := le_of_lt (lt_of_lt_of_le x.2 le_self_add)
      simp only [hle, true_iff]
      exact Or.inr (Or.inl Nat.zero_lt_one)
    | 1, _, x, 0, _, y =>
      change α + x.1 ≤ y.1 ↔ _
      have hnot : ¬ (α + x.1 ≤ y.1) := not_le.mpr (lt_of_lt_of_le y.2 le_self_add)
      simp only [hnot, false_iff]
      rintro (heq | hlt)
      · cases heq
      · rcases hlt with h10 | ⟨heq, _⟩
        · exact absurd h10 (Nat.not_lt_zero _)
        · cases heq
    | 1, _, x, 1, _, y =>
      change α + x.1 ≤ α + y.1 ↔ _
      rw [add_le_add_iff_left]
      constructor
      · intro hxy
        rcases eq_or_lt_of_le hxy with h | h
        · exact Or.inl (by cases Subtype.ext h; rfl)
        · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · rintro (heq | hlt)
        · cases heq; exact le_rfl
        · rcases hlt with h1 | ⟨_, hxy⟩
          · exact absurd h1 (lt_irrefl _)
          · exact le_of_lt hxy

lemma ordType_add_congr (k : ℕ) {α₁ α₂ β₁ β₂ : Ordinal.{u}}
    (hα : ordType k α₁ = ordType k α₂) (hβ : ordType k β₁ = ordType k β₂) :
    ordType k (α₁ + β₁) = ordType k (α₂ + β₂) := by
  rw [ordType_eq_Iio, ordType_eq_Iio] at hα hβ ⊢
  rw [← msoType_orderIso_zero (addIioOrderIso α₁ β₁) k,
      ← msoType_orderIso_zero (addIioOrderIso α₂ β₂) k]
  apply msoType_lexSum_zero
  intro i
  fin_cases i
  · exact hα
  · exact hβ

noncomputable def seqIioOrderIso (f : ℕ → Ordinal.{u}) (L : Ordinal.{u})
    (hf0 : f 0 = 0) (hfmono : ∀ n, f n ≤ f (n + 1)) (hfle : ∀ n, f n ≤ L)
    (hfcof : ∀ z < L, ∃ n, z < f n) :
    LexSum ℕ (fun n => Set.Iio (f (n + 1) - f n)) ≃o Set.Iio L where
  toFun x := ⟨f x.fst + x.snd.1, by
    have h1 : f x.fst + x.snd.1 < f (x.fst + 1) := by
      have := (add_lt_add_iff_left (f x.fst)).mpr x.snd.2
      rwa [Ordinal.add_sub_cancel_of_le (hfmono x.fst)] at this
    exact lt_of_lt_of_le h1 (hfle (x.fst + 1))⟩
  invFun z := by
    classical
    have hex : ∃ n, z.1 < f (n + 1) := by
      rcases hfcof z.1 z.2 with ⟨n, hn⟩
      cases n with
      | zero => rw [hf0] at hn; exact absurd hn (not_lt_of_ge (zero_le))
      | succ k => exact ⟨k, hn⟩
    let n := Nat.find hex
    have hlt : z.1 < f (n + 1) := Nat.find_spec hex
    have hle : f n ≤ z.1 := by
      cases hn : n with
      | zero => rw [hf0]; exact zero_le
      | succ k => exact le_of_not_gt (Nat.find_min hex (by change k < n; rw [hn]; exact Nat.lt_succ_self k))
    exact ⟨n, ⟨z.1 - f n, (Ordinal.sub_lt_of_le hle).mpr (by rwa [Ordinal.add_sub_cancel_of_le (hfmono n)])⟩⟩
  left_inv := by
    classical
    rintro ⟨n, ⟨x, hx⟩⟩
    have hlt : f n + x < f (n + 1) := by
      have := (add_lt_add_iff_left (f n)).mpr hx
      rwa [Ordinal.add_sub_cancel_of_le (hfmono n)] at this
    have hfind : Nat.find (show ∃ k, f n + x < f (k + 1) from ⟨n, hlt⟩) = n := by
      apply le_antisymm
      · exact Nat.find_min' _ hlt
      · by_contra hlt'
        push_neg at hlt'
        have hspec := Nat.find_spec (show ∃ k, f n + x < f (k + 1) from ⟨n, hlt⟩)
        have hmono_all : ∀ a b, a ≤ b → f a ≤ f b := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | step _ ih => exact le_trans ih (hfmono _)
        have hle1 : f (Nat.find (show ∃ k, f n + x < f (k + 1) from ⟨n, hlt⟩) + 1) ≤ f n :=
          hmono_all _ _ hlt'
        exact not_lt_of_ge (le_trans hle1 le_self_add) hspec
    rw [LexSum.ext_iff]
    refine ⟨hfind, ?_⟩
    dsimp only
    have hval : ∀ {m : ℕ} (hm : m = n) (h : f n + x - f m < f (m + 1) - f m),
        (hm ▸ (⟨f n + x - f m, h⟩ : Set.Iio (f (m + 1) - f m))) = ⟨x, hx⟩ := by
      rintro _ rfl _; ext; exact Ordinal.add_sub_cancel (f _) x
    exact hval hfind _
  right_inv := by
    classical
    rintro ⟨z, hz⟩
    dsimp only
    ext
    set hex : ∃ n, z < f (n + 1) := by
      rcases hfcof z hz with ⟨n, hn⟩
      cases n with
      | zero => rw [hf0] at hn; exact absurd hn (not_lt_of_ge (zero_le))
      | succ k => exact ⟨k, hn⟩
    have hle : f (Nat.find hex) ≤ z := by
      cases h : Nat.find hex with
      | zero => rw [hf0]; exact zero_le
      | succ k =>
        have hk : k < Nat.find hex := by rw [h]; exact Nat.lt_succ_self k
        exact le_of_not_gt (Nat.find_min hex hk)
    exact Ordinal.add_sub_cancel_of_le hle
  map_rel_iff' := by
    have hmono_all : ∀ a b, a ≤ b → f a ≤ f b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact le_trans ih (hfmono _)
    rintro ⟨i, ⟨a, ha⟩⟩ ⟨j, ⟨b, hb⟩⟩
    change f i + a ≤ f j + b ↔ _
    constructor
    · intro hle
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Or.inr (Or.inl hij)
      · have hab : a ≤ b := (add_le_add_iff_left (f i)).mp hle
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, hlt⟩)
      · have h1 : f j + b < f (j + 1) := by
          have := (add_lt_add_iff_left (f j)).mpr hb
          rwa [Ordinal.add_sub_cancel_of_le (hfmono j)] at this
        have h2 : f (j + 1) ≤ f i := hmono_all _ _ hji
        have h3 : f j + b < f i + a := lt_of_lt_of_le h1 (le_trans h2 le_self_add)
        exact absurd hle (not_le_of_gt h3)
    · rintro (heq | hlt)
      · cases heq; exact le_rfl
      · rcases hlt with hij | ⟨rfl, hab⟩
        · have h1 : f i + a < f (i + 1) := by
            have := (add_lt_add_iff_left (f i)).mpr ha
            rwa [Ordinal.add_sub_cancel_of_le (hfmono i)] at this
          exact le_of_lt (lt_of_lt_of_le h1 (le_trans (hmono_all _ _ hij) le_self_add))
        · exact (add_le_add_iff_left (f i)).mpr (le_of_lt hab)

lemma msoType_Iio_congr (k : ℕ) {α β : Ordinal.{u}} (h : α = β) :
    msoType k (A := Set.Iio α) Fin.elim0 Fin.elim0 =
    msoType k (A := Set.Iio β) Fin.elim0 Fin.elim0 := by
  subst h; rfl

lemma omega0_opow_succ_eq_sum (k n : ℕ) :
    ordType k ((Ordinal.omega0 : Ordinal.{u}) ^ ((n + 1 : ℕ) : Ordinal.{u})) =
    msoType k (A := LexSum ℕ (fun _ : ℕ => Set.Iio ((Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}))))
      Fin.elim0 Fin.elim0 := by
  rw [ordType_eq_Iio]
  let ω : Ordinal.{u} := Ordinal.omega0
  let f : ℕ → Ordinal.{u} := fun j => ω ^ (n : Ordinal.{u}) * (j : Ordinal.{u})
  have hdiff : ∀ j : ℕ, f (j + 1) - f j = ω ^ (n : Ordinal.{u}) := by
    intro j
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Ordinal.add_sub_cancel]
  have hmono : ∀ j : ℕ, f j ≤ f (j + 1) := by
    intro j; dsimp [f]; exact mul_le_mul_right (by norm_cast; exact Nat.le_succ j) _
  have hle : ∀ j : ℕ, f j ≤ ω ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
    intro j
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one]
    exact mul_le_mul_right (le_of_lt (Ordinal.natCast_lt_omega0 j)) _
  have hcof : ∀ z < ω ^ ((n + 1 : ℕ) : Ordinal.{u}), ∃ j : ℕ, z < f j := by
    intro z hz
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one] at hz
    have hpos : (0 : Ordinal.{u}) < ω ^ (n : Ordinal.{u}) :=
      Ordinal.opow_pos _ Ordinal.omega0_pos
    have hq : z / ω ^ (n : Ordinal.{u}) < ω := by
      rwa [← Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)]
    rcases Ordinal.lt_omega0.mp hq with ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    dsimp [f]
    have hmod : z % ω ^ (n : Ordinal.{u}) < ω ^ (n : Ordinal.{u}) :=
      Ordinal.mod_lt z (ne_of_gt hpos)
    calc z = ω ^ (n : Ordinal.{u}) * (z / ω ^ (n : Ordinal.{u})) + z % ω ^ (n : Ordinal.{u}) :=
          (Ordinal.div_add_mod z _).symm
      _ = ω ^ (n : Ordinal.{u}) * (j : Ordinal.{u}) + z % ω ^ (n : Ordinal.{u}) := by rw [hj]
      _ < ω ^ (n : Ordinal.{u}) * (j : Ordinal.{u}) + ω ^ (n : Ordinal.{u}) :=
          (add_lt_add_iff_left _).mpr hmod
      _ = ω ^ (n : Ordinal.{u}) * ((j + 1 : ℕ) : Ordinal.{u}) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  have e1 := seqIioOrderIso f (ω ^ ((n + 1 : ℕ) : Ordinal.{u})) (by simp [f]) hmono hle hcof
  rw [← msoType_orderIso_zero e1 k]
  apply msoType_lexSum_zero
  intro j
  exact msoType_Iio_congr k (hdiff j)

lemma ordType_omega0_opow_succ_congr (k n₁ n₂ : ℕ)
    (h : ordType k ((Ordinal.omega0 : Ordinal.{u}) ^ (n₁ : Ordinal.{u})) =
      ordType k ((Ordinal.omega0 : Ordinal.{u}) ^ (n₂ : Ordinal.{u}))) :
    ordType k ((Ordinal.omega0 : Ordinal.{u}) ^ ((n₁ + 1 : ℕ) : Ordinal.{u})) =
    ordType k ((Ordinal.omega0 : Ordinal.{u}) ^ ((n₂ + 1 : ℕ) : Ordinal.{u})) := by
  rw [omega0_opow_succ_eq_sum, omega0_opow_succ_eq_sum]
  rw [ordType_eq_Iio, ordType_eq_Iio] at h
  exact msoType_lexSum_zero k (fun _ => h)

lemma omega0_opow_sub_of_lt {a b : Ordinal.{u}} (hab : a < b) :
    (Ordinal.omega0 : Ordinal.{u}) ^ b - (Ordinal.omega0 : Ordinal.{u}) ^ a =
    (Ordinal.omega0 : Ordinal.{u}) ^ b := by
  have hadd : (Ordinal.omega0 : Ordinal.{u}) ^ a + (Ordinal.omega0 : Ordinal.{u}) ^ b =
      (Ordinal.omega0 : Ordinal.{u}) ^ b :=
    Ordinal.add_omega0_opow ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hab)
  conv_lhs => rw [← hadd]
  exact Ordinal.add_sub_cancel _ _

lemma omegaToOmega_eq_sum (k q p : ℕ) (hp : 0 < p) :
    ordType k omegaToOmega.{u} =
    msoType k (A := LexSum ℕ (fun j : ℕ =>
      Set.Iio ((Ordinal.omega0 : Ordinal.{u}) ^ ((q + j * p : ℕ) : Ordinal.{u}))))
      Fin.elim0 Fin.elim0 := by
  rw [ordType_eq_Iio]
  let ω : Ordinal.{u} := Ordinal.omega0
  let f : ℕ → Ordinal.{u}
    | 0 => 0
    | j + 1 => ω ^ ((q + j * p : ℕ) : Ordinal.{u})
  have hdiff : ∀ j : ℕ, f (j + 1) - f j = ω ^ ((q + j * p : ℕ) : Ordinal.{u}) := by
    intro j
    cases j with
    | zero => simp [f]
    | succ m =>
      dsimp [f]
      apply omega0_opow_sub_of_lt
      exact Nat.cast_lt.mpr (by nlinarith)
  have hmono : ∀ j : ℕ, f j ≤ f (j + 1) := by
    intro j
    cases j with
    | zero => exact zero_le
    | succ m =>
      dsimp [f]
      exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Nat.cast_le.mpr (by nlinarith))
  have hle : ∀ j : ℕ, f j ≤ omegaToOmega.{u} := by
    intro j
    cases j with
    | zero => exact zero_le
    | succ m =>
      dsimp [f, omegaToOmega]
      exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_of_lt (Ordinal.natCast_lt_omega0 _))
  have hcof : ∀ z < omegaToOmega.{u}, ∃ j : ℕ, z < f j := by
    intro z hz
    dsimp [omegaToOmega] at hz
    have hlog : Ordinal.log ω z < ω := by
      by_cases hz0 : z = 0
      · subst hz0; simp only [Ordinal.log_zero_right]; exact Ordinal.omega0_pos
      · exact Ordinal.lt_log_of_lt_opow (ne_of_gt Ordinal.omega0_pos) hz
    rcases Ordinal.lt_omega0.mp hlog with ⟨m, hm⟩
    refine ⟨m + 2, ?_⟩
    dsimp [f]
    have hlt_exp : ((m + 1 : ℕ) : Ordinal.{u}) ≤ ((q + (m + 1) * p : ℕ) : Ordinal.{u}) := by
      norm_cast
      nlinarith
    have hzlt : z < ω ^ ((m + 1 : ℕ) : Ordinal.{u}) := by
      by_cases hz0 : z = 0
      · subst hz0; exact Ordinal.opow_pos _ Ordinal.omega0_pos
      · rw [Nat.cast_add, Nat.cast_one, ← hm, ← Order.succ_eq_add_one]
        exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 z
    exact lt_of_lt_of_le hzlt (Ordinal.opow_le_opow_right Ordinal.omega0_pos hlt_exp)
  have e1 := seqIioOrderIso f omegaToOmega.{u} rfl hmono hle hcof
  rw [← msoType_orderIso_zero e1 k]
  apply msoType_lexSum_zero
  intro j
  exact msoType_Iio_congr k (hdiff j)

lemma monadicEquivalent_omegaToOmega_mul_two :
    MonadicEquivalent omegaToOmega.{u} (omegaToOmega * 2) := by
  intro φ
  let k := qrank φ
  suffices h : ordType k omegaToOmega.{u} = ordType k (omegaToOmega * 2) by
    exact msoType_adequacy φ (le_refl k) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 h
  let g : ℕ → MSOType k 0 0 := fun n => ordType k ((Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}))
  have hnotinj : ¬ Function.Injective g := fun hinj => by
    haveI : Finite ℕ := Finite.of_injective g hinj
    exact not_finite ℕ
  rw [Function.Injective] at hnotinj
  push_neg at hnotinj
  rcases hnotinj with ⟨a, b, hab, hne⟩
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  let p := b - a
  have hp : 0 < p := Nat.sub_pos_of_lt hlt
  have hper0 : g (a + p) = g a := by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hab.symm
  have hper_shift : ∀ r : ℕ, g (a + r + p) = g (a + r) := by
    intro r
    induction r with
    | zero => simpa using hper0
    | succ r ih =>
      have : a + (r + 1) + p = (a + r + p) + 1 := by omega
      rw [this]
      exact ordType_omega0_opow_succ_congr k _ _ ih
  have hper_mul : ∀ r j : ℕ, g (a + r + j * p) = g (a + r) := by
    intro r j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : a + r + (j + 1) * p = a + (r + j * p) + p := by ring
      have h2 : a + (r + j * p) = a + r + j * p := by ring
      rw [h1, hper_shift (r + j * p), h2, ih]
  have hω_eq : ∀ r : ℕ, ordType k omegaToOmega.{u} = g (a + r + 1) := by
    intro r
    rw [omegaToOmega_eq_sum k (a + r) p hp]
    dsimp [g]
    rw [omega0_opow_succ_eq_sum k (a + r)]
    apply msoType_lexSum_zero
    intro j
    have hj := hper_mul r j
    dsimp [g] at hj
    rwa [ordType_eq_Iio, ordType_eq_Iio] at hj
  have h1 : ordType k omegaToOmega.{u} = g (a + 1) := by simpa using hω_eq 0
  have h2 : ordType k omegaToOmega.{u} = g (a + 2) := by simpa [add_assoc] using hω_eq 1
  have hmul2 : omegaToOmega.{u} * 2 = omegaToOmega.{u} + omegaToOmega.{u} := by
    rw [Ordinal.mul_two]
  rw [hmul2]
  have hadd := ordType_add_congr k h1 h2
  rw [hadd]
  have habsorb : (Ordinal.omega0 : Ordinal.{u}) ^ ((a + 1 : ℕ) : Ordinal.{u}) +
      (Ordinal.omega0 : Ordinal.{u}) ^ ((a + 2 : ℕ) : Ordinal.{u}) =
      (Ordinal.omega0 : Ordinal.{u}) ^ ((a + 2 : ℕ) : Ordinal.{u}) :=
    Ordinal.add_omega0_opow
      ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Nat.cast_lt.mpr (by omega)))
  rw [habsorb]
  exact h2

/-! ### Part 2: First-order definability below ω^ω and uniqueness -/

inductive FOFormula : ℕ → Type
  | equal {n : ℕ} : Fin n → Fin n → FOFormula n
  | less {n : ℕ} : Fin n → Fin n → FOFormula n
  | neg {n : ℕ} : FOFormula n → FOFormula n
  | conj {n : ℕ} : FOFormula n → FOFormula n → FOFormula n
  | allElem {n : ℕ} : FOFormula (n + 1) → FOFormula n

def FOFormula.toFormula : {n : ℕ} → FOFormula n → Formula n 0
  | _, .equal i j => .equal i j
  | _, .less i j => .less i j
  | _, .neg φ => .neg φ.toFormula
  | _, .conj φ ψ => .conj φ.toFormula ψ.toFormula
  | _, .allElem φ => .allElem φ.toFormula

def FOFormula.holds {A : Type u} [LT A] : {n : ℕ} → FOFormula n → (Fin n → A) → Prop
  | _, .equal i j, e => e i = e j
  | _, .less i j, e => e i < e j
  | _, .neg φ, e => ¬ φ.holds e
  | _, .conj φ ψ, e => φ.holds e ∧ ψ.holds e
  | _, .allElem φ, e => ∀ x : A, φ.holds (Fin.cases x e)

lemma FOFormula.toFormula_holds {A : Type u} [LT A] :
    ∀ {n : ℕ} (φ : FOFormula n) (e : Fin n → A),
      φ.toFormula.holds e Fin.elim0 ↔ φ.holds e
  | _, .equal _ _, _ => Iff.rfl
  | _, .less _ _, _ => Iff.rfl
  | _, .neg φ, e => not_congr (φ.toFormula_holds e)
  | _, .conj φ ψ, e => and_congr (φ.toFormula_holds e) (ψ.toFormula_holds e)
  | _, .allElem φ, e => forall_congr' (fun x => φ.toFormula_holds (Fin.cases x e))

lemma FOFormula.holds_orderIso {A : Type u} {B : Type v} [Preorder A] [Preorder B] (iso : A ≃o B) :
    ∀ {n : ℕ} (φ : FOFormula n) (e : Fin n → A),
      φ.holds (fun i => iso (e i)) ↔ φ.holds e
  | _, .equal _ _, _ => iso.injective.eq_iff
  | _, .less _ _, _ => iso.lt_iff_lt
  | _, .neg φ, e => not_congr (φ.holds_orderIso iso e)
  | _, .conj φ ψ, e => and_congr (φ.holds_orderIso iso e) (ψ.holds_orderIso iso e)
  | _, .allElem φ, e => by
    constructor
    · intro h x
      have hx := h (iso x)
      refine (φ.holds_orderIso iso (Fin.cases x e)).mp ?_
      convert hx using 1
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    · intro h y
      have hy := (φ.holds_orderIso iso (Fin.cases (iso.symm y) e)).mpr (h (iso.symm y))
      convert hy using 1
      funext i; refine Fin.cases (by simp) (fun _ => rfl) i

def FOFormula.map : {n k : ℕ} → (Fin n → Fin k) → FOFormula n → FOFormula k
  | _, _, f, .equal i j => .equal (f i) (f j)
  | _, _, f, .less i j => .less (f i) (f j)
  | _, _, f, .neg φ => .neg (φ.map f)
  | _, _, f, .conj φ ψ => .conj (φ.map f) (ψ.map f)
  | _, _, f, .allElem φ => .allElem (φ.map (Fin.cases 0 (fun i => (f i).succ)))

lemma FOFormula.map_holds {A : Type u} [LT A] :
    ∀ {n k : ℕ} (f : Fin n → Fin k) (φ : FOFormula n) (e : Fin k → A),
      (φ.map f).holds e ↔ φ.holds (e ∘ f)
  | _, _, _, .equal _ _, _ => Iff.rfl
  | _, _, _, .less _ _, _ => Iff.rfl
  | _, _, f, .neg φ, e => not_congr (φ.map_holds f e)
  | _, _, f, .conj φ ψ, e => and_congr (φ.map_holds f e) (ψ.map_holds f e)
  | _, _, f, .allElem φ, e => by
    apply forall_congr'
    intro x
    rw [φ.map_holds]
    have hcomp : Fin.cases x e ∘ Fin.cases 0 (fun i => (f i).succ) = Fin.cases x (e ∘ f) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    rw [hcomp]

def FOFormula.disj {n : ℕ} (φ ψ : FOFormula n) : FOFormula n :=
  .neg (.conj (.neg φ) (.neg ψ))

def FOFormula.imp {n : ℕ} (φ ψ : FOFormula n) : FOFormula n :=
  .disj (.neg φ) ψ

def FOFormula.exElem {n : ℕ} (φ : FOFormula (n + 1)) : FOFormula n :=
  .neg (.allElem (.neg φ))

def FOFormula.le {n : ℕ} (i j : Fin n) : FOFormula n :=
  .disj (.less i j) (.equal i j)

@[simp] lemma FOFormula.disj_holds {A : Type u} [LT A] {n : ℕ} (φ ψ : FOFormula n) (e : Fin n → A) :
    (φ.disj ψ).holds e ↔ φ.holds e ∨ ψ.holds e := by
  simp only [FOFormula.disj, FOFormula.holds]; rw [not_and_or, not_not, not_not]

@[simp] lemma FOFormula.imp_holds {A : Type u} [LT A] {n : ℕ} (φ ψ : FOFormula n) (e : Fin n → A) :
    (φ.imp ψ).holds e ↔ (φ.holds e → ψ.holds e) := by
  simp [FOFormula.imp, FOFormula.holds, imp_iff_not_or]

@[simp] lemma FOFormula.exElem_holds {A : Type u} [LT A] {n : ℕ} (φ : FOFormula (n + 1)) (e : Fin n → A) :
    φ.exElem.holds e ↔ ∃ x : A, φ.holds (Fin.cases x e) := by
  simp [FOFormula.exElem, FOFormula.holds]

@[simp] lemma FOFormula.le_holds {A : Type u} [PartialOrder A] {n : ℕ} (i j : Fin n) (e : Fin n → A) :
    (FOFormula.le i j).holds e ↔ e i ≤ e j := by
  simp [FOFormula.le, FOFormula.holds, le_iff_lt_or_eq]

def FOFormula.relLt : {n : ℕ} → FOFormula n → FOFormula (n + 1)
  | _, .equal i j => .equal i.castSucc j.castSucc
  | _, .less i j => .less i.castSucc j.castSucc
  | _, .neg φ => .neg φ.relLt
  | _, .conj φ ψ => .conj φ.relLt ψ.relLt
  | n, .allElem φ => .allElem (.imp (.less 0 (Fin.last (n + 1))) φ.relLt)

def FOFormula.relGe : {n : ℕ} → FOFormula n → FOFormula (n + 1)
  | _, .equal i j => .equal i.castSucc j.castSucc
  | _, .less i j => .less i.castSucc j.castSucc
  | _, .neg φ => .neg φ.relGe
  | _, .conj φ ψ => .conj φ.relGe ψ.relGe
  | n, .allElem φ => .allElem (.imp (.le (Fin.last (n + 1)) 0) φ.relGe)

lemma fin_cases_snoc_last {A : Type u} {n : ℕ} (x a : A) (e : Fin n → A) :
    Fin.cases x (Fin.snoc (α := fun _ => A) e a) (Fin.last (n + 1)) = a := by
  rw [← Fin.succ_last, Fin.cases_succ, Fin.snoc_last]

lemma fin_cases_snoc {A : Type u} {n : ℕ} (x a : A) (e : Fin n → A) :
    Fin.cases x (Fin.snoc (α := fun _ => A) e a) = Fin.snoc (α := fun _ => A) (Fin.cases x e) a := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.snoc]
  · intro j
    simp only [Fin.cases_succ]
    by_cases hj : j.1 < n
    · have hj' : (j.succ : Fin (n + 2)).1 < n + 1 := Nat.succ_lt_succ hj
      simp only [Fin.snoc, hj, hj', ↓reduceDIte, cast_eq]
      rfl
    · have hj_eq : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
      subst hj_eq
      rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]

lemma FOFormula.relLt_holds {A : Type u} [PartialOrder A] (a : A) :
    ∀ {n : ℕ} (φ : FOFormula n) (e : Fin n → Set.Iio a),
      φ.relLt.holds (Fin.snoc (fun i => (e i).1) a) ↔ φ.holds e
  | _, .equal i j, e => by
    simp [FOFormula.relLt, FOFormula.holds, Fin.snoc_castSucc, Subtype.ext_iff]
  | _, .less i j, e => by
    simp [FOFormula.relLt, FOFormula.holds, Fin.snoc_castSucc]
  | _, .neg φ, e => not_congr (φ.relLt_holds a e)
  | _, .conj φ ψ, e => and_congr (φ.relLt_holds a e) (ψ.relLt_holds a e)
  | n, .allElem φ, e => by
    simp only [FOFormula.relLt, FOFormula.holds, FOFormula.imp_holds]
    constructor
    · intro h x
      have hx := h x.1 (by rw [Fin.cases_zero, fin_cases_snoc_last]; exact x.2)
      rw [fin_cases_snoc] at hx
      rw [show Fin.cases x.1 (fun i => (e i).1) = fun i => ((Fin.cases x e : Fin (n + 1) → Set.Iio a) i).1 by
        funext i; rcases i with ⟨_ | k, _⟩ <;> rfl] at hx
      exact (φ.relLt_holds a (Fin.cases x e)).mp hx
    · intro h x hx
      rw [Fin.cases_zero, fin_cases_snoc_last] at hx
      rw [fin_cases_snoc]
      have h1 := (φ.relLt_holds a (Fin.cases ⟨x, hx⟩ e)).mpr (h ⟨x, hx⟩)
      have hfun : Fin.cases x (fun i => (e i).1) =
          fun i => ((Fin.cases (⟨x, hx⟩ : Set.Iio a) e : Fin (n + 1) → Set.Iio a) i).1 := by
        funext i; rcases i with ⟨_ | k, _⟩ <;> rfl
      rw [hfun]
      exact h1

lemma FOFormula.relGe_holds {A : Type u} [PartialOrder A] (a : A) :
    ∀ {n : ℕ} (φ : FOFormula n) (e : Fin n → Set.Ici a),
      φ.relGe.holds (Fin.snoc (fun i => (e i).1) a) ↔ φ.holds e
  | _, .equal i j, e => by
    simp [FOFormula.relGe, FOFormula.holds, Fin.snoc_castSucc, Subtype.ext_iff]
  | _, .less i j, e => by
    simp [FOFormula.relGe, FOFormula.holds, Fin.snoc_castSucc]
  | _, .neg φ, e => not_congr (φ.relGe_holds a e)
  | _, .conj φ ψ, e => and_congr (φ.relGe_holds a e) (ψ.relGe_holds a e)
  | n, .allElem φ, e => by
    simp only [FOFormula.relGe, FOFormula.holds, FOFormula.imp_holds, FOFormula.le_holds]
    constructor
    · intro h x
      have hx := h x.1 (by rw [Fin.cases_zero, fin_cases_snoc_last]; exact x.2)
      rw [fin_cases_snoc] at hx
      rw [show Fin.cases x.1 (fun i => (e i).1) = fun i => ((Fin.cases x e : Fin (n + 1) → Set.Ici a) i).1 by
        funext i; rcases i with ⟨_ | k, _⟩ <;> rfl] at hx
      exact (φ.relGe_holds a (Fin.cases x e)).mp hx
    · intro h x hx
      rw [Fin.cases_zero, fin_cases_snoc_last] at hx
      rw [fin_cases_snoc]
      have h1 := (φ.relGe_holds a (Fin.cases ⟨x, hx⟩ e)).mpr (h ⟨x, hx⟩)
      have hfun : Fin.cases x (fun i => (e i).1) =
          fun i => ((Fin.cases (⟨x, hx⟩ : Set.Ici a) e : Fin (n + 1) → Set.Ici a) i).1 := by
        funext i; rcases i with ⟨_ | k, _⟩ <;> rfl
      rw [hfun]
      exact h1

def iioIioOrderIso {γ : Ordinal.{u}} (a : Set.Iio γ) :
    Set.Iio a ≃o Set.Iio a.1 where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, lt_trans (show y.1 < a.1 from y.2) (show a.1 < γ from a.2)⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

noncomputable def iciIioOrderIso {γ : Ordinal.{u}} (a : Set.Iio γ) :
    Set.Ici a ≃o Set.Iio (γ - a.1) where
  toFun x := ⟨x.1.1 - a.1, (Ordinal.sub_lt_of_le x.2).mpr (by
    rw [Ordinal.add_sub_cancel_of_le (le_of_lt a.2)]; exact x.1.2)⟩
  invFun y := ⟨⟨a.1 + y.1, by
    have := (add_lt_add_iff_left a.1).mpr y.2
    rwa [Ordinal.add_sub_cancel_of_le (le_of_lt a.2)] at this⟩, show a.1 ≤ a.1 + y.1 from le_self_add⟩
  left_inv x := by
    ext
    exact Ordinal.add_sub_cancel_of_le x.2
  right_inv y := by
    ext
    exact Ordinal.add_sub_cancel a.1 y.1
  map_rel_iff' := by
    rintro ⟨⟨x, hx⟩, hax⟩ ⟨⟨y, hy⟩, hay⟩
    change x - a.1 ≤ y - a.1 ↔ x ≤ y
    constructor
    · intro h
      have := (add_le_add_iff_left a.1).mpr h
      rwa [Ordinal.add_sub_cancel_of_le hax, Ordinal.add_sub_cancel_of_le hay] at this
    · intro h
      have h1 : a.1 + (x - a.1) ≤ a.1 + (y - a.1) := by
        rwa [Ordinal.add_sub_cancel_of_le hax, Ordinal.add_sub_cancel_of_le hay]
      exact (add_le_add_iff_left a.1).mp h1

lemma relLt_holds_ordinal {γ : Ordinal.{u}} (φ : FOFormula 0) (a : Set.Iio γ) :
    φ.relLt.holds ![a] ↔ φ.holds (A := Set.Iio a.1) Fin.elim0 := by
  have h1 := φ.relLt_holds a Fin.elim0
  have hsnoc : Fin.snoc (fun i : Fin 0 => (Fin.elim0 i : Set.Iio a).1) a = ![a] := by
    funext i; fin_cases i; rfl
  rw [hsnoc] at h1
  rw [h1]
  have h2 := φ.holds_orderIso (iioIioOrderIso a) Fin.elim0
  have hfun : (fun i : Fin 0 => (iioIioOrderIso a) (Fin.elim0 i)) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [hfun] at h2
  exact h2.symm

lemma relGe_holds_ordinal {γ : Ordinal.{u}} (φ : FOFormula 0) (a : Set.Iio γ) :
    φ.relGe.holds ![a] ↔ φ.holds (A := Set.Iio (γ - a.1)) Fin.elim0 := by
  have h1 := φ.relGe_holds a Fin.elim0
  have hsnoc : Fin.snoc (fun i : Fin 0 => (Fin.elim0 i : Set.Ici a).1) a = ![a] := by
    funext i; fin_cases i; rfl
  rw [hsnoc] at h1
  rw [h1]
  have h2 := φ.holds_orderIso (iciIioOrderIso a) Fin.elim0
  have hfun : (fun i : Fin 0 => (iciIioOrderIso a) (Fin.elim0 i)) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [hfun] at h2
  exact h2.symm

def isLim : ℕ → FOFormula 1
  | 0 => .equal 0 0
  | n + 1 =>
    .conj
      (.exElem (.conj (.less 0 1) ((isLim n).map ![0])))
      (.allElem (.imp (.less 0 1)
        (.exElem (.conj (.less 1 0) (.conj (.less 0 2) ((isLim n).map ![0]))))))

lemma isLim_holds_iff :
    ∀ (n : ℕ) {γ : Ordinal.{u}} (x : Set.Iio γ),
      (isLim n).holds ![x] ↔
        (n = 0 ∨ ∃ ξ : Ordinal.{u}, 0 < ξ ∧ x.1 = (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) * ξ)
  | 0, _, _ => by simp [isLim, FOFormula.holds]
  | n + 1, γ, x => by
    let ω : Ordinal.{u} := Ordinal.omega0
    simp only [isLim, FOFormula.holds, FOFormula.exElem_holds, FOFormula.imp_holds,
      FOFormula.map_holds, Nat.succ_ne_zero, false_or]
    have hsimp1 : ∀ y : Set.Iio γ,
        (Fin.cases y ![x] ∘ ![0]) = ![y] := fun y => by
      funext i; fin_cases i; rfl
    have hsimp2 : ∀ y z : Set.Iio γ,
        (Fin.cases z (Fin.cases y ![x]) ∘ ![0]) = ![z] := fun y z => by
      funext i; fin_cases i; rfl
    simp only [hsimp1, hsimp2, Fin.cases_zero]
    constructor
    · rintro ⟨⟨y₀, hy₀x, _⟩, hcof⟩
      have hpos : (0 : Ordinal.{u}) < ω ^ ((n + 1 : ℕ) : Ordinal.{u}) :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      have hpos_n : (0 : Ordinal.{u}) < ω ^ (n : Ordinal.{u}) :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      let q := x.1 / ω ^ ((n + 1 : ℕ) : Ordinal.{u})
      let r := x.1 % ω ^ ((n + 1 : ℕ) : Ordinal.{u})
      have hxqr : ω ^ ((n + 1 : ℕ) : Ordinal.{u}) * q + r = x.1 := Ordinal.div_add_mod x.1 _
      have hrlt : r < ω ^ ((n + 1 : ℕ) : Ordinal.{u}) := Ordinal.mod_lt x.1 (ne_of_gt hpos)
      have hr0 : r = 0 := by
        by_contra hrne
        have hrpos : 0 < r := pos_iff_ne_zero.mpr hrne
        rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one] at hrlt
        have hklt : r / ω ^ (n : Ordinal.{u}) < ω := by
          rwa [← Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos_n)]
        rcases Ordinal.lt_omega0.mp hklt with ⟨k, hk⟩
        let s := r % ω ^ (n : Ordinal.{u})
        have hrs : ω ^ (n : Ordinal.{u}) * (k : Ordinal.{u}) + s = r := by
          rw [← hk]; exact Ordinal.div_add_mod r _
        have hslt : s < ω ^ (n : Ordinal.{u}) := Ordinal.mod_lt r (ne_of_gt hpos_n)
        have hbase : ω ^ ((n + 1 : ℕ) : Ordinal.{u}) * q =
            ω ^ (n : Ordinal.{u}) * (ω * q) := by
          rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one, mul_assoc]
        by_cases hs0 : s = 0
        · rw [hs0, add_zero] at hrs
          have hkpos : 0 < k := by
            by_contra hk0
            have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
            rw [hk_eq, Nat.cast_zero, mul_zero] at hrs
            exact hrne hrs.symm
          let y_ord := ω ^ (n : Ordinal.{u}) * (ω * q + ((k - 1 : ℕ) : Ordinal.{u}))
          have hy_lt_x : y_ord < x.1 := by
            rw [← hxqr, hbase, ← hrs, ← mul_add]
            apply mul_lt_mul_of_pos_left _ hpos_n
            rw [add_lt_add_iff_left]
            norm_cast; omega
          rcases hcof ⟨y_ord, lt_trans hy_lt_x x.2⟩ hy_lt_x with ⟨z, hyz, hzx, hzlim⟩
          have hzih := (isLim_holds_iff n z).mp hzlim
          cases n with
          | zero =>
            have h1 : y_ord + 1 = x.1 := by
              dsimp [y_ord] at *
              rw [← hxqr, hbase, ← hrs]
              simp only [Nat.cast_zero, Ordinal.opow_zero, one_mul]
              rw [add_assoc]
              congr 1
              norm_cast; omega
            have hzx' : z.1 < y_ord + 1 := by rwa [h1]
            have hyz' : y_ord < z.1 := hyz
            exact not_lt_of_ge (Order.add_one_le_of_lt hyz') hzx'
          | succ m =>
            rcases hzih with h0 | ⟨ξ, _, hzξ⟩
            · exact absurd h0 (Nat.succ_ne_zero m)
            · have hlt_ξ : ω * q + ((k - 1 : ℕ) : Ordinal.{u}) < ξ := by
                by_contra hle
                have hle' := le_of_not_gt hle
                have := mul_le_mul_right hle' (ω ^ ((m + 1 : ℕ) : Ordinal.{u}))
                rw [← hzξ] at this
                exact not_lt_of_ge this hyz
              have hle_ξ : ω * q + (k : Ordinal.{u}) ≤ ξ := by
                have hsucc : Order.succ (ω * q + ((k - 1 : ℕ) : Ordinal.{u})) ≤ ξ :=
                  Order.succ_le_of_lt hlt_ξ
                have heq : Order.succ (ω * q + ((k - 1 : ℕ) : Ordinal.{u})) =
                    ω * q + (k : Ordinal.{u}) := by
                  rw [Order.succ_eq_add_one, add_assoc]
                  congr 1
                  norm_cast; omega
                rwa [heq] at hsucc
              have hxz : x.1 ≤ z.1 := by
                rw [← hxqr, hbase, ← hrs, ← mul_add, hzξ]
                exact mul_le_mul_right hle_ξ _
              exact not_lt_of_ge hxz hzx
        · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
          cases n with
          | zero =>
            simp only [Nat.cast_zero, Ordinal.opow_zero] at hslt
            exact hs0 (Order.lt_one_iff.mp hslt)
          | succ m =>
            let y_ord := ω ^ ((m + 1 : ℕ) : Ordinal.{u}) * (ω * q + (k : Ordinal.{u}))
            have hy_lt_x : y_ord < x.1 := by
              rw [← hxqr, hbase, ← hrs, ← add_assoc, ← mul_add]
              exact lt_add_of_pos_right y_ord hspos
            rcases hcof ⟨y_ord, lt_trans hy_lt_x x.2⟩ hy_lt_x with ⟨z, hyz, hzx, hzlim⟩
            rcases (isLim_holds_iff (m + 1) z).mp hzlim with h0 | ⟨ξ, _, hzξ⟩
            · exact absurd h0 (Nat.succ_ne_zero m)
            · have hlt_ξ : ω * q + (k : Ordinal.{u}) < ξ := by
                by_contra hle
                have hle' := le_of_not_gt hle
                have := mul_le_mul_right hle' (ω ^ ((m + 1 : ℕ) : Ordinal.{u}))
                rw [← hzξ] at this
                exact not_lt_of_ge this hyz
              have hle_ξ : ω * q + (k : Ordinal.{u}) + 1 ≤ ξ :=
                Order.add_one_le_of_lt hlt_ξ
              have hxz : x.1 < z.1 := by
                rw [← hxqr, hbase, ← hrs, ← add_assoc, ← mul_add, hzξ]
                calc ω ^ ((m + 1 : ℕ) : Ordinal.{u}) * (ω * q + k) + s
                    < ω ^ ((m + 1 : ℕ) : Ordinal.{u}) * (ω * q + k) +
                      ω ^ ((m + 1 : ℕ) : Ordinal.{u}) := (add_lt_add_iff_left _).mpr hslt
                  _ = ω ^ ((m + 1 : ℕ) : Ordinal.{u}) * (ω * q + k + 1) := by
                      conv_rhs => rw [mul_add, mul_one]
                  _ ≤ ω ^ ((m + 1 : ℕ) : Ordinal.{u}) * ξ := mul_le_mul_right hle_ξ _
              exact lt_asymm hxz hzx
      rw [hr0, add_zero] at hxqr
      refine ⟨q, ?_, hxqr.symm⟩
      by_contra hq0
      have hq_eq : q = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hq0)
      rw [hq_eq, mul_zero] at hxqr
      have hy₀x' : y₀.1 < x.1 := hy₀x
      have : y₀.1 < 0 := by rwa [← hxqr] at hy₀x'
      exact not_lt_of_ge (zero_le) this
    · rintro ⟨ξ, hξ, hxξ⟩
      have hpos_n : (0 : Ordinal.{u}) < ω ^ (n : Ordinal.{u}) :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      have hx_eq : x.1 = ω ^ (n : Ordinal.{u}) * (ω * ξ) := by
        rw [hxξ, Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one, mul_assoc]
      have h1lt : (1 : Ordinal.{u}) < ω * ξ := by
        calc (1 : Ordinal.{u}) < ω := Ordinal.one_lt_omega0
          _ = ω * 1 := (mul_one _).symm
          _ ≤ ω * ξ := mul_le_mul_right (Order.one_le_iff_pos.mpr hξ) _
      constructor
      · have hy0lt : ω ^ (n : Ordinal.{u}) * 1 < x.1 := by
          rw [hx_eq]; exact mul_lt_mul_of_pos_left h1lt hpos_n
        refine ⟨⟨ω ^ (n : Ordinal.{u}) * 1, lt_trans hy0lt x.2⟩, hy0lt, ?_⟩
        · rw [isLim_holds_iff n]
          cases n with
          | zero => exact Or.inl rfl
          | succ m => exact Or.inr ⟨1, zero_lt_one, rfl⟩
      · intro y hyx
        let q := y.1 / ω ^ (n : Ordinal.{u})
        let s := y.1 % ω ^ (n : Ordinal.{u})
        have hyqs : ω ^ (n : Ordinal.{u}) * q + s = y.1 := Ordinal.div_add_mod y.1 _
        have hslt : s < ω ^ (n : Ordinal.{u}) := Ordinal.mod_lt y.1 (ne_of_gt hpos_n)
        have hqlt : q < ω * ξ := by
          by_contra hle
          have hle' := le_of_not_gt hle
          have hxy : x.1 ≤ y.1 := by
            rw [hx_eq, ← hyqs]
            exact le_trans (mul_le_mul_right hle' _) le_self_add
          exact not_lt_of_ge hxy hyx
        have hq1lt : q + 1 < ω * ξ := by
          let a := q / ω
          let b := q % ω
          have hqab : ω * a + b = q := Ordinal.div_add_mod q ω
          have hblt : b < ω := Ordinal.mod_lt q (ne_of_gt Ordinal.omega0_pos)
          have halt : a < ξ := by
            by_contra hle
            have hle' := le_of_not_gt hle
            have : ω * ξ ≤ q := by
              rw [← hqab]
              exact le_trans (mul_le_mul_right hle' ω) le_self_add
            exact not_lt_of_ge this hqlt
          have hb1lt : b + 1 < ω := by
            rcases Ordinal.lt_omega0.mp hblt with ⟨k, hk⟩
            rw [hk]
            exact_mod_cast Ordinal.natCast_lt_omega0 (k + 1)
          calc q + 1 = ω * a + (b + 1) := by rw [← hqab, add_assoc]
            _ < ω * a + ω := (add_lt_add_iff_left _).mpr hb1lt
            _ = ω * (a + 1) := by rw [mul_add, mul_one]
            _ ≤ ω * ξ := mul_le_mul_right (Order.add_one_le_of_lt halt) _
        have hyz : y.1 < ω ^ (n : Ordinal.{u}) * (q + 1) := by
          rw [← hyqs, mul_add, mul_one]
          exact (add_lt_add_iff_left _).mpr hslt
        have hzx : ω ^ (n : Ordinal.{u}) * (q + 1) < x.1 := by
          rw [hx_eq]
          exact mul_lt_mul_of_pos_left hq1lt hpos_n
        refine ⟨⟨ω ^ (n : Ordinal.{u}) * (q + 1), lt_trans hzx x.2⟩, hyz, hzx, ?_⟩
        rw [isLim_holds_iff n]
        cases n with
        | zero => exact Or.inl rfl
        | succ m => exact Or.inr ⟨q + 1, (by rw [← Order.succ_eq_add_one]; exact lt_of_le_of_lt (zero_le) (Order.lt_succ q)), rfl⟩

lemma exists_nat_lt_omega0_opow {α : Ordinal.{u}} (hα : α < omegaToOmega.{u}) :
    ∃ n : ℕ, 0 < n ∧ α < (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) := by
  let ω : Ordinal.{u} := Ordinal.omega0
  by_cases h0 : α = 0
  · subst h0
    exact ⟨1, zero_lt_one, Ordinal.opow_pos _ Ordinal.omega0_pos⟩
  · have hlog : Ordinal.log ω α < ω :=
      Ordinal.lt_log_of_lt_opow (ne_of_gt Ordinal.omega0_pos) hα
    rcases Ordinal.lt_omega0.mp hlog with ⟨m, hm⟩
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, ← hm, ← Order.succ_eq_add_one]
    exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α

lemma exists_exactFormula (α : Ordinal.{u}) (hα : α < omegaToOmega.{u}) :
    ∃ φ : FOFormula 0, ∀ γ : Ordinal.{u}, φ.holds (A := Set.Iio γ) Fin.elim0 ↔ γ = α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    let ω : Ordinal.{u} := Ordinal.omega0
    by_cases h0 : α = 0
    · subst h0
      refine ⟨.neg (.exElem (.equal 0 0)), ?_⟩
      intro γ
      simp only [FOFormula.holds, FOFormula.exElem_holds, not_exists]
      constructor
      · intro h
        by_contra hne
        have hpos : (0 : Ordinal.{u}) < γ := pos_iff_ne_zero.mpr hne
        exact h ⟨0, hpos⟩ trivial
      · rintro rfl x
        exact False.elim (not_lt_of_ge zero_le (show x.1 < 0 from x.2))
    · have hlog : Ordinal.log ω α < ω :=
        Ordinal.lt_log_of_lt_opow (ne_of_gt Ordinal.omega0_pos) hα
      rcases Ordinal.lt_omega0.mp hlog with ⟨n, hn⟩
      have hpos_n : (0 : Ordinal.{u}) < ω ^ (n : Ordinal.{u}) :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      have hle_α : ω ^ (n : Ordinal.{u}) ≤ α := by
        rw [← hn]; exact Ordinal.opow_log_le_self ω h0
      have hlt_α : α < ω ^ ((n + 1 : ℕ) : Ordinal.{u}) := by
        rw [Nat.cast_add, Nat.cast_one, ← hn, ← Order.succ_eq_add_one]
        exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
      let k_ord := α / ω ^ (n : Ordinal.{u})
      let r := α % ω ^ (n : Ordinal.{u})
      have hαkr : ω ^ (n : Ordinal.{u}) * k_ord + r = α := Ordinal.div_add_mod α _
      have hrlt : r < ω ^ (n : Ordinal.{u}) := Ordinal.mod_lt α (ne_of_gt hpos_n)
      have hklt : k_ord < ω := by
        rw [← Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos_n)]
        simpa [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one] using hlt_α
      rcases Ordinal.lt_omega0.mp hklt with ⟨k, hk⟩
      rw [hk] at hαkr
      have hkpos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, Nat.cast_zero, mul_zero, zero_add] at hαkr
        rw [← hαkr] at hle_α
        exact not_lt_of_ge hle_α hrlt
      by_cases hr0 : r = 0
      · rw [hr0, add_zero] at hαkr
        by_cases hk1 : k = 1
        · rw [hk1, Nat.cast_one, mul_one] at hαkr
          subst hαkr
          cases n with
          | zero =>
            simp only [Nat.cast_zero, Ordinal.opow_zero]
            refine ⟨.exElem (.allElem (.equal 0 1)), ?_⟩
            intro γ
            simp only [FOFormula.holds, FOFormula.exElem_holds, Fin.cases_zero]
            constructor
            · rintro ⟨x, hx⟩
              have hpos : (0 : Ordinal.{u}) < γ := lt_of_le_of_lt (zero_le) x.2
              have hle1 : γ ≤ 1 := by
                by_contra hgt
                have h1lt : (1 : Ordinal.{u}) < γ := lt_of_not_ge hgt
                have h0eq := hx ⟨0, hpos⟩
                have h1eq := hx ⟨1, h1lt⟩
                have h01 : (⟨0, hpos⟩ : Set.Iio γ) = ⟨1, h1lt⟩ := h0eq.trans h1eq.symm
                exact zero_ne_one (congrArg Subtype.val h01)
              exact le_antisymm hle1 (Order.one_le_iff_pos.mpr hpos)
            · rintro rfl
              refine ⟨⟨0, show (0 : Ordinal.{u}) < 1 from zero_lt_one⟩, fun y => ?_⟩
              ext
              exact Order.lt_one_iff.mp y.2
          | succ m =>
            refine ⟨.conj (.exElem (.equal 0 0))
              (.conj (.neg (.exElem (isLim (m + 1))))
                (.allElem (.exElem (.conj (.less 1 0) ((isLim m).map ![0]))))), ?_⟩
            intro γ
            simp only [FOFormula.holds, FOFormula.exElem_holds, FOFormula.map_holds,
              Fin.cases_zero, not_exists]
            have hsimp : ∀ x y : Set.Iio γ,
                (Fin.cases y (Fin.cases x Fin.elim0) ∘ ![0]) = ![y] := fun x y => by
              funext i; fin_cases i; rfl
            simp only [hsimp]
            constructor
            · rintro ⟨⟨x₀, _⟩, hnolim, hcof⟩
              have hγpos : (0 : Ordinal.{u}) < γ := lt_of_le_of_lt (zero_le) x₀.2
              have hγle : γ ≤ ω ^ ((m + 1 : ℕ) : Ordinal.{u}) := by
                by_contra hgt
                have hlt : ω ^ ((m + 1 : ℕ) : Ordinal.{u}) < γ := lt_of_not_ge hgt
                have hlim := (isLim_holds_iff (m + 1) ⟨ω ^ ((m + 1 : ℕ) : Ordinal.{u}), hlt⟩).mpr
                  (Or.inr ⟨1, zero_lt_one, (mul_one _).symm⟩)
                exact hnolim ⟨ω ^ ((m + 1 : ℕ) : Ordinal.{u}), hlt⟩ hlim
              apply le_antisymm hγle
              by_contra hγlt
              have hlt : γ < ω ^ ((m + 1 : ℕ) : Ordinal.{u}) := lt_of_not_ge hγlt
              have hpos_m : (0 : Ordinal.{u}) < ω ^ (m : Ordinal.{u}) :=
                Ordinal.opow_pos _ Ordinal.omega0_pos
              have hqlt : γ / ω ^ (m : Ordinal.{u}) < ω := by
                rw [← Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos_m)]
                simpa [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one] using hlt
              rcases Ordinal.lt_omega0.mp hqlt with ⟨j, hj⟩
              let s := γ % ω ^ (m : Ordinal.{u})
              have hγjs : ω ^ (m : Ordinal.{u}) * (j : Ordinal.{u}) + s = γ := by
                rw [← hj]; exact Ordinal.div_add_mod γ _
              have hslt : s < ω ^ (m : Ordinal.{u}) := Ordinal.mod_lt γ (ne_of_gt hpos_m)
              by_cases hs0 : s = 0
              · rw [hs0, add_zero] at hγjs
                have hjpos : 0 < j := by
                  by_contra hj0
                  have hj_eq : j = 0 := Nat.eq_zero_of_not_pos hj0
                  rw [hj_eq, Nat.cast_zero, mul_zero] at hγjs
                  exact ne_of_gt hγpos hγjs.symm
                let x_ord := ω ^ (m : Ordinal.{u}) * ((j - 1 : ℕ) : Ordinal.{u})
                have hxlt : x_ord < γ := by
                  rw [← hγjs]
                  apply mul_lt_mul_of_pos_left _ hpos_m
                  norm_cast; omega
                rcases hcof ⟨x_ord, hxlt⟩ with ⟨y, hxy, hylim⟩
                cases m with
                | zero =>
                  have h1 : x_ord + 1 = γ := by
                    dsimp [x_ord]
                    rw [← hγjs]
                    simp only [Nat.cast_zero, Ordinal.opow_zero, one_mul]
                    norm_cast; omega
                  have : y.1 < x_ord + 1 := h1 ▸ y.2
                  have hxy' : x_ord < y.1 := hxy
                  exact not_lt_of_ge (Order.add_one_le_of_lt hxy') this
                | succ m' =>
                  rcases (isLim_holds_iff (m' + 1) y).mp hylim with h0 | ⟨ξ, _, hyξ⟩
                  · exact absurd h0 (Nat.succ_ne_zero m')
                  · have hlt_ξ : ((j - 1 : ℕ) : Ordinal.{u}) < ξ := by
                      by_contra hle
                      have := mul_le_mul_right (le_of_not_gt hle) (ω ^ ((m' + 1 : ℕ) : Ordinal.{u}))
                      rw [← hyξ] at this
                      exact not_lt_of_ge this hxy
                    have hle_ξ : (j : Ordinal.{u}) ≤ ξ := by
                      have hsucc : Order.succ ((j - 1 : ℕ) : Ordinal.{u}) ≤ ξ :=
                        Order.succ_le_of_lt hlt_ξ
                      have heq : Order.succ ((j - 1 : ℕ) : Ordinal.{u}) = (j : Ordinal.{u}) := by
                        rw [Order.succ_eq_add_one]; norm_cast; omega
                      rwa [heq] at hsucc
                    have hγy : γ ≤ y.1 := by
                      calc γ = ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) * (j : Ordinal.{u}) := hγjs.symm
                        _ ≤ ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) * ξ := mul_le_mul_right hle_ξ _
                        _ = y.1 := hyξ.symm
                    exact not_lt_of_ge hγy y.2
              · cases m with
                | zero =>
                  simp only [Nat.cast_zero, Ordinal.opow_zero] at hslt
                  exact hs0 (Order.lt_one_iff.mp hslt)
                | succ m' =>
                  let x_ord := ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) * (j : Ordinal.{u})
                  have hxlt : x_ord < γ := by
                    rw [← hγjs]
                    exact lt_add_of_pos_right x_ord (pos_iff_ne_zero.mpr hs0)
                  rcases hcof ⟨x_ord, hxlt⟩ with ⟨y, hxy, hylim⟩
                  rcases (isLim_holds_iff (m' + 1) y).mp hylim with h0 | ⟨ξ, _, hyξ⟩
                  · exact absurd h0 (Nat.succ_ne_zero m')
                  · have hlt_ξ : (j : Ordinal.{u}) < ξ := by
                      by_contra hle
                      have := mul_le_mul_right (le_of_not_gt hle) (ω ^ ((m' + 1 : ℕ) : Ordinal.{u}))
                      rw [← hyξ] at this
                      exact not_lt_of_ge this hxy
                    have hle_ξ : (j : Ordinal.{u}) + 1 ≤ ξ := Order.add_one_le_of_lt hlt_ξ
                    have hγy : γ < y.1 := by
                      calc γ = ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) * j + s := hγjs.symm
                        _ < ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) * j +
                            ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) := (add_lt_add_iff_left _).mpr hslt
                        _ = ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) * ((j : Ordinal.{u}) + 1) := by
                            rw [mul_add, mul_one]
                        _ ≤ ω ^ ((m' + 1 : ℕ) : Ordinal.{u}) * ξ := mul_le_mul_right hle_ξ _
                        _ = y.1 := hyξ.symm
                    exact lt_asymm hγy y.2
            · rintro rfl
              have hpos_m : (0 : Ordinal.{u}) < ω ^ (m : Ordinal.{u}) :=
                Ordinal.opow_pos _ Ordinal.omega0_pos
              refine ⟨⟨⟨0, Ordinal.opow_pos _ Ordinal.omega0_pos⟩, trivial⟩, ?_, ?_⟩
              · intro x hlim
                rcases (isLim_holds_iff (m + 1) x).mp hlim with h0 | ⟨ξ, hξ, hxξ⟩
                · exact absurd h0 (Nat.succ_ne_zero m)
                · have hle : ω ^ ((m + 1 : ℕ) : Ordinal.{u}) ≤ x.1 := by
                    rw [hxξ]
                    exact le_mul_of_one_le_right (zero_le) (Order.one_le_iff_pos.mpr hξ)
                  exact not_lt_of_ge hle x.2
              · intro x
                have hqlt : x.1 / ω ^ (m : Ordinal.{u}) < ω := by
                  rw [← Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos_m)]
                  simpa [Nat.cast_add, Nat.cast_one, Ordinal.opow_add_one] using x.2
                rcases Ordinal.lt_omega0.mp hqlt with ⟨j, hj⟩
                let s := x.1 % ω ^ (m : Ordinal.{u})
                have hxjs : ω ^ (m : Ordinal.{u}) * (j : Ordinal.{u}) + s = x.1 := by
                  rw [← hj]; exact Ordinal.div_add_mod x.1 _
                have hslt : s < ω ^ (m : Ordinal.{u}) := Ordinal.mod_lt x.1 (ne_of_gt hpos_m)
                let y_ord := ω ^ (m : Ordinal.{u}) * ((j + 1 : ℕ) : Ordinal.{u})
                have hylt : y_ord < ω ^ ((m + 1 : ℕ) : Ordinal.{u}) := by
                  dsimp [y_ord]
                  rw [show ((m + 1 : ℕ) : Ordinal.{u}) = (m : Ordinal.{u}) + 1 by norm_cast, Ordinal.opow_add_one]
                  exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 (j + 1)) hpos_m
                have hxy : x.1 < y_ord := by
                  dsimp [y_ord]
                  rw [← hxjs, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
                  exact (add_lt_add_iff_left _).mpr hslt
                refine ⟨⟨y_ord, hylt⟩, hxy, ?_⟩
                rw [isLim_holds_iff m]
                cases m with
                | zero => exact Or.inl rfl
                | succ m' => exact Or.inr ⟨((j + 1 : ℕ) : Ordinal.{u}), by norm_cast; omega, rfl⟩
        · have hk2 : 2 ≤ k := by omega
          let α₁ := ω ^ (n : Ordinal.{u}) * ((k - 1 : ℕ) : Ordinal.{u})
          let α₂ := ω ^ (n : Ordinal.{u})
          have hα_eq : α₁ + α₂ = α := by
            dsimp [α₁, α₂]
            rw [← hαkr]
            conv_rhs => rw [show (k : Ordinal.{u}) = ((k - 1 : ℕ) : Ordinal.{u}) + 1 by norm_cast; omega]
            rw [mul_add, mul_one]
          have hα₁lt : α₁ < α := by
            rw [← hα_eq]
            exact lt_add_of_pos_right α₁ hpos_n
          have hα₂lt : α₂ < α := by
            dsimp [α₂]
            rw [← hαkr]
            calc ω ^ (n : Ordinal.{u}) = ω ^ (n : Ordinal.{u}) * 1 := (mul_one _).symm
              _ < ω ^ (n : Ordinal.{u}) * (k : Ordinal.{u}) :=
                mul_lt_mul_of_pos_left (by norm_cast) hpos_n
          rcases ih α₁ hα₁lt (lt_trans hα₁lt hα) with ⟨φ₁, hφ₁⟩
          rcases ih α₂ hα₂lt (lt_trans hα₂lt hα) with ⟨φ₂, hφ₂⟩
          refine ⟨.exElem (.conj φ₁.relLt φ₂.relGe), ?_⟩
          intro γ
          simp only [FOFormula.holds, FOFormula.exElem_holds]
          constructor
          · rintro ⟨a, ha1, ha2⟩
            have h1 := (hφ₁ a.1).mp ((relLt_holds_ordinal φ₁ a).mp ha1)
            have h2 := (hφ₂ (γ - a.1)).mp ((relGe_holds_ordinal φ₂ a).mp ha2)
            rw [← hα_eq, ← h1, ← h2]
            exact (Ordinal.add_sub_cancel_of_le (le_of_lt a.2)).symm
          · rintro rfl
            refine ⟨⟨α₁, hα₁lt⟩, ?_, ?_⟩
            · exact (relLt_holds_ordinal φ₁ ⟨α₁, hα₁lt⟩).mpr ((hφ₁ α₁).mpr rfl)
            · exact (relGe_holds_ordinal φ₂ ⟨α₁, hα₁lt⟩).mpr ((hφ₂ _).mpr (by
                change γ - α₁ = α₂
                rw [← hα_eq, Ordinal.add_sub_cancel]))
      · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr0
        let α₁ := ω ^ (n : Ordinal.{u}) * (k : Ordinal.{u})
        have hα₁lt : α₁ < α := by
          rw [← hαkr]; exact lt_add_of_pos_right α₁ hrpos
        have hrlt_α : r < α := lt_of_lt_of_le hrlt hle_α
        rcases ih α₁ hα₁lt (lt_trans hα₁lt hα) with ⟨φ₁, hφ₁⟩
        rcases ih r hrlt_α (lt_trans hrlt_α hα) with ⟨φ₂, hφ₂⟩
        refine ⟨.exElem (.conj φ₁.relLt φ₂.relGe), ?_⟩
        intro γ
        simp only [FOFormula.holds, FOFormula.exElem_holds]
        constructor
        · rintro ⟨a, ha1, ha2⟩
          have h1 := (hφ₁ a.1).mp ((relLt_holds_ordinal φ₁ a).mp ha1)
          have h2 := (hφ₂ (γ - a.1)).mp ((relGe_holds_ordinal φ₂ a).mp ha2)
          dsimp only [α₁] at h1; rw [← hαkr, ← h1, ← h2]
          exact (Ordinal.add_sub_cancel_of_le (le_of_lt a.2)).symm
        · rintro rfl
          refine ⟨⟨α₁, hα₁lt⟩, ?_, ?_⟩
          · exact (relLt_holds_ordinal φ₁ ⟨α₁, hα₁lt⟩).mpr ((hφ₁ α₁).mpr rfl)
          · exact (relGe_holds_ordinal φ₂ ⟨α₁, hα₁lt⟩).mpr ((hφ₂ _).mpr (by
              change γ - α₁ = r
              rw [← hαkr]
              exact Ordinal.add_sub_cancel _ _))

def limCofinal (n : ℕ) : FOFormula 0 :=
  .allElem (.exElem (.conj (.less 1 0) ((isLim n).map ![0])))

def isMaxLim (n : ℕ) : FOFormula 1 :=
  .conj (isLim n) (.allElem (.imp ((isLim n).map ![0]) (.le 0 1)))

lemma omegaToOmega_eq_mul_opow (n : ℕ) :
    omegaToOmega.{u} = (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) * omegaToOmega.{u} := by
  dsimp [omegaToOmega]
  rw [← Ordinal.opow_add, Ordinal.natCast_add_omega0]

lemma no_lim_above_omegaToOmega {n : ℕ} (hn : 0 < n) {δ : Ordinal.{u}}
    (hδ : δ < (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}))
    (y : Set.Iio (omegaToOmega.{u} + δ)) (hgt : omegaToOmega.{u} < y.1) :
    ¬ (isLim n).holds ![y] := by
  intro hlim
  rcases (isLim_holds_iff n y).mp hlim with h0 | ⟨ξ, _, hyξ⟩
  · omega
  · have hω : omegaToOmega.{u} = (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) * omegaToOmega.{u} :=
      omegaToOmega_eq_mul_opow n
    have hlt_ξ : omegaToOmega.{u} < ξ := by
      by_contra hle
      have := mul_le_mul_right (le_of_not_gt hle) ((Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}))
      rw [← hω, ← hyξ] at this
      exact not_lt_of_ge this hgt
    have hle_ξ : omegaToOmega.{u} + 1 ≤ ξ := Order.add_one_le_of_lt hlt_ξ
    have hle_y : omegaToOmega.{u} + (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) ≤ y.1 := by
      calc omegaToOmega.{u} + (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u})
          = (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) * omegaToOmega.{u} +
            (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) * 1 := by rw [← hω, mul_one]
        _ = (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) * (omegaToOmega.{u} + 1) := by
            rw [mul_add]
        _ ≤ (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) * ξ := mul_le_mul_right hle_ξ _
        _ = y.1 := hyξ.symm
    have hlt_y : y.1 < omegaToOmega.{u} + (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) :=
      lt_trans y.2 ((add_lt_add_iff_left omegaToOmega.{u}).mpr hδ)
    exact not_lt_of_ge hle_y hlt_y

lemma limCofinal_holds_omegaToOmega (n : ℕ) :
    (limCofinal n).holds (A := Set.Iio omegaToOmega.{u}) Fin.elim0 := by
  simp only [limCofinal, FOFormula.holds, FOFormula.exElem_holds, FOFormula.map_holds,
    Fin.cases_zero]
  intro x
  rcases exists_nat_lt_omega0_opow x.2 with ⟨m, _, hxm⟩
  let k := max m n
  let y_ord := (Ordinal.omega0 : Ordinal.{u}) ^ (k : Ordinal.{u})
  have hxy : x.1 < y_ord := lt_of_lt_of_le hxm
    (Ordinal.opow_le_opow_right Ordinal.omega0_pos (by norm_cast; exact le_max_left m n))
  have hylt : y_ord < omegaToOmega.{u} :=
    (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 k)
  refine ⟨⟨y_ord, hylt⟩, hxy, ?_⟩
  have hsimp : (Fin.cases (⟨y_ord, hylt⟩ : Set.Iio omegaToOmega.{u}) (Fin.cases x Fin.elim0) ∘ ![0]) =
      ![⟨y_ord, hylt⟩] := by funext i; fin_cases i; rfl
  rw [hsimp, isLim_holds_iff n]
  right
  refine ⟨(Ordinal.omega0 : Ordinal.{u}) ^ ((k - n : ℕ) : Ordinal.{u}),
    Ordinal.opow_pos _ Ordinal.omega0_pos, ?_⟩
  dsimp [y_ord]
  rw [← Ordinal.opow_add]
  congr 1
  norm_cast
  exact (Nat.add_sub_of_le (le_max_right m n)).symm

lemma limCofinal_holds_omegaToOmega_mul_two (n : ℕ) :
    (limCofinal n).holds (A := Set.Iio (omegaToOmega.{u} * 2)) Fin.elim0 := by
  simp only [limCofinal, FOFormula.holds, FOFormula.exElem_holds, FOFormula.map_holds,
    Fin.cases_zero]
  intro x
  have hmul2 : omegaToOmega.{u} * 2 = omegaToOmega.{u} + omegaToOmega.{u} := Ordinal.mul_two _
  by_cases hx : x.1 < omegaToOmega.{u}
  · have hωlt : omegaToOmega.{u} < omegaToOmega.{u} * 2 := by
      rw [hmul2]
      exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
    refine ⟨⟨omegaToOmega.{u}, hωlt⟩, hx, ?_⟩
    have hsimp : (Fin.cases (⟨omegaToOmega.{u}, hωlt⟩ : Set.Iio (omegaToOmega.{u} * 2))
        (Fin.cases x Fin.elim0) ∘ ![0]) = ![⟨omegaToOmega.{u}, hωlt⟩] := by
      funext i; fin_cases i; rfl
    rw [hsimp, isLim_holds_iff n]
    right
    exact ⟨omegaToOmega.{u}, Ordinal.opow_pos _ Ordinal.omega0_pos, omegaToOmega_eq_mul_opow n⟩
  · have hle : omegaToOmega.{u} ≤ x.1 := le_of_not_gt hx
    have hsub : x.1 - omegaToOmega.{u} < omegaToOmega.{u} := by
      have hx2 : x.1 < omegaToOmega.{u} + omegaToOmega.{u} := hmul2 ▸ x.2
      exact (Ordinal.sub_lt_of_le hle).mpr hx2
    rcases exists_nat_lt_omega0_opow hsub with ⟨m, _, hxm⟩
    let k := max m n
    let y_ord := omegaToOmega.{u} + (Ordinal.omega0 : Ordinal.{u}) ^ (k : Ordinal.{u})
    have hxy : x.1 < y_ord := by
      dsimp [y_ord]
      rw [← Ordinal.add_sub_cancel_of_le hle]
      exact (add_lt_add_iff_left _).mpr (lt_of_lt_of_le hxm
        (Ordinal.opow_le_opow_right Ordinal.omega0_pos (by norm_cast; exact le_max_left m n)))
    have hylt : y_ord < omegaToOmega.{u} * 2 := by
      rw [hmul2]
      exact (add_lt_add_iff_left _).mpr
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 k))
    refine ⟨⟨y_ord, hylt⟩, hxy, ?_⟩
    have hsimp : (Fin.cases (⟨y_ord, hylt⟩ : Set.Iio (omegaToOmega.{u} * 2))
        (Fin.cases x Fin.elim0) ∘ ![0]) = ![⟨y_ord, hylt⟩] := by
      funext i; fin_cases i; rfl
    rw [hsimp, isLim_holds_iff n]
    right
    refine ⟨omegaToOmega.{u} + (Ordinal.omega0 : Ordinal.{u}) ^ ((k - n : ℕ) : Ordinal.{u}),
      lt_of_lt_of_le (Ordinal.opow_pos _ Ordinal.omega0_pos) le_self_add, ?_⟩
    dsimp [y_ord]
    rw [mul_add, ← omegaToOmega_eq_mul_opow n, ← Ordinal.opow_add]
    congr 2
    norm_cast
    exact (Nat.add_sub_of_le (le_max_right m n)).symm

lemma not_limCofinal_omegaToOmega_add {n : ℕ} (hn : 0 < n) {δ : Ordinal.{u}}
    (hδpos : 0 < δ) (hδ : δ < (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u})) :
    ¬ (limCofinal n).holds (A := Set.Iio (omegaToOmega.{u} + δ)) Fin.elim0 := by
  simp only [limCofinal, FOFormula.holds, FOFormula.exElem_holds, FOFormula.map_holds,
    Fin.cases_zero, not_forall, not_exists]
  have hωlt : omegaToOmega.{u} < omegaToOmega.{u} + δ := lt_add_of_pos_right _ hδpos
  refine ⟨⟨omegaToOmega.{u}, hωlt⟩, fun y => ?_⟩
  rintro ⟨hgt, hlim⟩
  have hsimp : (Fin.cases y (Fin.cases (⟨omegaToOmega.{u}, hωlt⟩ : Set.Iio (omegaToOmega.{u} + δ))
      Fin.elim0) ∘ ![0]) = ![y] := by funext i; fin_cases i; rfl
  rw [hsimp] at hlim
  exact no_lim_above_omegaToOmega hn hδ y hgt hlim

lemma isMaxLim_iff_omegaToOmega {n : ℕ} (hn : 0 < n) {δ : Ordinal.{u}}
    (hδpos : 0 < δ) (hδ : δ < (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}))
    (a : Set.Iio (omegaToOmega.{u} + δ)) :
    (isMaxLim n).holds ![a] ↔ a.1 = omegaToOmega.{u} := by
  simp only [isMaxLim, FOFormula.holds, FOFormula.imp_holds, FOFormula.le_holds,
    FOFormula.map_holds, Fin.cases_zero]
  have hsimp : ∀ y : Set.Iio (omegaToOmega.{u} + δ), (Fin.cases y ![a] ∘ ![0]) = ![y] := fun y => by
    funext i; fin_cases i; rfl
  have hsimp1 : ∀ y : Set.Iio (omegaToOmega.{u} + δ), Fin.cases y ![a] 1 = a := fun _ => rfl
  simp only [hsimp, hsimp1]
  have hωlt : omegaToOmega.{u} < omegaToOmega.{u} + δ := lt_add_of_pos_right _ hδpos
  have hωlim : (isLim n).holds ![(⟨omegaToOmega.{u}, hωlt⟩ : Set.Iio (omegaToOmega.{u} + δ))] := by
    rw [isLim_holds_iff n]
    right
    exact ⟨omegaToOmega.{u}, Ordinal.opow_pos _ Ordinal.omega0_pos, omegaToOmega_eq_mul_opow n⟩
  constructor
  · rintro ⟨halim, hamax⟩
    have hle1 : omegaToOmega.{u} ≤ a.1 := hamax ⟨omegaToOmega.{u}, hωlt⟩ hωlim
    have hle2 : a.1 ≤ omegaToOmega.{u} := by
      by_contra hgt
      exact no_lim_above_omegaToOmega hn hδ a (lt_of_not_ge hgt) halim
    exact le_antisymm hle2 hle1
  · intro ha
    have ha' : a = ⟨omegaToOmega.{u}, hωlt⟩ := Subtype.ext ha
    subst ha'
    refine ⟨hωlim, fun y hylim => ?_⟩
    by_contra hgt
    exact no_lim_above_omegaToOmega hn hδ y (lt_of_not_ge hgt) hylim

lemma fo_equiv_of_monadicEquivalent {α β : Ordinal.{u}} (heq : MonadicEquivalent α β)
    (φ : FOFormula 0) :
    φ.holds (A := Set.Iio α) Fin.elim0 ↔ φ.holds (A := Set.Iio β) Fin.elim0 := by
  have h1 := heq φ.toFormula
  rw [φ.toFormula_holds, φ.toFormula_holds] at h1
  have hα := φ.holds_orderIso (Ordinal.ToType.mk (o := α)) Fin.elim0
  have hβ := φ.holds_orderIso (Ordinal.ToType.mk (o := β)) Fin.elim0
  have hα' : φ.holds (A := α.ToType) Fin.elim0 ↔ φ.holds (A := Set.Iio α) Fin.elim0 := by
    convert hα using 2
  have hβ' : φ.holds (A := β.ToType) Fin.elim0 ↔ φ.holds (A := Set.Iio β) Fin.elim0 := by
    convert hβ using 2
  exact hα'.symm.trans (h1.trans hβ')

lemma unique_monadicEquivalent_le :
    ∀ α β : Ordinal.{u}, α < β → β ≤ omegaToOmega * 2 → MonadicEquivalent α β →
      α = omegaToOmega ∧ β = omegaToOmega * 2 := by
  intro α β hαβ hβle heq
  by_cases hαlt : α < omegaToOmega.{u}
  · rcases exists_exactFormula α hαlt with ⟨φ, hφ⟩
    have hβeq : β = α := (hφ β).mp ((fo_equiv_of_monadicEquivalent heq φ).mp ((hφ α).mpr rfl))
    exact absurd hβeq (ne_of_gt hαβ)
  · have hωleα : omegaToOmega.{u} ≤ α := le_of_not_gt hαlt
    have hωleβ : omegaToOmega.{u} ≤ β := le_trans hωleα (le_of_lt hαβ)
    let δ₁ := α - omegaToOmega.{u}
    let δ₂ := β - omegaToOmega.{u}
    have hα_eq : omegaToOmega.{u} + δ₁ = α := Ordinal.add_sub_cancel_of_le hωleα
    have hβ_eq : omegaToOmega.{u} + δ₂ = β := Ordinal.add_sub_cancel_of_le hωleβ
    have hδ12 : δ₁ < δ₂ := by
      by_contra hle
      have := (add_le_add_iff_left omegaToOmega.{u}).mpr (le_of_not_gt hle)
      rw [hα_eq, hβ_eq] at this
      exact not_lt_of_ge this hαβ
    have hδ₂le : δ₂ ≤ omegaToOmega.{u} := by
      have hmul2 : omegaToOmega.{u} * 2 = omegaToOmega.{u} + omegaToOmega.{u} := Ordinal.mul_two _
      rw [hmul2, ← hβ_eq] at hβle
      exact (add_le_add_iff_left omegaToOmega.{u}).mp hβle
    by_cases hδ₁0 : δ₁ = 0
    · by_cases hδ₂ω : δ₂ = omegaToOmega.{u}
      · rw [hδ₁0, add_zero] at hα_eq
        rw [hδ₂ω, ← Ordinal.mul_two] at hβ_eq
        exact ⟨hα_eq.symm, hβ_eq.symm⟩
      · have hδ₂lt : δ₂ < omegaToOmega.{u} := lt_of_le_of_ne hδ₂le hδ₂ω
        have hδ₂pos : 0 < δ₂ := hδ₁0 ▸ hδ12
        rcases exists_nat_lt_omega0_opow hδ₂lt with ⟨n, hn, hδ₂n⟩
        have h1 : (limCofinal n).holds (A := Set.Iio α) Fin.elim0 := by
          rw [← hα_eq, hδ₁0, add_zero]
          exact limCofinal_holds_omegaToOmega n
        have h2 : ¬ (limCofinal n).holds (A := Set.Iio β) Fin.elim0 := by
          rw [← hβ_eq]
          exact not_limCofinal_omegaToOmega_add hn hδ₂pos hδ₂n
        exact absurd ((fo_equiv_of_monadicEquivalent heq (limCofinal n)).mp h1) h2
    · have hδ₁pos : 0 < δ₁ := pos_iff_ne_zero.mpr hδ₁0
      have hδ₁lt : δ₁ < omegaToOmega.{u} := lt_of_lt_of_le hδ12 hδ₂le
      by_cases hδ₂ω : δ₂ = omegaToOmega.{u}
      · rcases exists_nat_lt_omega0_opow hδ₁lt with ⟨n, hn, hδ₁n⟩
        have h1 : ¬ (limCofinal n).holds (A := Set.Iio α) Fin.elim0 := by
          rw [← hα_eq]
          exact not_limCofinal_omegaToOmega_add hn hδ₁pos hδ₁n
        have h2 : (limCofinal n).holds (A := Set.Iio β) Fin.elim0 := by
          rw [← hβ_eq, hδ₂ω, ← Ordinal.mul_two]
          exact limCofinal_holds_omegaToOmega_mul_two n
        exact absurd ((fo_equiv_of_monadicEquivalent heq (limCofinal n)).mpr h2) h1
      · have hδ₂lt : δ₂ < omegaToOmega.{u} := lt_of_le_of_ne hδ₂le hδ₂ω
        have hδ₂pos : 0 < δ₂ := lt_trans hδ₁pos hδ12
        rcases exists_nat_lt_omega0_opow hδ₂lt with ⟨n, hn, hδ₂n⟩
        have hδ₁n : δ₁ < (Ordinal.omega0 : Ordinal.{u}) ^ (n : Ordinal.{u}) := lt_trans hδ12 hδ₂n
        rcases exists_exactFormula δ₁ hδ₁lt with ⟨φ₁, hφ₁⟩
        let ψ : FOFormula 0 := .exElem (.conj (isMaxLim n) φ₁.relGe)
        have h1 : ψ.holds (A := Set.Iio α) Fin.elim0 := by
          rw [← hα_eq]
          simp only [ψ, FOFormula.holds, FOFormula.exElem_holds]
          have hωlt : omegaToOmega.{u} < omegaToOmega.{u} + δ₁ :=
            lt_add_of_pos_right _ hδ₁pos
          refine ⟨⟨omegaToOmega.{u}, hωlt⟩, ?_, ?_⟩
          · exact (isMaxLim_iff_omegaToOmega hn hδ₁pos hδ₁n _).mpr rfl
          · exact (relGe_holds_ordinal φ₁ _).mpr ((hφ₁ _).mpr (Ordinal.add_sub_cancel _ _))
        have h2 := (fo_equiv_of_monadicEquivalent heq ψ).mp h1
        rw [← hβ_eq] at h2
        simp only [ψ, FOFormula.holds, FOFormula.exElem_holds] at h2
        rcases h2 with ⟨a, hamax, hage⟩
        have ha_eq : a.1 = omegaToOmega.{u} :=
          (isMaxLim_iff_omegaToOmega hn hδ₂pos hδ₂n a).mp hamax
        have hδeq : omegaToOmega.{u} + δ₂ - a.1 = δ₁ :=
          (hφ₁ _).mp ((relGe_holds_ordinal φ₁ a).mp hage)
        rw [ha_eq, Ordinal.add_sub_cancel] at hδeq
        exact absurd hδeq (ne_of_gt hδ12)

end OMA.P_mo_466874

theorem OMA.solution : type_of% @OMA.S_mo_466874.main :=
  ⟨OMA.P_mo_466874.monadicEquivalent_omegaToOmega_mul_two,
   OMA.P_mo_466874.unique_monadicEquivalent_le⟩
