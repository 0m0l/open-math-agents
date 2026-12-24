import OMAReductions.R_mo_483443_R2
import Mathlib.Computability.RE
import Mathlib.ModelTheory.Satisfiability

-- Reduction mo-483443.R2.H2.R1 of mo-483443.R2.H2
-- Splits the construction over L = { add : 2; S : 1, P : 1, E : 2 } using T := L.completeTheory ℕ:
--   H1: existence of M : L.Structure ℕ with add = (+), r.e. completeTheory ℕ, and
--       super-sparse divisible alternating ω-branching forest with two-sided F_d-sibling padding.
--   H2: for any such M : L.Structure ℕ, every rank n admits a prenex unary formula separating
--       two elements of some model N ⊨ L.completeTheory ℕ indistinguishable in game r.

namespace OMA.R_mo_483443_R2_H2_R1

open FirstOrder OMA.S_mo_483443 OMA.R_mo_483443_R2

/-- Existence of an expansion `M` of `(ℕ; +)` by `S, P` (unary) and `E` (binary) with a
recursively enumerable complete theory, super-sparse divisible `S`, unique-parent
alternating `ω`-branching forest structure, and two-sided `F_d`-sibling padding. -/
def H1 : Prop :=
  let L : FirstOrder.Language.{0, 0} := ⟨fun | 2 => Unit | _ => Empty, fun | 1 => Bool | 2 => Unit | _ => Empty⟩
  let fId : ∀ k, L.Functions k → ℕ := fun | 2, () => 0 | 0, e => e.elim | 1, e => e.elim | _ + 3, e => e.elim
  let rId : ∀ k, L.Relations k → ℕ := fun | 1, false => 0 | 1, true => 1 | 2, () => 2 | 0, e => e.elim | _ + 3, e => e.elim
  ∃ M : L.Structure ℕ, letI := M
    let S x := M.RelMap (n := 1) false ![x]
    let P x := M.RelMap (n := 1) true ![x]
    let E x y := M.RelMap (n := 2) () ![x, y]
    let sep : ℕ → ℕ → Prop := Nat.rec P (fun _ ih x => ∀ y, E x y → ¬ ih y)
    let dep : ℕ → ℕ → Prop := Nat.rec (fun x => ∀ y, ¬ E x y) (fun _ ih x => (∀ y, E x y → ih y) ∧ ∃ y, E x y)
    (∀ a : Fin 2 → ℕ, M.funMap (n := 2) () a = a 0 + a 1) ∧
    REPred (fun c => ∃ φ ∈ L.completeTheory ℕ, sentenceCode fId rId φ = c) ∧
    (∀ x y, E x y → S x ∧ S y) ∧ (∀ x, P x → S x ∧ ∀ y, ¬ E x y) ∧ (∀ x y z, E x z → E y z → x = y) ∧
    (∀ m x, S x → (m + 1).factorial < x → (m + 1) ∣ x ∧ ∀ y, S y → x < y → (m + 2) * x < y) ∧
    (∀ d, (∃ a, S a ∧ dep d a ∧ sep d a) ∧ (∃ b, S b ∧ dep d b ∧ ¬ sep d b)) ∧
    ∀ d c p, S p → dep (d + 1) p →
      (∃ ys : Fin c → ℕ, Function.Injective ys ∧ ∀ i, E p (ys i) ∧ ¬ sep d (ys i)) ∧
      (¬ sep (d + 1) p → ∃ ys : Fin c → ℕ, Function.Injective ys ∧ ∀ i, E p (ys i) ∧ sep d (ys i)) ∧
      ∃ B, ∀ y, E p y → B < y →
        (∃ l : Fin c → ℕ, Function.Injective l ∧ ∀ i, E p (l i) ∧ ¬ sep d (l i) ∧ l i < y) ∧
        (∃ r : Fin c → ℕ, Function.Injective r ∧ ∀ i, E p (r i) ∧ ¬ sep d (r i) ∧ y < r i)

/-- For any `M` over `L = { add : 2; S : 1, P : 1, E : 2 }` satisfying the super-sparse
divisible two-sided padded alternating-forest conditions of `H1`, every rank `n` has a
prenex unary formula separating two elements of some `N ⊨ L.completeTheory ℕ`
indistinguishable in the `(n - 1)`-block alternation EF game. -/
def H2 : Prop :=
 let L:FirstOrder.Language.{0,0}:=⟨fun | 2=>Unit | _=>Empty,fun | 1=>Bool | 2=>Unit | _=>Empty⟩
 ∀ M:L.Structure ℕ,letI:=M
  let S x:=M.RelMap (n:=1) false ![x];let P x:=M.RelMap (n:=1) true ![x];let E x y:=M.RelMap (n:=2) () ![x,y]
  let sep:ℕ→ℕ→Prop:=Nat.rec P fun _ h x=>∀ y,E x y→¬h y
  let dep:ℕ→ℕ→Prop:=Nat.rec (fun x=>∀ y,¬E x y) fun _ h x=>(∀ y,E x y→h y)∧∃ y,E x y
  (∀ a:Fin 2→ℕ,M.funMap (n:=2) () a=a 0+a 1)→(∀ x y,E x y→S x∧S y)→(∀ x,P x→S x∧∀ y,¬E x y)→(∀ x y z,E x z→E y z→x=y)→
  (∀ m x,S x→(m+1).factorial<x→(m+1)∣x∧∀ y,S y→x<y→(m+2)*x<y)→
  (∀ d,(∃ a,S a∧dep d a∧sep d a)∧(∃ b,S b∧dep d b∧¬sep d b))→
  (∀ d c p,S p→dep (d+1) p→(∃ f:Fin c→ℕ,f.Injective∧∀ i,E p (f i)∧¬sep d (f i))∧(¬sep (d+1) p→∃ f:Fin c→ℕ,f.Injective∧∀ i,E p (f i)∧sep d (f i))∧∃ B,∀ y,E p y→B<y→(∃ l:Fin c→ℕ,l.Injective∧∀ i,E p (l i)∧¬sep d (l i)∧l i<y)∧(∃ r:Fin c→ℕ,r.Injective∧∀ i,E p (r i)∧¬sep d (r i)∧y<r i))→
  ∀ n,∃(φ:L.Formula (Fin 1))(X:Type)(N:L.Structure X)(a b:X),letI:=N
   (0:Fin 1)∈φ.freeVarFinset∧φ.IsPrenex∧quantifierBlocks none φ=n∧X⊨L.completeTheory ℕ∧(φ.Realize fun _=>a)∧¬(φ.Realize fun _=>b)∧
   ∀ r,n=r+1→
    let g:=Nat.rec (motive:=fun _=>Bool→∀ k,(Fin k→X)→(Fin k→X)→Prop)
     (fun _ k u v=>(∀ t₁ t₂:L.Term (Fin 1⊕Fin k),t₁.realize (Sum.elim (fun _=>a) u)=t₂.realize (Sum.elim (fun _=>a) u)↔t₁.realize (Sum.elim (fun _=>b) v)=t₂.realize (Sum.elim (fun _=>b) v))∧∀ m (rl:L.Relations m)(ts:Fin m→L.Term (Fin 1⊕Fin k)),N.RelMap rl (fun i=>(ts i).realize (Sum.elim (fun _=>a) u))↔N.RelMap rl (fun i=>(ts i).realize (Sum.elim (fun _=>b) v)))
     (fun _ ih s k u v=>if s then ∀ m (w:Fin m→X),∃ z:Fin m→X,ih false (k+m) (Fin.append u z) (Fin.append v w) else ∀ m (z:Fin m→X),∃ w:Fin m→X,ih true (k+m) (Fin.append u z) (Fin.append v w))
    g r true 0 Fin.elim0 Fin.elim0∧g r false 0 Fin.elim0 Fin.elim0

theorem main : H1 → H2 → OMA.R_mo_483443_R2.H2 := by
  intro h1 h2
  let L : FirstOrder.Language.{0, 0} := ⟨fun | 2 => Unit | _ => Empty, fun | 1 => Bool | 2 => Unit | _ => Empty⟩
  let fId : ∀ k, L.Functions k → ℕ := fun | 2, () => 0 | 0, e => e.elim | 1, e => e.elim | _ + 3, e => e.elim
  let rId : ∀ k, L.Relations k → ℕ := fun | 1, false => 0 | 1, true => 1 | 2, () => 2 | 0, e => e.elim | _ + 3, e => e.elim
  obtain ⟨M, hadd, hre, hES, hPL, hup, hgap, hrt, hpad⟩ := h1
  letI := M
  have hFinF : Finite (Σ k, L.Functions k) := by
    refine Finite.of_surjective (fun _ : Unit => (⟨2, ()⟩ : Σ k, L.Functions k)) ?_
    rintro ⟨k, f⟩
    cases k with
    | zero => exact f.elim
    | succ k' => cases k' with
      | zero => exact f.elim
      | succ k'' => cases k'' with | zero => cases f; exact ⟨(), rfl⟩ | succ _ => exact f.elim
  have hFinR : Finite (Σ k, L.Relations k) := by
    let g : Fin 3 → Σ k, L.Relations k
      | 0 => ⟨1, false⟩
      | 1 => ⟨1, true⟩
      | 2 => ⟨2, ()⟩
    refine Finite.of_surjective g ?_
    rintro ⟨k, r⟩
    cases k with
    | zero => exact r.elim
    | succ k' => cases k' with
      | zero => cases r <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
      | succ k'' => cases k'' with | zero => cases r; exact ⟨2, rfl⟩ | succ _ => exact r.elim
  have hfInj : ∀ k, Function.Injective (fId k) := by
    intro k a b _
    cases k with
    | zero => exact a.elim
    | succ k' => cases k' with
      | zero => exact a.elim
      | succ k'' => cases k'' with | zero => cases a; cases b; rfl | succ _ => exact a.elim
  have hrInj : ∀ k, Function.Injective (rId k) := by
    intro k a b h
    cases k with
    | zero => exact a.elim
    | succ k' => cases k' with
      | zero => cases a <;> cases b <;> simp [rId] at h <;> rfl
      | succ k'' => cases k'' with | zero => cases a; cases b; rfl | succ _ => exact a.elim
  have hMod : ℕ ⊨ L.completeTheory ℕ := by
    rw [FirstOrder.Language.Theory.model_iff]
    intro φ hφ; exact (FirstOrder.Language.mem_completeTheory.mp hφ)
  have hComp : (L.completeTheory ℕ).IsComplete := by
    refine ⟨⟨FirstOrder.Language.Theory.ModelType.of (L.completeTheory ℕ) ℕ⟩, fun φ => ?_⟩
    by_cases h : ℕ ⊨ φ
    · left; intro N v xs
      have hv : v = default := Subsingleton.elim _ _
      have hxs : xs = default := Subsingleton.elim _ _
      rw [hv, hxs]
      exact N.is_model.realize_of_mem φ (FirstOrder.Language.mem_completeTheory.mpr h)
    · right; intro N v xs hN
      have hv : v = default := Subsingleton.elim _ _
      have hxs : xs = default := Subsingleton.elim _ _
      rw [hv, hxs] at hN
      have hnot : φ.not ∈ L.completeTheory ℕ := FirstOrder.Language.mem_completeTheory.mpr h
      exact (N.is_model.realize_of_mem φ.not hnot) hN
  exact ⟨L, (show L.Functions 2 from ()), M, hFinF, hFinR, hadd, L.completeTheory ℕ,
    fId, rId, hfInj, hrInj, hMod, hComp, hre, h2 M hadd hES hPL hup hgap hrt hpad⟩

end OMA.R_mo_483443_R2_H2_R1
