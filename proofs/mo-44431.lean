import OMAStatements.S_mo_44431
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_44431

theorem rev_card {n m : Nat} (h : Nonempty (RevCirc n m)) : n = m := by
  obtain ⟨e⟩ := h
  have := Fintype.card_congr e
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact Nat.pow_right_injective (le_refl 2) this

theorem split_left_append {n m : Nat} (a : Fin n → Bool) (b : Fin m → Bool) :
    bitSplitLeft (bitAppend a b) = a :=
  congrArg Prod.fst ((bitSplitEquiv n m).right_inv (a, b))

theorem split_right_append {n m : Nat} (a : Fin n → Bool) (b : Fin m → Bool) :
    bitSplitRight (bitAppend a b) = b :=
  congrArg Prod.snd ((bitSplitEquiv n m).right_inv (a, b))

theorem append_split {n m : Nat} (u : Fin (n + m) → Bool) :
    bitAppend (bitSplitLeft u) (bitSplitRight u) = u :=
  (bitSplitEquiv n m).left_inv u

theorem rev_unitary {n m : Nat} (f : RevCirc n m) :
    relComp (embedRev f) (relDag (embedRev f)) = relId m ∧
    relComp (relDag (embedRev f)) (embedRev f) = relId n := by
  constructor
  · funext x z
    apply propext
    simp only [relComp, relDag, embedRev, relId]
    constructor
    · rintro ⟨y, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨f.symm x, by simp, by simp⟩
  · funext x z
    apply propext
    simp only [relComp, relDag, embedRev, relId]
    constructor
    · rintro ⟨y, h1, h2⟩; exact f.injective (h1.trans h2.symm)
    · rintro rfl; exact ⟨f x, rfl, rfl⟩

theorem fredkin_invol : ∀ (v : Fin 3 → Bool) (i : Fin 3), fredkinFun (fredkinFun v) i = v i := by
  decide

theorem fredkin_weight : ∀ v : Fin 3 → Bool, bitWeight (fredkinFun v) = bitWeight v := by
  decide

def fredkinEquiv : RevCirc 3 3 where
  toFun := fredkinFun
  invFun := fredkinFun
  left_inv := fun v => funext (fredkin_invol v)
  right_inv := fun v => funext (fredkin_invol v)

def fredkinGate' : ConsCirc 3 3 where
  equiv := fredkinEquiv
  preserves_weight := fredkin_weight

theorem fredkin_not_perm : ∀ k : Fin 3,
    fredkinFun ![true, true, false] 1 = ![true, true, false] k →
    fredkinFun ![false, true, false] 1 = ![false, true, false] k → False := by
  decide

theorem cons_ext {n m : Nat} {f g : ConsCirc n m} (h : f.equiv = g.equiv) : f = g := by
  cases f; cases g; cases h; rfl

end OMA.S_mo_44431

open OMA.S_mo_44431 in
theorem OMA.solution : type_of% @OMA.S_mo_44431.main := by
  have h1 : ∀ n m, Nonempty (ConsCirc n m) → n = m :=
    fun n m ⟨f⟩ => rev_card ⟨f.equiv⟩
  refine ⟨⟨h1, fun h => absurd (h1 1 2 h) (by decide), fun h => absurd (h1 1 0 h) (by decide)⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n; rfl
  · intro n m k g f
    funext x z
    apply propext
    simp only [embedCons, embedRev, consComp, relComp, Equiv.trans_apply]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨y, rfl, h⟩; exact h
  · intro n₁ m₁ n₂ m₂ f g
    funext u v
    apply propext
    show bitAppend (f.equiv (bitSplitLeft u)) (g.equiv (bitSplitRight u)) = v ↔ _
    simp only [relTensor, embedCons, embedRev]
    constructor
    · rintro rfl; exact ⟨(split_left_append _ _).symm, (split_right_append _ _).symm⟩
    · rintro ⟨hl, hr⟩; rw [hl, hr, append_split]
  · intro n m f
    funext y x
    apply propext
    simp only [relDag, embedCons, embedRev, consDag]
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  · intro n m f g h
    apply cons_ext
    ext x i
    have := congrFun (congrFun h x) (f.equiv x)
    simp only [embedCons, embedRev] at this
    have h2 : g.equiv x = f.equiv x := this ▸ trivial
    rw [h2]
  · intro n m f
    exact rev_unitary f.equiv
  · intro n x y
    simp only [relId, mllUnit, mllCounit, split_left_append, split_right_append]
    constructor
    · rintro ⟨a, b, c, ⟨rfl, rfl⟩, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨x, x, x, ⟨rfl, rfl⟩, rfl, rfl⟩
  · refine ⟨fredkinGate', fun v => rfl, cons_ext (Equiv.ext fun v => rfl),
      cons_ext (Equiv.ext fun v => funext (fredkin_invol v)), ?_⟩
    rintro ⟨σ, h⟩
    exact fredkin_not_perm (σ 1) (h ![true, true, false] 1) (h ![false, true, false] 1)
  · refine ⟨⟨(rev_unitary notGate).1, fun h => absurd (h fun _ => false) (by decide)⟩, ?_⟩
    intro h
    exact absurd (rev_card h) (by decide)
