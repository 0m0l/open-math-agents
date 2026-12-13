import OMAStatements.S_mo_454117

/-!
# Proof of MO-454117: Canonical Equivalence Between Adelman's and Freyd's Free Abelian Categories

We construct:
1. Matrix/biproduct calculus in an arbitrary `AdditiveCat`.
2. Equivalence-relation exactness for `FpHom` and `AdelmanHom`.
3. The canonical functor `Φ : adelmanCat A → freydCat A` sending
   `(A₀ —f→ B₀ —g→ C₀)` to `((B₀ —g→ C₀) —(f, id)→ (A₀ —gf→ C₀))`,
   together with a natural isomorphism `Φ ∘ adelmanEmbed A ≅ freydEmbed A`.
4. Its quasi-inverse `Ψ : freydCat A → adelmanCat A` sending a commutative square
   `(u : X → Y) —(p, q)→ (u' : X' → Y')` to
   `(X' —(p, u')ᵀ→ X ⊕ Y' —diag(u, id)→ Y ⊕ Y')`.
5. Natural isomorphisms `unitIso : id ≅ Ψ ∘ Φ` and `counitIso : Φ ∘ Ψ ≅ id`.
6. The nondegenerate witness `matIntCat` (integer matrices `Fin n → Fin m → Int`)
   with `id 1 ≠ zero 1 1`.
-/

namespace MO454117Proof

open OMA.S_mo_454117

/-! ### Part 1: Additive Category Algebra and Biproduct Matrix Calculus -/

section AddAlg

variable (A : AdditiveCat)

private theorem add_zero {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.add f (A.zero X Y) = f := A.add_zero_pf f

private theorem zero_comp {X Y Z : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.toCat.comp (A.zero Y Z) f = A.zero X Z := A.zero_comp_pf f

private theorem comp_zero {X Y Z : A.toCat.Obj} (h : A.toCat.Hom Y Z) :
    A.toCat.comp h (A.zero X Y) = A.zero X Z := A.comp_zero_pf h

private theorem neg_comp {X Y Z : A.toCat.Obj} (h : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp (A.neg h) f = A.neg (A.toCat.comp h f) := A.neg_comp_pf h f

private theorem comp_neg {X Y Z : A.toCat.Obj} (h : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp h (A.neg f) = A.neg (A.toCat.comp h f) := A.comp_neg_pf h f

private theorem neg_add {X Y : A.toCat.Obj} (f g : A.toCat.Hom X Y) :
    A.neg (A.add f g) = A.add (A.neg f) (A.neg g) := A.neg_add_pf f g

private theorem neg_neg {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.neg (A.neg f) = f := A.neg_neg_pf f

private theorem neg_zero (X Y : A.toCat.Obj) :
    A.neg (A.zero X Y) = A.zero X Y := by
  have h := A.add_neg (A.zero X Y)
  rw [A.zero_add] at h
  exact h

private theorem sub_self {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.sub f f = A.zero X Y := A.sub_self_pf f

private theorem sub_zero {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.sub f (A.zero X Y) = f := by
  unfold AdditiveCat.sub
  rw [neg_zero, add_zero]

private theorem zero_sub {X Y : A.toCat.Obj} (f : A.toCat.Hom X Y) :
    A.sub (A.zero X Y) f = A.neg f := by
  unfold AdditiveCat.sub
  rw [A.zero_add]

private theorem neg_sub {X Y : A.toCat.Obj} (f g : A.toCat.Hom X Y) :
    A.neg (A.sub f g) = A.sub g f := by
  unfold AdditiveCat.sub
  rw [neg_add, neg_neg, A.add_comm]

private theorem sub_add_cancel {X Y : A.toCat.Obj} (f g : A.toCat.Hom X Y) :
    A.add (A.sub f g) g = f := by
  unfold AdditiveCat.sub
  rw [A.add_assoc, A.add_comm (A.neg g) g, A.add_neg, add_zero]

private theorem add_sub_cancel {X Y : A.toCat.Obj} (f g : A.toCat.Hom X Y) :
    A.sub (A.add f g) g = f := by
  unfold AdditiveCat.sub
  rw [A.add_assoc, A.add_neg, add_zero]

private theorem sub_add_sub {X Y : A.toCat.Obj} (f₁ f₂ g₁ g₂ : A.toCat.Hom X Y) :
    A.add (A.sub f₁ f₂) (A.sub g₁ g₂) = A.sub (A.add f₁ g₁) (A.add f₂ g₂) :=
  A.sub_add_sub_pf f₁ f₂ g₁ g₂

private theorem sub_trans {X Y : A.toCat.Obj} (f g h : A.toCat.Hom X Y) :
    A.add (A.sub f g) (A.sub g h) = A.sub f h := by
  unfold AdditiveCat.sub
  rw [A.add_assoc, ← A.add_assoc (A.neg g), A.add_comm (A.neg g) g, A.add_neg, A.zero_add]

private theorem sub_comp {X Y Z : A.toCat.Obj} (h₁ h₂ : A.toCat.Hom Y Z) (f : A.toCat.Hom X Y) :
    A.toCat.comp (A.sub h₁ h₂) f = A.sub (A.toCat.comp h₁ f) (A.toCat.comp h₂ f) :=
  A.sub_comp_pf h₁ h₂ f

private theorem comp_sub {X Y Z : A.toCat.Obj} (h : A.toCat.Hom Y Z) (f₁ f₂ : A.toCat.Hom X Y) :
    A.toCat.comp h (A.sub f₁ f₂) = A.sub (A.toCat.comp h f₁) (A.toCat.comp h f₂) :=
  A.comp_sub_pf h f₁ f₂

private theorem sub_eq_of_eq_add {X Y : A.toCat.Obj} {f g h : A.toCat.Hom X Y}
    (heq : f = A.add g h) : A.sub f g = h := by
  rw [heq, A.add_comm, add_sub_cancel]

private theorem eq_add_of_sub_eq {X Y : A.toCat.Obj} {f g h : A.toCat.Hom X Y}
    (heq : A.sub f g = h) : f = A.add h g := by
  rw [← heq, sub_add_cancel]

private theorem zeroObj_hom_to {X : A.toCat.Obj} (f : A.toCat.Hom X A.zeroObj) :
    f = A.zero X A.zeroObj := by
  calc f = A.toCat.comp (A.toCat.id A.zeroObj) f := (A.toCat.id_comp f).symm
    _ = A.toCat.comp (A.zero A.zeroObj A.zeroObj) f := by rw [A.zeroObj_id]
    _ = A.zero X A.zeroObj := zero_comp A f

private theorem zeroObj_hom_from {X : A.toCat.Obj} (f : A.toCat.Hom A.zeroObj X) :
    f = A.zero A.zeroObj X := by
  calc f = A.toCat.comp f (A.toCat.id A.zeroObj) := (A.toCat.comp_id f).symm
    _ = A.toCat.comp f (A.zero A.zeroObj A.zeroObj) := by rw [A.zeroObj_id]
    _ = A.zero A.zeroObj X := comp_zero A f

/-! #### Biproduct column, row, and 2x2 matrix constructors -/

private def col {Z X Y : A.toCat.Obj} (a : A.toCat.Hom Z X) (b : A.toCat.Hom Z Y) :
    A.toCat.Hom Z (A.biprod X Y) :=
  A.add (A.toCat.comp (A.inl X Y) a) (A.toCat.comp (A.inr X Y) b)

private def row {X Y Z : A.toCat.Obj} (a : A.toCat.Hom X Z) (b : A.toCat.Hom Y Z) :
    A.toCat.Hom (A.biprod X Y) Z :=
  A.add (A.toCat.comp a (A.fst X Y)) (A.toCat.comp b (A.snd X Y))

private def mat {X₁ Y₁ X₂ Y₂ : A.toCat.Obj}
    (a : A.toCat.Hom X₁ X₂) (b : A.toCat.Hom Y₁ X₂)
    (c : A.toCat.Hom X₁ Y₂) (d : A.toCat.Hom Y₁ Y₂) :
    A.toCat.Hom (A.biprod X₁ Y₁) (A.biprod X₂ Y₂) :=
  col A (row A a b) (row A c d)

private theorem fst_col {Z X Y : A.toCat.Obj} (a : A.toCat.Hom Z X) (b : A.toCat.Hom Z Y) :
    A.toCat.comp (A.fst X Y) (col A a b) = a := by
  unfold col
  rw [A.comp_add_right, ← A.toCat.assoc, A.fst_inl, A.toCat.id_comp,
    ← A.toCat.assoc, A.fst_inr, zero_comp, add_zero]

private theorem snd_col {Z X Y : A.toCat.Obj} (a : A.toCat.Hom Z X) (b : A.toCat.Hom Z Y) :
    A.toCat.comp (A.snd X Y) (col A a b) = b := by
  unfold col
  rw [A.comp_add_right, ← A.toCat.assoc, A.snd_inl, zero_comp,
    ← A.toCat.assoc, A.snd_inr, A.toCat.id_comp, A.zero_add]

private theorem row_inl {X Y Z : A.toCat.Obj} (a : A.toCat.Hom X Z) (b : A.toCat.Hom Y Z) :
    A.toCat.comp (row A a b) (A.inl X Y) = a := by
  unfold row
  rw [A.comp_add_left, A.toCat.assoc, A.fst_inl, A.toCat.comp_id,
    A.toCat.assoc, A.snd_inl, comp_zero, add_zero]

private theorem row_inr {X Y Z : A.toCat.Obj} (a : A.toCat.Hom X Z) (b : A.toCat.Hom Y Z) :
    A.toCat.comp (row A a b) (A.inr X Y) = b := by
  unfold row
  rw [A.comp_add_left, A.toCat.assoc, A.fst_inr, comp_zero,
    A.toCat.assoc, A.snd_inr, A.toCat.comp_id, A.zero_add]

private theorem col_comp {W Z X Y : A.toCat.Obj}
    (a : A.toCat.Hom Z X) (b : A.toCat.Hom Z Y) (f : A.toCat.Hom W Z) :
    A.toCat.comp (col A a b) f = col A (A.toCat.comp a f) (A.toCat.comp b f) := by
  unfold col
  rw [A.comp_add_left, A.toCat.assoc, A.toCat.assoc]

private theorem comp_row {X Y Z W : A.toCat.Obj}
    (f : A.toCat.Hom Z W) (a : A.toCat.Hom X Z) (b : A.toCat.Hom Y Z) :
    A.toCat.comp f (row A a b) = row A (A.toCat.comp f a) (A.toCat.comp f b) := by
  unfold row
  rw [A.comp_add_right, ← A.toCat.assoc, ← A.toCat.assoc]

private theorem row_col {W X Y Z : A.toCat.Obj}
    (a : A.toCat.Hom X Z) (b : A.toCat.Hom Y Z)
    (c : A.toCat.Hom W X) (d : A.toCat.Hom W Y) :
    A.toCat.comp (row A a b) (col A c d) = A.add (A.toCat.comp a c) (A.toCat.comp b d) := by
  unfold row
  rw [A.comp_add_left, A.toCat.assoc, fst_col, A.toCat.assoc, snd_col]

private theorem mat_col {W X₁ Y₁ X₂ Y₂ : A.toCat.Obj}
    (a : A.toCat.Hom X₁ X₂) (b : A.toCat.Hom Y₁ X₂)
    (c : A.toCat.Hom X₁ Y₂) (d : A.toCat.Hom Y₁ Y₂)
    (x : A.toCat.Hom W X₁) (y : A.toCat.Hom W Y₁) :
    A.toCat.comp (mat A a b c d) (col A x y) =
      col A (A.add (A.toCat.comp a x) (A.toCat.comp b y))
            (A.add (A.toCat.comp c x) (A.toCat.comp d y)) := by
  unfold mat
  rw [col_comp, row_col, row_col]

private theorem row_mat {X₁ Y₁ X₂ Y₂ Z : A.toCat.Obj}
    (x : A.toCat.Hom X₂ Z) (y : A.toCat.Hom Y₂ Z)
    (a : A.toCat.Hom X₁ X₂) (b : A.toCat.Hom Y₁ X₂)
    (c : A.toCat.Hom X₁ Y₂) (d : A.toCat.Hom Y₁ Y₂) :
    A.toCat.comp (row A x y) (mat A a b c d) =
      row A (A.add (A.toCat.comp x a) (A.toCat.comp y c))
            (A.add (A.toCat.comp x b) (A.toCat.comp y d)) := by
  unfold mat
  rw [row_col]
  unfold row
  rw [A.comp_add_right, A.comp_add_right, ← A.toCat.assoc, ← A.toCat.assoc,
    ← A.toCat.assoc, ← A.toCat.assoc, A.comp_add_left, A.comp_add_left]
  rw [A.add_assoc, ← A.add_assoc (A.toCat.comp (A.toCat.comp x b) _),
    A.add_comm (A.toCat.comp (A.toCat.comp x b) _) (A.toCat.comp (A.toCat.comp y c) _),
    A.add_assoc (A.toCat.comp (A.toCat.comp y c) _), ← A.add_assoc]

private theorem col_row {W X₁ Y₁ X₂ Y₂ : A.toCat.Obj}
    (a : A.toCat.Hom W X₂) (b : A.toCat.Hom W Y₂)
    (c : A.toCat.Hom X₁ W) (d : A.toCat.Hom Y₁ W) :
    A.toCat.comp (col A a b) (row A c d) =
      mat A (A.toCat.comp a c) (A.toCat.comp a d)
            (A.toCat.comp b c) (A.toCat.comp b d) := by
  unfold mat
  rw [col_comp, comp_row, comp_row]

private theorem mat_mat {X₁ Y₁ X₂ Y₂ X₃ Y₃ : A.toCat.Obj}
    (a₂ : A.toCat.Hom X₂ X₃) (b₂ : A.toCat.Hom Y₂ X₃)
    (c₂ : A.toCat.Hom X₂ Y₃) (d₂ : A.toCat.Hom Y₂ Y₃)
    (a₁ : A.toCat.Hom X₁ X₂) (b₁ : A.toCat.Hom Y₁ X₂)
    (c₁ : A.toCat.Hom X₁ Y₂) (d₁ : A.toCat.Hom Y₁ Y₂) :
    A.toCat.comp (mat A a₂ b₂ c₂ d₂) (mat A a₁ b₁ c₁ d₁) =
      mat A (A.add (A.toCat.comp a₂ a₁) (A.toCat.comp b₂ c₁))
            (A.add (A.toCat.comp a₂ b₁) (A.toCat.comp b₂ d₁))
            (A.add (A.toCat.comp c₂ a₁) (A.toCat.comp d₂ c₁))
            (A.add (A.toCat.comp c₂ b₁) (A.toCat.comp d₂ d₁)) := by
  unfold mat
  rw [col_comp]
  have h1 := row_mat A a₂ b₂ a₁ b₁ c₁ d₁
  have h2 := row_mat A c₂ d₂ a₁ b₁ c₁ d₁
  unfold mat at h1 h2
  rw [h1, h2]

private theorem col_sub {Z X Y : A.toCat.Obj}
    (a₁ a₂ : A.toCat.Hom Z X) (b₁ b₂ : A.toCat.Hom Z Y) :
    A.sub (col A a₁ b₁) (col A a₂ b₂) = col A (A.sub a₁ a₂) (A.sub b₁ b₂) := by
  unfold col
  rw [← sub_add_sub, comp_sub, comp_sub]

private theorem row_sub {X Y Z : A.toCat.Obj}
    (a₁ a₂ : A.toCat.Hom X Z) (b₁ b₂ : A.toCat.Hom Y Z) :
    A.sub (row A a₁ b₁) (row A a₂ b₂) = row A (A.sub a₁ a₂) (A.sub b₁ b₂) := by
  unfold row
  rw [← sub_add_sub, sub_comp, sub_comp]

private theorem mat_sub {X₁ Y₁ X₂ Y₂ : A.toCat.Obj}
    (a₁ a₂ : A.toCat.Hom X₁ X₂) (b₁ b₂ : A.toCat.Hom Y₁ X₂)
    (c₁ c₂ : A.toCat.Hom X₁ Y₂) (d₁ d₂ : A.toCat.Hom Y₁ Y₂) :
    A.sub (mat A a₁ b₁ c₁ d₁) (mat A a₂ b₂ c₂ d₂) =
      mat A (A.sub a₁ a₂) (A.sub b₁ b₂) (A.sub c₁ c₂) (A.sub d₁ d₂) := by
  unfold mat
  rw [col_sub, row_sub, row_sub]

private theorem mat_add {X₁ Y₁ X₂ Y₂ : A.toCat.Obj}
    (a₁ a₂ : A.toCat.Hom X₁ X₂) (b₁ b₂ : A.toCat.Hom Y₁ X₂)
    (c₁ c₂ : A.toCat.Hom X₁ Y₂) (d₁ d₂ : A.toCat.Hom Y₁ Y₂) :
    A.add (mat A a₁ b₁ c₁ d₁) (mat A a₂ b₂ c₂ d₂) =
      mat A (A.add a₁ a₂) (A.add b₁ b₂) (A.add c₁ c₂) (A.add d₁ d₂) := by
  unfold mat col row
  simp only [A.comp_add_right, A.comp_add_left]
  -- Rearrange 8 terms via commutativity & associativity
  have hcol : ∀ (p₁ q₁ p₂ q₂ : A.toCat.Hom (A.biprod X₁ Y₁) (A.biprod X₂ Y₂)),
      A.add (A.add p₁ q₁) (A.add p₂ q₂) = A.add (A.add p₁ p₂) (A.add q₁ q₂) := by
    intro p₁ q₁ p₂ q₂
    rw [A.add_assoc, ← A.add_assoc q₁, A.add_comm q₁ p₂, A.add_assoc p₂, ← A.add_assoc]
  rw [hcol]
  congr 1 <;> exact hcol _ _ _ _

private theorem mat_id (X Y : A.toCat.Obj) :
    mat A (A.toCat.id X) (A.zero Y X) (A.zero X Y) (A.toCat.id Y) =
      A.toCat.id (A.biprod X Y) := by
  unfold mat col row
  rw [A.toCat.id_comp, zero_comp, add_zero, zero_comp, A.toCat.id_comp, A.zero_add, A.biprod_id]

end AddAlg

/-! ### Part 2: Exactness of `FpRel` and `AdelmanRel` -/

section QuotExact

private theorem fpRel_refl (B : AdditiveCat) {X Y : FpObj B} (m : FpPreHom B X Y) :
    FpRel B m m :=
  ⟨B.zero Y.cod X.dom, by rw [sub_self, zero_comp]⟩

private theorem fpRel_symm (B : AdditiveCat) {X Y : FpObj B} {m₁ m₂ : FpPreHom B X Y}
    (h : FpRel B m₁ m₂) : FpRel B m₂ m₁ := by
  rcases h with ⟨k, hk⟩
  refine ⟨B.neg k, ?_⟩
  rw [neg_comp, ← hk, neg_sub]

private theorem fpRel_trans (B : AdditiveCat) {X Y : FpObj B} {m₁ m₂ m₃ : FpPreHom B X Y}
    (h₁ : FpRel B m₁ m₂) (h₂ : FpRel B m₂ m₃) : FpRel B m₁ m₃ := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  refine ⟨B.add k₁ k₂, ?_⟩
  rw [B.comp_add_left, ← hk₁, ← hk₂, sub_trans]

private theorem fpHom_exact (B : AdditiveCat) {X Y : FpObj B} {m₁ m₂ : FpPreHom B X Y}
    (heq : (Quot.mk (@FpRel B X Y) m₁ : FpHom B X Y) = Quot.mk (@FpRel B X Y) m₂) :
    FpRel B m₁ m₂ := by
  let s : Setoid (FpPreHom B X Y) :=
    ⟨@FpRel B X Y, ⟨fpRel_refl B, fpRel_symm B, fpRel_trans B⟩⟩
  exact Quotient.exact (s := s) heq

private theorem adelmanRel_refl (A : AdditiveCat) {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) :
    AdelmanRel A m m :=
  ⟨A.zero X.objB Y.objA, A.zero X.objC Y.objB, by
    rw [sub_self, comp_zero, zero_comp, A.zero_add]⟩

private theorem adelmanRel_symm (A : AdditiveCat) {X Y : AdelmanObj A}
    {m₁ m₂ : AdelmanPreHom A X Y} (h : AdelmanRel A m₁ m₂) : AdelmanRel A m₂ m₁ := by
  rcases h with ⟨δ, ε, hβ⟩
  refine ⟨A.neg δ, A.neg ε, ?_⟩
  rw [comp_neg, neg_comp, ← neg_add, ← hβ, neg_sub]

private theorem adelmanRel_trans (A : AdditiveCat) {X Y : AdelmanObj A}
    {m₁ m₂ m₃ : AdelmanPreHom A X Y}
    (h₁ : AdelmanRel A m₁ m₂) (h₂ : AdelmanRel A m₂ m₃) : AdelmanRel A m₁ m₃ := by
  rcases h₁ with ⟨δ₁, ε₁, hβ₁⟩
  rcases h₂ with ⟨δ₂, ε₂, hβ₂⟩
  refine ⟨A.add δ₁ δ₂, A.add ε₁ ε₂, ?_⟩
  rw [A.comp_add_right, A.comp_add_left]
  have hre : A.add (A.add (A.toCat.comp Y.f δ₁) (A.toCat.comp Y.f δ₂))
      (A.add (A.toCat.comp ε₁ X.g) (A.toCat.comp ε₂ X.g)) =
      A.add (A.add (A.toCat.comp Y.f δ₁) (A.toCat.comp ε₁ X.g))
        (A.add (A.toCat.comp Y.f δ₂) (A.toCat.comp ε₂ X.g)) := by
    rw [A.add_assoc, ← A.add_assoc (A.toCat.comp Y.f δ₂),
      A.add_comm (A.toCat.comp Y.f δ₂) (A.toCat.comp ε₁ X.g),
      A.add_assoc (A.toCat.comp ε₁ X.g), ← A.add_assoc]
  rw [hre, ← hβ₁, ← hβ₂, sub_trans]

private theorem adelmanHom_exact (A : AdditiveCat) {X Y : AdelmanObj A}
    {m₁ m₂ : AdelmanPreHom A X Y}
    (heq : (Quot.mk (@AdelmanRel A X Y) m₁ : AdelmanHom A X Y) = Quot.mk (@AdelmanRel A X Y) m₂) :
    AdelmanRel A m₁ m₂ := by
  let s : Setoid (AdelmanPreHom A X Y) :=
    ⟨@AdelmanRel A X Y, ⟨adelmanRel_refl A, adelmanRel_symm A, adelmanRel_trans A⟩⟩
  exact Quotient.exact (s := s) heq

end QuotExact

/-! ### Part 3: The Canonical Functor `Φ : adelmanCat A → freydCat A` -/

section Phi

variable (A : AdditiveCat)

private def phiObj (X : AdelmanObj A) : FpObj (fpCat A) where
  dom := FpObj.mk X.objB X.objC X.g
  cod := FpObj.mk X.objA X.objC (A.toCat.comp X.g X.f)
  u := Quot.mk _ (FpPreHom.mk X.f (A.toCat.id X.objC) (by rw [A.toCat.id_comp]))

private def phiPreMap {X Y : AdelmanObj A} (m : AdelmanPreHom A X Y) :
    FpPreHom (fpCat A) (phiObj A X) (phiObj A Y) where
  p := Quot.mk _ (FpPreHom.mk m.β m.γ m.sq2)
  q := Quot.mk _ (FpPreHom.mk m.α m.γ (by
    change A.toCat.comp (A.toCat.comp Y.g Y.f) m.α = A.toCat.comp m.γ (A.toCat.comp X.g X.f)
    rw [A.toCat.assoc, m.sq1, ← A.toCat.assoc, m.sq2, A.toCat.assoc]))
  sq := by
    apply Quot.sound
    refine ⟨A.zero X.objC Y.objB, ?_⟩
    change A.sub (A.toCat.comp m.β X.f) (A.toCat.comp Y.f m.α) = A.toCat.comp (A.zero X.objC Y.objB) (A.toCat.comp X.g X.f)
    rw [m.sq1, sub_self, zero_comp]

private def phiMap {X Y : AdelmanObj A} :
    AdelmanHom A X Y → FpHom (fpCat A) (phiObj A X) (phiObj A Y) :=
  Quot.lift (fun m => Quot.mk _ (phiPreMap A m)) (fun m₁ m₂ h => by
    apply Quot.sound
    rcases h with ⟨δ, ε, hβ⟩
    have hsq : A.toCat.comp (A.toCat.comp Y.g Y.f) δ =
        A.toCat.comp (A.sub (A.sub m₁.γ m₂.γ) (A.toCat.comp Y.g ε)) X.g := by
      have h1 : A.toCat.comp Y.g (A.sub m₁.β m₂.β) =
          A.toCat.comp (A.sub m₁.γ m₂.γ) X.g := by
        rw [comp_sub, sub_comp, m₁.sq2, m₂.sq2]
      rw [hβ, A.comp_add_right, ← A.toCat.assoc, ← A.toCat.assoc] at h1
      rw [sub_comp]
      exact (sub_eq_of_eq_add A (by rw [A.add_comm]; exact h1.symm)).symm
    refine ⟨Quot.mk _ (FpPreHom.mk δ (A.sub (A.sub m₁.γ m₂.γ) (A.toCat.comp Y.g ε)) hsq), ?_⟩
    apply Quot.sound
    refine ⟨ε, ?_⟩
    change A.sub (A.sub m₁.β m₂.β) (A.toCat.comp Y.f δ) = A.toCat.comp ε X.g
    exact sub_eq_of_eq_add A hβ)

private def phiFun : Functor (adelmanCat A) (freydCat A).toCat where
  obj := phiObj A
  map := phiMap A
  map_id X := by
    apply Quot.sound
    refine ⟨(fpCat A).zero _ _, ?_⟩
    rw [zero_comp (fpCat A)]
    apply Quot.sound
    refine ⟨A.zero X.objC X.objB, ?_⟩
    change A.sub (A.sub (A.toCat.id X.objB) (A.toCat.id X.objB)) (A.zero X.objB X.objB) = A.toCat.comp (A.zero X.objC X.objB) X.g
    rw [sub_self, sub_self, zero_comp]
  map_comp {X Y Z} g f := by
    induction g using Quot.ind with | _ m₂ =>
    induction f using Quot.ind with | _ m₁ =>
    apply Quot.sound
    refine ⟨(fpCat A).zero _ _, ?_⟩
    rw [zero_comp (fpCat A)]
    apply Quot.sound
    refine ⟨A.zero X.objC Z.objB, ?_⟩
    change A.sub (A.sub (A.toCat.comp m₂.β m₁.β) (A.toCat.comp m₂.β m₁.β)) (A.zero X.objB Z.objB) = A.toCat.comp (A.zero X.objC Z.objB) X.g
    rw [sub_self, sub_self, zero_comp]

private def phiEmbedIso :
    NatIso (funComp (phiFun A) (adelmanEmbed A)) (freydEmbed A) where
  app X :=
    { hom := Quot.mk _ (FpPreHom.mk
        (Quot.mk _ (FpPreHom.mk (A.toCat.id X) (A.zero A.zeroObj A.zeroObj) (by
          change A.toCat.comp (A.zero X A.zeroObj) (A.toCat.id X) =
            A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.zero X A.zeroObj)
          rw [A.toCat.comp_id, zero_comp])))
        (Quot.mk _ (FpPreHom.mk (A.zero A.zeroObj A.zeroObj) (A.zero A.zeroObj A.zeroObj) (by
          change A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.zero A.zeroObj A.zeroObj) =
            A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.toCat.comp (A.zero X A.zeroObj) (A.zero A.zeroObj X))
          rw [comp_zero, zero_comp])))
        (by
          apply Quot.sound
          refine ⟨A.zero A.zeroObj X, ?_⟩
          change A.sub (A.toCat.comp (A.toCat.id X) (A.zero A.zeroObj X))
            (A.toCat.comp (A.zero A.zeroObj X) (A.zero A.zeroObj A.zeroObj)) =
            A.toCat.comp (A.zero A.zeroObj X) (A.toCat.comp (A.zero X A.zeroObj) (A.zero A.zeroObj X))
          rw [A.toCat.id_comp, comp_zero, sub_self, zero_comp]))
      inv := Quot.mk _ (FpPreHom.mk
        (Quot.mk _ (FpPreHom.mk (A.toCat.id X) (A.zero A.zeroObj A.zeroObj) (by
          change A.toCat.comp (A.zero X A.zeroObj) (A.toCat.id X) =
            A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.zero X A.zeroObj)
          rw [A.toCat.comp_id, zero_comp])))
        (Quot.mk _ (FpPreHom.mk (A.zero A.zeroObj A.zeroObj) (A.zero A.zeroObj A.zeroObj) (by
          change A.toCat.comp (A.toCat.comp (A.zero X A.zeroObj) (A.zero A.zeroObj X)) (A.zero A.zeroObj A.zeroObj) =
            A.toCat.comp (A.zero A.zeroObj A.zeroObj) (A.zero A.zeroObj A.zeroObj)
          rw [comp_zero, comp_zero])))
        (by
          apply Quot.sound
          refine ⟨A.zero A.zeroObj X, ?_⟩
          change A.sub (A.toCat.comp (A.toCat.id X) (A.zero A.zeroObj X))
            (A.toCat.comp (A.zero A.zeroObj X) (A.zero A.zeroObj A.zeroObj)) =
            A.toCat.comp (A.zero A.zeroObj X) (A.zero A.zeroObj A.zeroObj)
          rw [A.toCat.id_comp, comp_zero, sub_self]))
      hom_inv := by
        apply Quot.sound
        refine ⟨(fpCat A).zero _ _, ?_⟩
        rw [zero_comp (fpCat A)]
        apply Quot.sound
        refine ⟨A.zero A.zeroObj X, ?_⟩
        change A.sub (A.sub (A.toCat.comp (A.toCat.id X) (A.toCat.id X)) (A.toCat.id X)) (A.zero X X) =
          A.toCat.comp (A.zero A.zeroObj X) (A.zero X A.zeroObj)
        rw [A.toCat.id_comp, sub_self, sub_self, zero_comp]
      inv_hom := by
        apply Quot.sound
        refine ⟨(fpCat A).zero _ _, ?_⟩
        rw [zero_comp (fpCat A)]
        apply Quot.sound
        refine ⟨A.zero A.zeroObj X, ?_⟩
        change A.sub (A.sub (A.toCat.comp (A.toCat.id X) (A.toCat.id X)) (A.toCat.id X)) (A.zero X X) =
          A.toCat.comp (A.zero A.zeroObj X) (A.zero X A.zeroObj)
        rw [A.toCat.id_comp, sub_self, sub_self, zero_comp] }
  naturality {X Y} f := by
    apply Quot.sound
    refine ⟨(fpCat A).zero _ _, ?_⟩
    rw [zero_comp (fpCat A)]
    apply Quot.sound
    refine ⟨A.zero A.zeroObj Y, ?_⟩
    change A.sub (A.sub (A.toCat.comp (A.toCat.id Y) f) (A.toCat.comp f (A.toCat.id X))) (A.zero X Y) =
      A.toCat.comp (A.zero A.zeroObj Y) (A.zero X A.zeroObj)
    rw [A.toCat.id_comp, A.toCat.comp_id, sub_self, sub_self, zero_comp]

end Phi

/-! ### Part 4: The Quasi-Inverse Functor `Ψ : freydCat A → adelmanCat A` -/

section Psi

variable (A : AdditiveCat)

/-- Chosen representative of the morphism `O.u` for an object `O` of `freydCat A`. -/
private noncomputable def freydObjRep (O : FpObj (fpCat A)) : FpPreHom A O.dom O.cod :=
  Classical.choose (Quot.exists_rep O.u)

private theorem freydObjRep_spec (O : FpObj (fpCat A)) :
    Quot.mk _ (freydObjRep A O) = O.u :=
  Classical.choose_spec (Quot.exists_rep O.u)

private noncomputable def psiObj (O : FpObj (fpCat A)) : AdelmanObj A where
  objA := O.cod.dom
  objB := A.biprod O.dom.dom O.cod.cod
  objC := A.biprod O.dom.cod O.cod.cod
  f := col A (freydObjRep A O).p O.cod.u
  g := mat A O.dom.u (A.zero O.cod.cod O.dom.cod) (A.zero O.dom.dom O.cod.cod) (A.toCat.id O.cod.cod)

/-- Build an `AdelmanPreHom` from explicit representatives `(pRep, qRep, h)` of a morphism
    `O₁ → O₂` in `freydCat A`. -/
private def psiPreHomOfReps {O₁ O₂ : FpObj (fpCat A)}
    (pRep : FpPreHom A O₂.dom O₁.dom) (qRep : FpPreHom A O₂.cod O₁.cod)
    (h : A.toCat.Hom O₁.cod.cod O₂.dom.dom)
    (hh : A.sub (A.toCat.comp pRep.p (freydObjRep A O₁).p)
            (A.toCat.comp (freydObjRep A O₂).p qRep.p) =
          A.toCat.comp h O₁.cod.u) :
    AdelmanPreHom A (psiObj A O₁) (psiObj A O₂) where
  α := qRep.p
  β := mat A pRep.p (A.neg h) (A.zero O₁.dom.dom O₂.cod.cod) qRep.q
  γ := mat A pRep.q (A.neg (A.toCat.comp O₂.dom.u h)) (A.zero O₁.dom.cod O₂.cod.cod) qRep.q
  sq1 := by
    change A.toCat.comp (col A (freydObjRep A O₂).p O₂.cod.u) qRep.p =
      A.toCat.comp (mat A pRep.p (A.neg h) (A.zero O₁.dom.dom O₂.cod.cod) qRep.q)
        (col A (freydObjRep A O₁).p O₁.cod.u)
    rw [col_comp, mat_col, zero_comp, A.zero_add, neg_comp, ← hh, qRep.sq]
    congr 1
    dsimp only [fpCat] at *
    unfold AdditiveCat.sub
    rw [neg_add, neg_neg, A.add_comm (A.neg _), ← A.add_assoc, A.add_comm (A.toCat.comp pRep.p _), A.add_assoc, A.add_neg, add_zero]
  sq2 := by
    change A.toCat.comp
        (mat A O₂.dom.u (A.zero O₂.cod.cod O₂.dom.cod) (A.zero O₂.dom.dom O₂.cod.cod) (A.toCat.id O₂.cod.cod))
        (mat A pRep.p (A.neg h) (A.zero O₁.dom.dom O₂.cod.cod) qRep.q) =
      A.toCat.comp
        (mat A pRep.q (A.neg (A.toCat.comp O₂.dom.u h)) (A.zero O₁.dom.cod O₂.cod.cod) qRep.q)
        (mat A O₁.dom.u (A.zero O₁.cod.cod O₁.dom.cod) (A.zero O₁.dom.dom O₁.cod.cod) (A.toCat.id O₁.cod.cod))
    rw [mat_mat, mat_mat]
    congr 1 <;> simp only [zero_comp, comp_zero, add_zero, A.zero_add, A.toCat.id_comp, A.toCat.comp_id, comp_neg, neg_zero, pRep.sq]

/-- Key invariance lemma: `Quot.mk _ (psiPreHomOfReps ...)` depends ONLY on `pRep.p`
    up to right multiples of `O₁.dom.u`, and is completely independent of `qRep` and `h`. -/
private theorem psiPreHom_eq_of_p_rel {O₁ O₂ : FpObj (fpCat A)}
    (p₁ p₂ : FpPreHom A O₂.dom O₁.dom) (q₁ q₂ : FpPreHom A O₂.cod O₁.cod)
    (h₁ h₂ : A.toCat.Hom O₁.cod.cod O₂.dom.dom)
    (hh₁ : A.sub (A.toCat.comp p₁.p (freydObjRep A O₁).p) (A.toCat.comp (freydObjRep A O₂).p q₁.p) = A.toCat.comp h₁ O₁.cod.u)
    (hh₂ : A.sub (A.toCat.comp p₂.p (freydObjRep A O₁).p) (A.toCat.comp (freydObjRep A O₂).p q₂.p) = A.toCat.comp h₂ O₁.cod.u)
    (hp : FpRel A p₁ p₂) :
    (Quot.mk _ (psiPreHomOfReps A p₁ q₁ h₁ hh₁) : AdelmanHom A (psiObj A O₁) (psiObj A O₂)) =
      Quot.mk _ (psiPreHomOfReps A p₂ q₂ h₂ hh₂) := by
  rcases hp with ⟨k, hk⟩
  apply Quot.sound
  refine ⟨A.zero _ _, mat A k (A.sub (A.neg h₁) (A.neg h₂)) (A.zero _ _) (A.sub q₁.q q₂.q), ?_⟩
  change A.sub
      (mat A p₁.p (A.neg h₁) (A.zero O₁.dom.dom O₂.cod.cod) q₁.q)
      (mat A p₂.p (A.neg h₂) (A.zero O₁.dom.dom O₂.cod.cod) q₂.q) =
    A.add (A.toCat.comp _ (A.zero _ _))
      (A.toCat.comp (mat A k (A.sub (A.neg h₁) (A.neg h₂)) (A.zero _ _) (A.sub q₁.q q₂.q))
        (mat A O₁.dom.u (A.zero _ _) (A.zero _ _) (A.toCat.id O₁.cod.cod)))
  dsimp only [psiObj]
  rw [comp_zero, A.zero_add, mat_sub, mat_mat]
  congr 1 <;> simp only [hk, sub_self, comp_zero, zero_comp, add_zero, A.zero_add, A.toCat.comp_id]

private noncomputable def psiPreMap {O₁ O₂ : FpObj (fpCat A)}
    (M : FpPreHom (fpCat A) O₁ O₂) : AdelmanHom A (psiObj A O₁) (psiObj A O₂) :=
  let pRep := Classical.choose (Quot.exists_rep M.p)
  let hpRep : Quot.mk _ pRep = M.p := Classical.choose_spec (Quot.exists_rep M.p)
  let qRep := Classical.choose (Quot.exists_rep M.q)
  let hqRep : Quot.mk _ qRep = M.q := Classical.choose_spec (Quot.exists_rep M.q)
  have hsq : FpRel A (fpPreComp A (freydObjRep A O₁) pRep) (fpPreComp A qRep (freydObjRep A O₂)) := by
    apply fpHom_exact A
    change (fpCat A).toCat.comp (Quot.mk _ (freydObjRep A O₁)) (Quot.mk _ pRep) =
      (fpCat A).toCat.comp (Quot.mk _ qRep) (Quot.mk _ (freydObjRep A O₂))
    rw [freydObjRep_spec, freydObjRep_spec, hpRep, hqRep]
    exact M.sq
  let h := Classical.choose hsq
  let hh := Classical.choose_spec hsq
  Quot.mk _ (psiPreHomOfReps A pRep qRep h hh)

private theorem psiPreMap_eq_of_reps {O₁ O₂ : FpObj (fpCat A)}
    (M : FpPreHom (fpCat A) O₁ O₂)
    (pRep : FpPreHom A O₂.dom O₁.dom) (hp : Quot.mk _ pRep = M.p)
    (qRep : FpPreHom A O₂.cod O₁.cod) (hq : Quot.mk _ qRep = M.q)
    (h : A.toCat.Hom O₁.cod.cod O₂.dom.dom)
    (hh : A.sub (A.toCat.comp pRep.p (freydObjRep A O₁).p) (A.toCat.comp (freydObjRep A O₂).p qRep.p) = A.toCat.comp h O₁.cod.u) :
    psiPreMap A M = Quot.mk _ (psiPreHomOfReps A pRep qRep h hh) := by
  unfold psiPreMap
  dsimp only
  apply psiPreHom_eq_of_p_rel A
  apply fpHom_exact A
  rw [Classical.choose_spec (Quot.exists_rep M.p), hp]

private noncomputable def psiMap {O₁ O₂ : FpObj (fpCat A)} :
    FpHom (fpCat A) O₁ O₂ → AdelmanHom A (psiObj A O₁) (psiObj A O₂) :=
  Quot.lift (psiPreMap A) (fun M₁ M₂ hrel => by
    rcases hrel with ⟨H, hH⟩
    let p₁ := Classical.choose (Quot.exists_rep M₁.p)
    let hp₁ : Quot.mk _ p₁ = M₁.p := Classical.choose_spec (Quot.exists_rep M₁.p)
    let q₁ := Classical.choose (Quot.exists_rep M₁.q)
    let hq₁ : Quot.mk _ q₁ = M₁.q := Classical.choose_spec (Quot.exists_rep M₁.q)
    let p₂ := Classical.choose (Quot.exists_rep M₂.p)
    let hp₂ : Quot.mk _ p₂ = M₂.p := Classical.choose_spec (Quot.exists_rep M₂.p)
    let q₂ := Classical.choose (Quot.exists_rep M₂.q)
    let hq₂ : Quot.mk _ q₂ = M₂.q := Classical.choose_spec (Quot.exists_rep M₂.q)
    let hRep := Classical.choose (Quot.exists_rep H)
    let hhRep : Quot.mk _ hRep = H := Classical.choose_spec (Quot.exists_rep H)
    have hsq₁ : FpRel A (fpPreComp A (freydObjRep A O₁) p₁) (fpPreComp A q₁ (freydObjRep A O₂)) := by
      apply fpHom_exact A
      change (fpCat A).toCat.comp (Quot.mk _ (freydObjRep A O₁)) (Quot.mk _ p₁) =
        (fpCat A).toCat.comp (Quot.mk _ q₁) (Quot.mk _ (freydObjRep A O₂))
      rw [freydObjRep_spec, freydObjRep_spec, hp₁, hq₁]; exact M₁.sq
    have hsq₂ : FpRel A (fpPreComp A (freydObjRep A O₁) p₂) (fpPreComp A q₂ (freydObjRep A O₂)) := by
      apply fpHom_exact A
      change (fpCat A).toCat.comp (Quot.mk _ (freydObjRep A O₁)) (Quot.mk _ p₂) =
        (fpCat A).toCat.comp (Quot.mk _ q₂) (Quot.mk _ (freydObjRep A O₂))
      rw [freydObjRep_spec, freydObjRep_spec, hp₂, hq₂]; exact M₂.sq
    rcases hsq₁ with ⟨h₁, hh₁⟩
    rcases hsq₂ with ⟨h₂, hh₂⟩
    rw [psiPreMap_eq_of_reps A M₁ p₁ hp₁ q₁ hq₁ h₁ hh₁,
        psiPreMap_eq_of_reps A M₂ p₂ hp₂ q₂ hq₂ h₂ hh₂]
    have hFp : FpRel A (fpPreAdd A p₁ (fpPreNeg A p₂)) (fpPreComp A hRep (freydObjRep A O₂)) := by
      apply fpHom_exact A
      change (fpCat A).sub (Quot.mk _ p₁) (Quot.mk _ p₂) =
        (fpCat A).toCat.comp (Quot.mk _ hRep) (Quot.mk _ (freydObjRep A O₂))
      rw [hp₁, hp₂, hhRep, freydObjRep_spec]; exact hH
    rcases hFp with ⟨k, hk⟩
    change A.sub (A.sub p₁.p p₂.p) (A.toCat.comp (freydObjRep A O₂).p hRep.p) = A.toCat.comp k O₁.dom.u at hk
    have hpdiff : A.sub p₁.p p₂.p = A.add (A.toCat.comp (freydObjRep A O₂).p hRep.p) (A.toCat.comp k O₁.dom.u) := by
      rw [A.add_comm]
      exact eq_add_of_sub_eq A hk
    apply Quot.sound
    refine ⟨row A hRep.p (A.zero O₁.cod.cod O₂.cod.dom),
      mat A k (A.sub (A.neg h₁) (A.neg h₂)) (A.neg hRep.q) (A.sub q₁.q q₂.q), ?_⟩
    change A.sub
        (mat A p₁.p (A.neg h₁) (A.zero _ _) q₁.q)
        (mat A p₂.p (A.neg h₂) (A.zero _ _) q₂.q) =
      A.add
        (A.toCat.comp (col A (freydObjRep A O₂).p O₂.cod.u) (row A hRep.p (A.zero _ _)))
        (A.toCat.comp (mat A k (A.sub (A.neg h₁) (A.neg h₂)) (A.neg hRep.q) (A.sub q₁.q q₂.q))
          (mat A O₁.dom.u (A.zero _ _) (A.zero _ _) (A.toCat.id O₁.cod.cod)))
    rw [mat_sub, col_row, mat_mat, mat_add]
    congr 1 <;> simp only [comp_zero, zero_comp, add_zero, A.zero_add, A.toCat.comp_id, hpdiff, sub_self, neg_comp, hRep.sq, A.add_neg])

private noncomputable def psiFun : Functor (freydCat A).toCat (adelmanCat A) where
  obj := psiObj A
  map := psiMap A
  map_id O := by
    change psiPreMap A (fpPreId (fpCat A) O) = Quot.mk _ (adelmanPreId A (psiObj A O))
    rw [psiPreMap_eq_of_reps A (fpPreId (fpCat A) O) (fpPreId A O.dom) rfl (fpPreId A O.cod) rfl
      (A.zero O.cod.cod O.dom.dom) (by
        change A.sub (A.toCat.comp (A.toCat.id _) (freydObjRep A O).p)
          (A.toCat.comp (freydObjRep A O).p (A.toCat.id _)) = _
        rw [A.toCat.id_comp, A.toCat.comp_id, sub_self, zero_comp])]
    apply Quot.sound
    refine ⟨A.zero _ _, A.zero _ _, ?_⟩
    change A.sub (mat A (A.toCat.id O.dom.dom) (A.neg (A.zero _ _)) (A.zero _ _) (A.toCat.id O.cod.cod))
      (A.toCat.id (A.biprod O.dom.dom O.cod.cod)) = _
    rw [neg_zero, mat_id, sub_self, comp_zero, zero_comp, A.zero_add]; rfl
  map_comp {O₁ O₂ O₃} g f := by
    change FpObj (fpCat A) at O₁ O₂ O₃
    induction g using Quot.ind with | _ M₂ =>
    induction f using Quot.ind with | _ M₁ =>
    let p₁ := Classical.choose (Quot.exists_rep M₁.p)
    let hp₁ : Quot.mk _ p₁ = M₁.p := Classical.choose_spec (Quot.exists_rep M₁.p)
    let q₁ := Classical.choose (Quot.exists_rep M₁.q)
    let hq₁ : Quot.mk _ q₁ = M₁.q := Classical.choose_spec (Quot.exists_rep M₁.q)
    let p₂ := Classical.choose (Quot.exists_rep M₂.p)
    let hp₂ : Quot.mk _ p₂ = M₂.p := Classical.choose_spec (Quot.exists_rep M₂.p)
    let q₂ := Classical.choose (Quot.exists_rep M₂.q)
    let hq₂ : Quot.mk _ q₂ = M₂.q := Classical.choose_spec (Quot.exists_rep M₂.q)
    have hsq₁ : FpRel A (fpPreComp A (freydObjRep A O₁) p₁) (fpPreComp A q₁ (freydObjRep A O₂)) := by
      apply fpHom_exact A
      change (fpCat A).toCat.comp (Quot.mk _ (freydObjRep A O₁)) (Quot.mk _ p₁) =
        (fpCat A).toCat.comp (Quot.mk _ q₁) (Quot.mk _ (freydObjRep A O₂))
      rw [freydObjRep_spec, freydObjRep_spec, hp₁, hq₁]; exact M₁.sq
    have hsq₂ : FpRel A (fpPreComp A (freydObjRep A O₂) p₂) (fpPreComp A q₂ (freydObjRep A O₃)) := by
      apply fpHom_exact A
      change (fpCat A).toCat.comp (Quot.mk _ (freydObjRep A O₂)) (Quot.mk _ p₂) =
        (fpCat A).toCat.comp (Quot.mk _ q₂) (Quot.mk _ (freydObjRep A O₃))
      rw [freydObjRep_spec, freydObjRep_spec, hp₂, hq₂]; exact M₂.sq
    rcases hsq₁ with ⟨h₁, hh₁⟩
    rcases hsq₂ with ⟨h₂, hh₂⟩
    have hhh : A.sub (A.toCat.comp (A.toCat.comp p₂.p p₁.p) (freydObjRep A O₁).p)
        (A.toCat.comp (freydObjRep A O₃).p (A.toCat.comp q₂.p q₁.p)) =
        A.toCat.comp (A.add (A.toCat.comp p₂.p h₁) (A.toCat.comp h₂ q₁.q)) O₁.cod.u := by
      rw [A.comp_add_left]
      erw [A.toCat.assoc p₂.p h₁, A.toCat.assoc h₂, ← q₁.sq, ← A.toCat.assoc h₂]
      dsimp only [fpPreComp] at hh₁ hh₂
      erw [← hh₂, ← hh₁, comp_sub, sub_comp, A.toCat.assoc p₂.p, ← A.toCat.assoc (freydObjRep A O₃).p,
        A.toCat.assoc p₂.p]
      exact (sub_trans A _ _ _).symm
    change psiPreMap A (fpPreComp (fpCat A) M₂ M₁) =
      (adelmanCat A).comp (psiPreMap A M₂) (psiPreMap A M₁)
    rw [psiPreMap_eq_of_reps A M₁ p₁ hp₁ q₁ hq₁ h₁ hh₁,
        psiPreMap_eq_of_reps A M₂ p₂ hp₂ q₂ hq₂ h₂ hh₂,
        psiPreMap_eq_of_reps A (fpPreComp (fpCat A) M₂ M₁)
          (fpPreComp A p₁ p₂) (by change (fpCat A).toCat.comp (Quot.mk _ p₁) (Quot.mk _ p₂) = _; rw [hp₁, hp₂]; rfl)
          (fpPreComp A q₁ q₂) (by change (fpCat A).toCat.comp (Quot.mk _ q₁) (Quot.mk _ q₂) = _; rw [hq₁, hq₂]; rfl)
          (A.add (A.toCat.comp p₂.p h₁) (A.toCat.comp h₂ q₁.q)) hhh]
    apply Quot.sound
    refine ⟨A.zero _ _, A.zero _ _, ?_⟩
    change A.sub
        (mat A (A.toCat.comp p₂.p p₁.p) (A.neg (A.add (A.toCat.comp p₂.p h₁) (A.toCat.comp h₂ q₁.q)))
          (A.zero _ _) (A.toCat.comp q₂.q q₁.q))
        (A.toCat.comp
          (mat A p₂.p (A.neg h₂) (A.zero _ _) q₂.q)
          (mat A p₁.p (A.neg h₁) (A.zero _ _) q₁.q)) = _
    simp only [mat_mat, mat_sub, comp_zero, zero_comp, A.zero_add]
    have hmz : A.zero (A.biprod O₁.dom.dom O₁.cod.cod) (A.biprod O₃.dom.dom O₃.cod.cod) =
        mat A (A.zero _ _) (A.zero _ _) (A.zero _ _) (A.zero _ _) := by
      unfold mat col row; simp only [comp_zero, zero_comp, add_zero]
    change _ = A.zero (A.biprod O₁.dom.dom O₁.cod.cod) (A.biprod O₃.dom.dom O₃.cod.cod)
    rw [hmz]
    congr 1 <;> simp only [comp_zero, zero_comp, add_zero, A.zero_add, comp_neg, neg_comp, neg_add, sub_self]

end Psi

/-! ### Part 5: Unit Natural Isomorphism `id ≅ Ψ ∘ Φ` -/

section UnitIso

variable (A : AdditiveCat)

private noncomputable def unitIso :
    NatIso (funId (adelmanCat A)) (funComp (psiFun A) (phiFun A)) where
  app (X : AdelmanObj A) :=
    let r := freydObjRep A (phiObj A X)
    have hr : FpRel A r (FpPreHom.mk X.f (A.toCat.id X.objC) (by dsimp only [phiObj]; rw [A.toCat.id_comp])) := by
      apply fpHom_exact A
      exact freydObjRep_spec A (phiObj A X)
    let k : A.toCat.Hom X.objC X.objB := Classical.choose hr
    have hk : A.sub r.p X.f = A.toCat.comp k (A.toCat.comp X.g X.f) := Classical.choose_spec hr
    have hrp : r.p = A.add (A.toCat.comp k (A.toCat.comp X.g X.f)) X.f := eq_add_of_sub_eq A hk
    { hom := Quot.mk _
        { α := A.toCat.id X.objA
          β := col A (A.add (A.toCat.id X.objB) (A.toCat.comp k X.g)) X.g
          γ := col A (A.add (A.toCat.id X.objC) (A.toCat.comp X.g k)) (A.toCat.id X.objC)
          sq1 := by
            change A.toCat.comp (col A r.p (A.toCat.comp X.g X.f)) (A.toCat.id X.objA) =
              A.toCat.comp (col A (A.add (A.toCat.id X.objB) (A.toCat.comp k X.g)) X.g) X.f
            simp only [col_comp, A.comp_add_left, A.toCat.id_comp, A.toCat.assoc, A.add_comm X.f, hrp]
            exact A.toCat.comp_id _
          sq2 := by
            change A.toCat.comp
                (mat A X.g (A.zero X.objC X.objC) (A.zero X.objB X.objC) (A.toCat.id X.objC))
                (col A (A.add (A.toCat.id X.objB) (A.toCat.comp k X.g)) X.g) =
              A.toCat.comp (col A (A.add (A.toCat.id X.objC) (A.toCat.comp X.g k)) (A.toCat.id X.objC)) X.g
            rw [mat_col, col_comp]
            congr 1 <;> simp only [A.toCat.id_comp, A.toCat.comp_id, comp_zero, zero_comp, add_zero, A.zero_add, A.comp_add_right, A.comp_add_left, A.toCat.assoc] }
      inv := Quot.mk _
        { α := A.toCat.id X.objA
          β := row A (A.toCat.id X.objB) (A.neg k)
          γ := row A (A.toCat.id X.objC) (A.neg (A.toCat.comp X.g k))
          sq1 := by
            change A.toCat.comp X.f (A.toCat.id X.objA) =
              A.toCat.comp (row A (A.toCat.id X.objB) (A.neg k)) (col A r.p (A.toCat.comp X.g X.f))
            rw [A.toCat.comp_id]
            erw [row_col]
            simp only [neg_comp, hrp, A.add_comm (A.toCat.comp k _)]
            erw [A.toCat.id_comp, A.add_assoc, A.add_neg, add_zero]
          sq2 := by
            change A.toCat.comp X.g (row A (A.toCat.id X.objB) (A.neg k)) =
              A.toCat.comp (row A (A.toCat.id X.objC) (A.neg (A.toCat.comp X.g k)))
                (mat A X.g (A.zero X.objC X.objC) (A.zero X.objB X.objC) (A.toCat.id X.objC))
            rw [comp_row, row_mat]
            congr 1 <;> simp only [A.toCat.comp_id, A.toCat.id_comp, comp_neg, zero_comp, comp_zero, add_zero, A.zero_add] }
      hom_inv := by
        apply Quot.sound
        refine ⟨A.zero _ _,
          mat A k (A.neg (A.add k (A.toCat.comp k (A.toCat.comp X.g k))))
            (A.toCat.id X.objC) (A.neg (A.add (A.toCat.id X.objC) (A.toCat.comp X.g k))), ?_⟩
        change A.sub
            (A.toCat.comp (col A (A.add (A.toCat.id X.objB) (A.toCat.comp k X.g)) X.g)
              (row A (A.toCat.id X.objB) (A.neg k)))
            (A.toCat.id (A.biprod X.objB X.objC)) =
          A.add (A.toCat.comp _ (A.zero _ _))
            (A.toCat.comp
              (mat A k (A.neg (A.add k (A.toCat.comp k (A.toCat.comp X.g k))))
                (A.toCat.id X.objC) (A.neg (A.add (A.toCat.id X.objC) (A.toCat.comp X.g k))))
              (mat A X.g (A.zero X.objC X.objC) (A.zero X.objB X.objC) (A.toCat.id X.objC)))
        dsimp only [funComp, phiFun, psiFun, phiObj, psiObj] at *
        rw [col_row, ← mat_id, mat_sub, comp_zero, A.zero_add, mat_mat]
        congr 1
        · simp only [A.toCat.comp_id, comp_zero, add_zero, A.add_comm (A.toCat.id X.objB), add_sub_cancel]
        · simp only [comp_neg, A.comp_add_left, A.toCat.id_comp, A.toCat.assoc, sub_zero, comp_zero, A.zero_add, A.toCat.comp_id]
          rw [neg_add]
        · simp only [A.toCat.comp_id, A.toCat.id_comp, sub_zero, comp_zero, add_zero]
        · simp only [comp_neg, comp_zero, A.zero_add, A.toCat.comp_id, AdditiveCat.sub]
          rw [neg_add, A.add_comm]
      inv_hom := by
        apply Quot.sound
        refine ⟨A.zero _ _, A.zero _ _, ?_⟩
        change A.sub
            (A.toCat.comp (row A (A.toCat.id X.objB) (A.neg k))
              (col A (A.add (A.toCat.id X.objB) (A.toCat.comp k X.g)) X.g))
            (A.toCat.id X.objB) = _
        rw [row_col, A.toCat.id_comp, neg_comp, A.add_assoc, A.add_neg, add_zero,
          sub_self, comp_zero, zero_comp, A.zero_add]; rfl }
  naturality {X Y} f := by
    change AdelmanObj A at X Y
    induction f using Quot.ind with | _ m =>
    let rX := freydObjRep A (phiObj A X)
    let rY := freydObjRep A (phiObj A Y)
    have hrX : FpRel A rX (FpPreHom.mk X.f (A.toCat.id X.objC) (by dsimp only [phiObj]; rw [A.toCat.id_comp])) :=
      fpHom_exact A (freydObjRep_spec A (phiObj A X))
    have hrY : FpRel A rY (FpPreHom.mk Y.f (A.toCat.id Y.objC) (by dsimp only [phiObj]; rw [A.toCat.id_comp])) :=
      fpHom_exact A (freydObjRep_spec A (phiObj A Y))
    let kX : A.toCat.Hom X.objC X.objB := Classical.choose hrX
    have hkX : A.sub rX.p X.f = A.toCat.comp kX (A.toCat.comp X.g X.f) := Classical.choose_spec hrX
    let kY : A.toCat.Hom Y.objC Y.objB := Classical.choose hrY
    have hkY : A.sub rY.p Y.f = A.toCat.comp kY (A.toCat.comp Y.g Y.f) := Classical.choose_spec hrY
    have hh : A.sub (A.toCat.comp m.β rX.p) (A.toCat.comp rY.p m.α) =
        A.toCat.comp (A.sub (A.toCat.comp m.β kX) (A.toCat.comp kY m.γ)) (A.toCat.comp X.g X.f) := by
      have h1 : rX.p = A.add (A.toCat.comp kX (A.toCat.comp X.g X.f)) X.f := eq_add_of_sub_eq A hkX
      have h2 : rY.p = A.add (A.toCat.comp kY (A.toCat.comp Y.g Y.f)) Y.f := eq_add_of_sub_eq A hkY
      simp only [h1, h2]
      change A.sub (A.toCat.comp m.β (A.add (A.toCat.comp kX (A.toCat.comp X.g X.f)) X.f))
          (A.toCat.comp (A.add (A.toCat.comp kY (A.toCat.comp Y.g Y.f)) Y.f) m.α) =
        A.toCat.comp (A.sub (A.toCat.comp m.β kX) (A.toCat.comp kY m.γ)) (A.toCat.comp X.g X.f)
      rw [A.comp_add_right, A.comp_add_left, ← sub_add_sub, m.sq1, sub_self, add_zero, sub_comp]
      congr 1
      · rw [A.toCat.assoc]
      · rw [← A.toCat.assoc kY, A.toCat.assoc (A.toCat.comp kY Y.g), m.sq1, ← A.toCat.assoc, A.toCat.assoc kY Y.g, m.sq2, ← A.toCat.assoc, A.toCat.assoc]
    change (adelmanCat A).comp _ (Quot.mk _ m) =
      (adelmanCat A).comp (psiPreMap A (phiPreMap A m)) _
    rw [psiPreMap_eq_of_reps A (phiPreMap A m)
      (FpPreHom.mk m.β m.γ m.sq2) rfl
      (FpPreHom.mk m.α m.γ (by
        change A.toCat.comp (A.toCat.comp Y.g Y.f) m.α = A.toCat.comp m.γ (A.toCat.comp X.g X.f)
        rw [A.toCat.assoc, m.sq1, ← A.toCat.assoc, m.sq2, A.toCat.assoc])) rfl
      (A.sub (A.toCat.comp m.β kX) (A.toCat.comp kY m.γ)) hh]
    apply Quot.sound
    refine ⟨A.zero _ _, A.zero _ _, ?_⟩
    change A.sub
        (A.toCat.comp (col A (A.add (A.toCat.id Y.objB) (A.toCat.comp kY Y.g)) Y.g) m.β)
        (A.toCat.comp
          (mat A m.β (A.neg (A.sub (A.toCat.comp m.β kX) (A.toCat.comp kY m.γ)))
            (A.zero X.objB Y.objC) m.γ)
          (col A (A.add (A.toCat.id X.objB) (A.toCat.comp kX X.g)) X.g)) = _
    simp only [col_comp, mat_col, col_sub, comp_zero, zero_comp, A.zero_add]
    have hcz : A.zero X.objB (A.biprod Y.objB Y.objC) = col A (A.zero _ _) (A.zero _ _) := by
      unfold col; simp only [comp_zero, add_zero]
    change _ = A.zero X.objB (A.biprod Y.objB Y.objC)
    rw [hcz]
    congr 1
    · rw [A.comp_add_left, A.toCat.id_comp, A.comp_add_right, A.toCat.comp_id, neg_sub, sub_comp,
        ← A.toCat.assoc, A.add_assoc m.β,
        A.add_comm (A.toCat.comp (A.toCat.comp m.β kX) X.g), sub_add_cancel,
        A.toCat.assoc kY, m.sq2, ← A.toCat.assoc kY, sub_self]
    · rw [m.sq2, sub_self]

end UnitIso

/-! ### Part 6: Counit Natural Isomorphism `Φ ∘ Ψ ≅ id` -/

section CounitIso

variable (A : AdditiveCat)

private noncomputable def counitIso :
    NatIso (funComp (phiFun A) (psiFun A)) (funId (freydCat A).toCat) where
  app (O : FpObj (fpCat A)) :=
    let r := freydObjRep A O
    let gO := mat A O.dom.u (A.zero O.cod.cod O.dom.cod) (A.zero O.dom.dom O.cod.cod) (A.toCat.id O.cod.cod)
    let fO := col A r.p O.cod.u
    { hom := Quot.mk _ (FpPreHom.mk
        (Quot.mk _ (FpPreHom.mk
          (row A (A.toCat.id O.dom.dom) (A.zero O.cod.cod O.dom.dom))
          (row A (A.toCat.id O.dom.cod) (A.zero O.cod.cod O.dom.cod))
          (by
            change A.toCat.comp O.dom.u (row A (A.toCat.id O.dom.dom) (A.zero _ _)) =
              A.toCat.comp (row A (A.toCat.id O.dom.cod) (A.zero _ _)) gO
            rw [comp_row, row_mat, A.toCat.comp_id, comp_zero, A.toCat.id_comp,
              zero_comp, add_zero, comp_zero, A.zero_add, zero_comp])))
        (Quot.mk _ (FpPreHom.mk
          (A.toCat.id O.cod.dom)
          (row A (A.zero O.dom.cod O.cod.cod) (A.toCat.id O.cod.cod))
          (by
            change A.toCat.comp O.cod.u (A.toCat.id O.cod.dom) =
              A.toCat.comp (row A (A.zero O.dom.cod O.cod.cod) (A.toCat.id O.cod.cod))
                (A.toCat.comp gO fO)
            rw [A.toCat.comp_id, mat_col, row_col, zero_comp, A.zero_add, zero_comp,
              A.zero_add, A.toCat.id_comp, A.toCat.id_comp])))
        (by
          dsimp only [funComp, funId, phiFun, psiFun, phiObj, psiObj]
          rw [← freydObjRep_spec A O]
          apply Quot.sound
          refine ⟨A.zero (A.biprod O.dom.cod O.cod.cod) O.dom.dom, ?_⟩
          change A.sub (A.toCat.comp (row A (A.toCat.id O.dom.dom) (A.zero _ _)) fO)
            (A.toCat.comp r.p (A.toCat.id O.cod.dom)) = _
          rw [row_col, A.toCat.id_comp, zero_comp, add_zero, A.toCat.comp_id,
            sub_self, zero_comp]))
      inv := Quot.mk _ (FpPreHom.mk
        (Quot.mk _ (FpPreHom.mk
          (col A (A.toCat.id O.dom.dom) (A.zero O.dom.dom O.cod.cod))
          (col A (A.toCat.id O.dom.cod) (A.zero O.dom.cod O.cod.cod))
          (by
            change A.toCat.comp gO (col A (A.toCat.id O.dom.dom) (A.zero _ _)) =
              A.toCat.comp (col A (A.toCat.id O.dom.cod) (A.zero _ _)) O.dom.u
            rw [mat_col, col_comp, A.toCat.comp_id, comp_zero, add_zero,
              zero_comp, A.zero_add, A.toCat.id_comp, A.toCat.id_comp, zero_comp])))
        (Quot.mk _ (FpPreHom.mk
          (A.toCat.id O.cod.dom)
          (col A r.q (A.toCat.id O.cod.cod))
          (by
            change A.toCat.comp (A.toCat.comp gO fO) (A.toCat.id O.cod.dom) =
              A.toCat.comp (col A r.q (A.toCat.id O.cod.cod)) O.cod.u
            rw [A.toCat.comp_id, mat_col, col_comp]
            congr 1 <;> simp only [zero_comp, add_zero, A.zero_add, A.toCat.id_comp, r.sq])))
        (by
          dsimp only [funComp, funId, phiFun, psiFun, phiObj, psiObj]
          rw [← freydObjRep_spec A O]
          apply Quot.sound
          refine ⟨col A (A.zero O.cod.cod O.dom.dom) (A.neg (A.toCat.id O.cod.cod)), ?_⟩
          change A.sub (A.toCat.comp (col A (A.toCat.id O.dom.dom) (A.zero _ _)) r.p)
            (A.toCat.comp fO (A.toCat.id O.cod.dom)) =
            A.toCat.comp (col A (A.zero _ _) (A.neg (A.toCat.id O.cod.cod))) O.cod.u
          rw [col_comp, A.toCat.comp_id, A.toCat.id_comp, zero_comp, col_sub, sub_self,
            zero_sub, col_comp, zero_comp, neg_comp, A.toCat.id_comp]))
      hom_inv := by
        apply Quot.sound
        refine ⟨(fpCat A).zero _ _, ?_⟩
        rw [zero_comp (fpCat A)]
        apply Quot.sound
        refine ⟨A.zero O.dom.cod O.dom.dom, ?_⟩
        change A.sub (A.sub (A.toCat.comp (row A (A.toCat.id O.dom.dom) (A.zero _ _))
            (col A (A.toCat.id O.dom.dom) (A.zero _ _))) (A.toCat.id O.dom.dom))
          (A.zero O.dom.dom O.dom.dom) = A.toCat.comp (A.zero O.dom.cod O.dom.dom) O.dom.u
        rw [row_col, A.toCat.id_comp, comp_zero, add_zero, sub_self, sub_self, zero_comp]
      inv_hom := by
        apply Quot.sound
        refine ⟨(fpCat A).zero _ _, ?_⟩
        rw [zero_comp (fpCat A)]
        apply Quot.sound
        refine ⟨mat A (A.zero O.dom.cod O.dom.dom) (A.zero O.cod.cod O.dom.dom)
            (A.zero O.dom.cod O.cod.cod) (A.neg (A.toCat.id O.cod.cod)), ?_⟩
        change A.sub (A.sub (A.toCat.comp (col A (A.toCat.id O.dom.dom) (A.zero _ _))
            (row A (A.toCat.id O.dom.dom) (A.zero _ _))) (A.toCat.id (A.biprod O.dom.dom O.cod.cod)))
          (A.zero _ _) =
          A.toCat.comp (mat A (A.zero _ _) (A.zero _ _) (A.zero _ _) (A.neg (A.toCat.id O.cod.cod))) gO
        rw [col_row, ← mat_id, mat_sub, sub_zero, mat_mat]
        congr 1 <;> simp only [A.toCat.id_comp, A.toCat.comp_id, comp_zero, zero_comp, add_zero, A.zero_add, sub_self, zero_sub] }
  naturality {O₁ O₂} f := by
    change FpObj (fpCat A) at O₁ O₂
    induction f using Quot.ind with | _ M =>
    let pRep := Classical.choose (Quot.exists_rep M.p)
    let hpRep : Quot.mk _ pRep = M.p := Classical.choose_spec (Quot.exists_rep M.p)
    let qRep := Classical.choose (Quot.exists_rep M.q)
    let hqRep : Quot.mk _ qRep = M.q := Classical.choose_spec (Quot.exists_rep M.q)
    have hsq : FpRel A (fpPreComp A (freydObjRep A O₁) pRep) (fpPreComp A qRep (freydObjRep A O₂)) := by
      apply fpHom_exact A
      change (fpCat A).toCat.comp (Quot.mk _ (freydObjRep A O₁)) (Quot.mk _ pRep) =
        (fpCat A).toCat.comp (Quot.mk _ qRep) (Quot.mk _ (freydObjRep A O₂))
      rw [freydObjRep_spec, freydObjRep_spec, hpRep, hqRep]; exact M.sq
    rcases hsq with ⟨h, hh⟩
    change (freydCat A).toCat.comp _ (phiMap A (psiPreMap A M)) =
      (freydCat A).toCat.comp (Quot.mk _ M) _
    rw [psiPreMap_eq_of_reps A M pRep hpRep qRep hqRep h hh]
    apply Quot.sound
    refine ⟨(fpCat A).zero _ _, ?_⟩
    rw [zero_comp (fpCat A)]
    dsimp only [fpPreComp]
    rw [← hpRep]
    apply Quot.sound
    refine ⟨row A (A.zero O₁.dom.cod O₂.dom.dom) (A.neg h), ?_⟩
    change A.sub
        (A.sub (A.toCat.comp (row A (A.toCat.id O₂.dom.dom) (A.zero _ _))
            (mat A pRep.p (A.neg h) (A.zero _ _) qRep.q))
          (A.toCat.comp pRep.p (row A (A.toCat.id O₁.dom.dom) (A.zero _ _))))
        (A.zero _ _) =
      A.toCat.comp (row A (A.zero O₁.dom.cod O₂.dom.dom) (A.neg h))
        (mat A O₁.dom.u (A.zero _ _) (A.zero _ _) (A.toCat.id O₁.cod.cod))
    rw [row_mat, comp_row, row_mat, sub_zero, row_sub]
    congr 1 <;> simp only [A.toCat.id_comp, A.toCat.comp_id, zero_comp, comp_zero, add_zero, A.zero_add, sub_self, sub_zero]

end CounitIso

/-! ### Part 7: Nondegenerate Witness (`matIntCat`: Integer Matrices) -/

section Witness

private def sumFin : ∀ (n : Nat), (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

private theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

private theorem sumFin_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

private theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ m ih =>
    simp only [sumFin, ih, sumFin_add]

private theorem sumFin_ite_eq (n : Nat) (k : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    by_cases hk : k.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      rw [if_neg hne, Int.add_zero]
      let k' : Fin n := ⟨k.val, hk⟩
      have hcast : ∀ i : Fin n, (i.castSucc = k) ↔ (i = k') := by
        intro i; constructor <;> intro h <;> exact Fin.ext (by simpa [k'] using congrArg Fin.val h)
      have heq : (fun i : Fin n => if i.castSucc = k then f i.castSucc else 0) =
          (fun i : Fin n => if i = k' then f i.castSucc else 0) := by
        funext i; by_cases h : i = k'
        · rw [if_pos ((hcast i).mpr h), if_pos h]
        · rw [if_neg (fun h' => h ((hcast i).mp h')), if_neg h]
      rw [heq, ih k' (fun i => f i.castSucc)]
      exact congrArg f (Fin.ext rfl)
    · have hk_eq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := k.isLt; dsimp only; omega)
      subst hk_eq
      rw [if_pos rfl]
      have hz : (fun i : Fin n => if i.castSucc = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) then f i.castSucc else 0) =
          (fun _ => 0) := by
        funext i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h; have := congrArg Fin.val h; exact Nat.ne_of_lt i.isLt this
        rw [if_neg hne]
      rw [hz, sumFin_zero, Int.zero_add]

private theorem sumFin_ite_eq_comm (n : Nat) (k : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => if k = i then f i else 0) = f k := by
  have heq : (fun i : Fin n => if k = i then f i else 0) =
      (fun i : Fin n => if i = k then f i else 0) := by
    funext i; by_cases h : i = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
  rw [heq]
  exact sumFin_ite_eq n k f

private theorem sumFin_split (m n : Nat) (f : Fin (m + n) → Int) :
    sumFin (m + n) f =
      sumFin m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      sumFin n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, sumFin, Int.add_zero]
    rfl
  | succ n ih =>
    change sumFin (m + n) (fun i => f i.castSucc) + f ⟨m + n, Nat.lt_succ_self (m + n)⟩ =
      sumFin m (fun i => f ⟨i.val, _⟩) + (sumFin n (fun j => f ⟨m + j.val, _⟩) + f ⟨m + n, _⟩)
    rw [ih (fun i => f i.castSucc), Int.add_assoc]; rfl

private def matIntCat : AdditiveCat where
  toCat :=
    { Obj := Nat
      Hom m n := Fin n → Fin m → Int
      id n i j := if i = j then 1 else 0
      comp {m n k} g f i j := sumFin n (fun t => g i t * f t j)
      id_comp {m n} f := by
        funext i j
        have h : (fun t : Fin n => (if i = t then (1 : Int) else 0) * f t j) =
            (fun t : Fin n => if i = t then f t j else 0) := by
          funext t; split <;> simp
        rw [h, sumFin_ite_eq_comm]
      comp_id {m n} f := by
        funext i j
        have h : (fun t : Fin m => f i t * (if t = j then (1 : Int) else 0)) =
            (fun t : Fin m => if t = j then f i t else 0) := by
          funext t; split <;> simp
        rw [h, sumFin_ite_eq]
      assoc {w x y z} h g f := by
        funext i j
        have h1 : sumFin y (fun t => sumFin x (fun s => (h i t * g t s) * f s j)) =
            sumFin y (fun t => h i t * sumFin x (fun s => g t s * f s j)) := by
          congr 1; funext t
          rw [← sumFin_mul_left]
          congr 1; funext s; exact Int.mul_assoc _ _ _
        have h2 : sumFin x (fun s => sumFin y (fun t => h i t * g t s) * f s j) =
            sumFin x (fun s => sumFin y (fun t => (h i t * g t s) * f s j)) := by
          congr 1; funext s; exact (sumFin_mul_right y (fun t => h i t * g t s) (f s j)).symm
        rw [h2, sumFin_swap, h1] }
  zero _ _ _ _ := 0
  add f g i j := f i j + g i j
  neg f i j := -f i j
  add_assoc f g h := by funext i j; exact Int.add_assoc _ _ _
  zero_add f := by funext i j; exact Int.zero_add _
  add_comm f g := by funext i j; exact Int.add_comm _ _
  add_neg f := by funext i j; exact Int.add_right_neg _
  comp_add_left h₁ h₂ f := by
    funext i j; dsimp only
    have h : (fun t => (h₁ i t + h₂ i t) * f t j) = (fun t => h₁ i t * f t j + h₂ i t * f t j) := by
      funext t; exact Int.add_mul _ _ _
    rw [h, sumFin_add]
  comp_add_right h f₁ f₂ := by
    funext i j; dsimp only
    have h1 : (fun t => h i t * (f₁ t j + f₂ t j)) = (fun t => h i t * f₁ t j + h i t * f₂ t j) := by
      funext t; exact Int.mul_add _ _ _
    rw [h1, sumFin_add]
  zeroObj := 0
  zeroObj_id := by funext i; exact Fin.elim0 i
  biprod m n := m + n
  inl m n i j := if i.val = j.val then 1 else 0
  inr m n i j := if i.val = m + j.val then 1 else 0
  fst m n i j := if i.val = j.val then 1 else 0
  snd m n i j := if m + i.val = j.val then 1 else 0
  fst_inl m n := by
    funext i j; dsimp only
    rw [sumFin_split]
    have h1 : (fun t : Fin m => (if i.val = t.val then (1 : Int) else 0) * (if t.val = j.val then 1 else 0)) =
        (fun t : Fin m => if i = t then (if t = j then 1 else 0) else 0) := by
      funext t
      by_cases h : i = t
      · subst h; by_cases h2 : i = j
        · subst h2; simp
        · have hv : i.val ≠ j.val := fun hv => h2 (Fin.ext hv); simp [h2, hv]
      · have hv : i.val ≠ t.val := fun hv => h (Fin.ext hv)
        simp [h, hv]
    have h2 : (fun t : Fin n => (if i.val = m + t.val then (1 : Int) else 0) * (if m + t.val = j.val then 1 else 0)) =
        (fun _ => 0) := by
      funext t
      have hlt : i.val < m + t.val := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m t.val)
      rw [if_neg (Nat.ne_of_lt hlt), Int.zero_mul]
    rw [h1, h2, sumFin_ite_eq_comm, sumFin_zero, Int.add_zero]
  snd_inr m n := by
    funext i j; dsimp only
    rw [sumFin_split]
    have h1 : (fun t : Fin m => (if m + i.val = t.val then (1 : Int) else 0) * (if t.val = m + j.val then 1 else 0)) =
        (fun _ => 0) := by
      funext t
      have hgt : t.val < m + i.val := Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right m i.val)
      rw [if_neg (Nat.ne_of_gt hgt), Int.zero_mul]
    have h2 : (fun t : Fin n => (if m + i.val = m + t.val then (1 : Int) else 0) * (if m + t.val = m + j.val then 1 else 0)) =
        (fun t : Fin n => if i = t then (if t = j then 1 else 0) else 0) := by
      funext t
      by_cases h : i = t
      · subst h; by_cases h2 : i = j
        · subst h2; simp
        · have hv : i.val ≠ j.val := fun hv => h2 (Fin.ext hv); simp [h2, hv]
      · have hv : i.val ≠ t.val := fun hv => h (Fin.ext hv)
        simp [h, hv]
    rw [h1, h2, sumFin_zero, Int.zero_add, sumFin_ite_eq_comm]
  fst_inr m n := by
    funext i j; dsimp only
    rw [sumFin_split]
    have h1 : (fun t : Fin m => (if i.val = t.val then (1 : Int) else 0) * (if t.val = m + j.val then 1 else 0)) =
        (fun _ => 0) := by
      funext t
      have hlt : t.val < m + j.val := Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right m j.val)
      rw [if_neg (Nat.ne_of_lt hlt), Int.mul_zero]
    have h2 : (fun t : Fin n => (if i.val = m + t.val then (1 : Int) else 0) * (if m + t.val = m + j.val then 1 else 0)) =
        (fun _ => 0) := by
      funext t
      have hlt : i.val < m + t.val := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m t.val)
      rw [if_neg (Nat.ne_of_lt hlt), Int.zero_mul]
    rw [h1, h2, sumFin_zero, sumFin_zero, Int.add_zero]
  snd_inl m n := by
    funext i j; dsimp only
    rw [sumFin_split]
    have h1 : (fun t : Fin m => (if m + i.val = t.val then (1 : Int) else 0) * (if t.val = j.val then 1 else 0)) =
        (fun _ => 0) := by
      funext t
      have hgt : t.val < m + i.val := Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right m i.val)
      rw [if_neg (Nat.ne_of_gt hgt), Int.zero_mul]
    have h2 : (fun t : Fin n => (if m + i.val = m + t.val then (1 : Int) else 0) * (if m + t.val = j.val then 1 else 0)) =
        (fun _ => 0) := by
      funext t
      have hgt : j.val < m + t.val := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m t.val)
      rw [if_neg (Nat.ne_of_gt hgt), Int.mul_zero]
    rw [h1, h2, sumFin_zero, sumFin_zero, Int.add_zero]
  biprod_id m n := by
    funext i j; dsimp only
    by_cases hi : i.val < m
    · let i' : Fin m := ⟨i.val, hi⟩
      have h1 : (fun t : Fin m => (if i.val = t.val then (1 : Int) else 0) * (if t.val = j.val then 1 else 0)) =
          (fun t : Fin m => if i' = t then (if i = j then 1 else 0) else 0) := by
        funext t
        by_cases ht : i' = t
        · subst ht; by_cases hij : i = j
          · subst hij; simp [i']
          · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv); simp [i', hij, hv]
        · have hv : i.val ≠ t.val := fun hv => ht (Fin.ext hv)
          simp [ht, hv]
      have h2 : (fun t : Fin n => (if i.val = m + t.val then (1 : Int) else 0) * (if m + t.val = j.val then 1 else 0)) =
          (fun _ => 0) := by
        funext t
        have hlt : i.val < m + t.val := Nat.lt_of_lt_of_le hi (Nat.le_add_right m t.val)
        rw [if_neg (Nat.ne_of_lt hlt), Int.zero_mul]
      rw [h1, h2, sumFin_ite_eq_comm, sumFin_zero, Int.add_zero]
    · have hi' : i.val - m < n := by omega
      let i' : Fin n := ⟨i.val - m, hi'⟩
      have hmi : m + i'.val = i.val := by simp [i']; omega
      have h1 : (fun t : Fin m => (if i.val = t.val then (1 : Int) else 0) * (if t.val = j.val then 1 else 0)) =
          (fun _ => 0) := by
        funext t
        have hgt : t.val < i.val := by omega
        rw [if_neg (Nat.ne_of_gt hgt), Int.zero_mul]
      have h2 : (fun t : Fin n => (if i.val = m + t.val then (1 : Int) else 0) * (if m + t.val = j.val then 1 else 0)) =
          (fun t : Fin n => if i' = t then (if i = j then 1 else 0) else 0) := by
        funext t
        by_cases ht : i' = t
        · subst ht; by_cases hij : i = j
          · subst hij; simp [hmi]
          · have hv : i.val ≠ j.val := fun hv => hij (Fin.ext hv); simp [hmi, hij, hv]
        · have hv : i.val ≠ m + t.val := fun hv => ht (Fin.ext (by dsimp only [i']; omega))
          simp [ht, hv]
      rw [h1, h2, sumFin_zero, Int.zero_add, sumFin_ite_eq_comm]

private theorem matIntCat_nontrivial :
    matIntCat.toCat.id (1 : Nat) ≠ matIntCat.zero (1 : Nat) (1 : Nat) := by
  intro h
  have h0 : matIntCat.toCat.id (1 : Nat) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
      matIntCat.zero (1 : Nat) (1 : Nat) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ :=
    congrFun (congrFun h ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
  revert h0
  decide

end Witness

end MO454117Proof

theorem OMA.solution : type_of% @OMA.S_mo_454117.main :=
  ⟨fun A =>
    ⟨{ toFun := MO454117Proof.phiFun A
       invFun := MO454117Proof.psiFun A
       unitIso := MO454117Proof.unitIso A
       counitIso := MO454117Proof.counitIso A },
     ⟨MO454117Proof.phiEmbedIso A⟩⟩,
   ⟨MO454117Proof.matIntCat, (1 : Nat), MO454117Proof.matIntCat_nontrivial⟩⟩
