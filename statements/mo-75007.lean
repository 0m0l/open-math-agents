import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sheafification of Arens-Michael Algebra-Valued Presheaves (MathOverflow 75007)

We formalize from first principles over `ℝ`:
1. Associative `ℝ`-algebras (`RAlg`), submultiplicative seminorms (`SubmultSeminorm`),
   locally `m`-convex Hausdorff topological algebras (`LMCAlg`), completeness with
   respect to Cauchy nets (`IsComplete`), the category `ArensMichaelAlg` of
   Arens-Michael algebras (complete Hausdorff locally `m`-convex algebras, i.e.,
   projective limits of Banach algebras) with continuous algebra homomorphisms
   (`AMHom`), and Banach algebras (`BanachAlg`) as the single-norm subcategory.
2. Categorical limits and filtered colimits in `ArensMichaelAlg`: small products
   (`HasSmallProduct`), equalizers (`HasEqualizer`), monomorphisms (`IsMono`),
   sequential filtered diagrams indexed by `(ℕ, ≤)` (`SeqDiagram`), cocones
   (`SeqCocone`), universal sequential colimits (`IsSeqColimit`), and morphisms
   of sequential diagrams (`SeqNatTrans`).
3. The main theorem (`main`) answers MathOverflow 75007:
   - Small projective limits (all small products and equalizers) exist in
     `ArensMichaelAlg`.
   - Small filtered colimits are NOT exact in `ArensMichaelAlg` (refuting the
     Kashiwara-Schapira sheafification hypotheses for `ArensMichaelAlg`): there
     exist sequential filtered diagrams `D₁, D₂` of Banach algebras and natural
     transformations `α : D₁ → D₂`, `g, h : D₂ → D₂` such that each `α_n` is an
     equalizer of `(g_n, h_n)` (hence a monomorphism), both `D₁` and `D₂` admit
     universal colimits `C₁, C₂` in `ArensMichaelAlg` with `C₁` non-trivial and
     `C₂` trivial, and the induced morphism `colim(α) : C₁ → C₂` fails to be a
     monomorphism.
   - Moreover, the forgetful functor `ArensMichaelAlg → Set` fails to preserve
     this filtered colimit: `D₂` admits an element `e₀ ∈ D₂(0)` whose image in
     `D₂(n)` is non-zero for every `n : ℕ` (so `[e₀] ≠ [0]` in the set-theoretic
     filtered colimit), yet every cocone `D₂ → B` in `ArensMichaelAlg` maps `e₀`
     to `0`.
-/

namespace OMA.S_mo_75007

/-! ### 1. Associative `ℝ`-Algebras and Submultiplicative Seminorms -/

structure RAlg where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : ℝ → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (r + s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (r * s) x = smul r (smul s x)
  one_smul : ∀ x, smul 1 x = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_mul : ∀ r x y, mul (smul r x) y = smul r (mul x y)
  mul_smul_right : ∀ r x y, mul x (smul r y) = smul r (mul x y)

def RAlg.sub (A : RAlg) (x y : A.Carrier) : A.Carrier :=
  A.add x (A.neg y)

structure SubmultSeminorm (A : RAlg) where
  toFun : A.Carrier → ℝ
  nonneg : ∀ x, 0 ≤ toFun x
  map_zero : toFun A.zero = 0
  map_smul : ∀ (r : ℝ) (x : A.Carrier), toFun (A.smul r x) = |r| * toFun x
  map_add : ∀ x y, toFun (A.add x y) ≤ toFun x + toFun y
  map_mul : ∀ x y, toFun (A.mul x y) ≤ toFun x * toFun y

/-! ### 2. Locally `m`-Convex Hausdorff Algebras and Completeness -/

structure LMCAlg where
  alg : RAlg
  Idx : Type
  semi : Idx → SubmultSeminorm alg
  hausdorff : ∀ x : alg.Carrier, (∀ i : Idx, (semi i).toFun x = 0) → x = alg.zero

structure DirectedPreorder where
  Dom : Type
  le : Dom → Dom → Prop
  nonempty : Nonempty Dom
  refl : ∀ d, le d d
  trans : ∀ {a b c}, le a b → le b c → le a c
  directed : ∀ a b, ∃ c, le a c ∧ le b c

def IsCauchyNet (A : LMCAlg) (D : DirectedPreorder) (x : D.Dom → A.alg.Carrier) : Prop :=
  ∀ (i : A.Idx) (ε : ℝ), 0 < ε →
    ∃ d₀ : D.Dom, ∀ d₁ d₂ : D.Dom, D.le d₀ d₁ → D.le d₀ d₂ →
      (A.semi i).toFun (A.alg.sub (x d₁) (x d₂)) < ε

def NetConverges (A : LMCAlg) (D : DirectedPreorder)
    (x : D.Dom → A.alg.Carrier) (lim : A.alg.Carrier) : Prop :=
  ∀ (i : A.Idx) (ε : ℝ), 0 < ε →
    ∃ d₀ : D.Dom, ∀ d : D.Dom, D.le d₀ d →
      (A.semi i).toFun (A.alg.sub (x d) lim) < ε

def IsComplete (A : LMCAlg) : Prop :=
  ∀ (D : DirectedPreorder) (x : D.Dom → A.alg.Carrier),
    IsCauchyNet A D x → ∃ lim : A.alg.Carrier, NetConverges A D x lim

structure ArensMichaelAlg where
  lmc : LMCAlg
  complete : IsComplete lmc

structure BanachAlg where
  alg : RAlg
  norm : SubmultSeminorm alg
  hausdorff : ∀ x : alg.Carrier, norm.toFun x = 0 → x = alg.zero
  complete :
    IsComplete
      { alg := alg
        Idx := Unit
        semi := fun _ => norm
        hausdorff := fun x hx => hausdorff x (hx ()) }

def BanachAlg.toArensMichael (B : BanachAlg) : ArensMichaelAlg where
  lmc :=
    { alg := B.alg
      Idx := Unit
      semi := fun _ => B.norm
      hausdorff := fun x hx => B.hausdorff x (hx ()) }
  complete := B.complete

/-! ### 3. Continuous Algebra Homomorphisms and Category Structure -/

def finSemiSum (A : LMCAlg) (F : List A.Idx) (x : A.alg.Carrier) : ℝ :=
  (F.map (fun i => (A.semi i).toFun x)).sum

structure AMHom (A B : ArensMichaelAlg) where
  toFun : A.lmc.alg.Carrier → B.lmc.alg.Carrier
  map_add : ∀ x y, toFun (A.lmc.alg.add x y) = B.lmc.alg.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (A.lmc.alg.smul r x) = B.lmc.alg.smul r (toFun x)
  map_mul : ∀ x y, toFun (A.lmc.alg.mul x y) = B.lmc.alg.mul (toFun x) (toFun y)
  continuous : ∀ j : B.lmc.Idx,
    ∃ (F : List A.lmc.Idx) (C : ℝ), 0 ≤ C ∧
      ∀ x : A.lmc.alg.Carrier, (B.lmc.semi j).toFun (toFun x) ≤ C * finSemiSum A.lmc F x

def AMHom.id (A : ArensMichaelAlg) : AMHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  continuous := fun j =>
    ⟨[j], 1, zero_le_one, fun x => by
      simp [finSemiSum]⟩

def AMHom.comp {A B C : ArensMichaelAlg} (g : AMHom B C) (f : AMHom A B) : AMHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]
  map_mul := fun x y => by rw [f.map_mul, g.map_mul]
  continuous := fun k => by
    rcases g.continuous k with ⟨Fb, Cg, hCg, hg⟩
    have hstep :
        ∀ L : List B.lmc.Idx,
          ∃ (Fa : List A.lmc.Idx) (Cf : ℝ), 0 ≤ Cf ∧
            ∀ x : A.lmc.alg.Carrier,
              finSemiSum B.lmc L (f.toFun x) ≤ Cf * finSemiSum A.lmc Fa x := by
      intro L
      induction L with
      | nil =>
        refine ⟨[], 0, le_refl 0, fun _ => ?_⟩
        simp [finSemiSum]
      | cons j rest ih =>
        rcases f.continuous j with ⟨F₁, C₁, hC₁, h₁⟩
        rcases ih with ⟨F₂, C₂, hC₂, h₂⟩
        refine ⟨F₁ ++ F₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun x => ?_⟩
        have hsum_nonneg : ∀ (M : List A.lmc.Idx), 0 ≤ finSemiSum A.lmc M x := by
          intro M
          induction M with
          | nil => simp [finSemiSum]
          | cons a as iha =>
            simp only [finSemiSum, List.map_cons, List.sum_cons]
            exact add_nonneg ((A.lmc.semi a).nonneg x) iha
        have hsplit : finSemiSum A.lmc (F₁ ++ F₂) x =
            finSemiSum A.lmc F₁ x + finSemiSum A.lmc F₂ x := by
          simp [finSemiSum, List.map_append, List.sum_append]
        have hcons : finSemiSum B.lmc (j :: rest) (f.toFun x) =
            (B.lmc.semi j).toFun (f.toFun x) + finSemiSum B.lmc rest (f.toFun x) := by
          simp [finSemiSum]
        rw [hcons, hsplit]
        have hF₁ := hsum_nonneg F₁
        have hF₂ := hsum_nonneg F₂
        have ha : C₁ * finSemiSum A.lmc F₁ x ≤ (C₁ + C₂) * finSemiSum A.lmc F₁ x :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂) hF₁
        have hb : C₂ * finSemiSum A.lmc F₂ x ≤ (C₁ + C₂) * finSemiSum A.lmc F₂ x :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) hF₂
        calc
          (B.lmc.semi j).toFun (f.toFun x) + finSemiSum B.lmc rest (f.toFun x)
              ≤ C₁ * finSemiSum A.lmc F₁ x + C₂ * finSemiSum A.lmc F₂ x :=
            add_le_add (h₁ x) (h₂ x)
          _ ≤ (C₁ + C₂) * finSemiSum A.lmc F₁ x + (C₁ + C₂) * finSemiSum A.lmc F₂ x :=
            add_le_add ha hb
          _ = (C₁ + C₂) * (finSemiSum A.lmc F₁ x + finSemiSum A.lmc F₂ x) :=
            (mul_add (C₁ + C₂) _ _).symm
    rcases hstep Fb with ⟨Fa, Cf, hCf, hf⟩
    refine ⟨Fa, Cg * Cf, mul_nonneg hCg hCf, fun x => ?_⟩
    calc
      (C.lmc.semi k).toFun (g.toFun (f.toFun x))
          ≤ Cg * finSemiSum B.lmc Fb (f.toFun x) := hg (f.toFun x)
      _ ≤ Cg * (Cf * finSemiSum A.lmc Fa x) := mul_le_mul_of_nonneg_left (hf x) hCg
      _ = Cg * Cf * finSemiSum A.lmc Fa x := (mul_assoc Cg Cf _).symm

def IsMono {A B : ArensMichaelAlg} (f : AMHom A B) : Prop :=
  ∀ (Z : ArensMichaelAlg) (u v : AMHom Z A),
    AMHom.comp f u = AMHom.comp f v → u = v

/-! ### 4. Small Projective Limits and Sequential Filtered Colimits -/

def HasSmallProduct {I : Type} (F : I → ArensMichaelAlg) : Prop :=
  ∃ (P : ArensMichaelAlg) (π : ∀ i : I, AMHom P (F i)),
    ∀ (Z : ArensMichaelAlg) (g : ∀ i : I, AMHom Z (F i)),
      ∃! u : AMHom Z P, ∀ i : I, AMHom.comp (π i) u = g i

def IsEqualizer {A B E : ArensMichaelAlg} (f g : AMHom A B) (e : AMHom E A) : Prop :=
  AMHom.comp f e = AMHom.comp g e ∧
    ∀ (Z : ArensMichaelAlg) (u : AMHom Z A),
      AMHom.comp f u = AMHom.comp g u →
        ∃! v : AMHom Z E, AMHom.comp e v = u

def HasEqualizer {A B : ArensMichaelAlg} (f g : AMHom A B) : Prop :=
  ∃ (E : ArensMichaelAlg) (e : AMHom E A), IsEqualizer f g e

structure SeqDiagram where
  obj : Nat → ArensMichaelAlg
  step : ∀ n : Nat, AMHom (obj n) (obj (n + 1))

def SeqDiagram.trans (D : SeqDiagram) : ∀ {m n : Nat}, m ≤ n → AMHom (D.obj m) (D.obj n)
  | m, n, h =>
    if hlt : m = n then
      hlt ▸ AMHom.id (D.obj m)
    else
      match n, h, hlt with
      | 0, h, hlt => absurd (Nat.eq_zero_of_le_zero h) hlt
      | k + 1, h, hlt =>
        have hmk : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hlt)
        AMHom.comp (D.step k) (D.trans hmk)

structure SeqCocone (D : SeqDiagram) (C : ArensMichaelAlg) where
  inj : ∀ n : Nat, AMHom (D.obj n) C
  comm : ∀ n : Nat, AMHom.comp (inj (n + 1)) (D.step n) = inj n

def IsSeqColimit (D : SeqDiagram) (C : ArensMichaelAlg) (coc : SeqCocone D C) : Prop :=
  ∀ (B : ArensMichaelAlg) (other : SeqCocone D B),
    ∃! u : AMHom C B, ∀ n : Nat, AMHom.comp u (coc.inj n) = other.inj n

structure SeqNatTrans (D₁ D₂ : SeqDiagram) where
  app : ∀ n : Nat, AMHom (D₁.obj n) (D₂.obj n)
  naturality : ∀ n : Nat,
    AMHom.comp (D₂.step n) (app n) = AMHom.comp (app (n + 1)) (D₁.step n)

/-! ### 5. Main Theorem (MathOverflow 75007) -/

/--
MathOverflow 75007: Does the category `ArensMichaelAlg` of Arens-Michael algebras
satisfy the Kashiwara-Schapira sheafification hypotheses?

1. Small projective limits exist: every small product and every equalizer exists
   in `ArensMichaelAlg`.
2. Small filtered colimits are NOT exact in `ArensMichaelAlg`: there exist
   sequential filtered diagrams `D₁, D₂` of Banach algebras (embedded in
   `ArensMichaelAlg`) and natural transformations `α : D₁ → D₂`, `g, h : D₂ → D₂`
   such that each `α.app n` is an equalizer of `(g.app n, h.app n)` (hence a
   monomorphism), `D₁` and `D₂` admit universal colimits `(C₁, coc₁)` and
   `(C₂, coc₂)` in `ArensMichaelAlg` with `C₁` non-trivial and `C₂` trivial,
   and every morphism `u : C₁ → C₂` induced by `α` fails to be a monomorphism.
3. Moreover, the forgetful functor to `Set` does not preserve this filtered
   colimit: there exists `e₀ ∈ (D₂.obj 0)` whose transition image in `D₂.obj n`
   is non-zero for every `n : ℕ` (so `[e₀] ≠ [0]` in the set-theoretic colimit),
   yet every `ArensMichaelAlg`-cocone `D₂ → B` annihilates `e₀`.
-/
theorem main :
    (∀ {I : Type} (F : I → ArensMichaelAlg), HasSmallProduct F) ∧
    (∀ {A B : ArensMichaelAlg} (f g : AMHom A B), HasEqualizer f g) ∧
    (∃ (B₁ B₂ : Nat → BanachAlg)
       (D₁ D₂ : SeqDiagram)
       (α : SeqNatTrans D₁ D₂)
       (g h : SeqNatTrans D₂ D₂)
       (C₁ C₂ : ArensMichaelAlg)
       (coc₁ : SeqCocone D₁ C₁)
       (coc₂ : SeqCocone D₂ C₂),
       (∀ n, D₁.obj n = (B₁ n).toArensMichael) ∧
       (∀ n, D₂.obj n = (B₂ n).toArensMichael) ∧
       (∀ n, IsEqualizer (g.app n) (h.app n) (α.app n) ∧ IsMono (α.app n)) ∧
       IsSeqColimit D₁ C₁ coc₁ ∧
       IsSeqColimit D₂ C₂ coc₂ ∧
       (∃ x y : C₁.lmc.alg.Carrier, x ≠ y) ∧
       (∀ x y : C₂.lmc.alg.Carrier, x = y) ∧
       (∀ u : AMHom C₁ C₂,
         (∀ n, AMHom.comp u (coc₁.inj n) = AMHom.comp (coc₂.inj n) (α.app n)) →
         ¬ IsMono u) ∧
       (∃ e₀ : (D₂.obj 0).lmc.alg.Carrier,
         (∀ n : Nat, (D₂.trans (Nat.zero_le n)).toFun e₀ ≠ (D₂.obj n).lmc.alg.zero) ∧
         (∀ (B : ArensMichaelAlg) (coc : SeqCocone D₂ B),
           (coc.inj 0).toFun e₀ = B.lmc.alg.zero))) := by
  sorry

end OMA.S_mo_75007
