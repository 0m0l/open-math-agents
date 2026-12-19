import Mathlib.Data.ZMod.Basic

/-
Left to Solve: mo-108438 (K-theory of topological groupoids)
Baum, Connes, and Higson showed that K_*^G(EG_bar) ≅ K_*(BG) when G is a
torsion-free discrete group. When G has torsion (already for finite cyclic
groups G = ℤ/nℤ with n ≥ 2, where EG_bar = pt so K_0^G(EG_bar) = R(G)),
the two theories diverge sharply both rationally and integrally:
1. (Rational / delocalized discrepancy) For any finite group G and any
   commutative ring K in which |G| is invertible, the homogeneous bar
   cohomology of BG satisfies H^k(BG; K) = 0 for all k ≥ 1 and
   H^0(BG; K) ≃+ K (rank 1 over K). In contrast, for G = ℤ/nℤ (n ≥ 2) and
   any nontrivial K with n invertible, R(G) ⊗ K ≅ K^n has rank n ≥ 2, so
   there is no K-linear isomorphism H^0(BG; K) ≃_K (ZMod n → K).
2. (Atiyah-Segal I-adic completion for G = ℤ/2ℤ) For G = ℤ/2ℤ, the
   representation ring R(ℤ/2ℤ) = ℤ[t]/(t^2 - 1) has augmentation ideal
   I = ker(ε) with I^{k+1} = 2^k I. Its I-adic completion
   R(ℤ/2ℤ)^_I = lim_k R(ℤ/2ℤ)/I^{k+1} (computing K^0(B(ℤ/2ℤ)) = K^0(ℝP^∞))
   is canonically isomorphic as an abelian group to ℤ × ℤ_2, where
   ℤ_2 = lim_k ℤ/2^kℤ is the ring of 2-adic integers.
3. (Failure of isomorphism) The canonical map ι : R(ℤ/2ℤ) → R(ℤ/2ℤ)^_I
   is injective but not surjective; moreover, there is no bijection at all
   between R(ℤ/2ℤ) and R(ℤ/2ℤ)^_I.
-/

namespace OMA.S_mo_108438

/-- Homogeneous bar k-cochains C^k(BG; K) = { f : G^{k+1} → K | G-invariant }. -/
def BarCochain (G : Type) [Group G] (K : Type) : ℕ → Type
  | k => { f : (Fin (k + 1) → G) → K // ∀ (g : G) (σ : Fin (k + 1) → G), f (fun i => g * σ i) = f σ }

/-- Homogeneous bar coboundary d^k : C^k(BG; K) → C^{k+1}(BG; K). -/
def barCoboundary {G : Type} [Group G] {K : Type} [CommRing K] {k : ℕ}
    (f : BarCochain G K k) : BarCochain G K (k + 1) :=
  ⟨fun σ => ∑ i : Fin (k + 2), ((-1 : K) ^ (i : ℕ)) * f.1 (σ ∘ i.succAbove),
   fun g σ => by
     refine Finset.sum_congr rfl fun i _ => ?_
     have h : (fun j => g * σ (i.succAbove j)) = (fun j => g * (σ ∘ i.succAbove) j) := rfl
     rw [Function.comp_def]
     change ((-1 : K) ^ (i : ℕ)) * f.1 (fun j => g * σ (i.succAbove j)) =
            ((-1 : K) ^ (i : ℕ)) * f.1 (σ ∘ i.succAbove)
     rw [h, f.2 g (σ ∘ i.succAbove)]⟩

/-- Homogeneous bar k-cocycles Z^k(BG; K) = ker(d^k). -/
def BarCocycle (G : Type) [Group G] (K : Type) [CommRing K] (k : ℕ) : Type :=
  { f : BarCochain G K k // (barCoboundary f).1 = fun _ => 0 }

instance instAddBarCocycle {G : Type} [Group G] {K : Type} [CommRing K] {k : ℕ} :
    Add (BarCocycle G K k) where
  add f g :=
    ⟨⟨fun σ => f.1.1 σ + g.1.1 σ,
      fun h σ => by dsimp only; rw [f.1.2 h σ, g.1.2 h σ]⟩,
     by
       funext σ
       have hf := congrFun f.2 σ
       have hg := congrFun g.2 σ
       simp only [barCoboundary, mul_add, Finset.sum_add_distrib] at hf hg ⊢
       rw [hf, hg, add_zero]⟩

/-- The representation ring R(ℤ/2ℤ) ≅ ℤ[t]/(t^2 - 1), represented as pairs (a, b)
corresponding to a · 1 + b · t. -/
structure RepRingZ2 where
  a : ℤ
  b : ℤ

instance instZeroRepRingZ2 : Zero RepRingZ2 where
  zero := ⟨0, 0⟩

instance instOneRepRingZ2 : One RepRingZ2 where
  one := ⟨1, 0⟩

instance instAddRepRingZ2 : Add RepRingZ2 where
  add x y := ⟨x.a + y.a, x.b + y.b⟩

instance instNegRepRingZ2 : Neg RepRingZ2 where
  neg x := ⟨-x.a, -x.b⟩

instance instMulRepRingZ2 : Mul RepRingZ2 where
  mul x y := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a⟩

instance instCommRingRepRingZ2 : CommRing RepRingZ2 where
  add_assoc x y z := by
    cases x; cases y; cases z
    exact congrArg₂ RepRingZ2.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := by
    cases x
    exact congrArg₂ RepRingZ2.mk (zero_add _) (zero_add _)
  add_zero x := by
    cases x
    exact congrArg₂ RepRingZ2.mk (add_zero _) (add_zero _)
  add_comm x y := by
    cases x; cases y
    exact congrArg₂ RepRingZ2.mk (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := by
    cases x
    exact congrArg₂ RepRingZ2.mk (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by
    cases x with | mk x₁ x₂ =>
    cases y with | mk y₁ y₂ =>
    cases z with | mk z₁ z₂ =>
    change RepRingZ2.mk
      ((x₁ * y₁ + x₂ * y₂) * z₁ + (x₁ * y₂ + x₂ * y₁) * z₂)
      ((x₁ * y₁ + x₂ * y₂) * z₂ + (x₁ * y₂ + x₂ * y₁) * z₁) =
      RepRingZ2.mk
      (x₁ * (y₁ * z₁ + y₂ * z₂) + x₂ * (y₁ * z₂ + y₂ * z₁))
      (x₁ * (y₁ * z₂ + y₂ * z₁) + x₂ * (y₁ * z₁ + y₂ * z₂))
    congr 1 <;> simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
  one_mul x := by
    cases x with | mk x₁ x₂ =>
    change RepRingZ2.mk (1 * x₁ + 0 * x₂) (1 * x₂ + 0 * x₁) = ⟨x₁, x₂⟩
    simp
  mul_one x := by
    cases x with | mk x₁ x₂ =>
    change RepRingZ2.mk (x₁ * 1 + x₂ * 0) (x₁ * 0 + x₂ * 1) = ⟨x₁, x₂⟩
    simp
  mul_comm x y := by
    cases x with | mk x₁ x₂ =>
    cases y with | mk y₁ y₂ =>
    change RepRingZ2.mk (x₁ * y₁ + x₂ * y₂) (x₁ * y₂ + x₂ * y₁) =
      RepRingZ2.mk (y₁ * x₁ + y₂ * x₂) (y₁ * x₂ + y₂ * x₁)
    congr 1
    · rw [mul_comm x₁ y₁, mul_comm x₂ y₂]
    · rw [mul_comm x₁ y₂, mul_comm x₂ y₁, add_comm]
  left_distrib x y z := by
    cases x with | mk x₁ x₂ =>
    cases y with | mk y₁ y₂ =>
    cases z with | mk z₁ z₂ =>
    change RepRingZ2.mk (x₁ * (y₁ + z₁) + x₂ * (y₂ + z₂)) (x₁ * (y₂ + z₂) + x₂ * (y₁ + z₁)) =
      RepRingZ2.mk ((x₁ * y₁ + x₂ * y₂) + (x₁ * z₁ + x₂ * z₂))
        ((x₁ * y₂ + x₂ * y₁) + (x₁ * z₂ + x₂ * z₁))
    congr 1 <;> simp only [mul_add, add_assoc, add_left_comm]
  right_distrib x y z := by
    cases x with | mk x₁ x₂ =>
    cases y with | mk y₁ y₂ =>
    cases z with | mk z₁ z₂ =>
    change RepRingZ2.mk ((x₁ + y₁) * z₁ + (x₂ + y₂) * z₂) ((x₁ + y₁) * z₂ + (x₂ + y₂) * z₁) =
      RepRingZ2.mk ((x₁ * z₁ + x₂ * z₂) + (y₁ * z₁ + y₂ * z₂))
        ((x₁ * z₂ + x₂ * z₁) + (y₁ * z₂ + y₂ * z₁))
    congr 1 <;> simp only [add_mul, add_assoc, add_left_comm]
  zero_mul x := by
    cases x with | mk x₁ x₂ =>
    change RepRingZ2.mk (0 * x₁ + 0 * x₂) (0 * x₂ + 0 * x₁) = ⟨0, 0⟩
    simp
  mul_zero x := by
    cases x with | mk x₁ x₂ =>
    change RepRingZ2.mk (x₁ * 0 + x₂ * 0) (x₁ * 0 + x₂ * 0) = ⟨0, 0⟩
    simp

/-- Congruence modulo the (k+1)-th power of the augmentation ideal I = (1 - t),
which equals 2^k I = { (m, -m) | 2^k ∣ m }. -/
def repIModRel (k : ℕ) (x y : RepRingZ2) : Prop :=
  x.a + x.b = y.a + y.b ∧ ((2 : ℤ) ^ k) ∣ (x.b - y.b)

/-- The quotient ring R(ℤ/2ℤ) / I^{k+1}. -/
abbrev RepRingZ2Mod (k : ℕ) : Type :=
  Quot (repIModRel k)

instance instZeroRepRingZ2Mod (k : ℕ) : Zero (RepRingZ2Mod k) where
  zero := Quot.mk _ 0

instance instAddRepRingZ2Mod (k : ℕ) : Add (RepRingZ2Mod k) where
  add := Quot.lift₂ (fun x y => Quot.mk _ (x + y))
    (fun x y₁ y₂ ⟨hsum, hdvd⟩ => Quot.sound ⟨by
      change (x.a + y₁.a) + (x.b + y₁.b) = (x.a + y₂.a) + (x.b + y₂.b)
      omega, by
      change ((2 : ℤ) ^ k) ∣ ((x.b + y₁.b) - (x.b + y₂.b))
      simpa [add_sub_add_left_eq_sub] using hdvd⟩)
    (fun x₁ x₂ y ⟨hsum, hdvd⟩ => Quot.sound ⟨by
      change (x₁.a + y.a) + (x₁.b + y.b) = (x₂.a + y.a) + (x₂.b + y.b)
      omega, by
      change ((2 : ℤ) ^ k) ∣ ((x₁.b + y.b) - (x₂.b + y.b))
      simpa [add_sub_add_right_eq_sub] using hdvd⟩)

instance instNegRepRingZ2Mod (k : ℕ) : Neg (RepRingZ2Mod k) where
  neg := Quot.lift (fun x => Quot.mk _ (-x))
    (fun x y ⟨hsum, hdvd⟩ => Quot.sound ⟨by
      change -x.a + -x.b = -y.a + -y.b
      omega, by
      change ((2 : ℤ) ^ k) ∣ (-x.b - -y.b)
      have h : -x.b - -y.b = -(x.b - y.b) := by omega
      rw [h]
      exact dvd_neg.mpr hdvd⟩)

instance instAddCommGroupRepRingZ2Mod (k : ℕ) : AddCommGroup (RepRingZ2Mod k) where
  add_assoc x y z := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => Quot.inductionOn z fun _ =>
    congrArg (Quot.mk _) (add_assoc _ _ _)
  zero_add x := Quot.inductionOn x fun _ => congrArg (Quot.mk _) (zero_add _)
  add_zero x := Quot.inductionOn x fun _ => congrArg (Quot.mk _) (add_zero _)
  add_comm x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ =>
    congrArg (Quot.mk _) (add_comm _ _)
  neg_add_cancel x := Quot.inductionOn x fun _ => congrArg (Quot.mk _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Projection map R(ℤ/2ℤ)/I^{k+2} → R(ℤ/2ℤ)/I^{k+1}. -/
def repModProj (k : ℕ) : RepRingZ2Mod (k + 1) → RepRingZ2Mod k :=
  Quot.lift (fun x => Quot.mk _ x) (fun _ _ ⟨hsum, hdvd⟩ =>
    Quot.sound ⟨hsum, dvd_trans (pow_dvd_pow (2 : ℤ) (Nat.le_succ k)) hdvd⟩)

/-- The I-adic completion R(ℤ/2ℤ)^_I = lim_k R(ℤ/2ℤ)/I^{k+1}. -/
def RepRingZ2Hat : Type :=
  { f : ∀ k : ℕ, RepRingZ2Mod k // ∀ k : ℕ, repModProj k (f (k + 1)) = f k }

instance instZeroRepRingZ2Hat : Zero RepRingZ2Hat where
  zero := ⟨fun _ => 0, fun _ => rfl⟩

instance instAddRepRingZ2Hat : Add RepRingZ2Hat where
  add f g := ⟨fun k => f.1 k + g.1 k, fun k => by
    have hf := f.2 k
    have hg := g.2 k
    have hproj : ∀ x y : RepRingZ2Mod (k + 1),
        repModProj k (x + y) = repModProj k x + repModProj k y :=
      fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
    rw [hproj, hf, hg]⟩

instance instNegRepRingZ2Hat : Neg RepRingZ2Hat where
  neg f := ⟨fun k => -f.1 k, fun k => by
    have hf := f.2 k
    have hproj : ∀ x : RepRingZ2Mod (k + 1), repModProj k (-x) = -repModProj k x :=
      fun x => Quot.inductionOn x fun _ => rfl
    rw [hproj, hf]⟩

instance instAddCommGroupRepRingZ2Hat : AddCommGroup RepRingZ2Hat where
  add_assoc a b c := Subtype.ext (funext fun k => add_assoc (a.1 k) (b.1 k) (c.1 k))
  zero_add a := Subtype.ext (funext fun k => zero_add (a.1 k))
  add_zero a := Subtype.ext (funext fun k => add_zero (a.1 k))
  add_comm a b := Subtype.ext (funext fun k => add_comm (a.1 k) (b.1 k))
  neg_add_cancel a := Subtype.ext (funext fun k => neg_add_cancel (a.1 k))
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical completion homomorphism ι : R(ℤ/2ℤ) →+ R(ℤ/2ℤ)^_I. -/
def repCompletionMap : RepRingZ2 →+ RepRingZ2Hat where
  toFun x := ⟨fun _ => Quot.mk _ x, fun _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The ring of 2-adic integers ℤ_2 = lim_k ℤ/2^kℤ. -/
def Padic2Int : Type :=
  { f : ∀ k : ℕ, ZMod (2 ^ k) //
    ∀ k : ℕ, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (f (k + 1)) = f k }

instance instZeroPadic2Int : Zero Padic2Int where
  zero := ⟨fun _ => 0, fun _ => map_zero _⟩

instance instAddPadic2Int : Add Padic2Int where
  add f g := ⟨fun k => f.1 k + g.1 k, fun k => by rw [map_add, f.2 k, g.2 k]⟩

instance instNegPadic2Int : Neg Padic2Int where
  neg f := ⟨fun k => -f.1 k, fun k => by rw [map_neg, f.2 k]⟩

instance instAddCommGroupPadic2Int : AddCommGroup Padic2Int where
  add_assoc a b c := Subtype.ext (funext fun k => add_assoc (a.1 k) (b.1 k) (c.1 k))
  zero_add a := Subtype.ext (funext fun k => zero_add (a.1 k))
  add_zero a := Subtype.ext (funext fun k => add_zero (a.1 k))
  add_comm a b := Subtype.ext (funext fun k => add_comm (a.1 k) (b.1 k))
  neg_add_cancel a := Subtype.ext (funext fun k => neg_add_cancel (a.1 k))
  nsmul := nsmulRec
  zsmul := zsmulRec

/--
Main theorem for mo-108438 (K-theory of topological groupoids: K_*^G(EG_bar) vs K_*(BG)
in the presence of torsion):
1. (Rational / delocalized discrepancy)
   (a) For every finite group G and every commutative ring K in which |G| is a unit,
       every homogeneous bar cocycle f ∈ Z^{k+1}(BG; K) (k ≥ 0) is a coboundary
       (so H^{k+1}(BG; K) = 0), and H^0(BG; K) = Z^0(BG; K) is isomorphic as an
       additive group to K (via evaluation at the constant 1-tuple).
   (b) For every n ≥ 2 and every nontrivial commutative ring K in which n is a unit,
       there is no K-linear bijection between H^0(B(ℤ/nℤ); K) and R(ℤ/nℤ) ⊗ K ≅ (ZMod n → K).
2. (Atiyah-Segal I-adic completion for G = ℤ/2ℤ)
   The I-adic completion R(ℤ/2ℤ)^_I is isomorphic as an abelian group to ℤ × ℤ_2.
3. (Failure of isomorphism for G = ℤ/2ℤ)
   The canonical completion map ι : R(ℤ/2ℤ) →+ R(ℤ/2ℤ)^_I is injective and not surjective;
   moreover, there is no bijection between R(ℤ/2ℤ) and R(ℤ/2ℤ)^_I.
-/
theorem main :
    (∀ (G : Type) [Group G] [Fintype G] (K : Type) [CommRing K],
      IsUnit (Fintype.card G : K) →
      (∀ (k : ℕ) (f : BarCocycle G K (k + 1)),
        ∃ g : BarCochain G K k, barCoboundary g = f.1) ∧
      (∃ e : BarCocycle G K 0 ≃+ K,
        ∀ f : BarCocycle G K 0, e f = f.1.1 (fun _ => 1))) ∧
    (∀ (n : ℕ) [NeZero n] (K : Type) [CommRing K] [Nontrivial K],
      2 ≤ n →
      ¬ ∃ (φ : BarCocycle (Multiplicative (ZMod n)) K 0 → (ZMod n → K)),
        Function.Bijective φ ∧
        (∀ (c : K) (x : BarCocycle (Multiplicative (ZMod n)) K 0)
           (cx : BarCocycle (Multiplicative (ZMod n)) K 0),
          (∀ σ, cx.1.1 σ = c * x.1.1 σ) → ∀ j, φ cx j = c * φ x j)) ∧
    Nonempty (RepRingZ2Hat ≃+ (ℤ × Padic2Int)) ∧
    Function.Injective repCompletionMap ∧
    ¬ Function.Surjective repCompletionMap ∧
    ¬ ∃ f : RepRingZ2 → RepRingZ2Hat, Function.Bijective f := by
  sorry

end OMA.S_mo_108438
