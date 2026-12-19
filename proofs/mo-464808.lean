import OMAStatements.S_mo_464808
/- References:
Terence Tao, Relations in a certain Lie algebra, 2024, https://mathoverflow.net/questions/464808
Qiyuan Ma, The relations of a Lie subalgebra considered by Tao: a complete presentation, 2026, https://hexagonmath.org/2611.00542v1
George M. Bergman, The diamond lemma for ring theory, 1978, https://doi.org/10.1016/0001-8708(78)90010-5
Claude Reutenauer, Free Lie Algebras, 1993, https://books.google.com/books?vid=ISBN0198536798
-/

-- Problem: Relations in a certain Lie algebra
-- Upstream: formal-conjectures statements/mo-464808.lean:0 (declaration OMA.S_mo_464808.main)

namespace Mo464808

open scoped Ring

/-- Free associative words and the Dynkin operator for free Lie algebras. -/
abbrev Words (X : Type) := MonoidAlgebra ℝ (FreeMonoid X)

noncomputable def monomial {X : Type} (l : List X) : Words X :=
  MonoidAlgebra.single (FreeMonoid.toList.symm l) 1

theorem monomial_mul {X : Type} (u v : List X) :
    monomial u * monomial v = monomial (u ++ v) := by
  unfold monomial
  rw [MonoidAlgebra.single_mul_single, one_mul]
  rfl

noncomputable def wordLinear {X M : Type} [AddCommMonoid M] [Module ℝ M]
    (f : List X → M) : Words X →ₗ[ℝ] M :=
  let L := Finsupp.linearCombination ℝ (fun w : FreeMonoid X => f (FreeMonoid.toList w))
  { toFun := fun g => L g.coeff
    map_add' := fun g h => L.map_add g.coeff h.coeff
    map_smul' := fun a g => L.map_smul a g.coeff }

@[simp] theorem wordLinear_monomial {X M : Type} [AddCommMonoid M] [Module ℝ M]
    (f : List X → M) (w : List X) : wordLinear f (monomial w) = f w := by
  change Finsupp.linearCombination ℝ _ (Finsupp.single _ (1 : ℝ)) = _
  rw [Finsupp.linearCombination_single, one_smul]
  simp

theorem words_induction {X : Type} (p : Words X → Prop) (z : p 0)
    (a : ∀ f g, p f → p g → p (f + g))
    (s : ∀ (c : ℝ) f, p f → p (c • f))
    (m : ∀ w, p (monomial w)) (f : Words X) : p f := by
  apply MonoidAlgebra.induction_linear (motive := p) f z a
  intro w c
  have h := s c _ (m (FreeMonoid.toList w))
  have he : c • monomial (FreeMonoid.toList w) = MonoidAlgebra.single w c := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro v
    change (c • Finsupp.single (FreeMonoid.toList.symm (FreeMonoid.toList w)) (1 : ℝ)) v =
      (Finsupp.single w c) v
    simp [Finsupp.smul_single]
  exact he ▸ h

theorem freeLie_induction {X : Type} {p : FreeLieAlgebra ℝ X → Prop}
    (of : ∀ x, p (FreeLieAlgebra.of ℝ x)) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (a : ℝ) x, p x → p (a • x))
    (lie : ∀ x y, p x → p y → p ⁅x, y⁆) (x : FreeLieAlgebra ℝ X) : p x := by
  let K : LieSubalgebra ℝ (FreeLieAlgebra ℝ X) :=
    { carrier := {x | p x}
      add_mem' := fun h₁ h₂ => add _ _ h₁ h₂
      zero_mem' := zero
      smul_mem' := fun c _ h => smul c _ h
      lie_mem' := fun h₁ h₂ => lie _ _ h₁ h₂ }
  let φ := FreeLieAlgebra.lift ℝ (fun a : X => (⟨FreeLieAlgebra.of ℝ a, of a⟩ : K))
  have h : K.incl.comp φ = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro a
    rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
    rfl
  have hx : K.incl (φ x) = x := DFunLike.congr_fun h x
  rw [← hx]
  exact (φ x).property

noncomputable instance {X : Type} : LieRing (Words X) := LieRing.ofAssociativeRing
noncomputable instance {X : Type} : LieAlgebra ℝ (Words X) := LieAlgebra.ofAssociativeAlgebra

noncomputable def freeToWords {X : Type} : FreeLieAlgebra ℝ X →ₗ⁅ℝ⁆ Words X :=
  FreeLieAlgebra.lift ℝ (fun x : X => monomial [x])

variable {X : Type}

theorem freeToWords_of (x : X) :
    freeToWords (FreeLieAlgebra.of ℝ x) = monomial [x] :=
  FreeLieAlgebra.lift_of_apply _ _

noncomputable def wordAd : Words X →ₐ[ℝ] Module.End ℝ (FreeLieAlgebra ℝ X) :=
  (MonoidAlgebra.lift ℝ _ _) <|
    FreeMonoid.lift (fun x : X => LieAlgebra.ad ℝ _ (FreeLieAlgebra.of ℝ x))

theorem wordAd_cons (x : X) (w : List X) :
    wordAd (monomial (x :: w)) =
      LieAlgebra.ad ℝ _ (FreeLieAlgebra.of ℝ x) * wordAd (monomial w) := by
  rw [← show [x] ++ w = x :: w from rfl, ← monomial_mul, map_mul]
  simp [wordAd, monomial, MonoidAlgebra.lift_apply]

noncomputable instance {X : Type} : LieRing (Module.End ℝ (FreeLieAlgebra ℝ X)) :=
  LieRing.ofAssociativeRing

noncomputable instance {X : Type} : LieAlgebra ℝ (Module.End ℝ (FreeLieAlgebra ℝ X)) :=
  LieAlgebra.ofAssociativeAlgebra

theorem wordAd_freeToWords (z : FreeLieAlgebra ℝ X) :
    wordAd (freeToWords z) = LieAlgebra.ad ℝ _ z := by
  have h : (wordAd (X := X)).toLieHom.comp freeToWords = LieAlgebra.ad ℝ _ := by
    apply FreeLieAlgebra.hom_ext
    intro x
    change wordAd (freeToWords (FreeLieAlgebra.of ℝ x)) = _
    rw [freeToWords_of]
    simp [wordAd, monomial, MonoidAlgebra.lift_apply]
  exact DFunLike.congr_fun h z

noncomputable def nested : List X → FreeLieAlgebra ℝ X
  | [] => 0
  | [x] => FreeLieAlgebra.of ℝ x
  | x :: y :: ys => ⁅FreeLieAlgebra.of ℝ x, nested (y :: ys)⁆

theorem nested_append (u v : List X) (hv : v ≠ []) :
    nested (u ++ v) = wordAd (monomial u) (nested v) := by
  induction u with
  | nil =>
    have h : monomial ([] : List X) = 1 := rfl
    simp [h]
  | cons x u ih =>
    have h : u ++ v ≠ [] := by simp [hv]
    rw [List.cons_append, wordAd_cons, Module.End.mul_apply, ← ih]
    cases he : u ++ v with
    | nil => exact (h he).elim
    | cons y ys => rfl

inductive LieWord (X : Type)
  | atom : X → LieWord X
  | bracket : LieWord X → LieWord X → LieWord X

namespace LieWord

noncomputable def val : LieWord X → FreeLieAlgebra ℝ X
  | atom x => FreeLieAlgebra.of ℝ x
  | bracket u v => ⁅u.val, v.val⁆

def weight : LieWord X → ℕ
  | atom _ => 1
  | bracket u v => u.weight + v.weight

theorem weight_pos (w : LieWord X) : 0 < w.weight := by
  induction w <;> simp_all [weight]

end LieWord

def Homogeneous (n : ℕ) (p : Words X) : Prop :=
  ∀ w : FreeMonoid X, (FreeMonoid.toList w).length ≠ n → p.coeff w = 0

theorem hom_single (w : List X) : Homogeneous w.length (monomial w) := by
  intro u hu
  classical
  change Finsupp.single _ (1 : ℝ) u = 0
  apply Finsupp.single_eq_of_ne'
  intro h
  apply hu
  simpa using congrArg (fun x : FreeMonoid X => (FreeMonoid.toList x).length) h.symm

theorem words_hom_induction (p : Words X → Prop) (hzero : p 0)
    (hadd : ∀ f g, p f → p g → p (f + g))
    (hmono : ∀ (w : List X) (c : ℝ), w.length = n → p (c • monomial w))
    (f : Words X) (hf : Homogeneous n f) : p f := by
  classical
  have hsum : f = ∑ w ∈ f.coeff.support, f.coeff w • monomial (FreeMonoid.toList w) := by
    apply MonoidAlgebra.ext
    have map_sum_coeff (t : Finset (FreeMonoid X)) (g : FreeMonoid X → Words X) :
        (∑ w ∈ t, g w).coeff = ∑ w ∈ t, (g w).coeff := by
      induction t using Finset.induction_on with
      | empty => rfl
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a).coeff + (∑ w ∈ t, g w).coeff = _
        rw [ih]
    rw [map_sum_coeff]
    nth_rw 1 [← Finsupp.sum_single f.coeff]
    simp only [Finsupp.sum]
    apply Finset.sum_congr rfl
    intro w _
    change Finsupp.single w (f.coeff w) = f.coeff w • Finsupp.single
      (FreeMonoid.toList.symm (FreeMonoid.toList w)) 1
    simp [Finsupp.smul_single]
  rw [hsum]
  apply Finset.sum_induction _ _ hadd hzero
  intro w hw
  apply hmono
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hw) (hf w hn)

theorem hom_mul {n m : ℕ} (f g : Words X)
    (hf : Homogeneous n f) (hg : Homogeneous m g) : Homogeneous (n+m) (f*g) := by
  apply words_hom_induction (fun f => Homogeneous (n+m) (f*g)) _ _ _ f hf
  · simp [Homogeneous]
  · intro a b ha hb w hw
    rw [add_mul]
    change ( _ + _ : FreeMonoid X →₀ ℝ) w = _
    rw [Finsupp.add_apply]
    exact (congrArg₂ (· + ·) (ha w hw) (hb w hw)).trans (add_zero 0)
  · intro u c hu
    apply words_hom_induction (fun g => Homogeneous (n+m) ((c • monomial u)*g)) _ _ _ g hg
    · simp [Homogeneous]
    · intro a b ha hb w hw
      rw [mul_add]
      change (_ + _ : FreeMonoid X →₀ ℝ) w = _
      rw [Finsupp.add_apply]
      exact (congrArg₂ (· + ·) (ha w hw) (hb w hw)).trans (add_zero 0)
    · intro v d hv w hw
      rw [smul_mul_assoc, mul_smul_comm, monomial_mul]
      have h' : (FreeMonoid.toList w).length ≠ (u ++ v).length := by simpa [hu, hv] using hw
      change (c • (d • (monomial (u ++ v)).coeff)) w = 0
      simp [hom_single _ _ h']

theorem word_val_hom (w : LieWord X) :
    Homogeneous w.weight (freeToWords w.val) := by
  induction w with
  | atom x =>
    rw [LieWord.val, freeToWords_of]
    exact hom_single [x]
  | bracket u v hu hv =>
    rw [LieWord.val, LieHom.map_lie]
    intro w hw
    change (freeToWords u.val * freeToWords v.val - freeToWords v.val * freeToWords u.val).coeff w = 0
    change (_ - _ : FreeMonoid X →₀ ℝ) w = _
    rw [Finsupp.sub_apply]
    exact (congrArg₂ (· - ·) (hom_mul _ _ hu hv w hw)
      (hom_mul _ _ hv hu w (by simpa [LieWord.weight, add_comm] using hw))).trans (sub_zero 0)

theorem dyn_mul (f g : Words X) (hg : Homogeneous n g) (hn : 0 < n) :
    wordLinear (nested (X := X)) (f*g) = wordAd f (wordLinear nested g) := by
  apply words_induction (fun f => wordLinear nested (f*g) = wordAd f (wordLinear nested g))
    (by simp) (by intro f g hf hg; simp [add_mul, hf, hg])
    (by intro c f hf; simp [hf]) _ f
  intro u
  apply words_hom_induction (fun g =>
      wordLinear nested (monomial u*g) = wordAd (monomial u) (wordLinear nested g))
    (by simp) (by intro f g hf hg; simp [mul_add, hf, hg]) _ g hg
  intro v c hv
  rw [mul_smul_comm, map_smul, map_smul, map_smul, monomial_mul,
    wordLinear_monomial, wordLinear_monomial, nested_append]
  intro he
  simp [he] at hv
  omega

theorem dyn_value (w : LieWord X) :
    wordLinear nested (freeToWords w.val) = (w.weight : ℝ) • w.val := by
  induction w with
  | atom x =>
    simp [LieWord.val, LieWord.weight, freeToWords_of, nested]
  | bracket u v hu hv =>
    rw [LieWord.val, LieHom.map_lie]
    change wordLinear nested (freeToWords u.val * freeToWords v.val -
      freeToWords v.val * freeToWords u.val) = ((u.weight + v.weight : ℕ) : ℝ) • ⁅u.val, v.val⁆
    rw [map_sub, dyn_mul _ _ (word_val_hom v) v.weight_pos,
      dyn_mul _ _ (word_val_hom u) u.weight_pos, wordAd_freeToWords, wordAd_freeToWords, hu, hv]
    change ⁅u.val, (v.weight : ℝ) • v.val⁆ - ⁅v.val, (u.weight : ℝ) • u.val⁆ = _
    rw [lie_smul, lie_smul, ← lie_skew v.val u.val, smul_neg, sub_neg_eq_add,
      Nat.cast_add, add_smul, add_comm]

noncomputable def dynInv : Words X →ₗ[ℝ] FreeLieAlgebra ℝ X :=
  wordLinear (fun w => ((w.length : ℕ) : ℝ)⁻¹ • nested w)

theorem dynInv_hom (f : Words X) (hf : Homogeneous n f) :
    dynInv f = (n : ℝ)⁻¹ • wordLinear nested f := by
  apply words_hom_induction (fun f => dynInv f = (n : ℝ)⁻¹ • wordLinear nested f)
    (by simp) (by intro a b ha hb; simp [ha, hb, smul_add]) _ f hf
  intro w c hw
  simp [dynInv, hw, smul_comm c (n : ℝ)⁻¹]

theorem freeToWords_injective (X : Type) :
    Function.Injective (freeToWords (X := X)) := by
  apply Function.LeftInverse.injective (g := dynInv)
  let S := Submodule.span ℝ (Set.range (LieWord.val (X := X)))
  have all : ∀ x, x ∈ S := by
    apply freeLie_induction (p := fun x => x ∈ S)
    · exact fun x => Submodule.subset_span ⟨LieWord.atom x, rfl⟩
    · exact S.zero_mem
    · exact fun _ _ => S.add_mem
    · exact fun a _ => S.smul_mem a
    · intro x y hx hy
      apply Submodule.span_induction (p := fun x _ => ⁅x, y⁆ ∈ S) _ _ _ _ hx
      · rintro x ⟨u, rfl⟩
        apply Submodule.span_induction (p := fun y _ => ⁅u.val, y⁆ ∈ S) _ _ _ _ hy
        · rintro y ⟨v, rfl⟩
          exact Submodule.subset_span ⟨LieWord.bracket u v, rfl⟩
        · simp
        · intro a b _ _ ha hb
          simpa [lie_add] using S.add_mem ha hb
        · intro a b _ hb
          simpa [lie_smul] using S.smul_mem a hb
      · simp
      · intro a b _ _ ha hb
        simpa [add_lie] using S.add_mem ha hb
      · intro a b _ hb
        simpa [smul_lie] using S.smul_mem a hb
  intro x
  apply Submodule.span_induction (p := fun x _ => dynInv (freeToWords x) = x) _ _ _ _ (all x)
  · rintro x ⟨w, rfl⟩
    rw [dynInv_hom _ (word_val_hom w), dyn_value, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Nat.ne_of_gt w.weight_pos
  · simp
  · intro a b _ _ ha hb
    simp [ha, hb]
  · intro a b _ hb
    simp [hb]

end Mo464808

open OMA.S_mo_464808

namespace Mo464808

/-- The three proposed relators vanish in the ambient quotient. -/
noncomputable def q : AmbientFree →ₗ⁅ℝ⁆ Ambient :=
  { (LieSubmodule.Quotient.mk' ambientIdeal).toLinearMap with map_lie' := by intros; rfl }

theorem ambient_zero {x : AmbientFree} (hx : x ∈ ambientRelators) :
    q x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero ambientIdeal).2
    (LieSubmodule.subset_lieSpan hx)

theorem ambient_E_comm (i j : PNat) :
    ⁅q (E i), q (E j)⁆ = 0 := by
  rw [← LieHom.map_lie]
  exact ambient_zero (Or.inr (Or.inl ⟨i, j, rfl⟩))

theorem ambient_symm (i j : PNat) :
    q ⁅D i, E j⁆ = q ⁅D j, E i⁆ := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact ambient_zero (Or.inr (Or.inr ⟨i, j, rfl⟩))

theorem ambient_jacobi (i j k : PNat) :
    ⁅q (E i), q ⁅D j, E k⁆⁆ =
      ⁅q (E k), q ⁅D j, E i⁆⁆ := by
  rw [LieHom.map_lie, LieHom.map_lie]
  have h := leibniz_lie (q (D j)) (q (E i))
    (q (E k))
  rw [ambient_E_comm, lie_zero] at h
  rw [← lie_skew ⁅q (D j), q (E i)⁆ (q (E k))] at h
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h.symm)

theorem subst_F (i j : PNat) : substitution (F i j) = q ⁅D i, E j⁆ := by
  simp only [substitution, F, FreeLieAlgebra.lift_of_apply]
  rfl

theorem subst_ε (i : PNat) : substitution (ε i) = q (E i) := by
  simp only [substitution, ε, FreeLieAlgebra.lift_of_apply]
  rfl

theorem proposed_le_ker :
    LieSubmodule.lieSpan ℝ SubalgebraFree subalgebraRelators ≤ substitution.ker := by
  apply LieSubmodule.lieSpan_le.mpr
  rintro r (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩)
  · change substitution (F i j - F j i) = 0
    rw [map_sub, subst_F, subst_F, ambient_symm i j, sub_self]
  · change substitution ⁅ε i, ε j⁆ = 0
    rw [LieHom.map_lie, subst_ε, subst_ε, ambient_E_comm]
  · change substitution (⁅ε i, F j k⁆ - ⁅ε k, F j i⁆) = 0
    rw [map_sub, LieHom.map_lie, LieHom.map_lie, subst_F, subst_F, subst_ε, subst_ε,
      ambient_jacobi, sub_self]



end Mo464808
namespace Mo464808

open OMA.S_mo_464808

/-- The proposed presentation is spanned by the commuting generators and iterated brackets on sorted lists. -/
noncomputable abbrev relIdeal : LieIdeal ℝ SubalgebraFree :=
  LieSubmodule.lieSpan ℝ SubalgebraFree subalgebraRelators

abbrev Presented := SubalgebraFree ⧸ relIdeal

noncomputable def quotientHom {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) : L →ₗ⁅ℝ⁆ L ⧸ I :=
  { (LieSubmodule.Quotient.mk' I).toLinearMap with map_lie' := by intros; rfl }

theorem quotientHom_eq_zero {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {x : L} : quotientHom I x = 0 ↔ x ∈ I :=
  LieSubmodule.Quotient.mk_eq_zero I

noncomputable def quotientLift {L M : Type} [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] (I : LieIdeal ℝ L)
    (f : L →ₗ⁅ℝ⁆ M) (hf : I ≤ f.ker) : L ⧸ I →ₗ⁅ℝ⁆ M where
  toLinearMap := I.toSubmodule.liftQ f.toLinearMap (fun _ hm => LieHom.mem_ker.mp (hf hm))
  map_lie' := by
    intro x y
    refine Submodule.Quotient.induction_on _ x fun a => ?_
    refine Submodule.Quotient.induction_on _ y fun b => ?_
    exact LieHom.map_lie f a b

@[simp] theorem quotientLift_mk {L M : Type} [LieRing L] [LieAlgebra ℝ L]
    [LieRing M] [LieAlgebra ℝ M] (I : LieIdeal ℝ L)
    (f : L →ₗ⁅ℝ⁆ M) (hf : I ≤ f.ker) (x : L) :
    quotientLift I f hf (quotientHom I x) = f x := rfl

noncomputable def outSub : Presented →ₗ⁅ℝ⁆ Ambient :=
  quotientLift relIdeal substitution proposed_le_ker

noncomputable def ef (i j : PNat) : Presented := quotientHom relIdeal (F i j)
noncomputable def ee (i : PNat) : Presented := quotientHom relIdeal (ε i)

theorem rel_zero {x : SubalgebraFree} (h : x ∈ subalgebraRelators) :
    quotientHom relIdeal x = 0 :=
  (quotientHom_eq_zero relIdeal).2 (LieSubmodule.subset_lieSpan h)

theorem ef_symm (i j : PNat) : ef i j = ef j i := by
  apply sub_eq_zero.mp
  rw [ef, ef, ← map_sub]
  exact rel_zero (Or.inl ⟨i, j, rfl⟩)

theorem ee_comm (i j : PNat) : ⁅ee i, ee j⁆ = 0 := by
  rw [ee, ee, ← LieHom.map_lie]
  exact rel_zero (Or.inr (Or.inl ⟨i, j, rfl⟩))

theorem ee_ef (i j k : PNat) : ⁅ee i, ef j k⁆ = ⁅ee j, ef i k⁆ := by
  have h : ⁅ee i, ef k j⁆ = ⁅ee j, ef k i⁆ := by
    apply sub_eq_zero.mp
    rw [ee, ee, ef, ef, ← LieHom.map_lie, ← LieHom.map_lie, ← map_sub]
    exact rel_zero (Or.inr (Or.inr ⟨i, k, j, rfl⟩))
  rwa [ef_symm k j, ef_symm k i] at h

noncomputable def yList : List PNat → Presented
  | [] => 0
  | [_] => 0
  | [i,j] => ef i j
  | i :: j :: k :: xs => ⁅ee i, yList (j :: k :: xs)⁆

theorem yList_cons (i : PNat) {l : List PNat} (h : 2 ≤ l.length) :
    yList (i :: l) = ⁅ee i, yList l⁆ := by
  rcases l with _ | ⟨j, _ | ⟨k, l⟩⟩ <;> simp_all [yList]

theorem yList_swap (i j : PNat) (l : List PNat) :
    yList (i :: j :: l) = yList (j :: i :: l) := by
  rcases l with _ | ⟨k, _ | ⟨m, l⟩⟩
  · exact ef_symm i j
  · exact ee_ef i j k
  · simp only [yList]
    rw [leibniz_lie (ee i) (ee j), ee_comm, zero_lie, zero_add]

theorem yList_perm {l m : List PNat} (h : l.Perm m) : yList l = yList m := by
  induction h with
  | nil => rfl
  | @cons i l m hp ih =>
    rcases l with _ | ⟨j, _ | ⟨k, l⟩⟩
    · have em : m = [] := List.length_eq_zero_iff.mp hp.length_eq.symm
      subst m
      rfl
    · rcases m with _ | ⟨j', _ | ⟨k', m⟩⟩
      · cases hp.length_eq
      · have h := hp.mem_iff.mp (List.mem_singleton_self j)
        simp only [List.mem_singleton] at h
        subst j'
        rfl
      · cases hp.length_eq
    · rw [yList_cons i (by simp)]
      rw [yList_cons i (by rw [← hp.length_eq]; simp)]
      rw [ih]
  | swap i j l => exact yList_swap _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

abbrev Big := {l : List PNat // 2 ≤ l.length ∧ l.Pairwise (· ≤ ·)}

noncomputable def sortedBig (l : List PNat) (h : 2 ≤ l.length) : Big :=
  ⟨l.mergeSort (· ≤ ·), by
    constructor
    · simpa using h
    · simpa only [decide_eq_true_eq] using
        List.pairwise_mergeSort (le := fun a b : PNat => decide (a ≤ b))
          (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
          (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total) l⟩

noncomputable def yLift : FreeLieAlgebra ℝ Big →ₗ⁅ℝ⁆ Presented :=
  FreeLieAlgebra.lift ℝ (fun g : Big => yList g.val)

@[simp] theorem yLift_of (g : Big) : yLift (FreeLieAlgebra.of ℝ g) = yList g.val :=
  FreeLieAlgebra.lift_of_apply _ _

theorem yList_in_range (l : List PNat) (h : 2 ≤ l.length) : yList l ∈ yLift.range := by
  refine ⟨FreeLieAlgebra.of ℝ (sortedBig l h), ?_⟩
  change yLift (FreeLieAlgebra.of ℝ (sortedBig l h)) = _
  rw [yLift_of]
  exact yList_perm (List.mergeSort_perm _ _)

theorem ee_yLift (i : PNat) (x : FreeLieAlgebra ℝ Big) : ⁅ee i, yLift x⁆ ∈ yLift.range := by
  apply freeLie_induction (p := fun x => ⁅ee i, yLift x⁆ ∈ yLift.range) _ _ _ _ _ x
  · intro g
    rw [yLift_of, ← yList_cons i g.property.1]
    exact yList_in_range _ (Nat.le.step g.property.1)
  · simp
  · intro a b ha hb
    rw [map_add, lie_add]
    exact yLift.range.add_mem ha hb
  · intro a b hb
    rw [map_smul, lie_smul]
    exact yLift.range.smul_mem a hb
  · intro a b ha hb
    rw [LieHom.map_lie, leibniz_lie]
    exact yLift.range.add_mem (yLift.range.lie_mem ha ⟨b, rfl⟩) (yLift.range.lie_mem ⟨a, rfl⟩ hb)

noncomputable def eLinear : (PNat →₀ ℝ) →ₗ[ℝ] Presented :=
  Finsupp.linearCombination ℝ ee

theorem eLinear_lie (a b : PNat →₀ ℝ) : ⁅eLinear a, eLinear b⁆ = 0 := by
  apply Finsupp.induction_linear (motive := fun a => ⁅eLinear a, eLinear b⁆ = 0) a
  · simp
  · intro a a' ha ha'
    simp [add_lie, ha, ha']
  · intro i c
    change ⁅(Finsupp.linearCombination ℝ ee) (Finsupp.single i c), eLinear b⁆ = 0
    rw [Finsupp.linearCombination_single, smul_lie]
    suffices ⁅ee i, eLinear b⁆ = 0 by simp [this]
    apply Finsupp.induction_linear (motive := fun b => ⁅ee i, eLinear b⁆ = 0) b
    · simp
    · intro b b' hb hb'
      simp [lie_add, hb, hb']
    · intro j d
      change ⁅ee i, (Finsupp.linearCombination ℝ ee) (Finsupp.single j d)⁆ = 0
      simp [Finsupp.linearCombination_single, lie_smul, ee_comm]

theorem eLinear_lie_y (a : PNat →₀ ℝ) (b : FreeLieAlgebra ℝ Big) :
    ⁅eLinear a, yLift b⁆ ∈ yLift.range := by
  apply Finsupp.induction_linear (motive := fun a => ⁅eLinear a, yLift b⁆ ∈ yLift.range) a
  · simp
  · intro a a' ha ha'
    simpa [add_lie] using yLift.range.add_mem ha ha'
  · intro i c
    change ⁅(Finsupp.linearCombination ℝ ee) (Finsupp.single i c), yLift b⁆ ∈ _
    rw [Finsupp.linearCombination_single, smul_lie]
    exact yLift.range.smul_mem c (ee_yLift i b)

theorem source_decompose (z : SubalgebraFree) :
    ∃ (a : PNat →₀ ℝ) (b : FreeLieAlgebra ℝ Big), quotientHom relIdeal z = eLinear a + yLift b := by
  apply freeLie_induction
    (p := fun z => ∃ (a : PNat →₀ ℝ) (b : FreeLieAlgebra ℝ Big),
      quotientHom relIdeal z = eLinear a + yLift b) _ _ _ _ _ z
  · rintro (⟨i, j⟩ | i)
    · obtain ⟨b, hb⟩ := yList_in_range [i,j] (by simp)
      refine ⟨0, b, ?_⟩
      change ef i j = _
      simpa [yList] using hb.symm
    · refine ⟨Finsupp.single i 1, 0, ?_⟩
      change ee i = _
      simp [eLinear]
  · exact ⟨0, 0, by simp⟩
  · rintro x y ⟨a, b, hx⟩ ⟨c, d, hy⟩
    exact ⟨a+c, b+d, by rw [map_add, hx, hy, map_add, map_add]; abel⟩
  · rintro r x ⟨a, b, hx⟩
    exact ⟨r • a, r • b, by rw [map_smul, hx, map_smul, map_smul, smul_add]⟩
  · rintro x y ⟨a, b, hx⟩ ⟨c, d, hy⟩
    obtain ⟨u, hu⟩ := eLinear_lie_y a d
    obtain ⟨v, hv⟩ := eLinear_lie_y c b
    change yLift u = _ at hu
    change yLift v = _ at hv
    refine ⟨0, u - v + ⁅b, d⁆, ?_⟩
    rw [LieHom.map_lie, hx, hy, map_zero, zero_add, map_add, map_sub, LieHom.map_lie,
      hu, hv, add_lie, lie_add, lie_add, eLinear_lie, zero_add, ← lie_skew (yLift b) (eLinear c)]
    abel

end Mo464808

namespace Mo464808

/-- Quadratic word rewriting. The critical cases are DDD, EDD, EED, and EEE with decreasing indices. -/
abbrev Letter := Bool × ℕ+
abbrev Word := List Letter

def d (i : ℕ+) : Letter := (false, i)
def e (i : ℕ+) : Letter := (true, i)
def letterKey (x : Letter) : ℕ × ℕ := (x.1.toNat, x.2.val)
def letterLt (x y : Letter) : Prop := Prod.Lex (· < ·) (· < ·) (letterKey x) (letterKey y)
def wordLt (x y : Word) : Prop := List.Shortlex letterLt x y

theorem wordLt_wf : WellFounded wordLt :=
  List.Shortlex.wf ((Prod.lex (inferInstance : WellFoundedRelation ℕ)
    (inferInstance : WellFoundedRelation ℕ)).wf.onFun (f := letterKey))

theorem letterLt_dd {i j : ℕ+} (h : i < j) : letterLt (d i) (d j) :=
  Prod.Lex.right _ h

theorem letterLt_ee {i j : ℕ+} (h : i < j) : letterLt (e i) (e j) :=
  Prod.Lex.right _ h

theorem letterLt_de (i j : ℕ+) : letterLt (d i) (e j) :=
  Prod.Lex.left _ _ (by change 0 < 1; decide)

instance : Std.Irrefl letterLt := ⟨by
  intro x h
  unfold letterLt at h
  rcases hx : letterKey x with ⟨a, b⟩
  rw [hx] at h
  cases h with
  | left _ _ h => exact Nat.lt_irrefl _ h
  | right _ h => exact Nat.lt_irrefl _ h⟩

theorem wordLt_cons (x : Letter) {u v : Word} (h : wordLt u v) :
    wordLt (x :: u) (x :: v) :=
  List.Shortlex.cons h

theorem wordLt_of_pair (p s : Word) {a b x y : Letter} (h : letterLt a x) :
    wordLt (p ++ a :: b :: s) (p ++ x :: y :: s) :=
  List.Shortlex.of_lex (by simp) ((List.Lex.rel h).append_left _ p)

def bad (x y : Letter) : Prop :=
  y.2 < x.2 ∧ (x.1 = true ∨ y.1 = false)

theorem bad_dd {i j : ℕ+} (h : i < j) : bad (d j) (d i) := ⟨h, Or.inr rfl⟩
theorem bad_ee {i j : ℕ+} (h : i < j) : bad (e j) (e i) := ⟨h, Or.inl rfl⟩
theorem bad_ed {i j : ℕ+} (h : i < j) : bad (e j) (d i) := ⟨h, Or.inl rfl⟩

def terms (x y : Letter) : List (ℤ × Letter × Letter) :=
  match x.1, y.1 with
  | true, false => [(1, y, x), (-1, d x.2, e y.2), (1, e y.2, d x.2)]
  | _, _ => [(1, y, x)]

theorem term_lt (p s : Word) {x y : Letter} (h : bad x y) {t : ℤ × Letter × Letter}
    (ht : t ∈ terms x y) :
    wordLt (p ++ t.2.1 :: t.2.2 :: s) (p ++ x :: y :: s) := by
  apply wordLt_of_pair
  obtain ⟨a, j⟩ := x
  obtain ⟨b, i⟩ := y
  cases a <;> cases b
  · simp [terms] at ht
    subst t
    exact letterLt_dd h.1
  · exact (by simpa [bad] using h.2 : False).elim
  · simp [terms] at ht
    rcases ht with rfl | rfl | rfl
    · exact letterLt_de _ _
    · exact letterLt_de _ _
    · exact letterLt_ee h.1
  · simp [terms] at ht
    subst t
    exact letterLt_ee h.1

def evalRule {M : Type} [AddCommGroup M] (f : Word → M) (p : Word)
    (x y : Letter) (s : Word) : M :=
  ((terms x y).map fun t => t.1 • f (p ++ t.2.1 :: t.2.2 :: s)).sum

theorem evalRule_dd {M : Type} [AddCommGroup M] (f : Word → M) (p s : Word) (i j : ℕ+) :
    evalRule f p (d j) (d i) s = f (p ++ d i :: d j :: s) := by
  simp [evalRule, terms, d]

theorem evalRule_ee {M : Type} [AddCommGroup M] (f : Word → M) (p s : Word) (i j : ℕ+) :
    evalRule f p (e j) (e i) s = f (p ++ e i :: e j :: s) := by
  simp [evalRule, terms, e]

theorem evalRule_ed {M : Type} [AddCommGroup M] (f : Word → M) (p s : Word) (i j : ℕ+) :
    evalRule f p (e j) (d i) s =
      f (p ++ d i :: e j :: s) - f (p ++ d j :: e i :: s) + f (p ++ e i :: d j :: s) := by
  simp [evalRule, terms, d, e, sub_eq_add_neg, add_assoc]

theorem evalRule_congr {M : Type} [AddCommGroup M] {f g : Word → M}
    (p : Word) (x y : Letter) (s : Word)
    (h : ∀ t ∈ terms x y, f (p ++ t.2.1 :: t.2.2 :: s) = g (p ++ t.2.1 :: t.2.2 :: s)) :
    evalRule f p x y s = evalRule g p x y s := by
  unfold evalRule
  congr 1
  exact List.map_congr_left (fun t ht => congrArg (t.1 • ·) (h t ht))

theorem evalRule_cons {M : Type} [AddCommGroup M] (f : Word → M) (a : Letter)
    (p : Word) (x y : Letter) (s : Word) :
    evalRule (fun w => f (a :: w)) p x y s = evalRule f (a :: p) x y s := rfl

structure Redex (w : Word) where
  pre : Word
  a : Letter
  b : Letter
  post : Word
  eq_word : w = pre ++ a :: b :: post
  is_bad : bad a b

def Redex.eval {M : Type} [AddCommGroup M] {w : Word} (f : Word → M) (r : Redex w) : M :=
  evalRule f r.pre r.a r.b r.post

theorem redex_eval_cons {M : Type} [AddCommGroup M] {w : Word} (f : Word → M)
    (a : Letter) (r : Redex w) :
    r.eval (fun u => f (a :: u)) =
      (Redex.mk (a :: r.pre) r.a r.b r.post (congrArg (List.cons a) r.eq_word)
        r.is_bad : Redex (a :: w)).eval f := rfl

def RespectsBelow {M : Type} [AddCommGroup M] (f : Word → M) (w : Word) : Prop :=
  ∀ u, wordLt u w → ∀ r : Redex u, f u = r.eval f

theorem respects_cons {M : Type} [AddCommGroup M] (f : Word → M) (a : Letter) (w : Word)
    (h : RespectsBelow f (a :: w)) : RespectsBelow (fun u => f (a :: u)) w := by
  intro u hu r
  rw [redex_eval_cons]
  exact h _ (wordLt_cons _ hu) _

theorem list_sum_map_comm {M A B : Type} [AddCommMonoid M] (xs : List A) (ys : List B)
    (f : A → B → M) :
    (xs.map fun x => (ys.map (f x)).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => induction ys <;> simp [*]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons] at *
      rw [← ihy]
      ac_rfl

theorem rule_disjoint {M : Type} [AddCommGroup M] (f : Word → M)
    (x y z t : Letter) (m s : Word)
    (hxy : bad x y) (hzt : bad z t) (h : RespectsBelow f (x :: y :: m ++ z :: t :: s)) :
    evalRule f [] x y (m ++ z :: t :: s) = evalRule f (x :: y :: m) z t s := by
  let g (a b : ℤ × Letter × Letter) :=
    (a.1 * b.1) • f (a.2.1 :: a.2.2 :: m ++ b.2.1 :: b.2.2 :: s)
  change ((terms x y).map fun a => a.1 • f (a.2.1 :: a.2.2 :: m ++ z :: t :: s)).sum =
    ((terms z t).map fun b => b.1 • f (x :: y :: m ++ b.2.1 :: b.2.2 :: s)).sum
  calc
    _ = ((terms x y).map fun a => ((terms z t).map (g a)).sum).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      have hs := h _ (term_lt [] (m ++ z :: t :: s) hxy ha)
        ⟨a.2.1 :: a.2.2 :: m, z, t, s, rfl, hzt⟩
      change f (a.2.1 :: a.2.2 :: m ++ z :: t :: s) = _ at hs
      rw [hs]
      unfold Redex.eval evalRule g
      simp only [List.cons_append]
      generalize terms z t = bs
      induction bs with
      | nil => simp
      | cons b bs ih => simp only [List.map_cons, List.sum_cons, zsmul_add, ih, mul_zsmul]
    _ = ((terms z t).map fun b => ((terms x y).map fun a => g a b).sum).sum :=
      list_sum_map_comm _ _ _
    _ = _ := by
      congr 1
      apply List.map_congr_left
      intro b hb
      have hs := h _ (term_lt (x :: y :: m) s hzt hb)
        ⟨[], x, y, m ++ b.2.1 :: b.2.2 :: s, rfl, hxy⟩
      change f (x :: y :: m ++ b.2.1 :: b.2.2 :: s) = _ at hs
      rw [hs]
      unfold Redex.eval evalRule g
      simp only [List.nil_append, mul_comm _ b.1, mul_zsmul]
      generalize terms x y = as
      induction as with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, zsmul_add]
        exact congrArg (_ + ·) ih


theorem rule_overlap {M : Type} [AddCommGroup M] (f : Word → M)
    (x y z : Letter) (s : Word)
    (hxy : bad x y) (hyz : bad y z) (h : RespectsBelow f (x :: y :: z :: s)) :
    evalRule f [] x y (z :: s) = evalRule f [x] y z s := by
  obtain ⟨tx, k⟩ := x
  obtain ⟨ty, j⟩ := y
  obtain ⟨tz, i⟩ := z
  cases tx <;> cases ty <;> cases tz
  all_goals try (solve | simp [bad] at hxy | simp [bad] at hyz)
  · change RespectsBelow f ((d k) :: (d j) :: (d i) :: s) at h
    change evalRule f [] (d k) (d j) ((d i) :: s) = evalRule f [(d k)] (d j) (d i) s
    have hij : i < j := hyz.1
    have hjk : j < k := hxy.1
    have hik : i < k := lt_trans hij hjk
    have step_didkdj : f ((d i) :: (d k) :: (d j) :: s) = evalRule f [(d i)] (d k) (d j) s := by
      apply h _ _ ⟨[(d i)], (d k), (d j), s, rfl, bad_dd hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_dd hik
    have step_djdidk : f ((d j) :: (d i) :: (d k) :: s) = evalRule f [] (d j) (d i) ((d k) :: s) := by
      apply h _ _ ⟨[], (d j), (d i), ((d k) :: s), rfl, bad_dd hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_dd hjk
    have step_djdkdi : f ((d j) :: (d k) :: (d i) :: s) = evalRule f [(d j)] (d k) (d i) s := by
      apply h _ _ ⟨[(d j)], (d k), (d i), s, rfl, bad_dd hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_dd hjk
    have step_dkdidj : f ((d k) :: (d i) :: (d j) :: s) = evalRule f [] (d k) (d i) ((d j) :: s) := by
      apply h _ _ ⟨[], (d k), (d i), ((d j) :: s), rfl, bad_dd hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.cons
      apply List.Lex.rel
      exact letterLt_dd hij
    simp only [evalRule_dd, List.nil_append, List.cons_append, step_didkdj, step_djdidk, step_djdkdi, step_dkdidj]

  · change RespectsBelow f ((e k) :: (d j) :: (d i) :: s) at h
    change evalRule f [] (e k) (d j) ((d i) :: s) = evalRule f [(e k)] (d j) (d i) s
    have hij : i < j := hyz.1
    have hjk : j < k := hxy.1
    have hik : i < k := lt_trans hij hjk
    have step_diekdj : f ((d i) :: (e k) :: (d j) :: s) = evalRule f [(d i)] (e k) (d j) s := by
      apply h _ _ ⟨[(d i)], (e k), (d j), s, rfl, bad_ed hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de i k
    have step_djdiek : f ((d j) :: (d i) :: (e k) :: s) = evalRule f [] (d j) (d i) ((e k) :: s) := by
      apply h _ _ ⟨[], (d j), (d i), ((e k) :: s), rfl, bad_dd hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de j k
    have step_djekdi : f ((d j) :: (e k) :: (d i) :: s) = evalRule f [(d j)] (e k) (d i) s := by
      apply h _ _ ⟨[(d j)], (e k), (d i), s, rfl, bad_ed hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de j k
    have step_dkdiej : f ((d k) :: (d i) :: (e j) :: s) = evalRule f [] (d k) (d i) ((e j) :: s) := by
      apply h _ _ ⟨[], (d k), (d i), ((e j) :: s), rfl, bad_dd hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de k k
    have step_dkdjei : f ((d k) :: (d j) :: (e i) :: s) = evalRule f [] (d k) (d j) ((e i) :: s) := by
      apply h _ _ ⟨[], (d k), (d j), ((e i) :: s), rfl, bad_dd hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de k k
    have step_dkejdi : f ((d k) :: (e j) :: (d i) :: s) = evalRule f [(d k)] (e j) (d i) s := by
      apply h _ _ ⟨[(d k)], (e j), (d i), s, rfl, bad_ed hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de k k
    have step_eidkdj : f ((e i) :: (d k) :: (d j) :: s) = evalRule f [(e i)] (d k) (d j) s := by
      apply h _ _ ⟨[(e i)], (d k), (d j), s, rfl, bad_dd hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hik
    have step_ejdidk : f ((e j) :: (d i) :: (d k) :: s) = evalRule f [] (e j) (d i) ((d k) :: s) := by
      apply h _ _ ⟨[], (e j), (d i), ((d k) :: s), rfl, bad_ed hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hjk
    have step_ejdkdi : f ((e j) :: (d k) :: (d i) :: s) = evalRule f [(e j)] (d k) (d i) s := by
      apply h _ _ ⟨[(e j)], (d k), (d i), s, rfl, bad_dd hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hjk
    have step_ekdidj : f ((e k) :: (d i) :: (d j) :: s) = evalRule f [] (e k) (d i) ((d j) :: s) := by
      apply h _ _ ⟨[], (e k), (d i), ((d j) :: s), rfl, bad_ed hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.cons
      apply List.Lex.rel
      exact letterLt_dd hij
    simp only [evalRule_dd, evalRule_ed, List.nil_append, List.cons_append, step_diekdj, step_djdiek, step_djekdi, step_dkdiej, step_dkdjei, step_dkejdi, step_eidkdj, step_ejdidk, step_ejdkdi, step_ekdidj]
    abel
  · change RespectsBelow f ((e k) :: (e j) :: (d i) :: s) at h
    change evalRule f [] (e k) (e j) ((d i) :: s) = evalRule f [(e k)] (e j) (d i) s
    have hij : i < j := hyz.1
    have hjk : j < k := hxy.1
    have hik : i < k := lt_trans hij hjk
    have step_diekej : f ((d i) :: (e k) :: (e j) :: s) = evalRule f [(d i)] (e k) (e j) s := by
      apply h _ _ ⟨[(d i)], (e k), (e j), s, rfl, bad_ee hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de i k
    have step_djekei : f ((d j) :: (e k) :: (e i) :: s) = evalRule f [(d j)] (e k) (e i) s := by
      apply h _ _ ⟨[(d j)], (e k), (e i), s, rfl, bad_ee hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de j k
    have step_dkejei : f ((d k) :: (e j) :: (e i) :: s) = evalRule f [(d k)] (e j) (e i) s := by
      apply h _ _ ⟨[(d k)], (e j), (e i), s, rfl, bad_ee hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_de k k
    have step_eiekdj : f ((e i) :: (e k) :: (d j) :: s) = evalRule f [(e i)] (e k) (d j) s := by
      apply h _ _ ⟨[(e i)], (e k), (d j), s, rfl, bad_ed hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hik
    have step_ejdiek : f ((e j) :: (d i) :: (e k) :: s) = evalRule f [] (e j) (d i) ((e k) :: s) := by
      apply h _ _ ⟨[], (e j), (d i), ((e k) :: s), rfl, bad_ed hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hjk
    have step_ejeidk : f ((e j) :: (e i) :: (d k) :: s) = evalRule f [] (e j) (e i) ((d k) :: s) := by
      apply h _ _ ⟨[], (e j), (e i), ((d k) :: s), rfl, bad_ee hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hjk
    have step_ejekdi : f ((e j) :: (e k) :: (d i) :: s) = evalRule f [(e j)] (e k) (d i) s := by
      apply h _ _ ⟨[(e j)], (e k), (d i), s, rfl, bad_ed hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hjk
    have step_ekdiej : f ((e k) :: (d i) :: (e j) :: s) = evalRule f [] (e k) (d i) ((e j) :: s) := by
      apply h _ _ ⟨[], (e k), (d i), ((e j) :: s), rfl, bad_ed hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.cons
      apply List.Lex.rel
      exact letterLt_de i j
    have step_ekdjei : f ((e k) :: (d j) :: (e i) :: s) = evalRule f [] (e k) (d j) ((e i) :: s) := by
      apply h _ _ ⟨[], (e k), (d j), ((e i) :: s), rfl, bad_ed hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.cons
      apply List.Lex.rel
      exact letterLt_de j j
    have step_ekeidj : f ((e k) :: (e i) :: (d j) :: s) = evalRule f [] (e k) (e i) ((d j) :: s) := by
      apply h _ _ ⟨[], (e k), (e i), ((d j) :: s), rfl, bad_ee hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.cons
      apply List.Lex.rel
      exact letterLt_ee hij
    simp only [evalRule_ee, evalRule_ed, List.nil_append, List.cons_append, step_diekej, step_djekei, step_dkejei, step_eiekdj, step_ejdiek, step_ejeidk, step_ejekdi, step_ekdiej, step_ekdjei, step_ekeidj]
    abel
  · change RespectsBelow f ((e k) :: (e j) :: (e i) :: s) at h
    change evalRule f [] (e k) (e j) ((e i) :: s) = evalRule f [(e k)] (e j) (e i) s
    have hij : i < j := hyz.1
    have hjk : j < k := hxy.1
    have hik : i < k := lt_trans hij hjk
    have step_eiekej : f ((e i) :: (e k) :: (e j) :: s) = evalRule f [(e i)] (e k) (e j) s := by
      apply h _ _ ⟨[(e i)], (e k), (e j), s, rfl, bad_ee hjk⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hik
    have step_ejeiek : f ((e j) :: (e i) :: (e k) :: s) = evalRule f [] (e j) (e i) ((e k) :: s) := by
      apply h _ _ ⟨[], (e j), (e i), ((e k) :: s), rfl, bad_ee hij⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hjk
    have step_ejekei : f ((e j) :: (e k) :: (e i) :: s) = evalRule f [(e j)] (e k) (e i) s := by
      apply h _ _ ⟨[(e j)], (e k), (e i), s, rfl, bad_ee hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.rel
      exact letterLt_ee hjk
    have step_ekeiej : f ((e k) :: (e i) :: (e j) :: s) = evalRule f [] (e k) (e i) ((e j) :: s) := by
      apply h _ _ ⟨[], (e k), (e i), ((e j) :: s), rfl, bad_ee hik⟩
      apply List.Shortlex.of_lex (by rfl)
      apply List.Lex.cons
      apply List.Lex.rel
      exact letterLt_ee hij
    simp only [evalRule_ee, List.nil_append, List.cons_append, step_eiekej, step_ejeiek, step_ejekei, step_ekeiej]


theorem rule_diamond {M : Type} [AddCommGroup M] (w : Word)
    (r t : Redex w) (f : Word → M) (h : RespectsBelow f w) :
    r.eval f = t.eval f := by
  obtain ⟨p, x, y, s, rfl, hxy⟩ := r
  induction p generalizing f with
  | nil =>
    obtain ⟨q, z, v, b, he, hzv⟩ := t
    cases q with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      rfl
    | cons a q =>
      cases q with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact rule_overlap f x y v b hxy hzv h
      | cons b₀ q =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact rule_disjoint f x y z v q b hxy hzv h
  | cons a p ih =>
    obtain ⟨q, z, v, b, he, hzv⟩ := t
    cases q with
    | nil =>
      cases p with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact (rule_overlap f a x y s hzv hxy h).symm
      | cons c p =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact (rule_disjoint f a c x y p s hzv hxy h).symm
    | cons c q =>
      change a :: (p ++ x :: y :: s) = c :: (q ++ z :: v :: b) at he
      have hac := (List.cons.inj he).1
      have hpq := (List.cons.inj he).2
      subst c
      exact ih (fun u => f (a :: u)) ⟨q, z, v, b, hpq, hzv⟩ (respects_cons f _ _ h)

end Mo464808
namespace Mo464808

open Classical
open OMA.S_mo_464808
open scoped Ring

/-- The four overlap checks and disjoint commutation make normalization independent of the redex. -/
noncomputable def normalAux (w : Word) (rec : ∀ u, wordLt u w → Words Letter) : Words Letter :=
  if h : Nonempty (Redex w) then
    let r := Classical.choice h
    ((terms r.a r.b).attach.map fun t => t.val.1 • rec
      (r.pre ++ t.val.2.1 :: t.val.2.2 :: r.post)
      (Eq.mpr (congrArg (wordLt _) r.eq_word) (term_lt r.pre r.post r.is_bad t.property))).sum
  else monomial w

noncomputable def normWord : Word → Words Letter := wordLt_wf.fix normalAux

theorem normWord_eq_aux (w : Word) :
    normWord w = normalAux w (fun u _ => normWord u) :=
  WellFounded.fix_eq wordLt_wf normalAux w

theorem normalAux_of_redex {w : Word} (h : Nonempty (Redex w)) :
    normalAux w (fun u _ => normWord u) = (Classical.choice h).eval normWord := by
  simp only [normalAux, dif_pos h, Redex.eval, evalRule]
  congr 1
  generalize Classical.choice h = r
  let g (t : ℤ × Letter × Letter) :=
    t.1 • normWord (r.pre ++ t.2.1 :: t.2.2 :: r.post)
  change ((terms r.a r.b).attach.map (g ∘ Subtype.val)) = (terms r.a r.b).map g
  exact List.attach_map_val

theorem normWord_rule {w : Word} (r : Redex w) :
    normWord w = r.eval normWord := by
  induction w using wordLt_wf.induction with
  | h w ih =>
    have h : Nonempty (Redex w) := ⟨r⟩
    rw [normWord_eq_aux w, normalAux_of_redex h]
    exact rule_diamond w (Classical.choice h) r normWord ih

theorem normWord_normal (w : Word) (h : ¬ Nonempty (Redex w)) :
    normWord w = monomial w := by
  rw [normWord_eq_aux, normalAux, dif_neg h]

noncomputable def normalize : Words Letter →ₗ[ℝ] Words Letter := wordLinear normWord

@[simp] theorem normalize_monomial (w : Word) : normalize (monomial w) = normWord w :=
  wordLinear_monomial _ _

theorem normWord_dd (p s : Word) {i j : PNat} (h : i < j) :
    normWord (p ++ d j :: d i :: s) = normWord (p ++ d i :: d j :: s) := by
  exact (normWord_rule ⟨p, d j, d i, s, rfl, bad_dd h⟩).trans (evalRule_dd _ _ _ _ _)

theorem normWord_ee (p s : Word) {i j : PNat} (h : i < j) :
    normWord (p ++ e j :: e i :: s) = normWord (p ++ e i :: e j :: s) := by
  exact (normWord_rule ⟨p, e j, e i, s, rfl, bad_ee h⟩).trans (evalRule_ee _ _ _ _ _)

theorem normWord_ed (p s : Word) {i j : PNat} (h : i < j) :
    normWord (p ++ e j :: d i :: s) =
      normWord (p ++ d i :: e j :: s) - normWord (p ++ d j :: e i :: s) +
        normWord (p ++ e i :: d j :: s) := by
  exact (normWord_rule ⟨p, e j, d i, s, rfl, bad_ed h⟩).trans (evalRule_ed _ _ _ _ _)

def contextZero (L : Words Letter) : Prop :=
  ∀ p s : Word, normalize (monomial p * L * monomial s) = 0

theorem contextZero_add {a b : Words Letter} (ha : contextZero a) (hb : contextZero b) :
    contextZero (a + b) := by
  intro p s
  simp only [mul_add, add_mul, map_add, ha p s, hb p s, add_zero]

theorem contextZero_smul {a : Words Letter} (c : ℝ) (ha : contextZero a) :
    contextZero (c • a) := by
  intro p s
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, ha p s, smul_zero]

theorem contextZero_neg {a : Words Letter} (ha : contextZero a) : contextZero (-a) := by
  intro p s
  simp only [mul_neg, neg_mul, map_neg, ha p s, neg_zero]

theorem contextZero_mul_left {a : Words Letter} (ha : contextZero a) (b : Words Letter) :
    contextZero (b*a) := by
  apply words_induction (fun b => contextZero (b*a)) (by simp [contextZero])
    (fun x y hx hy => by rw [add_mul]; exact contextZero_add hx hy)
    (fun c x hx => by rw [smul_mul_assoc]; exact contextZero_smul c hx) _ b
  intro w p s
  rw [← mul_assoc, monomial_mul]
  exact ha _ _

theorem contextZero_mul_right {a : Words Letter} (ha : contextZero a) (b : Words Letter) :
    contextZero (a*b) := by
  apply words_induction (fun b => contextZero (a*b)) (by simp [contextZero])
    (fun x y hx hy => by rw [mul_add]; exact contextZero_add hx hy)
    (fun c x hx => by rw [mul_smul_comm]; exact contextZero_smul c hx) _ b
  intro w p s
  rw [← mul_assoc (monomial p) a, mul_assoc, monomial_mul]
  exact ha _ _

noncomputable def ambientWord : AmbientFree →ₗ⁅ℝ⁆ Words Letter :=
  FreeLieAlgebra.lift ℝ (fun
    | Sum.inl i => monomial [d i]
    | Sum.inr i => monomial [e i])

@[simp] theorem ambientWord_D (i : PNat) : ambientWord (D i) = monomial [d i] :=
  FreeLieAlgebra.lift_of_apply _ _

@[simp] theorem ambientWord_E (i : PNat) : ambientWord (E i) = monomial [e i] :=
  FreeLieAlgebra.lift_of_apply _ _

def ambientWordIdeal : LieIdeal ℝ AmbientFree where
  carrier := {x | contextZero (ambientWord x)}
  zero_mem' := by simp [contextZero]
  add_mem' := by intro a b ha hb; change contextZero (ambientWord (a + b)); rw [map_add]; exact contextZero_add ha hb
  smul_mem' := by intro c a ha; change contextZero (ambientWord (c • a)); rw [map_smul]; exact contextZero_smul c ha
  lie_mem := by
    intro a b hb
    change contextZero (ambientWord ⁅a,b⁆)
    rw [LieHom.map_lie, Ring.lie_def, sub_eq_add_neg]
    exact contextZero_add (contextZero_mul_left hb _) (contextZero_neg (contextZero_mul_right hb _))

theorem normalize_bracket (p s : Word) (x y : Letter) :
    normalize (monomial p * ⁅monomial [x], monomial [y]⁆ * monomial s) =
      normWord (p ++ x :: y :: s) - normWord (p ++ y :: x :: s) := by
  simp only [Ring.lie_def, mul_sub, sub_mul, map_sub, monomial_mul, normalize_monomial,
    List.append_assoc, List.cons_append, List.nil_append]

theorem ideal_le_wordIdeal : ambientIdeal ≤ ambientWordIdeal := by
  apply LieSubmodule.lieSpan_le.mpr
  rintro x (⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩)
  · change contextZero (ambientWord ⁅D i,D j⁆)
    rw [LieHom.map_lie, ambientWord_D, ambientWord_D]
    intro p s
    rw [normalize_bracket]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [normWord_dd p s h, sub_self]
    · rw [sub_self]
    · rw [normWord_dd p s h, sub_self]
  · change contextZero (ambientWord ⁅E i,E j⁆)
    rw [LieHom.map_lie, ambientWord_E, ambientWord_E]
    intro p s
    rw [normalize_bracket]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [normWord_ee p s h, sub_self]
    · rw [sub_self]
    · rw [normWord_ee p s h, sub_self]
  · change contextZero (ambientWord (⁅D i,E j⁆ - ⁅D j,E i⁆))
    rw [map_sub, LieHom.map_lie, LieHom.map_lie, ambientWord_D, ambientWord_D,
      ambientWord_E, ambientWord_E]
    intro p s
    rw [mul_sub, sub_mul, map_sub, normalize_bracket, normalize_bracket]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [normWord_ed p s h]; abel
    · rw [sub_self]
    · rw [normWord_ed p s h]; abel

theorem ambientWord_norm_of_mem {z : AmbientFree} (hz : z ∈ ambientIdeal) :
    normalize (ambientWord z) = 0 := by
  have h : contextZero (ambientWord z) := ideal_le_wordIdeal hz
  have hempty : monomial ([] : Word) = 1 := rfl
  simpa only [hempty, one_mul, mul_one] using h [] []

end Mo464808
namespace Mo464808

open scoped BigOperators

/-- Track the D/E type pattern by a binary numeral. Normalization preserves length and never increases this numeral. -/
def shape : Word → ℕ
  | [] => 0
  | a :: w => a.1.toNat * 2 ^ w.length + shape w

theorem shape_append (u v : Word) :
    shape (u ++ v) = shape u * 2 ^ v.length + shape v := by
  induction u with
  | nil => simp [shape]
  | cons a u ih =>
    simp only [List.cons_append, shape, List.length_append, Nat.pow_add, ih]
    ring

theorem shape_ed_lower (i j : PNat) (p s : Word) :
    shape (p ++ d i :: e j :: s) < shape (p ++ e j :: d i :: s) := by
  rw [shape_append, shape_append]
  simp only [shape, d, e, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add]
  have hs : 0 < 2 ^ s.length := by positivity
  simp only [List.length_cons, pow_succ]
  omega

theorem term_shape (p s : Word) {x y : Letter} {t : ℤ × Letter × Letter}
    (hxy : bad x y) (ht : t ∈ terms x y) :
    let u := p ++ t.2.1 :: t.2.2 :: s
    let v := p ++ x :: y :: s
    u.length = v.length ∧ shape u ≤ shape v := by
  refine ⟨by simp, ?_⟩
  obtain ⟨a, j⟩ := x
  obtain ⟨b, i⟩ := y
  cases a <;> cases b
  · simp [terms] at ht
    subst t
    simp [shape_append, shape]
  · exact (by simpa [bad] using hxy.2 : False).elim
  · simp [terms] at ht
    rcases ht with rfl | rfl | rfl
    · exact (shape_ed_lower i j p s).le
    · simpa [shape_append, shape, d, e] using (shape_ed_lower j i p s).le
    · simp [shape_append, shape, d, e]
  · simp [terms] at ht
    subst t
    simp [shape_append, shape]

def Supported (P : Word → Prop) (f : Words Letter) : Prop :=
  ∀ w, f.coeff (FreeMonoid.ofList w) ≠ 0 → P w

theorem supp_zero (P : Word → Prop) : Supported P 0 := by
  simp [Supported]

theorem supp_mono {P Q : Word → Prop} {f : Words Letter}
    (hf : Supported P f) (h : ∀ w, P w → Q w) : Supported Q f :=
  fun w hw => h w (hf w hw)

theorem supp_add {P : Word → Prop} {f g : Words Letter}
    (hf : Supported P f) (hg : Supported P g) : Supported P (f+g) := by
  intro w hw
  by_cases h : f.coeff (FreeMonoid.ofList w) = 0
  · apply hg
    simpa [MonoidAlgebra.coeff_add, h] using hw
  · exact hf w h

theorem supp_smul {S : Type} [SMulZeroClass S ℝ] {P : Word → Prop} {f : Words Letter}
    (hf : Supported P f) (c : S) : Supported P (c • f) := by
  intro w hw
  apply hf
  intro he
  exact hw (by simp [MonoidAlgebra.coeff_smul, he])

theorem supp_neg {P : Word → Prop} {f : Words Letter}
    (hf : Supported P f) : Supported P (-f) := by
  intro w hw
  apply hf
  simpa [MonoidAlgebra.coeff_neg] using hw

theorem monomial_coeff {X : Type} [DecidableEq X] (u v : List X) :
    (monomial u).coeff (FreeMonoid.ofList v) = if u = v then 1 else 0 := by
  classical
  simp [monomial, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem supp_monomial {P : Word → Prop} {w : Word} (h : P w) :
    Supported P (monomial w) := by
  intro v hv
  classical
  rw [monomial_coeff] at hv
  by_cases he : w = v
  · rwa [← he]
  · simp [he] at hv

theorem supp_sum {P : Word → Prop} {α : Type} (l : List α) (f : α → Words Letter)
    (h : ∀ a ∈ l, Supported P (f a)) : Supported P (l.map f).sum := by
  induction l with
  | nil => exact supp_zero P
  | cons a l ih =>
    apply supp_add (h a (by simp))
    apply ih
    intro b hb
    exact h b (List.mem_cons_of_mem _ hb)

theorem supp_multiply {P Q : Word → Prop} {f g : Words Letter}
    (hf : Supported P f) (hg : Supported Q g) :
    Supported (fun w => ∃ u v, w = u ++ v ∧ P u ∧ Q v) (f*g) := by
  classical
  intro w hw
  by_contra! H
  apply hw
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro v hv
  rw [if_neg]
  intro he
  have hp := hf (FreeMonoid.toList u) (by simpa using Finsupp.mem_support_iff.mp hu)
  have hq := hg (FreeMonoid.toList v) (by simpa using Finsupp.mem_support_iff.mp hv)
  apply H (FreeMonoid.toList u) (FreeMonoid.toList v) _ hp hq
  simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList he.symm

def AtMost (u : Word) (v : Word) : Prop := v.length = u.length ∧ shape v ≤ shape u
def Below (u : Word) (v : Word) : Prop := v.length = u.length ∧ shape v < shape u

theorem normWord_supported (w : Word) : Supported (AtMost w) (normWord w) := by
  induction w using wordLt_wf.induction with
  | h w ih =>
    by_cases he : Nonempty (Redex w)
    · let r := Classical.choice he
      have hr := normWord_rule r
      rw [hr]
      apply supp_sum
      intro t ht
      have hu : wordLt (r.pre ++ t.2.1 :: t.2.2 :: r.post) w :=
        Eq.mpr (congrArg (wordLt _) r.eq_word) (term_lt _ _ r.is_bad ht)
      have hs := term_shape r.pre r.post r.is_bad ht
      have hs' : AtMost w (r.pre ++ t.2.1 :: t.2.2 :: r.post) :=
        Eq.mpr (congrArg (fun v => AtMost v _) r.eq_word) hs
      exact supp_smul (supp_mono (ih _ hu) (fun v hv =>
        ⟨hv.1.trans hs'.1, hv.2.trans hs'.2⟩)) _
    · rw [normWord_normal _ he]
      exact supp_monomial ⟨rfl, le_rfl⟩

theorem wordLinear_apply {X M : Type} [AddCommMonoid M] [Module ℝ M]
    (f : List X → M) (p : Words X) :
    wordLinear f p = p.coeff.sum (fun a c => c • f (FreeMonoid.toList a)) := rfl

theorem norm_preserve_below {w : Word} {p : Words Letter} (hp : Supported (Below w) p) :
    Supported (Below w) (normalize p) := by
  classical
  change Supported (Below w) (wordLinear normWord p)
  rw [wordLinear_apply, Finsupp.sum]
  apply Finset.sum_induction _ (Supported (Below w)) (fun _ _ => supp_add) (supp_zero _)
  intro u hu
  have h := hp (FreeMonoid.toList u) (by simpa using Finsupp.mem_support_iff.mp hu)
  exact supp_smul (supp_mono (normWord_supported _) (fun v hv =>
    ⟨hv.1.trans h.1, hv.2.trans_lt h.2⟩)) _

def Leading (p : Words Letter) (w : Word) (c : ℝ) : Prop :=
  ∃ tail, p = c • monomial w + tail ∧ Supported (Below w) tail

theorem leading_monomial (w : Word) : Leading (monomial w) w 1 :=
  ⟨0, by simp, supp_zero _⟩

theorem leading_smul {p : Words Letter} {w : Word} {c : ℝ}
    (hp : Leading p w c) (a : ℝ) : Leading (a • p) w (a*c) := by
  obtain ⟨t, hp, ht⟩ := hp
  exact ⟨a • t, by rw [hp, smul_add, smul_smul], supp_smul ht _⟩

theorem leading_sub {p q : Words Letter} {w : Word} {c : ℝ}
    (hp : Leading p w c) (hq : Supported (Below w) q) : Leading (p-q) w c := by
  obtain ⟨t, hp, ht⟩ := hp
  refine ⟨t-q, by rw [hp, add_sub_assoc], ?_⟩
  rw [sub_eq_add_neg]
  exact supp_add ht (supp_neg hq)

theorem leading_supported {p : Words Letter} {w : Word} {c : ℝ} (h : Leading p w c) :
    Supported (AtMost w) p := by
  obtain ⟨t, rfl, ht⟩ := h
  apply supp_add (supp_smul (supp_monomial (P := AtMost w) (w := w) ⟨rfl, le_rfl⟩) c)
  exact supp_mono ht (fun _ h => ⟨h.1, h.2.le⟩)

theorem lead_prod_below_left {u v a b : Word}
    (ha : Below u a) (hb : AtMost v b) : Below (u ++ v) (a ++ b) := by
  obtain ⟨hal, has⟩ := ha
  obtain ⟨hbl, hbs⟩ := hb
  refine ⟨by simp [hal, hbl], ?_⟩
  rw [shape_append, shape_append, hbl]
  exact Nat.add_lt_add_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right has (by positivity)) hbs

theorem lead_prod_below_right {u v a b : Word}
    (ha : AtMost u a) (hb : Below v b) : Below (u ++ v) (a ++ b) := by
  obtain ⟨hal, has⟩ := ha
  obtain ⟨hbl, hbs⟩ := hb
  refine ⟨by simp [hal, hbl], ?_⟩
  rw [shape_append, shape_append, hbl]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ has) hbs

theorem leading_mul {p q : Words Letter} {u v : Word} {c d₀ : ℝ}
    (hp : Leading p u c) (hq : Leading q v d₀) : Leading (p*q) (u ++ v) (c*d₀) := by
  have hs := leading_supported hq
  obtain ⟨r, hpr, hr⟩ := hp
  obtain ⟨t, hqt, ht⟩ := hq
  refine ⟨(c • monomial u)*t + r*q, ?_, ?_⟩
  · rw [hpr, add_mul]
    conv_lhs => left; rw [hqt, mul_add, smul_mul_assoc, mul_smul_comm, monomial_mul, smul_smul]
    rw [add_assoc]
  · apply supp_add
    · apply supp_mono (Q := Below (u ++ v)) (supp_multiply (supp_smul (supp_monomial (P := AtMost u) ⟨rfl, le_rfl⟩) c) ht)
      rintro _ ⟨a,b,rfl,ha,hb⟩
      exact lead_prod_below_right ha hb
    · apply supp_mono (Q := Below (u ++ v)) (supp_multiply hr hs)
      rintro _ ⟨a,b,rfl,ha,hb⟩
      exact lead_prod_below_left ha hb

theorem leading_norm {p : Words Letter} {w : Word} {c : ℝ} (hp : Leading p w c)
    (hw : ¬ Nonempty (Redex w)) : Leading (normalize p) w c := by
  obtain ⟨t, hp, ht⟩ := hp
  exact ⟨normalize t, by rw [hp, map_add, map_smul, normalize_monomial, normWord_normal _ hw],
    norm_preserve_below ht⟩

end Mo464808
namespace Mo464808

open OMA.S_mo_464808
open scoped Ring

/-- Each sorted list has a normal representative with all E letters before its unique D letter. -/
theorem big_nonempty (g : Big) : g.val ≠ [] := by
  intro h
  have hg := g.property.1
  simp [h] at hg

def beforePivot (g : Big) : List PNat := g.val.dropLast
def pivot (g : Big) : PNat := g.val.getLast (big_nonempty g)

theorem big_split (g : Big) : beforePivot g ++ [pivot g] = g.val :=
  List.dropLast_append_getLast (big_nonempty g)

theorem prefix_nonempty (g : Big) : beforePivot g ≠ [] := by
  intro h
  have hh := big_split g
  have hn := g.property.1
  rw [h] at hh
  rw [← hh] at hn
  simp at hn

def block (g : Big) : Word := (beforePivot g).map e ++ [d (pivot g)]

def blocks : List Big → Word
  | [] => []
  | g :: gs => block g ++ blocks gs

def decode : Word → List (List PNat)
  | [] => []
  | (false, i) :: w => [i] :: decode w
  | (true, i) :: w =>
    match decode w with
    | [] => [[i]]
    | l :: ls => (i :: l) :: ls

theorem decode_block (xs : List PNat) (i : PNat) (w : Word) :
    decode (xs.map e ++ d i :: w) = (xs ++ [i]) :: decode w := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.map_cons, List.cons_append, e, decode, ih]

theorem decode_blocks (gs : List Big) : decode (blocks gs) = gs.map Subtype.val := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [blocks, block, List.append_assoc, List.singleton_append, decode_block, big_split, ih,
      List.map_cons]

theorem blocks_injective : Function.Injective blocks := by
  intro u v h
  have he : u.map Subtype.val = v.map Subtype.val := by simpa only [decode_blocks] using congrArg decode h
  exact List.map_injective_iff.mpr Subtype.val_injective he

def Good : Word → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => ¬ bad a b ∧ Good (b :: w)

theorem Good.tail {a : Letter} {w : Word} (h : Good (a :: w)) : Good w := by
  cases w with
  | nil => trivial
  | cons _ _ => exact h.2

theorem good_normal {w : Word} (h : Good w) : ¬ Nonempty (Redex w) := by
  rintro ⟨⟨p, a, b, s, rfl, hb⟩⟩
  induction p with
  | nil => exact h.1 hb
  | cons y p ih => exact ih h.tail

def EHead : Word → Prop
  | [] => True
  | a :: _ => a.1 = true

theorem good_block (xs : List PNat) (i : PNat) (w : Word)
    (h : (xs ++ [i]).Pairwise (· ≤ ·)) (hw : Good w) (he : EHead w) :
    Good (xs.map e ++ d i :: w) := by
  induction xs with
  | nil =>
    cases w with
    | nil => trivial
    | cons a w =>
      constructor
      · rintro ⟨_, hb⟩
        have he' : a.1 = true := he
        simp [d, he'] at hb
      · exact hw
  | cons a xs ih =>
    have h₁ := (List.pairwise_cons.mp h).1
    have h₂ := ih (List.pairwise_cons.mp h).2
    cases xs with
    | nil =>
      refine ⟨?_, h₂⟩
      exact fun hb => (not_lt_of_ge (h₁ i (by simp))) hb.1
    | cons b xs =>
      refine ⟨?_, h₂⟩
      exact fun hb => (not_lt_of_ge (h₁ b (by simp))) hb.1

theorem blocks_good (gs : List Big) : Good (blocks gs) ∧ EHead (blocks gs) := by
  induction gs with
  | nil => exact ⟨trivial, trivial⟩
  | cons g gs ih =>
    refine ⟨?_, ?_⟩
    · change Good (((beforePivot g).map e ++ [d (pivot g)]) ++ blocks gs)
      rw [List.append_assoc]
      apply good_block _ _ _ _ ih.1 ih.2
      rw [big_split]
      exact g.property.2
    · change EHead (((beforePivot g).map e ++ [d (pivot g)]) ++ blocks gs)
      have h := prefix_nonempty g
      rcases hp : beforePivot g with _ | ⟨i, xs⟩
      · exact (h hp).elim
      · rfl

theorem blocks_length_ne_one (gs : List Big) : (blocks gs).length ≠ 1 := by
  cases gs with
  | nil => simp [blocks]
  | cons g gs =>
    have hl := g.property.1
    rw [← big_split g] at hl
    simp only [List.length_append, List.length_singleton, List.length_map, blocks, block] at *
    omega

def adjointChain {L : Type} [LieRing L] (family : PNat → L) (x : L) : List PNat → L
  | [] => x
  | i :: l => ⁅family i, adjointChain family x l⁆

theorem map_chain {L M : Type} [LieRing L] [LieRing M] [LieAlgebra ℝ L] [LieAlgebra ℝ M]
    (f : L →ₗ⁅ℝ⁆ M) (family : PNat → L) (x : L) (l : List PNat) :
    f (adjointChain family x l) =
      adjointChain (fun i => f (family i)) (f x) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [adjointChain, LieHom.map_lie, ih, adjointChain]

theorem shape_block (l : List PNat) (i : PNat) :
    shape (l.map e ++ [d i]) + 2 = 2 ^ (l.map e ++ [d i]).length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.cons_append, shape, e, Bool.toNat_true, one_mul,
      List.length_cons, pow_succ]
    omega

theorem right_of_block {l : List PNat} {i : PNat} {u : Word}
    (hu : AtMost (l.map e ++ [d i]) u) (j : PNat) :
    Below (e j :: l.map e ++ [d i]) (u ++ [e j]) := by
  obtain ⟨hl, hs⟩ := hu
  refine ⟨by simp [hl, List.length_map], ?_⟩
  have he := shape_block l i
  change shape (u ++ [e j]) < shape (e j :: (l.map e ++ [d i]))
  rw [shape_append]
  simp only [List.length_singleton, pow_one, shape, e, Bool.toNat_true, one_mul,
    List.length_nil, pow_zero, add_zero]
  omega

theorem chain_leading (xs : List PNat) (i : PNat) :
    Leading (adjointChain (fun j => monomial [e j]) (monomial [d i]) xs)
      (xs.map e ++ [d i]) 1 := by
  induction xs with
  | nil => exact leading_monomial _
  | cons j xs ih =>
    have h₁ := leading_mul (leading_monomial [e j]) ih
    simp only [one_mul, List.singleton_append] at h₁
    have h₂ : Supported (Below (e j :: xs.map e ++ [d i]))
        (adjointChain (fun j => monomial [e j]) (monomial [d i]) xs * monomial [e j]) := by
      apply supp_mono (Q := Below (e j :: xs.map e ++ [d i])) (supp_multiply (leading_supported ih)
        (supp_monomial (P := fun w => w = [e j]) rfl))
      rintro _ ⟨u, _, rfl, hu, rfl⟩
      exact right_of_block hu j
    change Leading (⁅monomial [e j], adjointChain (fun j => monomial [e j]) (monomial [d i]) xs⁆)
      (e j :: xs.map e ++ [d i]) 1
    rw [Ring.lie_def]
    exact leading_sub h₁ h₂

noncomputable def evaluation (g : Big) : Words Letter :=
  -adjointChain (fun j => monomial [e j]) (monomial [d (pivot g)]) (beforePivot g)

theorem evaluation_leading (g : Big) : Leading (evaluation g) (block g) (-1) := by
  simpa [evaluation, block] using leading_smul (chain_leading (beforePivot g) (pivot g)) (-1)

noncomputable def tensorEval : Words Big →ₐ[ℝ] Words Letter :=
  (MonoidAlgebra.lift ℝ _ _) (FreeMonoid.lift evaluation)

theorem tensorEval_of (g : Big) : tensorEval (monomial [g]) = evaluation g := by
  change tensorEval ((MonoidAlgebra.of ℝ (FreeMonoid Big)) (FreeMonoid.of g)) = _
  rw [tensorEval, MonoidAlgebra.lift_of, FreeMonoid.lift_apply]
  simp

theorem tensorEval_monomial (gs : List Big) :
    Leading (tensorEval (monomial gs)) (blocks gs) ((-1 : ℝ) ^ gs.length) := by
  induction gs with
  | nil =>
    change Leading (tensorEval 1) [] ((-1 : ℝ) ^ 0)
    rw [map_one, pow_zero]
    exact leading_monomial _
  | cons g gs ih =>
    rw [← show [g] ++ gs = g :: gs from rfl, ← monomial_mul, map_mul, tensorEval_of]
    simp only [List.singleton_append, List.length_cons, blocks, pow_succ, mul_comm _ (-1 : ℝ)]
    exact leading_mul (evaluation_leading g) ih

noncomputable def normalizedTensor : Words Big →ₗ[ℝ] Words Letter :=
  normalize.comp tensorEval.toLinearMap

theorem normalizedTensor_leading (gs : List Big) :
    Leading (normalizedTensor (monomial gs)) (blocks gs) ((-1 : ℝ) ^ gs.length) :=
  leading_norm (tensorEval_monomial gs) (good_normal (blocks_good gs).1)

end Mo464808
namespace Mo464808

open OMA.S_mo_464808
open scoped Ring

/-- Compare the quotient maps with normalization and use the coefficient at a maximal type pattern. -/
noncomputable def ambientNormal : Ambient →ₗ[ℝ] Words Letter :=
  ambientIdeal.toSubmodule.liftQ (normalize.comp ambientWord.toLinearMap)
    (fun _ hx => ambientWord_norm_of_mem hx)

theorem ambientNormal_q (x : AmbientFree) : ambientNormal (q x) = normalize (ambientWord x) :=
  rfl

theorem outSub_ef (i j : PNat) :
    outSub (ef i j) = q ⁅D i, E j⁆ :=
  subst_F _ _

theorem outSub_ee (i : PNat) : outSub (ee i) = q (E i) :=
  subst_ε _

theorem outSub_yList (xs : List PNat) (i : PNat) (hxs : xs ≠ []) :
    outSub (yList (xs ++ [i])) =
      -adjointChain (fun j => q (E j)) (q (D i)) xs := by
  induction xs with
  | nil => exact (hxs rfl).elim
  | cons j xs ih =>
    cases xs with
    | nil =>
      change outSub (ef j i) = -⁅q (E j), q (D i)⁆
      rw [outSub_ef, ambient_symm, LieHom.map_lie, lie_skew]
    | cons k xs =>
      rw [List.cons_append, yList_cons _ (by simp), LieHom.map_lie, outSub_ee,
        ih (List.cons_ne_nil _ _), adjointChain, lie_neg]
      rfl

noncomputable def yFree : FreeLieAlgebra ℝ Big →ₗ⁅ℝ⁆ AmbientFree :=
  FreeLieAlgebra.lift ℝ (fun g : Big => -adjointChain E (D (pivot g)) (beforePivot g))

theorem yFree_of (g : Big) :
    yFree (FreeLieAlgebra.of ℝ g) = -adjointChain E (D (pivot g)) (beforePivot g) :=
  FreeLieAlgebra.lift_of_apply _ _

theorem ambientWord_yFree_eq : ambientWord.comp yFree = tensorEval.toLieHom.comp freeToWords := by
  apply FreeLieAlgebra.hom_ext
  intro g
  change ambientWord (yFree (FreeLieAlgebra.of ℝ g)) = tensorEval (freeToWords (FreeLieAlgebra.of ℝ g))
  rw [yFree_of, map_neg, map_chain, ambientWord_D, freeToWords_of, tensorEval_of]
  simp only [ambientWord_E, evaluation]

theorem outSub_yLift_eq : outSub.comp yLift = q.comp yFree := by
  apply FreeLieAlgebra.hom_ext
  intro g
  change outSub (yLift (FreeLieAlgebra.of ℝ g)) = q (yFree (FreeLieAlgebra.of ℝ g))
  rw [yLift_of, yFree_of, map_neg, map_chain, ← big_split g]
  exact outSub_yList _ _ (prefix_nonempty g)

theorem norm_yLift (b : FreeLieAlgebra ℝ Big) :
    ambientNormal (outSub (yLift b)) = normalizedTensor (freeToWords b) := by
  have h₁ : outSub (yLift b) = q (yFree b) := DFunLike.congr_fun outSub_yLift_eq b
  have h₂ : ambientWord (yFree b) = tensorEval (freeToWords b) :=
    DFunLike.congr_fun ambientWord_yFree_eq b
  rw [h₁, ambientNormal_q, h₂]
  rfl

noncomputable def eWords : (PNat →₀ ℝ) →ₗ[ℝ] Words Letter :=
  Finsupp.linearCombination ℝ (fun i => monomial [e i])

theorem norm_eLinear (a : PNat →₀ ℝ) : ambientNormal (outSub (eLinear a)) = eWords a := by
  apply Finsupp.induction_linear
    (motive := fun a => ambientNormal (outSub (eLinear a)) = eWords a) a
  · simp
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro i c
    change ambientNormal (outSub ((Finsupp.linearCombination ℝ ee) (Finsupp.single i c))) =
      (Finsupp.linearCombination ℝ (fun j => monomial [e j])) (Finsupp.single i c)
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul, map_smul, outSub_ee, ambientNormal_q, ambientWord_E, normalize_monomial,
      normWord_normal _ (good_normal (show Good [e i] from trivial))]

noncomputable def extractCoeff {X : Type} (w : List X) : Words X →ₗ[ℝ] ℝ where
  toFun p := p.coeff (FreeMonoid.ofList w)
  map_add' p q := Finsupp.add_apply p.coeff q.coeff _
  map_smul' c p := Finsupp.smul_apply c p.coeff _

theorem extractCoeff_monomial {X : Type} [DecidableEq X] (u v : List X) :
    extractCoeff v (monomial u) = if u = v then 1 else 0 :=
  monomial_coeff u v

theorem eWords_extract (a : PNat →₀ ℝ) (w : Word) :
    extractCoeff w (eWords a) = a.sum (fun i c => c * (if [e i] = w then 1 else 0)) := by
  change extractCoeff w (Finsupp.linearCombination ℝ _ a) = _
  rw [Finsupp.linearCombination_apply]
  simp [Finsupp.sum, extractCoeff_monomial, smul_eq_mul]

theorem eWords_on_blocks (a : PNat →₀ ℝ) (gs : List Big) :
    extractCoeff (blocks gs) (eWords a) = 0 := by
  rw [eWords_extract, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i _
  have h : [e i] ≠ blocks gs := by
    intro he
    exact blocks_length_ne_one gs (congrArg List.length he.symm)
  rw [if_neg h, mul_zero]

theorem eWords_on_e (a : PNat →₀ ℝ) (i : PNat) : extractCoeff [e i] (eWords a) = a i := by
  rw [eWords_extract, Finsupp.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : [e j] ≠ [e i] := by
      intro h
      exact hj (congrArg Prod.snd (List.cons.inj h).1)
    simp [h]
  · intro _
    simp

theorem normalizedTensor_as_words (p : Words Big) :
    normalizedTensor p = wordLinear (fun w => normalizedTensor (monomial w)) p := by
  apply words_induction (fun p =>
    normalizedTensor p = wordLinear (fun w => normalizedTensor (monomial w)) p)
    (by simp) (by intro p q hp hq; simp [hp, hq])
    (by intro c p hp; simp [hp]) _ p
  intro w
  rw [wordLinear_monomial]

theorem coeff_leading {f : Words Letter} {u v : Word} {c : ℝ}
    (hf : Leading f u c) (h : ¬ Below u v) :
    extractCoeff v f = if u = v then c else 0 := by
  obtain ⟨t, rfl, ht⟩ := hf
  have ht' : extractCoeff v t = 0 := not_not.mp (fun hn => h (ht v hn))
  rw [map_add, map_smul, ht', add_zero, extractCoeff_monomial]
  split <;> simp

theorem normalizedTensor_separates (a : PNat →₀ ℝ) (p : Words Big)
    (h : eWords a + normalizedTensor p = 0) : p = 0 := by
  classical
  by_contra hp
  have hne : p.coeff.support.Nonempty := by
    by_contra hn
    exact hp (MonoidAlgebra.ext (by simpa using (Finset.not_nonempty_iff_eq_empty.mp hn)))
  obtain ⟨u, hu, hmax⟩ :=
    Finset.exists_max_image p.coeff.support (fun w => shape (blocks (FreeMonoid.toList w))) hne
  let v := blocks (FreeMonoid.toList u)
  have coeff_at :
      extractCoeff v (normalizedTensor p) =
      p.coeff u * ((-1 : ℝ) ^ (FreeMonoid.toList u).length) := by
    rw [normalizedTensor_as_words, wordLinear_apply]
    simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    change p.coeff.sum (fun w c => c * extractCoeff v (normalizedTensor (monomial (FreeMonoid.toList w)))) = _
    rw [Finsupp.sum_eq_single u]
    · have hc := coeff_leading (normalizedTensor_leading (FreeMonoid.toList u))
        (v := v) (by intro h; exact lt_irrefl _ h.2)
      rw [hc, if_pos rfl]
    · intro w hw hwu
      have hwshape := hmax w (Finsupp.mem_support_iff.mpr hw)
      have hc := coeff_leading (normalizedTensor_leading (FreeMonoid.toList w))
        (v := v) (by intro hh; exact (not_lt_of_ge hwshape) hh.2)
      have hv : blocks (FreeMonoid.toList w) ≠ v := by
        intro he
        exact hwu (FreeMonoid.toList.injective (blocks_injective he))
      rw [hc, if_neg hv, mul_zero]
    · intro _
      simp
  have hz := congrArg (extractCoeff v) h
  rw [map_add, eWords_on_blocks, coeff_at, zero_add, map_zero] at hz
  exact (mul_ne_zero (Finsupp.mem_support_iff.mp hu) (pow_ne_zero _ (by norm_num))) hz

theorem ker_le_proposed : substitution.ker ≤ relIdeal := by
  intro x hx
  obtain ⟨a, b, hab⟩ := source_decompose x
  have hv : outSub (quotientHom relIdeal x) = 0 := LieHom.mem_ker.mp hx
  rw [hab, map_add] at hv
  have hn : eWords a + normalizedTensor (freeToWords b) = 0 := by
    have h := congrArg ambientNormal hv
    rw [map_add, norm_eLinear, norm_yLift, map_zero] at h
    exact h
  have hb : b = 0 := freeToWords_injective Big (by
    rw [map_zero]
    exact normalizedTensor_separates a _ hn)
  rw [hb, map_zero, map_zero, add_zero] at hn
  have ha : a = 0 := by
    ext i
    have h := congrArg (extractCoeff [e i]) hn
    rw [eWords_on_e, map_zero] at h
    exact h
  apply (quotientHom_eq_zero relIdeal).mp
  rw [hab, ha, hb, map_zero, map_zero, add_zero]

end Mo464808

theorem OMA.solution : type_of% @OMA.S_mo_464808.main := by
  exact le_antisymm Mo464808.proposed_le_ker Mo464808.ker_le_proposed

