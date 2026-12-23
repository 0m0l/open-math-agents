import OMAStatements.S_mo_71573
import Mathlib

-- Problem: mo-71573
-- Upstream: https://mathoverflow.net/questions/71573
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P71573
open OMA.S_mo_71573

theorem zad (K : OrderedField) (a : K.F) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem mz (K : OrderedField) (a : K.F) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun z => K.add z (K.neg (K.mul a K.zero))) h
  simp only [K.add_assoc, K.add_neg, zad] at h2
  exact h2

instance i0 (K : OrderedField) : Zero K.F := ⟨K.zero⟩
instance i1 (K : OrderedField) : Add K.F := ⟨K.add⟩
instance i2 (K : OrderedField) : Neg K.F := ⟨K.neg⟩

open Classical in
noncomputable instance fld (K : OrderedField) : Field K.F where
  zero := K.zero
  one := K.one
  add := K.add
  neg := K.neg
  mul := K.mul
  inv := fun a => if a = K.zero then K.zero else K.inv a
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_zero := zad K
  neg_add_cancel := fun a => (K.add_comm _ _).trans (K.add_neg a)
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.one_mul
  mul_one := fun a => (K.mul_comm _ _).trans (K.one_mul a)
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    change K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  zero_mul := fun a => (K.mul_comm _ _).trans (mz K a)
  mul_zero := mz K
  exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
  mul_inv_cancel := fun a ha => by
    change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
    have ha' : a ≠ K.zero := ha
    rw [if_neg ha']; exact K.mul_inv a ha'
  inv_zero := if_pos rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  nnqsmul := _
  qsmul := _

theorem hz (K : OrderedField) : K.zero = 0 := rfl
theorem ho (K : OrderedField) : K.one = 1 := rfl
theorem ha (K : OrderedField) (a b : K.F) : K.add a b = a + b := rfl
theorem hm (K : OrderedField) (a b : K.F) : K.mul a b = a * b := rfl
theorem hn (K : OrderedField) (a : K.F) : K.neg a = -a := rfl

theorem tri (K : OrderedField) (a b : K.F) : K.lt a b ∨ a = b ∨ K.lt b a := by
  rcases h : K.cmp a b with _ | _ | _
  · exact Or.inl ((K.cmp_lt a b).1 h)
  · exact Or.inr (Or.inl ((K.cmp_eq a b).1 h))
  · exact Or.inr (Or.inr ((K.cmp_gt a b).1 h))

noncomputable instance lo (K : OrderedField) : LinearOrder K.F where
  le a b := K.lt a b ∨ a = b
  lt := K.lt
  le_refl a := Or.inr rfl
  le_trans a b c := by
    rintro (h | rfl) (h' | rfl)
    · exact Or.inl (K.lt_trans _ _ _ h h')
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr rfl
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (h' | rfl)
      · exact K.lt_irrefl _ (K.lt_trans _ _ _ h h')
      · exact K.lt_irrefl _ h
    · rintro ⟨h | rfl, h'⟩
      · exact h
      · exact absurd (Or.inr rfl) h'
  le_antisymm a b := by
    rintro (h | rfl) (h' | h')
    · exact absurd (K.lt_trans _ _ _ h h') (K.lt_irrefl _)
    · exact h'.symm
    · rfl
    · rfl
  le_total a b := by
    rcases tri K a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

instance oam (K : OrderedField) : IsOrderedAddMonoid K.F where
  add_le_add_left := by
    intro a b h c
    have h' : K.lt a b ∨ a = b := h
    rcases h' with h' | rfl
    · have := K.add_lt_add_left a b c h'
      first
        | exact Or.inl this
        | (rw [K.add_comm c a, K.add_comm c b] at this
           exact Or.inl this)
    · exact le_refl _

instance zlo (K : OrderedField) : ZeroLEOneClass K.F where
  zero_le_one := by
    rcases tri K K.zero K.one with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have h1 : (1 : K.F) < 0 := h
      have h2 : (0 : K.F) < -1 := neg_pos.2 h1
      have h3 : (0 : K.F) < (-1) * (-1) := K.mul_pos _ _ h2 h2
      rw [neg_mul_neg, one_mul] at h3
      exact h3.le

instance sor (K : OrderedField) : IsStrictOrderedRing K.F :=
  IsStrictOrderedRing.of_mul_pos (fun a b h1 h2 => K.mul_pos a b h1 h2)

theorem fr (K : OrderedField) : IsFormallyReal K.zero K.one K.add K.neg K.mul := by
  have key : ∀ x : K.F, SumOfSquares K.zero K.add K.mul x → (0 : K.F) ≤ x := by
    intro x h
    induction h with
    | zero => exact le_refl _
    | add_sq s x _ ih => exact add_nonneg ih (mul_self_nonneg x)
  intro h
  have h1 : (0 : K.F) ≤ -1 := key _ h
  linarith

theorem frq (K : OrderedField) (t : K.F) (ht : K.lt K.zero t) :
    IsFormallyReal (qeZero K t) (qeOne K t) (qeAdd K t) (qeNeg K t) (qeMul K t) := by
  have ht' : (0 : K.F) < t := ht
  have key : ∀ x : QuadExt K t, SumOfSquares (qeZero K t) (qeAdd K t) (qeMul K t) x →
      (0 : K.F) ≤ x.1 := by
    intro x h
    induction h with
    | zero => exact le_refl _
    | add_sq s x _ ih =>
      exact add_nonneg ih (add_nonneg (mul_self_nonneg x.1)
        (mul_nonneg (mul_self_nonneg x.2) ht'.le))
  intro h
  have h1 : (0 : K.F) ≤ -1 := key _ h
  linarith

theorem nsneg (K : OrderedField) (d : K.F) (hd : d < 0) : IsNonSquare K d := by
  intro a h
  have h' : a * a = d := h
  nlinarith [mul_self_nonneg a]

theorem quad (K : OrderedField) (d : K.F) (hd : IsNonSquare K d) : IsQuadField K d := by
  have hd' : ∀ a : K.F, a * a ≠ d := hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, e⟩ ⟨f, g⟩
    exact Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _)
  · rintro ⟨a, b⟩ ⟨c, e⟩
    simp only [qeAdd, ha]
    exact Prod.ext (add_comm _ _) (add_comm _ _)
  · rintro ⟨a, b⟩
    exact Prod.ext (zero_add (M := K.F) _) (zero_add (M := K.F) _)
  · rintro ⟨a, b⟩
    exact Prod.ext (add_neg_cancel (G := K.F) _) (add_neg_cancel (G := K.F) _)
  · rintro ⟨a, b⟩ ⟨c, e⟩ ⟨f, g⟩
    simp only [qeMul, ha, hm]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · rintro ⟨a, b⟩ ⟨c, e⟩
    simp only [qeMul, ha, hm]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · rintro ⟨a, b⟩
    simp only [qeMul, qeOne, ha, hm, hz, ho]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · rintro ⟨a, b⟩ ⟨c, e⟩ ⟨f, g⟩
    simp only [qeMul, qeAdd, ha, hm]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · intro h
    exact K.zero_ne_one (congrArg Prod.fst h)
  · rintro ⟨a, b⟩ hx
    have hN : a * a - b * b * d ≠ 0 := by
      intro h
      by_cases hb : b = 0
      · subst hb
        have : a = 0 := by simpa using h
        subst this
        exact hx rfl
      · apply hd' (a / b)
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hb hb)]
        linear_combination h
    refine ⟨(a / (a * a - b * b * d), -b / (a * a - b * b * d)), ?_⟩
    simp only [qeMul, qeOne, ha, hm, hz, ho]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · have : a * (a / (a * a - b * b * d)) + b * (-b / (a * a - b * b * d)) * d =
        (a * a - b * b * d) / (a * a - b * b * d) := by ring
      rw [this, div_self hN]
    · ring

theorem conjAut (K : OrderedField) (d : K.F) : IsQuadKAut K d (qeConj K d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Prod.ext rfl (neg_zero (G := K.F))
  · rintro ⟨a, b⟩ ⟨c, e⟩
    simp only [qeConj, qeAdd, ha, hn]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · rintro ⟨a, b⟩ ⟨c, e⟩
    simp only [qeConj, qeMul, ha, hn, hm]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · intro a
    exact Prod.ext rfl (neg_zero (G := K.F))

theorem auts (K : OrderedField) (d : K.F) (hd : IsNonSquare K d)
    (σ : QuadExt K d → QuadExt K d) (h : IsQuadKAut K d σ) :
    (∀ x, σ x = x) ∨ (∀ x, σ x = qeConj K d x) := by
  have hd' : ∀ a : K.F, a * a ≠ d := hd
  obtain ⟨_, h2, h3, h4⟩ := h
  obtain ⟨a, b, hu⟩ : ∃ a b : K.F, σ ((0 : K.F), (1 : K.F)) = (a, b) := ⟨_, _, rfl⟩
  have hsq : qeMul K d ((0 : K.F), (1 : K.F)) ((0 : K.F), (1 : K.F)) = qeEmbed K d d := by
    simp only [qeMul, qeEmbed, ha, hm, hz]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  have e := h3 ((0 : K.F), (1 : K.F)) ((0 : K.F), (1 : K.F))
  rw [hsq, h4, hu] at e
  have e1 : d = a * a + b * b * d := congrArg Prod.fst e
  have e2 : (0 : K.F) = a * b + b * a := congrArg Prod.snd e
  have hab : a * b = 0 := by linarith
  have hx : ∀ x y : K.F, σ (x, y) = (x + y * a, y * b) := by
    intro x y
    have : ((x, y) : K.F × K.F) =
        qeAdd K d (qeEmbed K d x) (qeMul K d (qeEmbed K d y) ((0 : K.F), (1 : K.F))) := by
      simp only [qeMul, qeAdd, qeEmbed, ha, hm, hz]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
    have k := h3 (qeEmbed K d y) ((0 : K.F), (1 : K.F))
    rw [h4, hu] at k
    refine (congrArg σ this).trans ((h2 _ _).trans ?_)
    rw [h4]
    refine (congrArg (qeAdd K d (qeEmbed K d x)) k).trans ?_
    simp only [qeMul, qeAdd, qeEmbed, ha, hm, hz]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  rcases mul_eq_zero.1 hab with h0 | h0
  · subst h0
    have hd0 : d ≠ 0 := fun h => hd' 0 (by rw [h]; ring)
    have hb : (b - 1) * (b + 1) = 0 := by
      apply mul_right_cancel₀ hd0
      linear_combination -e1
    rcases mul_eq_zero.1 hb with h1 | h1
    · left
      rintro ⟨x, y⟩
      have : b = 1 := by linarith
      rw [hx, this]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
    · right
      rintro ⟨x, y⟩
      have : b = -1 := by linarith
      rw [hx, this]
      simp only [qeConj, hn]
      refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · subst h0
    exact absurd (by linear_combination -e1) (hd' a)

theorem conjfix (K : OrderedField) (d : K.F) (x : QuadExt K d) :
    qeConj K d x = x ↔ x.2 = K.zero := by
  obtain ⟨a, b⟩ := x
  constructor
  · intro h
    have h1 : -b = b := congrArg Prod.snd h
    change b = 0
    linarith
  · intro h
    have h1 : b = 0 := h
    subst h1
    exact Prod.ext rfl (neg_zero (G := K.F))

/-- Build an ordered field from a field embedded in a linearly ordered one. -/
noncomputable def mkOF (L M : Type) [Field L] [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    (φ : L →+* M) : OrderedField where
  F := L
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun a => -a
  mul := (· * ·)
  inv := fun a => a⁻¹
  lt a b := φ a < φ b
  cmp a b := cmp (φ a) (φ b)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv := fun _ h => mul_inv_cancel₀ h
  lt_irrefl := fun _ => lt_irrefl _
  lt_trans := fun _ _ _ => lt_trans
  add_lt_add_left := fun a b c h => by simpa using h
  mul_pos := fun a b h1 h2 => by
    simp only [map_zero, map_mul] at *
    exact _root_.mul_pos h1 h2
  cmp_lt := fun _ _ => cmp_eq_lt_iff _ _
  cmp_eq := fun _ _ => (cmp_eq_eq_iff _ _).trans φ.injective.eq_iff
  cmp_gt := fun _ _ => cmp_eq_gt_iff _ _

noncomputable def toP (F : OrderedField) : List F.F → Polynomial F.F
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * toP F cs

theorem toP_zero (F : OrderedField) : ∀ p : List F.F, toP F p = 0 → allZeroCoeffs F p
  | [], _ => trivial
  | c :: cs, h => by
    have h' : Polynomial.C c + Polynomial.X * toP F cs = 0 := h
    have h0 : c = 0 := by
      have := congrArg (fun q => Polynomial.coeff q 0) h'
      simpa using this
    refine ⟨h0, toP_zero F cs ?_⟩
    subst h0
    simpa using h'

abbrev G (L : Type) := Filter.Germ ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) L

noncomputable def ev (L : Type) [Field L] : Polynomial L →+* G L :=
  (Filter.Germ.coeRingHom _).comp
    (RingHom.pi (fun n : ℕ => Polynomial.evalRingHom (n : L)))

theorem ev_apply (L : Type) [Field L] (p : Polynomial L) :
    ev L p = ((fun n : ℕ => p.eval (n : L) : ℕ → L) : G L) := rfl

theorem ev_inj (L : Type) [Field L] [CharZero L] : Function.Injective (ev L) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [ev_apply] at hp
  have h1 : ∀ᶠ n : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      p.eval (n : L) = 0 := Filter.Germ.coe_eq.1 hp
  have h2 : {n : ℕ | p.eval (n : L) = 0}.Infinite := by
    intro hf
    exact Filter.notMem_hyperfilter_of_finite hf h1
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (h2.image (Nat.cast_injective (R := L)).injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hn

theorem exK (F : OrderedField) : ∃ (K : OrderedField) (ι : F.F → K.F) (t : K.F),
    IsOrderedFieldEmbedding F K ι ∧ IsTranscendental F K ι t ∧ IsNonSquare K t ∧
    K.lt K.zero t := by
  let φ : RatFunc F.F →+* G F.F := IsFractionRing.lift (ev_inj F.F)
  have hφ : ∀ p : Polynomial F.F, φ (algebraMap _ (RatFunc F.F) p) = ev F.F p :=
    fun p => IsFractionRing.lift_algebraMap (ev_inj F.F) p
  refine ⟨mkOF (RatFunc F.F) (G F.F) φ,
    fun a => algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C a),
    algebraMap (Polynomial F.F) (RatFunc F.F) Polynomial.X, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C (0 : F.F)) = 0
    rw [Polynomial.C_0, map_zero]
  · change algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C (1 : F.F)) = 1
    rw [Polynomial.C_1, map_one]
  · intro a b
    change algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C (a + b)) =
      algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C a) +
      algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C b)
    rw [Polynomial.C_add, map_add]
  · intro a b
    change algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C (a * b)) =
      algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C a) *
      algebraMap (Polynomial F.F) (RatFunc F.F) (Polynomial.C b)
    rw [Polynomial.C_mul, map_mul]
  · intro a b hab
    have hab' : a < b := hab
    change φ (algebraMap _ _ _) < φ (algebraMap _ _ _)
    rw [hφ, hφ, ev_apply, ev_apply, Filter.Germ.coe_lt]
    simp [hab']
  · intro p hp
    apply toP_zero
    apply IsFractionRing.injective (Polynomial F.F) (RatFunc F.F)
    rw [map_zero]
    refine Eq.trans ?_ hp
    clear hp
    induction p with
    | nil => exact map_zero _
    | cons c cs ih =>
      change algebraMap (Polynomial F.F) (RatFunc F.F)
        (Polynomial.C c + Polynomial.X * toP F cs) = _
      rw [map_add, map_mul, ih]
      rfl
  · intro a h
    change RatFunc F.F at a
    have h' : a * a = (RatFunc.X : RatFunc F.F) := by
      rw [← RatFunc.algebraMap_X]; exact h
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact RatFunc.X_ne_zero (by rw [← h', mul_zero])
    have := congrArg RatFunc.intDegree h'
    rw [RatFunc.intDegree_mul ha0 ha0, RatFunc.intDegree_X] at this
    omega
  · change φ 0 < φ (algebraMap _ _ _)
    rw [map_zero, hφ]
    refine lt_of_le_of_ne ?_ ?_
    · rw [ev_apply]
      refine Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun n => ?_)
      simp
    · intro h
      exact Polynomial.X_ne_zero (ev_inj F.F (h.symm.trans (map_zero _).symm))

theorem nfr (K : OrderedField) (d s : K.F) (h : d + s * s = -1) :
    ¬ IsFormallyReal (qeZero K d) (qeOne K d) (qeAdd K d) (qeNeg K d) (qeMul K d) := by
  intro hf
  apply hf
  have h1 : SumOfSquares (qeZero K d) (qeAdd K d) (qeMul K d) _ :=
    SumOfSquares.add_sq _ ((s, 0) : K.F × K.F)
      (SumOfSquares.add_sq _ ((0, 1) : K.F × K.F) SumOfSquares.zero)
  convert h1 using 1
  simp only [qeMul, qeAdd, qeZero, qeNeg, qeOne, ha, hm, hz, hn, ho]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · linear_combination -h
  · ring

end OMA.P71573

open OMA.S_mo_71573 OMA.P71573 in
theorem OMA.solution : type_of% @OMA.S_mo_71573.main := by
  refine ⟨⟨mkOF ℚ ℚ (RingHom.id ℚ)⟩, fr, ?_, ?_, ?_⟩
  · intro K d hd
    refine ⟨quad K d hd, conjAut K d, ?_, ?_, conjfix K d, auts K d hd⟩
    · rintro ⟨a, b⟩
      exact Prod.ext rfl (neg_neg (G := K.F) b)
    · refine ⟨((0 : K.F), (1 : K.F)), fun h => ?_⟩
      exact one_ne_zero (α := K.F) ((conjfix K d _).1 h)
  · intro K
    refine ⟨nsneg K _ ?_, nfr K _ 0 ?_⟩
    · rw [hn, ho]; linarith [zero_lt_one (α := K.F)]
    · rw [hn, ho]; ring
  · intro F
    obtain ⟨K, ι, t, h1, h2, h3, h4⟩ := exK F
    refine ⟨K, ι, t, h1, h2, ⟨nsneg K _ ?_, nfr K _ t ?_, ?_⟩, h3, frq K t h4, ?_, ?_, ?_⟩
    · rw [hn, ho, ha, hm]; nlinarith [mul_self_nonneg t]
    · rw [hn, ho, ha, hm]; ring
    · intro x y h
      rw [ha, ha, hm, hm, ho, hz] at h
      nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    · intro x hx
      exact nsneg F x hx
    · intro y
      exact mul_self_eq_zero (M₀ := F.F)
    · intro s hs
      have hs' : (0 : F.F) < s := hs
      refine ⟨fun h => ?_, fun y => mul_self_eq_mul_self_iff (R := F.F)⟩
      rw [hn] at h
      linarith
