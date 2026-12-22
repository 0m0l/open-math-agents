import OMAStatements.S_mo_231679

-- Problem: mo-231679
-- Credit: @apullin
-- The word approximation follows the idea of Ershov and Jaikin-Zapirain,
-- Groups of positive weighted deficiency and their applications, Section 7
-- (https://arxiv.org/abs/1007.1489).
-- The dimension estimate is a filtered Golod-Shafarevich argument, as in
-- Ershov, Golod-Shafarevich groups: a survey, Section 2
-- (https://arxiv.org/abs/1206.0490).

namespace FrattiniTwo

open scoped BigOperators
open Function
open Module

noncomputable section

abbrev K := ZMod 2
abbrev W := FreeMonoid Bool
abbrev A := MonoidAlgebra K W

instance : DecidableEq W := fun a b =>
  decidable_of_iff (a.toList = b.toList) FreeMonoid.toList.injective.eq_iff

def len (w : W) := w.toList.length

def mono (w : W) : A := MonoidAlgebra.single w 1

def letter (i : Bool) : W := FreeMonoid.of i

def X (i : Bool) : A := mono (letter i)

@[simp] lemma len_one : len (1 : W) = 0 := rfl
@[simp] lemma len_letter (i : Bool) : len (letter i) = 1 := rfl
@[simp] lemma len_mul (v w : W) : len (v * w) = len v + len w := List.length_append
@[simp] lemma mono_one : mono 1 = 1 := rfl
@[simp] lemma mono_mul (v w : W) : mono v * mono w = mono (v * w) := by
  simp [mono]

def coeff (w : W) : A →ₗ[K] K :=
  (Finsupp.lapply w).comp (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] lemma coeff_mono (v w : W) : coeff v (mono w) = if w = v then 1 else 0 := by
  simp [coeff, mono, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma linear_mem (P : Submodule K A) {V : Type*} [AddCommGroup V] [Module K V]
    (Q : Submodule K V) (f : A →ₗ[K] V) (s : Set W)
    (hP : P = Submodule.span K (mono '' s)) (h : ∀ w ∈ s, f (mono w) ∈ Q) :
    P ≤ Q.comap f := by
  rw [hP, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

def depth (n : ℕ) : Submodule K A :=
  MonoidAlgebra.supported K K { w | n ≤ len w }

lemma depth_span (n : ℕ) : depth n = Submodule.span K (mono '' {w | n ≤ len w}) :=
  MonoidAlgebra.supported_eq_span_single _ _

lemma mem_depth {n : ℕ} {a : A} : a ∈ depth n ↔ ∀ w, len w < n → coeff w a = 0 := by
  rw [depth, MonoidAlgebra.mem_supported']
  simp only [Set.mem_ofPred_eq, not_le]
  rfl

lemma depth_mono {n : ℕ} {w : W} (hw : n ≤ len w) : mono w ∈ depth n :=
  (depth_span n).symm ▸ Submodule.subset_span (Set.mem_image_of_mem mono hw)

lemma depth_antitone : Antitone depth := by
  intro n m h
  exact MonoidAlgebra.supported_mono fun w hw => le_trans h hw

@[simp] lemma depth_zero : depth 0 = ⊤ := by
  ext a
  simp [mem_depth]

lemma mul_depth {n m : ℕ} {a b : A} (ha : a ∈ depth n) (hb : b ∈ depth m) :
    a * b ∈ depth (n + m) := by
  refine linear_mem (depth n) (depth (n+m)) ((LinearMap.mul K A).flip b) _
    (depth_span n) (fun v hv => ?_) ha
  change mono v * b ∈ depth (n + m)
  refine linear_mem (depth m) (depth (n+m)) (LinearMap.mul K A (mono v)) _
    (depth_span m) (fun w hw => ?_) hb
  change mono v * mono w ∈ depth (n + m)
  rw [mono_mul]
  apply depth_mono
  rw [len_mul]
  exact Nat.add_le_add hv hw

def level (n : ℕ) : Ideal A where
  carrier := depth n
  zero_mem' := (depth n).zero_mem
  add_mem' := (depth n).add_mem
  smul_mem' a b hb := by
    exact (Nat.zero_add n) ▸ mul_depth (n := 0) (by simp : a ∈ depth 0) hb

instance (n : ℕ) : (level n).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    exact (Nat.add_zero n) ▸ mul_depth ha (by simp : b ∈ depth 0)

lemma mem_level {n : ℕ} {a : A} : a ∈ level n ↔ a ∈ depth n := Iff.rfl

lemma level_antitone : Antitone level := depth_antitone

@[simp] lemma level_zero : level 0 = ⊤ := by
  ext a
  simp [mem_level]

def cst : A →ₗ[K] K := coeff 1

def cons (i : Bool) (w : W) : W := letter i * w

lemma cons_injective (i : Bool) : Injective (cons i) := by
  intro w v h
  apply FreeMonoid.toList.injective
  exact (List.cons.inj (congrArg FreeMonoid.toList h)).2

def tail (i : Bool) : A →ₗ[K] A :=
  (MonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    Finsupp.lcomapDomain (cons i) (cons_injective i) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp] lemma coeff_tail (i : Bool) (w : W) (a : A) :
    coeff w (tail i a) = coeff (cons i w) a := rfl

@[simp] lemma len_cons (i : Bool) (w : W) : len (cons i w) = len w + 1 := by
  simp [cons, Nat.add_comm]

lemma tail_depth (i : Bool) {n : ℕ} {a : A} (h : a ∈ depth n) :
    tail i a ∈ depth (n - 1) := by
  rw [mem_depth] at h ⊢
  intro w hw
  rw [coeff_tail]
  apply h
  rw [len_cons]
  omega

lemma indA {P : A → Prop} (a : A) (hm : ∀ w, P (mono w))
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : K) x, P x → P (c • x)) : P a :=
  MonoidAlgebra.induction_on a hm ha hs

lemma indW {P : W → Prop} (h₀ : P 1) (hs : ∀ i w, P w → P (cons i w)) : ∀ w, P w := by
  intro w
  rw [← FreeMonoid.ofList_toList w]
  induction w.toList with
  | nil => exact h₀
  | cons i t ih => exact hs i (FreeMonoid.ofList t) ih

@[simp] lemma cst_one : cst 1 = 1 := by
  change coeff 1 (mono 1) = 1
  rw [coeff_mono, if_pos rfl]

@[simp] lemma cst_mono_cons (i : Bool) (w : W) : cst (mono (cons i w)) = 0 := by
  have h : cons i w ≠ 1 := by
    intro h
    have := congrArg len h
    simp at this
  simp [cst, h]

@[simp] lemma tail_one (i : Bool) : tail i 1 = 0 := by
  apply MonoidAlgebra.coeff_injective
  ext w
  change coeff w (tail i (mono 1)) = 0
  have h : (1 : W) ≠ cons i w := by
    intro h
    have := congrArg len h
    simp at this
  rw [coeff_tail, coeff_mono, if_neg h]

@[simp] lemma tail_mono_cons (i j : Bool) (w : W) :
    tail i (mono (cons j w)) = if i = j then mono w else 0 := by
  apply MonoidAlgebra.coeff_injective
  ext v
  change coeff v (tail i (mono (cons j w))) = coeff v (if i = j then mono w else 0)
  by_cases h : i = j
  · subst j
    simp [(cons_injective i).eq_iff]
  · have h' : cons j w ≠ cons i v := by
      intro e
      exact h ((List.cons.inj (congrArg FreeMonoid.toList e)).1.symm)
    simp [h, h']

lemma cst_mul (a b : A) : cst (a * b) = cst a * cst b := by
  apply indA (P := fun a => cst (a*b) = cst a * cst b) a
  · apply indW (P := fun w => cst (mono w * b) = cst (mono w) * cst b)
    · simp
    · intro i w _
      rw [cst_mono_cons, zero_mul]
      apply indA (P := fun b => cst (mono (cons i w) * b) = 0) b
      · intro v
        rw [mono_mul]
        change cst (mono (cons i (w*v))) = _
        simp
      · intro x y hx hy
        simp [mul_add, hx, hy]
      · intro c x hx
        simp [hx]
  · intro x y hx hy
    simp [add_mul, hx, hy]
  · intro c x hx
    simp [hx, mul_assoc]

lemma tail_mul (i : Bool) (a b : A) :
    tail i (a * b) = tail i a * b + cst a • tail i b := by
  apply indA (P := fun a => tail i (a*b) = tail i a * b + cst a • tail i b) a
  · apply indW (P := fun w => tail i (mono w * b) = tail i (mono w) * b + cst (mono w) • tail i b)
    · simp
    · intro j w _
      simp only [cst_mono_cons, zero_smul, add_zero]
      apply indA (P := fun b => tail i (mono (cons j w)*b) = tail i (mono (cons j w)) * b) b
      · intro v
        rw [mono_mul]
        change tail i (mono (cons j (w*v))) = _
        by_cases h : i = j <;> simp [h]
      · intro x y hx hy
        simp [mul_add, hx, hy]
      · intro c x hx
        simp [hx]
  · intro x y hx hy
    simp only [add_mul, map_add, hx, hy, add_smul]
    abel
  · intro c x hx
    simp [hx, smul_add, smul_smul]

end

end FrattiniTwo

namespace FrattiniTwo

open scoped BigOperators
open Function Module

noncomputable section

abbrev AQ (I : Ideal A) := A ⧸ I

def q (I : Ideal A) [I.IsTwoSided] : A →ₐ[K] AQ I := Ideal.Quotient.mkₐ K I

lemma q_surj (I : Ideal A) [I.IsTwoSided] : Surjective (q I) :=
  Ideal.Quotient.mkₐ_surjective K I

@[simp] lemma q_zero_iff {I : Ideal A} [I.IsTwoSided] {a : A} :
    q I a = 0 ↔ a ∈ I := Ideal.Quotient.eq_zero_iff_mem

def desc (I : Ideal A) [I.IsTwoSided] {V : Type*} [AddCommGroup V] [Module K V]
    (f : A →ₗ[K] V) (hf : ∀ a ∈ I, f a = 0) : AQ I →ₗ[K] V :=
  ((I.restrictScalars K).liftQ f (fun a ha => hf a ha)).comp
    (Submodule.Quotient.restrictScalarsEquiv K I).symm.toLinearMap

@[simp] lemma desc_q (I : Ideal A) [I.IsTwoSided] {V : Type*} [AddCommGroup V] [Module K V]
    (f : A →ₗ[K] V) (hf : ∀ a ∈ I, f a = 0) (a : A) :
    desc I f hf (q I a) = f a := rfl

lemma q_span (I : Ideal A) [I.IsTwoSided] (U : Submodule K (AQ I))
    (hU : ∀ w, q I (mono w) ∈ U) : U = ⊤ := by
  apply eq_top_iff.mpr
  rintro a -
  obtain ⟨a, rfl⟩ := q_surj I a
  exact indA (P := fun a => q I a ∈ U) a hU (fun x y hx hy => by simpa only [map_add] using U.add_mem hx hy)
    (fun c x hx => by simpa only [map_smul] using U.smul_mem c hx)

lemma finite_short (n : ℕ) : {w : W | len w < n}.Finite := by
  apply Set.Finite.of_finite_image (f := FreeMonoid.toList) _ FreeMonoid.toList.injective.injOn
  refine (List.finite_length_le Bool n).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact Nat.le_of_lt hw

lemma finite_quot {I : Ideal A} [I.IsTwoSided] {n : ℕ} (h : level n ≤ I) :
    Module.Finite K (AQ I) := by
  let S := (fun w => q I (mono w)) '' {w : W | len w < n}
  have hS : Submodule.span K S = ⊤ := by
    apply q_span
    intro w
    by_cases hw : len w < n
    · exact Submodule.subset_span (Set.mem_image_of_mem _ hw)
    · rw [q_zero_iff.mpr (h (depth_mono (Nat.le_of_not_gt hw)))]
      exact Submodule.zero_mem _
  exact ⟨hS ▸ Submodule.fg_span ((finite_short n).image _)⟩

def rel (r : ℕ → A) : Ideal A := (TwoSidedIdeal.span (Set.range r)).asIdeal

instance (r : ℕ → A) : (rel r).IsTwoSided :=
  inferInstanceAs (TwoSidedIdeal.span (Set.range r)).asIdeal.IsTwoSided

lemma mem_rel (r : ℕ → A) (i : ℕ) : r i ∈ rel r :=
  TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_range_self i))

lemma rel_le {r : ℕ → A} {I : Ideal A} [I.IsTwoSided] (h : ∀ i, r i ∈ I) : rel r ≤ I := by
  intro x hx
  apply (Ideal.mem_toTwoSided (I := I)).mp
  apply TwoSidedIdeal.span_le.mpr (Set.range_subset_iff.mpr fun i => Ideal.mem_toTwoSided.mpr (h i))
  exact TwoSidedIdeal.mem_asIdeal.mp hx

def cut (r : ℕ → A) (n : ℕ) : Ideal A := rel r ⊔ level n

instance (r : ℕ → A) (n : ℕ) : (cut r n).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact (cut r n).add_mem
      (Ideal.mem_sup_left ((rel r).mul_mem_right b hx)) (Ideal.mem_sup_right ((level n).mul_mem_right b hy))

abbrev B (r : ℕ → A) (n : ℕ) := AQ (cut r n)

instance (r : ℕ → A) (n : ℕ) : Module.Finite K (B r n) := finite_quot (n := n) le_sup_right

abbrev qn (r : ℕ → A) (n : ℕ) := q (cut r n)

def dim (r : ℕ → A) (n : ℕ) : ℕ := finrank K (B r n)

@[simp] lemma dim_zero (r : ℕ → A) : dim r 0 = 0 := by
  have : Subsingleton (B r 0) := by
    apply Ideal.Quotient.subsingleton_iff.mpr
    simp [cut]
  exact finrank_zero_of_subsingleton

lemma cst_of_depth {n : ℕ} {a : A} (hn : 0 < n) (ha : a ∈ depth n) : cst a = 0 :=
  mem_depth.mp ha 1 (by simpa using hn)

lemma dim_one_pos (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) : 0 < dim r 1 := by
  have hle : cut r 1 ≤ level 1 := sup_le (rel_le fun i => depth_antitone (by omega) (hr i)) le_rfl
  have h : qn r 1 1 ≠ 0 := by
    intro h0
    have := cst_of_depth (n := 1) Nat.zero_lt_one (hle (q_zero_iff.mp h0))
    exact one_ne_zero (cst_one.symm.trans this)
  have : Nontrivial (B r 1) := ⟨⟨qn r 1 1, 0, h⟩⟩
  exact Module.finrank_pos

def dt (r : ℕ → A) (n : ℕ) : A →ₗ[K] B r n × B r n :=
  ((qn r n).toLinearMap.comp (tail false)).prod ((qn r n).toLinearMap.comp (tail true))

def damageMap (r : ℕ → A) (n i : ℕ) : A →ₗ[K] B r n × B r n :=
  (dt r n).comp (LinearMap.mul K A (r i))

/-- The possible tails of the relations in the truncation. -/
def damage (r : ℕ → A) (n : ℕ) : Submodule K (B r n × B r n) :=
  (Finset.range (n - 6)).sup fun i => LinearMap.range (damageMap r n i)

lemma dt_level (r : ℕ → A) (n : ℕ) {a : A} (ha : a ∈ level (n+1)) :
    dt r n a = 0 := by
  have ht (i : Bool) : qn r n (tail i a) = 0 :=
    q_zero_iff.mpr (Ideal.mem_sup_right (tail_depth i ha))
  exact Prod.ext (ht false) (ht true)

lemma dt_rel (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) (n : ℕ) {a : A} (ha : a ∈ rel r) :
    dt r n a ∈ damage r n := by
  have hs : ∀ b : A, dt r n (a*b) ∈ damage r n := by
    apply TwoSidedIdeal.span_induction
      (p := fun x _ => ∀ b : A, dt r n (x*b) ∈ damage r n)
      (hx := TwoSidedIdeal.mem_asIdeal.mp ha)
    · rintro _ ⟨i, rfl⟩ b
      by_cases hi : i ∈ Finset.range (n-6)
      · exact SetLike.le_def.mp (Finset.le_sup (f := fun i => (damageMap r n i).range) hi) ⟨b, rfl⟩
      · have hin : n + 1 ≤ 8+i := by simp at hi; omega
        have hb : r i*b ∈ level (n+1) := by
          apply depth_antitone (a := n+1) (b := (8+i)+0) (by omega)
          exact mul_depth (hr i) (by simp : b ∈ depth 0)
        rw [dt_level r n hb]
        exact (damage r n).zero_mem
    · intro b
      simp
    · intro x y hx hy hx' hy' b
      rw [add_mul, map_add]
      exact (damage r n).add_mem (hx' b) (hy' b)
    · intro x hx hx' b
      rw [neg_mul, map_neg]
      exact (damage r n).neg_mem (hx' b)
    · intro c x hx hx' b
      rw [mul_assoc]
      have hzero (i : Bool) : qn r n (tail i c * (x*b)) = 0 := by
        apply q_zero_iff.mpr
        exact Ideal.mem_sup_left ((rel r).mul_mem_left _ ((rel r).mul_mem_right b
          (TwoSidedIdeal.mem_asIdeal.mpr hx)))
      have hdt : dt r n (c*(x*b)) = cst c • dt r n (x*b) := by
        apply Prod.ext
        · change qn r n (tail false (c*(x*b))) = cst c • qn r n (tail false (x*b))
          rw [tail_mul, map_add, hzero, zero_add, map_smul]
        · change qn r n (tail true (c*(x*b))) = cst c • qn r n (tail true (x*b))
          rw [tail_mul, map_add, hzero, zero_add, map_smul]
      rw [hdt]
      exact (damage r n).smul_mem _ (hx' b)
    · intro c x hx hx' b
      rw [mul_assoc]
      exact hx' (c*b)
  simpa using hs 1

lemma damageMap_vanish (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) (n i : ℕ)
    {b : A} (hb : b ∈ cut r (n+1-(8+i))) : damageMap r n i b = 0 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hb
  have hcomp (j : Bool) : qn r n (tail j (r i * (x+y))) = 0 := by
    rw [tail_mul, cst_of_depth (by omega) (hr i), zero_smul, add_zero, mul_add, map_add]
    have hx0 : qn r n (tail j (r i) * x) = 0 :=
      q_zero_iff.mpr (Ideal.mem_sup_left ((rel r).mul_mem_left _ hx))
    have hy0 : qn r n (tail j (r i) * y) = 0 := by
      apply q_zero_iff.mpr
      apply Ideal.mem_sup_right
      apply depth_antitone (a := n) (b := (8+i-1)+(n+1-(8+i))) (by omega)
      exact mul_depth (tail_depth j (hr i)) hy
    rw [hx0, hy0, add_zero]
  exact Prod.ext (hcomp false) (hcomp true)

lemma damageMap_rank (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) (n i : ℕ) :
    finrank K (LinearMap.range (damageMap r n i)) ≤ dim r (n+1-(8+i)) := by
  let L := desc (cut r (n+1-(8+i))) (damageMap r n i) (fun _ hb => damageMap_vanish r hr n i hb)
  have he : LinearMap.range L = LinearMap.range (damageMap r n i) := by
    ext z
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, rfl⟩ := q_surj (cut r (n+1-(8+i))) z
      exact ⟨a, (desc_q ..).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨qn r (n+1-(8+i)) a, desc_q ..⟩
  rw [← he]
  exact LinearMap.finrank_range_le L

lemma finrank_sup_finset {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (s : Finset ℕ) (p : ℕ → Submodule K V) :
    finrank K ↥(s.sup p) ≤ ∑ i ∈ s, finrank K (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have := Submodule.finrank_sup_add_finrank_inf_eq (p i) (s.sup p)
    omega

def prepend (r : ℕ → A) (n : ℕ) (i : Bool) : B r n →ₗ[K] B r (n+1) :=
  desc (cut r n) ((qn r (n+1)).toLinearMap.comp (LinearMap.mul K A (X i))) (by
    intro a ha
    change qn r (n+1) (X i * a) = 0
    apply q_zero_iff.mpr
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [mul_add]
    exact (cut r (n+1)).add_mem (Ideal.mem_sup_left ((rel r).mul_mem_left _ hx))
      (Ideal.mem_sup_right (mul_depth (n := 1) (m := n)
        (depth_mono (show 1 ≤ len (letter i) by simp)) hy |> (Nat.add_comm 1 n ▸ ·))))

def combine (r : ℕ → A) (n : ℕ) : B r n × B r n →ₗ[K] B r (n+1) :=
  (prepend r n false).coprod (prepend r n true)

lemma tail_X (i j : Bool) : tail i (X j) = if i = j then 1 else 0 := by
  change tail i (mono (cons j 1)) = _
  rw [tail_mono_cons, mono_one]

lemma cst_X (i : Bool) : cst (X i) = 0 := by
  change cst (mono (cons i 1)) = _
  exact cst_mono_cons i 1

lemma combine_ker_le (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) (n : ℕ) :
    LinearMap.ker (combine r n) ≤ damage r n := by
  rintro ⟨a,b⟩ hab
  obtain ⟨a, rfl⟩ := q_surj (cut r n) a
  obtain ⟨b, rfl⟩ := q_surj (cut r n) b
  let z := X false * a + X true * b
  have hz : z ∈ cut r (n+1) := by
    apply q_zero_iff.mp
    simpa [LinearMap.mem_ker, combine, prepend, z] using hab
  obtain ⟨x, hx, y, hy, hz'⟩ := Submodule.mem_sup.mp hz
  have hdt : dt r n z ∈ damage r n := by
    rw [← hz', map_add, dt_level r n hy, add_zero]
    exact dt_rel r hr n hx
  have hdz : dt r n z = (qn r n a, qn r n b) := by
    apply Prod.ext
    · change qn r n (tail false z) = qn r n a
      simp [z, tail_mul, tail_X, cst_X]
    · change qn r n (tail true z) = qn r n b
      simp [z, tail_mul, tail_X, cst_X]
  exact hdz ▸ hdt

/-- The filtered Golod-Shafarevich estimate for one relation per degree from eight on. -/
lemma dim_step (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) (n : ℕ) :
    2 * dim r n ≤ dim r (n+1) + ∑ j ∈ Finset.range (n-6), dim r j := by
  have hd : finrank K (B r n × B r n) = 2 * dim r n := by
    rw [Module.finrank_prod, two_mul, dim]
  have hk := Submodule.finrank_mono (combine_ker_le r hr n)
  have hg := (combine r n).finrank_range_add_finrank_ker
  have hb := (LinearMap.range (combine r n)).finrank_le
  rw [hd] at hg
  have hdam : finrank K (damage r n) ≤ ∑ j ∈ Finset.range (n-6), dim r j := by
    refine (finrank_sup_finset _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range (n-6), dim r (n+1-(8+i)) :=
        Finset.sum_le_sum (fun i _ => damageMap_rank r hr n i)
      _ = _ := by
        rw [← Finset.sum_range_reflect (dim r) (n-6)]
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        omega
  change finrank K (LinearMap.range (combine r n)) ≤ dim r (n+1) at hb
  omega

lemma growth_ratio (b : ℕ → ℕ) (h0 : b 0 = 0)
    (hs : ∀ n, 2 * b n ≤ b (n+1) + ∑ j ∈ Finset.range (n-6), b j) :
    ∀ n, 3 * b n ≤ 2 * b (n+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := hs n
    by_cases hn : n ≤ 6
    · rw [Nat.sub_eq_zero_of_le hn, Finset.sum_range_zero, add_zero] at h
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n-7, by omega⟩
      have hsum : ∀ j ≤ k, (∑ i ∈ Finset.range (j+1), b i) ≤ 3*b j := by
        intro j
        induction j with
        | zero => simp [h0]
        | succ j hj =>
          intro hjk
          rw [Finset.sum_range_succ]
          have ha := hj (by omega)
          have hb := ih j (by omega)
          omega
      have ha := hsum k le_rfl
      have h1 := ih k (by omega)
      have h2 : 3 * b (k+1) ≤ 2 * b (k+2) := Nat.add_assoc k 1 1 ▸ ih (k+1) (by omega)
      have h3 : 3 * b (k+2) ≤ 2 * b (k+3) := Nat.add_assoc k 2 1 ▸ ih (k+2) (by omega)
      have h4 : 3 * b (k+3) ≤ 2 * b (k+4) := Nat.add_assoc k 3 1 ▸ ih (k+3) (by omega)
      have h5 : 3 * b (k+4) ≤ 2 * b (k+5) := Nat.add_assoc k 4 1 ▸ ih (k+4) (by omega)
      have h6 : 3 * b (k+5) ≤ 2 * b (k+6) := Nat.add_assoc k 5 1 ▸ ih (k+5) (by omega)
      have h7 : 3 * b (k+6) ≤ 2 * b (k+7) := Nat.add_assoc k 6 1 ▸ ih (k+6) (by omega)
      rw [show k + 7 - 6 = k + 1 by omega] at h
      omega

lemma unbounded_dim (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) :
    ∀ n, n ≤ dim r n := by
  have hr' := growth_ratio (dim r) (dim_zero r) (dim_step r hr)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact dim_one_pos r hr
    | succ n =>
      have := hr' (n+1)
      omega

theorem rel_quot_not_finite (r : ℕ → A) (hr : ∀ i, r i ∈ depth (8+i)) :
    ¬ Module.Finite K (AQ (rel r)) := by
  intro h
  let n := finrank K (AQ (rel r)) + 1
  have hsur : Surjective (Ideal.Quotient.factorₐ K (show rel r ≤ cut r n from le_sup_left)) := by
    intro b
    obtain ⟨a, rfl⟩ := q_surj (cut r n) b
    exact ⟨q (rel r) a, rfl⟩
  have hle : dim r n ≤ finrank K (AQ (rel r)) :=
    LinearMap.finrank_le_finrank_of_surjective (f :=
      (Ideal.Quotient.factorₐ K (show rel r ≤ cut r n from le_sup_left)).toLinearMap) hsur
  have := unbounded_dim r hr n
  omega

end

end FrattiniTwo

namespace FrattiniTwo

open Function

noncomputable section

abbrev Klein := Multiplicative (K × K)

def basisElt : Bool → Klein
  | false => Multiplicative.ofAdd (1, 0)
  | true => Multiplicative.ofAdd (0, 1)

lemma bit_cases : ∀ a : K, a = 0 ∨ a = 1 := by decide

lemma klein_cases (a : Klein) :
    a = 1 ∨ a = basisElt false ∨ a = basisElt true ∨ a = basisElt false * basisElt true := by
  obtain ⟨x,y⟩ := a
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | right; right; right
      change ((1,1):K × K) = (1+0,0+1)
      simp

lemma basis_gen : Subgroup.closure (Set.range basisElt) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h (i : Bool) : basisElt i ∈ Subgroup.closure (Set.range basisElt) :=
    Subgroup.subset_closure (Set.mem_range_self i)
  rcases klein_cases x with rfl | rfl | rfl | rfl
  · exact Subgroup.one_mem _
  · exact h false
  · exact h true
  · exact Subgroup.mul_mem _ (h false) (h true)

def pair {M : Type*} (a b : M) : Bool → M
  | false => a
  | true => b

abbrev evalW {M : Type*} [Monoid M] (g : Bool → M) : W →* M := FreeMonoid.lift g

@[simp] lemma evalW_letter {M : Type*} [Monoid M] (g : Bool → M) (i : Bool) :
    evalW g (letter i) = g i := FreeMonoid.lift_eval_of _ _

@[simp] lemma evalW_cons {M : Type*} [Monoid M] (g : Bool → M) (i : Bool) (w : W) :
    evalW g (cons i w) = g i * evalW g w := by simp [cons]

lemma evalW_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (g : Bool → M)
    (w : W) : f (evalW g w) = evalW (f ∘ g) w := by
  induction w using indW with
  | h₀ => simp
  | hs i w ih => simp [ih]

lemma evalW_mem {H : Type*} [Group H] {S : Subgroup H} {g : Bool → H}
    (hg : ∀ i, g i ∈ S) (w : W) : evalW g w ∈ S := by
  induction w using indW with
  | h₀ => simp
  | hs i w ih => exact evalW_cons g i w ▸ S.mul_mem (hg i) ih

lemma exists_word {H : Type*} [Group H] (g : Bool → H)
    (hg : ∀ i, IsOfFinOrder (g i)) {x : H} (hx : x ∈ Subgroup.closure (Set.range g)) :
    ∃ w, evalW g w = x := by
  have he := Subgroup.closure_toSubmonoid_of_isOfFinOrder
    (s := Set.range g) (by rintro _ ⟨i, rfl⟩; exact hg i)
  change x ∈ (Subgroup.closure (Set.range g)).toSubmonoid at hx
  rw [he, ← FreeMonoid.mrange_lift] at hx
  exact hx

abbrev Gen {H : Type*} [Group H] (g : Bool → H) := Subgroup.closure (Set.range g)

def gen {H : Type*} [Group H] (g : Bool → H) (i : Bool) : Gen g :=
  ⟨g i, Subgroup.subset_closure (Set.mem_range_self i)⟩

@[simp] lemma coe_gen {H : Type*} [Group H] (g : Bool → H) (i : Bool) :
    (gen g i : H) = g i := rfl

lemma gen_top {H : Type*} [Group H] (g : Bool → H) :
    Subgroup.closure (Set.range (gen g)) = ⊤ := by
  convert Subgroup.closure_preimage_eq_top (Set.range g) using 2
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi⟩

lemma map_gen {H J : Type*} [Group H] [Group J] (f : H →* J) (g : Bool → H) :
    (Gen g).map f = Gen (f ∘ g) := by
  change (Subgroup.closure (Set.range g)).map f = Subgroup.closure (Set.range (f ∘ g))
  rw [MonoidHom.map_closure, Set.range_comp]

lemma basis_surj {H : Type*} [Group H] {φ : H →* Klein} (g : Bool → H)
    (h : ∀ i, φ (g i) = basisElt i) : Surjective φ := by
  intro x
  rcases klein_cases x with rfl | rfl | rfl | rfl
  · exact ⟨1, map_one φ⟩
  · exact ⟨g false, h false⟩
  · exact ⟨g true, h true⟩
  · exact ⟨g false * g true, by rw [map_mul, h, h]⟩

def bitHom {H : Type*} [Group H] (x : H) (hx : x * x = 1) : Multiplicative K →* H where
  toFun a := if a.toAdd = 0 then 1 else x
  map_one' := if_pos rfl
  map_mul' a b := by
    have hone : (1 : K) + 1 = 0 := by decide
    have hne : (1 : K) ≠ 0 := by decide
    change (if a.toAdd + b.toAdd = 0 then 1 else x) = _
    rcases bit_cases a.toAdd with h | h <;> rcases bit_cases b.toAdd with h' | h' <;>
      simp [h, h', hone, hne, hx]

def basisHom {H : Type*} [CommGroup H] (x y : H) (hx : x*x = 1) (hy : y*y = 1) :
    Klein →* H where
  toFun a := bitHom x hx (Multiplicative.ofAdd a.toAdd.1) *
    bitHom y hy (Multiplicative.ofAdd a.toAdd.2)
  map_one' := by change bitHom x hx 1 * bitHom y hy 1 = 1; simp
  map_mul' a b := by
    change bitHom x hx (Multiplicative.ofAdd a.toAdd.1 * Multiplicative.ofAdd b.toAdd.1) *
      bitHom y hy (Multiplicative.ofAdd a.toAdd.2 * Multiplicative.ofAdd b.toAdd.2) = _
    simp only [map_mul]
    exact mul_mul_mul_comm ..

@[simp] lemma basisHom_false {H : Type*} [CommGroup H] (x y : H) (hx : x*x = 1) (hy : y*y = 1) :
    basisHom x y hx hy (basisElt false) = x := by
  change (if (1:K) = 0 then 1 else x) * (if (0:K) = 0 then 1 else y) = x
  simp

@[simp] lemma basisHom_true {H : Type*} [CommGroup H] (x y : H) (hx : x*x = 1) (hy : y*y = 1) :
    basisHom x y hx hy (basisElt true) = y := by
  change (if (0:K) = 0 then 1 else x) * (if (1:K) = 0 then 1 else y) = y
  simp

lemma coatom_simple {H : Type*} [Group H] {M : Subgroup H} [M.Normal] (hM : IsCoatom M) :
    IsSimpleGroup (H ⧸ M) := by
  have : Nontrivial (H ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.ne_top
  refine ⟨fun U _ => ?_⟩
  let f := QuotientGroup.mk' M
  have hf : Surjective f := QuotientGroup.mk'_surjective M
  have hle : M ≤ U.comap f :=
    (show f.ker = M from QuotientGroup.ker_mk' M).ge.trans (Subgroup.ker_le_comap f U)
  rcases hM.le_iff.mp hle with he | he
  · right
    apply Subgroup.comap_injective hf
    simpa using he
  · left
    apply Subgroup.comap_injective hf
    rw [he, MonoidHom.comap_bot]
    exact (QuotientGroup.ker_mk' M).symm

lemma finite_two_frattini {H : Type*} [Group H] [Finite H] (hp : IsPGroup 2 H)
    (g : Bool → H) (hg : Gen g = ⊤) (φ : H →* Klein) (hφ : ∀ i, φ (g i) = basisElt i) :
    φ.ker ≤ frattini H := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [frattini, Order.radical]
  refine le_iInf (fun M => le_iInf (fun hM => ?_))
  have hnil : Group.IsNilpotent H := hp.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    (Group.normalizerCondition_of_isNilpotent (G := H)) hM
  have hSimple : IsSimpleGroup (H ⧸ M) := coatom_simple hM
  have hP := hp.to_quotient M
  have hNilQ : Group.IsNilpotent (H ⧸ M) := hP.isNilpotent
  have hprime : (Nat.card (H ⧸ M)).Prime := IsSimpleGroup.prime_card
  obtain ⟨n, hn⟩ := hP.exists_card_dvd_pow
  have hcard : Nat.card (H ⧸ M) = 2 :=
    (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hn)
  have hsq (x : H ⧸ M) : x*x = 1 := by
    rw [← pow_two, ← hcard]
    exact pow_card_eq_one'
  let f := QuotientGroup.mk' M
  let v := basisHom (f (g false)) (f (g true)) (hsq _) (hsq _)
  have he : f = v.comp φ := by
    apply MonoidHom.eq_of_eqOn_dense hg
    rintro _ ⟨i, rfl⟩
    change f (g i) = v (φ (g i))
    rw [hφ]
    cases i <;> simp [v]
  intro x hx
  have hx' : f x = 1 := by rw [he, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  rw [← QuotientGroup.ker_mk' M]
  exact hx'

lemma subgroup_map_top {H J : Type*} [Group H] [Group J] [IsCoatomic (Subgroup H)]
    (φ : H →* J) (hφ : φ.ker ≤ frattini H) (S : Subgroup H) (hS : S.map φ = ⊤) :
    S = ⊤ := by
  apply frattini_nongenerating
  have h : S ⊔ φ.ker = ⊤ := by rw [← Subgroup.comap_map_eq, hS, Subgroup.comap_top]
  exact top_unique (h ▸ sup_le_sup_left hφ S)

lemma frattini_bit : frattini (Multiplicative K) = ⊥ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nat.card (Multiplicative K) = 2 := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative K ≃ K), Nat.card_eq_fintype_card]
    exact ZMod.card 2
  have h : IsCoatom (⊥ : Subgroup (Multiplicative K)) := by
    refine ⟨bot_ne_top, fun S hS => ?_⟩
    have : Fact (Nat.card (Multiplicative K)).Prime := ⟨hc.symm ▸ Nat.prime_two⟩
    exact S.eq_bot_or_eq_top_of_prime_card.resolve_left hS.ne'
  exact bot_unique (frattini_le_coatom h)

def coord (i : Bool) : Klein →* Multiplicative K :=
  AddMonoidHom.toMultiplicative (cond i (AddMonoidHom.snd K K) (AddMonoidHom.fst K K))

lemma coord_surj (i : Bool) : Surjective (coord i) := by
  intro x
  cases i
  · exact ⟨Multiplicative.ofAdd (x.toAdd, 0), rfl⟩
  · exact ⟨Multiplicative.ofAdd (0, x.toAdd), rfl⟩

lemma frattini_eq_ker {H : Type*} [Group H] (φ : H →* Klein) (hφ : Surjective φ)
    (h : ∀ (M : Subgroup H), M.map φ = ⊤ → M = ⊤) : frattini H = φ.ker := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hc (i : Bool) : coord i (φ x) = 1 := by
      have hh := frattini_le_comap_frattini_of_surjective (φ := (coord i).comp φ) ((coord_surj i).comp hφ) hx
      rw [frattini_bit] at hh
      exact Subgroup.mem_bot.mp hh
    change φ x = 1
    exact Prod.ext (hc false) (hc true)
  · rw [frattini, Order.radical]
    refine le_iInf (fun M => le_iInf (fun hM => ?_))
    have hle := Subgroup.le_comap_map (f := φ) M
    have hne : (M.map φ).comap φ ≠ ⊤ := by
      intro he
      apply hM.ne_top
      apply h M
      apply Subgroup.comap_injective hφ
      simpa using he
    rw [← (hM.le_iff_eq hne).mp hle]
    exact Subgroup.ker_le_comap _ _

end

end FrattiniTwo

namespace FrattiniTwo

open Module Function

noncomputable section

def aug : A →+* K :=
  { cst.toAddMonoidHom with
    map_one' := cst_one
    map_mul' := cst_mul }

def augQ (I : Ideal A) [I.IsTwoSided] (h : I ≤ level 1) : AQ I →+* K :=
  Ideal.Quotient.lift I aug (fun _ ha => cst_of_depth Nat.zero_lt_one (h ha))

lemma cst_unit {I : Ideal A} [I.IsTwoSided] (h : I ≤ level 1) (u : (AQ I)ˣ)
    {a : A} (ha : q I a = (u : AQ I)) : cst a = 1 := by
  have hu : IsUnit (cst a) := by
    change IsUnit (augQ I h (q I a))
    rw [ha]
    exact u.isUnit.map (augQ I h)
  exact (bit_cases _).resolve_left hu.ne_zero

lemma depth_one_iff (a : A) : a ∈ depth 1 ↔ cst a = 0 := by
  refine ⟨cst_of_depth Nat.zero_lt_one, fun h => mem_depth.mpr fun w hw => ?_⟩
  have he : w = 1 := FreeMonoid.toList.injective (List.eq_nil_of_length_eq_zero (by
    change w.toList.length < 1 at hw
    omega))
  simpa only [he, cst] using h

lemma pow_depth {a : A} (ha : a ∈ depth 1) : ∀ n : ℕ, a ^ n ∈ depth n
  | 0 => by simp
  | n+1 => pow_succ a n ▸ mul_depth (pow_depth ha n) ha

instance : CharP A 2 := charP_of_injective_algebraMap' K 2

lemma add_one_pow_two (a : A) (n : ℕ) : (1 + a) ^ (2 ^ n : ℕ) = 1 + a ^ (2 ^ n : ℕ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [add_pow_char_pow_of_commute 2 n (Commute.one_left a), one_pow]

def polyGen (i : Bool) : A := 1 + X i

def linParts : A →ₗ[K] K × K :=
  (cst.comp (tail false)).prod (cst.comp (tail true))

lemma linParts_depth {a : A} (ha : a ∈ depth 2) : linParts a = 0 :=
  Prod.ext (cst_of_depth Nat.zero_lt_one (tail_depth false ha))
    (cst_of_depth Nat.zero_lt_one (tail_depth true ha))

lemma linParts_one : linParts 1 = 0 := by
  apply Prod.ext
  · change cst (tail false 1) = 0
    simp
  · change cst (tail true 1) = 0
    simp

lemma linParts_mul (a b : A) (ha : cst a = 1) (hb : cst b = 1) :
    linParts (a*b) = linParts a + linParts b := by
  have h (i : Bool) : cst (tail i (a*b)) = cst (tail i a) + cst (tail i b) := by
    simp [tail_mul, cst_mul, ha, hb]
  exact Prod.ext (h false) (h true)

lemma linParts_poly (i : Bool) : linParts (polyGen i) = (basisElt i).toAdd := by
  rw [polyGen, map_add, linParts_one, zero_add]
  cases i <;> apply Prod.ext <;>
    change cst (tail _ (X _)) = _ <;> simp [tail_X, basisElt]

def linPartsQ (I : Ideal A) [I.IsTwoSided] (hi : I ≤ level 2) : AQ I →ₗ[K] K × K :=
  desc I linParts (fun _ h => linParts_depth (hi h))

@[simp] lemma linPartsQ_q (I : Ideal A) [I.IsTwoSided] (hi : I ≤ level 2) (a : A) :
    linPartsQ I hi (q I a) = linParts a := rfl

def kleinQ (I : Ideal A) [I.IsTwoSided] (hi : I ≤ level 2) : (AQ I)ˣ →* Klein where
  toFun u := Multiplicative.ofAdd (linPartsQ I hi u.val)
  map_one' := by
    change Multiplicative.ofAdd (linPartsQ I hi (q I 1)) = _
    rw [linPartsQ_q, linParts_one]
    rfl
  map_mul' u v := by
    obtain ⟨a, ha⟩ := q_surj I u.val
    obtain ⟨b, hb⟩ := q_surj I v.val
    have hab : (u * v).val = q I (a*b) := by rw [map_mul, ha, hb]; rfl
    change linPartsQ I hi (u*v).val = linPartsQ I hi u.val + linPartsQ I hi v.val
    rw [hab, ← ha, ← hb]
    simp only [linPartsQ_q]
    have h₁ : I ≤ level 1 := hi.trans (level_antitone (by decide))
    exact linParts_mul a b (cst_unit h₁ u ha) (cst_unit h₁ v hb)

lemma kleinQ_poly {I : Ideal A} [I.IsTwoSided] (hi : I ≤ level 2) (i : Bool) (u : (AQ I)ˣ)
    (hu : u.val = q I (polyGen i)) : kleinQ I hi u = basisElt i := by
  change Multiplicative.ofAdd (linPartsQ I hi u.val) = _
  rw [hu, linPartsQ_q, linParts_poly]
  rfl

def unitsGen (I : Ideal A) [I.IsTwoSided] (k : ℕ) (hk : ∀ i, X i ^ (2 ^ k : ℕ) ∈ I) (i : Bool) :
    (AQ I)ˣ :=
  Units.ofPowEqOne (q I (polyGen i)) (2^k) (by
    rw [← map_pow, polyGen, add_one_pow_two, map_add, map_one, q_zero_iff.mpr (hk i), add_zero])
    (by positivity)

lemma unitsGen_order {I : Ideal A} [I.IsTwoSided] (k : ℕ)
    (hk : ∀ i, X i ^ (2 ^ k : ℕ) ∈ I) (i : Bool) :
    (unitsGen I k hk i)^(2^k : ℕ) = 1 := Units.pow_ofPowEqOne _ _

def vals {I : Ideal A} [I.IsTwoSided] (g : Bool → (AQ I)ˣ) : Gen g →* AQ I :=
  (Units.coeHom _).comp (Gen g).subtype

lemma vals_inj {I : Ideal A} [I.IsTwoSided] (g : Bool → (AQ I)ˣ) : Injective (vals g) :=
  Units.val_injective.comp Subtype.val_injective

lemma q_eval {H : Type*} [Monoid H] {I : Ideal A} [I.IsTwoSided] (f : H →* AQ I)
    (g : Bool → H) (a : Bool → A) (h : ∀ i, f (g i) = q I (a i)) (w : W) :
    f (evalW g w) = q I (evalW a w) := by
  change f (evalW g w) = (q I).toMonoidHom (evalW a w)
  rw [evalW_map, evalW_map]
  exact congrArg (fun e : Bool → AQ I => evalW e w) (funext h)

def abWord : W →* Klein := evalW basisElt

lemma eval_ab {H : Type*} [Group H] (φ : H →* Klein)
    (g : Bool → H) (h : ∀ i, φ (g i) = basisElt i) (w : W) :
    φ (evalW g w) = abWord w := by
  rw [evalW_map]
  exact congrArg (fun e : Bool → Klein => evalW e w) (funext h)

lemma trunc_isP (n : ℕ) (hn : 0 < n) : IsPGroup 2 ((AQ (level n))ˣ) := by
  intro u
  obtain ⟨a, ha⟩ := q_surj (level n) u.val
  have hc := cst_unit (level_antitone hn) u ha
  have h₁ : a - 1 ∈ depth 1 := (depth_one_iff _).mpr (by simp [hc])
  have hpow : (a-1)^(2^n : ℕ) ∈ level n :=
    depth_antitone n.lt_two_pow_self.le (pow_depth h₁ _)
  refine ⟨n, Units.ext ?_⟩
  change u.val ^ (2^n : ℕ) = 1
  rw [← ha, ← map_pow, show a = 1 + (a-1) by abel, add_one_pow_two,
    map_add, map_one, q_zero_iff.mpr hpow, add_zero]

lemma X_pow_depth (i : Bool) (k : ℕ) : X i ^ k ∈ depth k :=
  pow_depth (a := X i) (depth_mono (by simp)) k

def qualifies (u v : W) : Prop := Gen (pair (abWord u) (abWord v)) = ⊤

/-- A pair that generates modulo degree two also generates in each finite truncation. -/
lemma approximate (n : ℕ) (hn : 2 ≤ n) (u v : W) (h : qualifies u v) (i : Bool) :
    ∃ w, polyGen i - evalW (pair (evalW polyGen u) (evalW polyGen v)) w ∈ depth n := by
  let I := level n
  have hmod : Module.Finite K (AQ I) := finite_quot (n := n) le_rfl
  have hfin : Finite (AQ I) := by
    apply Nat.finite_of_card_ne_zero
    rw [Module.natCard_eq_pow_finrank (K := K)]
    exact pow_ne_zero _ Nat.card_pos.ne'
  let g₀ := unitsGen I n (fun j => depth_antitone n.lt_two_pow_self.le (X_pow_depth j _))
  let g := gen g₀
  let φ : Gen g₀ →* Klein := (kleinQ I (level_antitone hn)).comp (Gen g₀).subtype
  have hφ (j : Bool) : φ (g j) = basisElt j := kleinQ_poly (level_antitone hn) j (g₀ j) rfl
  have hval (j : Bool) : vals g₀ (g j) = q I (polyGen j) := rfl
  let s := pair (evalW g u) (evalW g v)
  have hs : (Gen s).map φ = ⊤ := by
    rw [map_gen]
    have he : φ ∘ s = pair (abWord u) (abWord v) := by
      funext j
      cases j
      · exact eval_ab φ g hφ u
      · exact eval_ab φ g hφ v
    rwa [he]
  have hp : IsPGroup 2 (Gen g₀) := by
    intro x
    obtain ⟨k, hk⟩ := trunc_isP n (by omega) x.val
    exact ⟨k, Subtype.ext hk⟩
  have hgen := subgroup_map_top φ (finite_two_frattini hp g (gen_top g₀) φ hφ) (Gen s) hs
  have hmem : g i ∈ Gen s := hgen.symm ▸ Subgroup.mem_top (g i)
  obtain ⟨w, hw⟩ := exists_word s (fun j => isOfFinOrder_of_finite _) hmem
  refine ⟨w, (q_zero_iff (I := I)).mp ?_⟩
  rw [map_sub, sub_eq_zero]
  calc
    q I (polyGen i) = vals g₀ (g i) := (hval i).symm
    _ = vals g₀ (evalW s w) := congrArg (vals g₀) hw.symm
    _ = _ := q_eval (vals g₀) s (pair (evalW polyGen u) (evalW polyGen v)) (fun j => by
      cases j
      · exact q_eval (vals g₀) g polyGen hval u
      · exact q_eval (vals g₀) g polyGen hval v) w

abbrev Task := List Bool × List Bool × Bool

def taskRel (n : ℕ) (t : Task) : A := by
  classical
  let u := FreeMonoid.ofList t.1
  let v := FreeMonoid.ofList t.2.1
  exact if h : 2 ≤ n ∧ qualifies u v then
    polyGen t.2.2 - evalW (pair (evalW polyGen u) (evalW polyGen v))
      ((approximate n h.1 u v h.2 t.2.2).choose)
    else 0

lemma taskRel_depth (n : ℕ) (t : Task) : taskRel n t ∈ depth n := by
  classical
  unfold taskRel
  dsimp only
  split
  · rename_i h
    exact (approximate n h.1 _ _ h.2 _).choose_spec
  · exact (depth n).zero_mem

/-- Two power relations make the generators units. Subsequent slots handle all word pairs. -/
def relations : ℕ → A
  | 0 => X false ^ (2^4 : ℕ)
  | 1 => X true ^ (2^4 : ℕ)
  | n+2 => (Encodable.decode (α := Task) n).elim 0 (taskRel (n+10))

lemma relations_depth : ∀ i, relations i ∈ depth (8+i)
  | 0 => depth_antitone (by decide) (X_pow_depth false 16)
  | 1 => depth_antitone (by decide) (X_pow_depth true 16)
  | n+2 => by
    change (Encodable.decode (α := Task) n).elim 0 (taskRel (n+10)) ∈ depth (8+(n+2))
    have h : 8 + (n+2) = n+10 := by omega
    rw [h]
    cases Encodable.decode (α := Task) n
    · exact (depth (n+10)).zero_mem
    · exact taskRel_depth _ _

abbrev J := rel relations

lemma J_small : J ≤ level 2 :=
  rel_le fun i => depth_antitone (by omega) (relations_depth i)

lemma finalPowers (i : Bool) : X i ^ (2^4 : ℕ) ∈ J := by
  cases i
  · exact mem_rel relations 0
  · exact mem_rel relations 1

def finalUnits : Bool → (AQ J)ˣ := unitsGen J 4 finalPowers

abbrev G := Gen finalUnits

def finalGen : Bool → G := gen finalUnits

def finalMap : G →* Klein := (kleinQ J J_small).comp G.subtype

lemma finalMap_gen (i : Bool) : finalMap (finalGen i) = basisElt i :=
  kleinQ_poly J_small i (finalUnits i) rfl

lemma finalGen_val (i : Bool) : vals finalUnits (finalGen i) = q J (polyGen i) := rfl

lemma final_word (g : G) : ∃ w, evalW finalGen w = g :=
  exists_word finalGen (fun i => isOfFinOrder_iff_pow_eq_one.mpr
    ⟨16, by decide, Subtype.ext (unitsGen_order 4 finalPowers i)⟩) (by rw [finalGen, gen_top]; trivial)

lemma imposed (u v : W) (h : qualifies u v) (i : Bool) :
    ∃ w, q J (polyGen i) = q J (evalW (pair (evalW polyGen u) (evalW polyGen v)) w) := by
  classical
  let t : Task := (u.toList, v.toList, i)
  let k := Encodable.encode t
  have he : relations (k+2) = taskRel (k+10) t := by
    simp [relations, k]
  have hz : q J (taskRel (k+10) t) = 0 := by
    rw [← he]
    exact q_zero_iff.mpr (mem_rel relations _)
  have hd : 2 ≤ k+10 ∧ qualifies (FreeMonoid.ofList t.1) (FreeMonoid.ofList t.2.1) :=
    ⟨by omega, by simpa [t] using h⟩
  unfold taskRel at hz
  rw [dif_pos hd, map_sub, sub_eq_zero] at hz
  exact ⟨_, hz⟩

/-- Any subgroup mapping onto Klein contains both original generators. -/
lemma final_full (S : Subgroup G) (hS : S.map finalMap = ⊤) : S = ⊤ := by
  have hsuch (i : Bool) : ∃ x ∈ S, finalMap x = basisElt i :=
    Subgroup.mem_map.mp (show basisElt i ∈ S.map finalMap by rw [hS]; trivial)
  obtain ⟨x, hx, hx'⟩ := hsuch false
  obtain ⟨y, hy, hy'⟩ := hsuch true
  obtain ⟨u, rfl⟩ := final_word x
  obtain ⟨v, rfl⟩ := final_word y
  rw [eval_ab finalMap finalGen finalMap_gen] at hx' hy'
  have hq : qualifies u v := by
    unfold qualifies
    rw [hx', hy']
    exact basis_gen
  have hsub (i) : finalGen i ∈ S := by
    obtain ⟨w, hw⟩ := imposed u v hq i
    let f := pair (evalW finalGen u) (evalW finalGen v)
    have he : finalGen i = evalW f w := by
      apply vals_inj finalUnits
      rw [q_eval (vals finalUnits) f (pair (evalW polyGen u) (evalW polyGen v))
        (fun j => by cases j <;> exact q_eval (vals finalUnits) finalGen polyGen finalGen_val _) w]
      exact hw
    rw [he]
    exact evalW_mem (g := f) (fun j => by cases j; exact hx; exact hy) w
  apply top_unique
  rw [← gen_top finalUnits]
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact hsub i

/-- The image of the group spans the whole quotient algebra, since it contains each 1+X. -/
lemma final_infinite : Infinite G := by
  constructor
  intro hfin
  let f := vals finalUnits
  let S : Submodule K (AQ J) := Submodule.span K (Set.range f)
  have hv (u : G) : f u ∈ S := Submodule.subset_span (Set.mem_range_self u)
  have hLeft (u : G) : ∀ b ∈ S, f u * b ∈ S := by
    have h : S ≤ S.comap (LinearMap.mul K (AQ J) (f u)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      change f u * f v ∈ S
      rw [← map_mul]
      exact hv _
    exact fun b hb => h hb
  have hspan : S = ⊤ := by
    apply q_span
    apply indW
    · simpa using hv 1
    · intro i w hw
      have hX : q J (X i) = f (finalGen i) - 1 := by
        change q J (X i) = q J (polyGen i) - 1
        rw [polyGen, map_add, map_one]
        abel
      rw [show mono (cons i w) = X i * mono w from (mono_mul ..).symm, map_mul, hX,
        sub_mul, one_mul]
      exact S.sub_mem (hLeft _ _ hw) hw
  have hQ : Module.Finite K (AQ J) := ⟨hspan ▸ Submodule.fg_span (Set.finite_range f)⟩
  exact rel_quot_not_finite relations relations_depth hQ

theorem constructed : ∃ (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧
    Nonempty (G ⧸ frattini G ≃* Klein) := by
  have : Finite (Set.range finalUnits) := (Set.finite_range _).to_subtype
  have hFG : Group.FG G := Group.closure_finite_fg _
  have hsurj := basis_surj finalGen finalMap_gen
  have he := frattini_eq_ker finalMap hsurj final_full
  exact ⟨G, inferInstance, hFG, final_infinite,
    ⟨(QuotientGroup.quotientMulEquivOfEq he).trans
      (QuotientGroup.quotientKerEquivOfSurjective finalMap hsurj)⟩⟩

end

end FrattiniTwo

theorem OMA.solution : type_of% @OMA.S_mo_231679.main := by
  exact FrattiniTwo.constructed
