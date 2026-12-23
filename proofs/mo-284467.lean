import OMAStatements.S_mo_284467

/-!
# Detecting a norm-one projection by an inner derivation

Source: https://mathoverflow.net/questions/284467
Credit: @Cameron-Lyons

* The proof works for every inclusion M ≤ A. In standard form N ≤ M
  gives M ≤ (J N J)', including the finite case of the question.
* A projection gives a cochain by subtracting its tensor powers from
  those of the inclusion. The output commutes with M', so the two
  coboundaries agree.
* Conversely, subtract an implementing cochain to get central forms F.
  Choose a symbol supported in just one coordinate. Then F vanishes
  whenever one slot is in the span J₀ of the commutator relations.
* If w ∈ W and j ∈ J₀, evaluate the n-th form at w+j in every slot.
  The result is p(w)^n for p evaluation at the inclusion. Uniform
  boundedness gives ‖p(w)‖ ≤ ‖w+j‖ by taking all powers. Hahn–Banach
  now gives a contractive functional on V killing J₀ and extending p|W.
* Apply it to matrix coefficients. Riesz representation gives a
  contractive map fixing M, and the bicommutant identity puts the
  image in M. Fixing the identity forces the exact norm.

The final sections spell out the quotient defining H¹ and verify the
cocycle and innerness equations for arbitrary elements of ℂ[S].
-/

namespace Relative
open OMA.S_mo_284467 Set
open scoped InnerProductSpace
noncomputable section

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Hahn–Banach with prescribed values on W and zero on J. -/
lemma extension (W J : Submodule ℂ V) (p : V →L[ℂ] ℂ)
    (h : ∀ w ∈ W, ∀ j ∈ J, ‖p w‖ ≤ ‖w + j‖) :
    ∃ q : V →L[ℂ] ℂ, ‖q‖ ≤ 1 ∧ (∀ w ∈ W, q w = p w) ∧ (∀ j ∈ J, q j = 0) := by
  let U := W ⊔ J
  have parts (x : U) : ∃ w ∈ W, ∃ j ∈ J, w + j = x.val := Submodule.mem_sup.mp x.property
  choose w hw j hj hjw using parts
  have agree (x : U) (a : V) (ha : a ∈ W) (b : V) (hb : b ∈ J)
      (he : a + b = x.val) : p (w x) = p a := by
    have e := h _ (W.sub_mem (hw x) ha) _ (J.sub_mem (hj x) hb)
    rw [sub_add_sub_comm,hjw,he,sub_self,norm_zero,map_sub] at e
    exact sub_eq_zero.mp (norm_le_zero_iff.mp e)
  let f : U →ₗ[ℂ] ℂ :=
    { toFun := fun x => p (w x)
      map_add' := by
        intro x y
        rw [← map_add]
        apply agree _ _ (W.add_mem (hw x) (hw y)) _ (J.add_mem (hj x) (hj y))
        rw [add_add_add_comm,hjw,hjw]
        rfl
      map_smul' := by
        intro c x
        change p _ = c • p (w x)
        rw [← map_smul]
        apply agree _ _ (W.smul_mem c (hw x)) _ (J.smul_mem c (hj x))
        rw [← smul_add,hjw]
        rfl }
  have hb (x : U) : ‖f x‖ ≤ 1 * ‖x‖ := by
    have e := h _ (hw x) _ (hj x)
    rw [hjw] at e
    rw [one_mul]
    exact e
  obtain ⟨q,hq,hqn⟩ := exists_extension_norm_eq U (f.mkContinuous 1 hb)
  refine ⟨q,hqn.le.trans (f.mkContinuous_norm_le zero_le_one hb),?_,?_⟩
  · intro a ha
    let x : U := ⟨a,Submodule.mem_sup_left ha⟩
    exact (hq x).trans (agree x a ha 0 J.zero_mem (add_zero a))
  · intro b hb'
    let x : U := ⟨b,Submodule.mem_sup_right hb'⟩
    exact (hq x).trans ((agree x 0 W.zero_mem b hb' (zero_add b)).trans (map_zero p))

lemma compare_powers {a b C : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ C * b ^ n) : a ≤ b := by
  rcases hb.eq_or_lt with he|hp
  · subst b
    simpa using h 1
  by_contra! ha
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hp).mpr ha)
  rw [div_pow] at hn
  exact (h n).not_gt ((lt_div_iff₀ (pow_pos hp n)).mp hn)

end

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- If a subspace is killed in each slot, the multilinear form descends
in every variable independently. -/
lemma each_slot {n : ℕ} (F : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) ℂ)
    (J : Submodule ℂ V)
    (h : ∀ (x : Fin n → V) i, ∀ j ∈ J, F (Function.update x i j) = 0)
    (w : V) {j : V} (hj : j ∈ J) : F (fun _ => w+j) = F (fun _ => w) := by
  classical
  let x (S : Finset (Fin n)) (i : Fin n) : V := if i ∈ S then w+j else w
  have e (S : Finset (Fin n)) : F (x S) = F (fun _ => w) := by
    induction S using Finset.induction_on with
    | empty => simp [x]
    | @insert i S hi ih =>
      have h1 : x (insert i S) = Function.update (x S) i (w+j) := by
        funext k
        by_cases hk : k = i
        · subst k; simp [x]
        · simp [x,hk]
      have h2 : Function.update (x S) i w = x S := by
        funext k
        by_cases hk : k = i
        · subst k; simp [x,hi]
        · simp [hk]
      rw [h1,F.map_update_add,h2,h _ i j hj,add_zero,ih]
  simpa only [x,Finset.mem_univ,if_true] using e Finset.univ

lemma power_apply (p : V →L[ℂ] ℂ) (n : ℕ) (v : Fin n → V) :
    powers p n v = ∏ i, p (v i) := by
  simp only [powers,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

lemma power_norm {p : V →L[ℂ] ℂ} (hp : ‖p‖ ≤ 1) (n : ℕ) :
    ‖powers p n‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [power_apply,norm_prod,one_mul]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
    (p.le_of_opNorm_le hp _).trans (one_mul _).le

/-- Uniform control of all tensor powers forces a contractive lift.
A bounded correction at degree one alone would not give this bound. -/
lemma amplify (W J : Submodule ℂ V) (p : V →L[ℂ] ℂ) (F : SeriesOf V)
    (hK : ∃ K : ℝ, ∀ n, ‖F n‖ ≤ K)
    (hw : ∀ n (v : Fin n → V), (∀ i, v i ∈ W) → F n v = powers p n v)
    (hz : ∀ n (x : Fin n → V) i, ∀ j ∈ J, F n (Function.update x i j) = 0) :
    ∃ q : V →L[ℂ] ℂ, ‖q‖ ≤ 1 ∧ (∀ w ∈ W, q w = p w) ∧ (∀ j ∈ J, q j = 0) := by
  obtain ⟨K,hK⟩ := hK
  apply extension W J p
  intro w hw' j hj
  apply compare_powers (C := K) (norm_nonneg _)
  intro n
  have hb := (F n).le_opNorm (fun _ => w+j)
  rw [each_slot (F n) J (hz n) w hj,hw n _ (fun _ => hw'),power_apply] at hb
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,norm_pow] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (hK n) (pow_nonneg (norm_nonneg _) n))

end

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma slots_norm (s : ℕ → V →L[ℂ] V) (hs : ∀ i x, ‖s i x‖ ≤ ‖x‖)
    (F : SeriesOf V) (n : ℕ) : ‖slots s F n‖ ≤ ‖F n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  change ‖F n (fun i => s i.val (v i))‖ ≤ _
  apply ((F n).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hs i.val (v i)

lemma slots_mem (W : Submodule ℂ V) (s : ℕ → V →L[ℂ] V)
    (hs : ∀ i x, ‖s i x‖ ≤ ‖x‖) (hw : ∀ i, ∀ v ∈ W, s i v ∈ W)
    {F : SeriesOf V} (hf : F ∈ coefficients W) : slots s F ∈ coefficients W := by
  obtain ⟨⟨K,hK⟩,h⟩ := hf
  refine ⟨⟨K,fun n => (slots_norm s hs F n).trans (hK n)⟩,?_⟩
  intro n v hv
  exact h n _ (fun i => hw i.val _ (hv i))

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}

def lm (A : VonNeumannAlgebra H) (s : Op H) : Maps A →L[ℂ] Maps A :=
  ContinuousLinearMap.compL ℂ (Space A) (Op H) (Op H) (ContinuousLinearMap.mul ℂ _ s)

def rm (A : VonNeumannAlgebra H) (s : Op H) : Maps A →L[ℂ] Maps A :=
  ContinuousLinearMap.compL ℂ (Space A) (Op H) (Op H)
    ((ContinuousLinearMap.mul ℂ (Op H)).flip s)

lemma lm_apply (s : Op H) (T : Maps A) (x : Space A) : lm A s T x = s * T x := rfl
lemma rm_apply (s : Op H) (T : Maps A) (x : Space A) : rm A s T x = T x * s := rfl

lemma lt_apply (v : Test A) (s : Op H) (T : Maps A) : ltTest A s v T = v (lm A s T) := rfl
lemma rt_apply (v : Test A) (s : Op H) (T : Maps A) : rtTest A s v T = v (rm A s T) := rfl

lemma lm_norm {s : Op H} (hs : ‖s‖ ≤ 1) (T : Maps A) : ‖lm A s T‖ ≤ ‖T‖ := by
  refine (lm A s T).opNorm_le_bound (norm_nonneg T) fun a => ?_
  rw [lm_apply]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hs).trans (T.le_opNorm a))

lemma rm_norm {s : Op H} (hs : ‖s‖ ≤ 1) (T : Maps A) : ‖rm A s T‖ ≤ ‖T‖ := by
  refine (rm A s T).opNorm_le_bound (norm_nonneg T) fun a => ?_
  rw [rm_apply]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans (T.le_opNorm a))

lemma lt_norm {s : Op H} (hs : ‖s‖ ≤ 1) (v : Test A) : ‖ltTest A s v‖ ≤ ‖v‖ := by
  refine (ltTest A s v).opNorm_le_bound (norm_nonneg _) fun T => ?_
  rw [lt_apply]
  exact (v.le_opNorm _).trans (mul_le_mul_of_nonneg_left (lm_norm hs T) (norm_nonneg _))

lemma rt_norm {s : Op H} (hs : ‖s‖ ≤ 1) (v : Test A) : ‖rtTest A s v‖ ≤ ‖v‖ := by
  refine (rtTest A s v).opNorm_le_bound (norm_nonneg _) fun T => ?_
  rw [rt_apply]
  exact (v.le_opNorm _).trans (mul_le_mul_of_nonneg_left (rm_norm hs T) (norm_nonneg _))

lemma lt_supported {v : Test A} (hv : v ∈ supported M A) (s : Op H) :
    ltTest A s v ∈ supported M A := by
  intro T ht
  apply hv (lm A s T)
  intro a ha
  rw [lm_apply,ht a ha,mul_zero]

lemma rt_supported {v : Test A} (hv : v ∈ supported M A) (s : Op H) :
    rtTest A s v ∈ supported M A := by
  intro T ht
  apply hv (rm A s T)
  intro a ha
  rw [rm_apply,ht a ha,zero_mul]

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}

lemma lt_one (v : Test A) : ltTest A 1 v = v := by
  apply ContinuousLinearMap.ext
  intro T
  rw [lt_apply]
  congr 1

lemma rt_one (v : Test A) : rtTest A 1 v = v := by
  apply ContinuousLinearMap.ext
  intro T
  rw [rt_apply]
  congr 1

lemma lt_mul (v : Test A) (s t : Op H) :
    ltTest A (s*t) v = ltTest A t (ltTest A s v) := by
  apply ContinuousLinearMap.ext
  intro T
  rw [lt_apply,lt_apply,lt_apply]
  congr 1

lemma rt_mul (v : Test A) (s t : Op H) :
    rtTest A (s*t) v = rtTest A s (rtTest A t v) := by
  apply ContinuousLinearMap.ext
  intro T
  rw [rt_apply,rt_apply,rt_apply]
  congr 1

lemma lr_comm (v : Test A) (s t : Op H) :
    rtTest A t (ltTest A s v) = ltTest A s (rtTest A t v) := by
  apply ContinuousLinearMap.ext
  intro T
  rw [rt_apply,lt_apply,lt_apply,rt_apply]
  congr 1

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}
variable [Nontrivial H]

lemma left_apply (s : Symbols M) (F : SeriesOf (Test A)) (n : ℕ) (v : Fin n → Test A) :
    left M A s F n v = F n (fun i => ltTest A (s i.val).val (v i)) := rfl

lemma right_apply (s : Symbols M) (F : SeriesOf (Test A)) (n : ℕ) (v : Fin n → Test A) :
    right M A s F n v = F n (fun i => rtTest A (s i.val).val (v i)) := rfl

lemma left_mem (s : Symbols M) {F : SeriesOf (Test A)}
    (hf : F ∈ coefficients (supported M A)) :
    left M A s F ∈ coefficients (supported M A) :=
  slots_mem (supported M A) (fun i => ltTest A (s i).val)
    (fun i => lt_norm (A := A) (s i).property.2)
    (fun i _ h => lt_supported (A := A) (M := M) h (s i).val) hf

lemma right_mem (s : Symbols M) {F : SeriesOf (Test A)}
    (hf : F ∈ coefficients (supported M A)) :
    right M A s F ∈ coefficients (supported M A) :=
  slots_mem (supported M A) (fun i => rtTest A (s i).val)
    (fun i => rt_norm (A := A) (s i).property.2)
    (fun i _ h => rt_supported (A := A) (M := M) h (s i).val) hf

lemma left_unit (M : VonNeumannAlgebra H) (F : SeriesOf (Test A)) : left M A 1 F = F := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  rw [left_apply]
  exact congrArg (F n) (funext fun i => lt_one (v i))

lemma right_unit (M : VonNeumannAlgebra H) (F : SeriesOf (Test A)) : right M A 1 F = F := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  rw [right_apply]
  exact congrArg (F n) (funext fun i => rt_one (v i))

lemma left_prod (s t : Symbols M) (F : SeriesOf (Test A)) :
    left M A (s*t) F = left M A s (left M A t F) := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [left_apply]
  exact congrArg (F n) (funext fun i => lt_mul (v i) (s i.val).val (t i.val).val)

lemma right_prod (s t : Symbols M) (F : SeriesOf (Test A)) :
    right M A (s*t) F = right M A t (right M A s F) := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [right_apply]
  exact congrArg (F n) (funext fun i => rt_mul (v i) (s i.val).val (t i.val).val)

lemma commute_actions (s t : Symbols M) (F : SeriesOf (Test A)) :
    left M A s (right M A t F) = right M A t (left M A s F) := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [left_apply,right_apply]
  exact congrArg (F n) (funext fun i => lr_comm (v i) (s i.val).val (t i.val).val)

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}

def atMap (T : Maps A) : Test A →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ T

lemma atMap_norm {T : Maps A} (h : ‖T‖ ≤ 1) : ‖atMap T‖ ≤ 1 := by
  refine (atMap T).opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  exact (v.le_opNorm T).trans (mul_le_of_le_one_right (norm_nonneg v) h)

lemma incl_norm (A : VonNeumannAlgebra H) : ‖incl A‖ ≤ 1 := by
  refine (incl A).opNorm_le_bound zero_le_one fun a => ?_
  rw [one_mul]
  exact le_rfl

lemma evaluation_norm (A : VonNeumannAlgebra H) : ‖evaluation A‖ ≤ 1 :=
  atMap_norm (incl_norm A)

lemma supported_same {v : Test A} (hv : v ∈ supported M A)
    {T U : Maps A} (h : ∀ a : Space A, a.val ∈ M → T a = U a) : v T = v U := by
  have he := hv (T-U) fun a ha => sub_eq_zero.mpr (h a ha)
  exact sub_eq_zero.mp ((map_sub v T U).symm.trans he)

variable [Nontrivial H]

lemma supported_comm {v : Test A} (hv : v ∈ supported M A) (x : multipliers M) :
    evaluation A (ltTest A x.val v) = evaluation A (rtTest A x.val v) := by
  apply supported_same hv (T := lm A x.val (incl A)) (U := rm A x.val (incl A))
  intro a ha
  exact ((VonNeumannAlgebra.mem_commutant_iff.mp x.property.1) a.val ha).symm

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
lemma is_derivation_of_mem {F : SeriesOf (Test A)}
    (h : ∀ s, delta M A F s ∈ coefficients (supported M A)) :
    derivation M A (delta M A F) := by
  refine ⟨h,fun s t => ?_⟩
  unfold delta
  rw [left_prod,right_prod,map_sub,map_sub,commute_actions]
  exact (sub_add_sub_cancel _ _ _).symm

lemma inner_derivation {F : SeriesOf (Test A)} (hf : F ∈ coefficients (supported M A)) :
    derivation M A (delta M A F) :=
  is_derivation_of_mem (fun s =>
    (coefficients (supported M A)).sub_mem (left_mem s hf) (right_mem s hf))

set_option maxHeartbeats 900000 in
theorem valid_class (M A : VonNeumannAlgebra H) : derivation M A (obstruction M A) := by
  apply is_derivation_of_mem
  intro s
  refine ⟨⟨2,fun n => ?_⟩,?_⟩
  · let F := powers (evaluation A)
    change ‖left M A s F n - right M A s F n‖ ≤ 2
    have h : ‖F n‖ ≤ 1 := power_norm (evaluation_norm A) n
    have hl := slots_norm (fun i => ltTest A (s i).val)
      (fun i => lt_norm (A := A) (s i).property.2) F n
    have hr := slots_norm (fun i => rtTest A (s i).val)
      (fun i => rt_norm (A := A) (s i).property.2) F n
    exact (norm_sub_le _ _).trans ((add_le_add (hl.trans h) (hr.trans h)).trans (by norm_num))
  intro n v hv
  change left M A s _ n v - right M A s _ n v = 0
  rw [sub_eq_zero,left_apply,right_apply,power_apply,power_apply]
  exact Finset.prod_congr rfl (fun i _ => supported_comm (hv i) (s i.val))

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}
variable [Nontrivial H]

def central (M : VonNeumannAlgebra H) (F : SeriesOf (Test A)) : Prop :=
  ∀ s, left M A s F = right M A s F

lemma commute_values {P : Maps A} (h : ∀ a, P a ∈ M)
    (s : multipliers M) (v : Test A) : atMap P (ltTest A s.val v) = atMap P (rtTest A s.val v) := by
  change v (lm A s.val P) = v (rm A s.val P)
  apply congrArg v
  apply ContinuousLinearMap.ext
  intro a
  exact (VonNeumannAlgebra.mem_commutant_iff.mp s.property.1 _ (h a)).symm

lemma central_powers {P : Maps A} (h : ∀ a, P a ∈ M) :
    central M (powers (atMap P)) := by
  intro s
  funext n
  apply ContinuousMultilinearMap.ext
  intro v
  rw [left_apply,right_apply,power_apply,power_apply]
  exact Finset.prod_congr rfl (fun i _ => commute_values h (s i.val) (v i))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
lemma boundary_sub (F G : SeriesOf (Test A)) (s : Symbols M) :
    delta M A (F-G) s = delta M A F s - delta M A G s := by
  unfold delta
  rw [map_sub,map_sub,sub_sub_sub_comm]

/-- Subtract the tensor powers of the projection from those of the
inclusion. The difference is a bounded cochain in the coefficient module. -/
theorem forward (h : hasProjection M A) : classZero M A (obstruction M A) := by
  obtain ⟨P,hp,hout,hfix⟩ := h
  let F := powers (evaluation A)
  let G := powers (atMap (A := A) P)
  refine ⟨F-G,⟨⟨2,?_⟩,?_⟩,?_⟩
  · intro n
    have hf : ‖F n‖ ≤ 1 := power_norm (evaluation_norm A) n
    have hg : ‖G n‖ ≤ 1 := power_norm (atMap_norm (A := A) (T := P) hp.le) n
    exact (norm_sub_le _ _).trans ((add_le_add hf hg).trans (by norm_num))
  · intro n v hv
    change F n v - G n v = 0
    unfold F G
    rw [sub_eq_zero,power_apply,power_apply]
    exact Finset.prod_congr rfl fun i _ =>
      supported_same (hv i) (T := incl A) (U := P) (fun a ha => (hfix a ha).symm)
  · funext s
    change delta M A F s = delta M A (F-G) s
    have e : delta M A G s = 0 := sub_eq_zero.mpr (central_powers hout s)
    rw [boundary_sub,e,sub_zero]

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}
variable [Nontrivial H]

/-- A vanishing class gives a bounded central lift of all powers at once. -/
lemma central_lift (hz : classZero M A (obstruction M A)) :
    ∃ F : SeriesOf (Test A), central M F ∧ (∃ K : ℝ, ∀ n, ‖F n‖ ≤ K) ∧
      ∀ n (v : Fin n → Test A), (∀ i, v i ∈ supported M A) →
        F n v = powers (evaluation A) n v := by
  obtain ⟨G,⟨⟨K,hK⟩,hw⟩,e⟩ := hz
  let I := powers (evaluation A)
  refine ⟨I-G,?_,⟨1+K,?_⟩,?_⟩
  · intro s
    apply sub_eq_zero.mp
    change delta M A (I-G) s = 0
    rw [boundary_sub]
    exact sub_eq_zero.mpr (congrFun e s)
  · intro n
    have h : ‖I n‖ ≤ 1 := power_norm (evaluation_norm A) n
    exact (norm_sub_le (I n) (G n)).trans (add_le_add h (hK n))
  · intro n v hv
    change I n v - G n v = I n v
    rw [hw n v hv,sub_zero]

/-- Relations generated by a single commutant multiplier. -/
def differences (M A : VonNeumannAlgebra H) : Submodule ℂ (Test A) :=
  Submodule.span ℂ {u | ∃ s : multipliers M, ∃ v : Test A,
    u = ltTest A s.val v - rtTest A s.val v}

/-- Switch on one coordinate only. Independence of the multipliers
is what lets us descend in every variable, even off the diagonal. -/
lemma central_slot {F : SeriesOf (Test A)} (hf : central M F) (n : ℕ)
    (x : Fin n → Test A) (i : Fin n) (s : multipliers M) (v : Test A) :
    F n (Function.update x i (ltTest A s.val v)) =
      F n (Function.update x i (rtTest A s.val v)) := by
  let u : Symbols M := fun k => if k = i.val then s else 1
  let y := Function.update x i v
  have e := congrArg (fun g : SeriesOf (Test A) => g n y) (hf u)
  change left M A u F n y = right M A u F n y at e
  rw [left_apply,right_apply] at e
  have el : (fun k : Fin n => ltTest A (u k.val).val (y k)) =
      Function.update x i (ltTest A s.val v) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [u,y]
    have hn : k.val ≠ i.val := fun h => hk (Fin.ext h)
    simp only [u,y,if_neg hn,Function.update_of_ne hk]
    exact lt_one (x k)
  have er : (fun k : Fin n => rtTest A (u k.val).val (y k)) =
      Function.update x i (rtTest A s.val v) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [u,y]
    have hn : k.val ≠ i.val := fun h => hk (Fin.ext h)
    simp only [u,y,if_neg hn,Function.update_of_ne hk]
    exact rt_one (x k)
  rwa [el,er] at e

lemma slot_zero {F : SeriesOf (Test A)} (hf : central M F) (n : ℕ)
    (x : Fin n → Test A) (i : Fin n) :
    ∀ j ∈ differences M A, F n (Function.update x i j) = 0 := by
  let L := (F n).toContinuousLinearMap x i
  have hl : differences M A ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,v,rfl⟩
    change F n (Function.update x i (ltTest A s.val v - rtTest A s.val v)) = 0
    rw [(F n).map_update_sub,central_slot hf n x i s v,sub_self]
  exact fun _ hj => hl hj

lemma lift_functional (hz : classZero M A (obstruction M A)) :
    ∃ q : Test A →L[ℂ] ℂ, ‖q‖ ≤ 1 ∧
      (∀ w ∈ supported M A, q w = evaluation A w) ∧
        (∀ j ∈ differences M A, q j = 0) := by
  obtain ⟨F,hf,hK,hw⟩ := central_lift hz
  exact amplify (supported M A) (differences M A) (evaluation A) F hK hw (slot_zero hf)

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}

/-- Riesz representation with the inner product linear in the second slot. -/
lemma represent_vector (f : H → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (ha : ∀ y z, f (y+z) = f y + f z)
    (hs : ∀ (c : ℂ) y, f (c • y) = star c * f y)
    (hn : ∀ y, ‖f y‖ ≤ C * ‖y‖) :
    ∃ x : H, ‖x‖ ≤ C ∧ ∀ y, ⟪y,x⟫_ℂ = f y := by
  let l : H →ₗ[ℂ] ℂ :=
    { toFun := fun y => star (f y)
      map_add' := by intro y z; rw [ha,star_add]
      map_smul' := by
        intro c y
        change star (f (c • y)) = c * star (f y)
        rw [hs,star_mul,star_star,mul_comm] }
  have hb (y : H) : ‖l y‖ ≤ C * ‖y‖ := by
    change ‖star (f y)‖ ≤ _
    rw [norm_star]
    exact hn y
  let L := l.mkContinuous C hb
  refine ⟨(InnerProductSpace.toDual ℂ H).symm L,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact l.mkContinuous_norm_le hc hb
  · intro y
    rw [← inner_conj_symm,InnerProductSpace.toDual_symm_apply,starRingEnd_apply]
    exact star_star (f y)

lemma represent_operator (B : H → H → ℂ) {K : ℝ} (hk : 0 ≤ K)
    (ha : ∀ x x' y, B (x+x') y = B x y + B x' y)
    (hs : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (ha' : ∀ x y z, B x (y+z) = B x y + B x z)
    (hs' : ∀ x (c : ℂ) y, B x (c • y) = star c * B x y)
    (hn : ∀ x y, ‖B x y‖ ≤ K * ‖x‖ * ‖y‖) :
    ∃ T : Op H, ‖T‖ ≤ K ∧ ∀ x y, ⟪y,T x⟫_ℂ = B x y := by
  choose T hT he using fun x => represent_vector (B x)
    (mul_nonneg hk (norm_nonneg x)) (ha' x) (hs' x) (hn x)
  let t : H →ₗ[ℂ] H :=
    { toFun := T
      map_add' := by
        intro x x'
        apply ext_inner_left ℂ
        intro y
        rw [inner_add_right,he,he,he,ha]
      map_smul' := by
        intro c x
        change T (c • x) = c • T x
        apply ext_inner_left ℂ
        intro y
        rw [inner_smul_right,he,he,hs] }
  exact ⟨t.mkContinuous K hT,t.mkContinuous_norm_le hk hT,he⟩

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}

/-- Matrix coefficient of T(a), considered as a functional of T. -/
def vec (a : Space A) (x y : H) : Test A :=
  (innerSL ℂ y).comp (((ContinuousLinearMap.apply ℂ H) x).comp
    ((ContinuousLinearMap.apply ℂ (Op H)) a))

lemma vec_apply (a : Space A) (x y : H) (T : Maps A) :
    vec a x y T = ⟪y,T a x⟫_ℂ := rfl

lemma vec_norm (a : Space A) (x y : H) : ‖vec a x y‖ ≤ ‖a‖ * ‖x‖ * ‖y‖ := by
  apply (vec a x y).opNorm_le_bound (by positivity)
  intro T
  rw [vec_apply]
  calc
    ‖⟪y,T a x⟫_ℂ‖ ≤ ‖y‖ * ‖T a x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * ((‖T‖ * ‖a‖) * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((T a).le_opNorm x |>.trans
        (mul_le_mul_of_nonneg_right (T.le_opNorm a) (norm_nonneg _))) (norm_nonneg _)
    _ = ‖a‖ * ‖x‖ * ‖y‖ * ‖T‖ := by ac_rfl

lemma vec_supported (a : Space A) (ha : a.val ∈ M) (x y : H) :
    vec a x y ∈ supported M A := by
  intro T ht
  rw [vec_apply,ht a ha]
  simp

lemma lt_vec (s : Op H) (a : Space A) (x y : H) :
    ltTest A s (vec a x y) = vec a x (star s y) := by
  apply ContinuousLinearMap.ext
  intro T
  rw [lt_apply,vec_apply,lm_apply,vec_apply,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

lemma rt_vec (s : Op H) (a : Space A) (x y : H) :
    rtTest A s (vec a x y) = vec a (s x) y := rfl

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}

lemma vec_add_x (a : Space A) (x x' y : H) :
    vec a (x+x') y = vec a x y + vec a x' y := by
  apply ContinuousLinearMap.ext
  intro T
  rw [add_apply,vec_apply,map_add,inner_add_right,vec_apply,vec_apply]

lemma vec_smul_x (a : Space A) (c : ℂ) (x y : H) :
    vec a (c • x) y = c • vec a x y := by
  apply ContinuousLinearMap.ext
  intro T
  rw [smul_apply,vec_apply,map_smul,inner_smul_right,vec_apply,smul_eq_mul]

lemma vec_add_y (a : Space A) (x y z : H) :
    vec a x (y+z) = vec a x y + vec a x z := by
  apply ContinuousLinearMap.ext
  intro T
  rw [add_apply,vec_apply,inner_add_left,vec_apply,vec_apply]

lemma vec_smul_y (a : Space A) (c : ℂ) (x y : H) :
    vec a x (c • y) = star c • vec a x y := by
  apply ContinuousLinearMap.ext
  intro T
  rw [smul_apply,vec_apply,inner_smul_left,starRingEnd_apply,vec_apply,smul_eq_mul]

lemma vec_add (a b : Space A) (x y : H) :
    vec (a+b) x y = vec a x y + vec b x y := by
  apply ContinuousLinearMap.ext
  intro T
  rw [add_apply,vec_apply,map_add,add_apply,inner_add_right,vec_apply,vec_apply]

lemma vec_smul (c : ℂ) (a : Space A) (x y : H) :
    vec (c • a) x y = c • vec a x y := by
  apply ContinuousLinearMap.ext
  intro T
  rw [smul_apply,vec_apply,map_smul,smul_apply,inner_smul_right,
    vec_apply,smul_eq_mul]

lemma at_operator {q : Test A →L[ℂ] ℂ} (hq : ‖q‖ ≤ 1) (a : Space A) :
    ∃ T : Op H, ‖T‖ ≤ ‖a‖ ∧ ∀ x y, ⟪y,T x⟫_ℂ = q (vec a x y) := by
  apply represent_operator (fun x y => q (vec a x y)) (norm_nonneg a)
  · intro x x' y
    rw [vec_add_x,map_add]
  · intro c x y
    rw [vec_smul_x,map_smul,smul_eq_mul]
  · intro x y z
    rw [vec_add_y,map_add]
  · intro x c y
    rw [vec_smul_y,map_smul,smul_eq_mul]
  · intro x y
    exact (q.le_of_opNorm_le hq _).trans ((one_mul _).le.trans (vec_norm a x y))

/-- Pass from a functional in the bidual to a concrete operator-valued map. -/
lemma reconstruct {q : Test A →L[ℂ] ℂ} (hq : ‖q‖ ≤ 1) :
    ∃ P : Maps A, ‖P‖ ≤ 1 ∧ ∀ a x y, ⟪y,P a x⟫_ℂ = q (vec a x y) := by
  choose T ht he using fun a => at_operator (A := A) hq a
  let t : Space A →ₗ[ℂ] Op H :=
    { toFun := T
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℂ
        intro y
        rw [add_apply,inner_add_right,he,he,he,vec_add,map_add]
      map_smul' := by
        intro c a
        change T (c • a) = c • T a
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℂ
        intro y
        rw [smul_apply,inner_smul_right,he,he,vec_smul,map_smul,smul_eq_mul] }
  have hb (a : Space A) : ‖t a‖ ≤ 1 * ‖a‖ := by rw [one_mul]; exact ht a
  exact ⟨t.mkContinuous 1 hb,t.mkContinuous_norm_le zero_le_one hb,he⟩

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}
variable [Nontrivial H]

/-- Commuting with the contractions suffices by scaling. -/
lemma in_algebra {z : Op H} (h : ∀ s : multipliers M, s.val * z = z * s.val) :
    z ∈ M := by
  rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro u hu
  let r : ℝ := ‖u‖ + 1
  have hr : 0 < r := by unfold r; positivity
  let c := (r : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  have hn : ‖c • u‖ ≤ 1 := by
    rw [norm_smul,show ‖c‖ = r⁻¹ by rw [show c = (r : ℂ)⁻¹ from rfl,norm_inv,
      Complex.norm_of_nonneg hr.le],mul_comm,← div_eq_mul_inv]
    exact (div_le_one hr).mpr (le_add_of_nonneg_right zero_le_one)
  have hm : c • u ∈ M.commutant :=
    (Space M.commutant).smul_mem c hu
  have e : (c • u) * z = z * (c • u) := h ⟨c • u,hm,hn⟩
  rw [smul_mul_assoc,mul_smul_comm] at e
  exact smul_right_injective (Op H) hc e

lemma in_range {q : Test A →L[ℂ] ℂ} {P : Maps A}
    (hz : ∀ j ∈ differences M A, q j = 0)
    (he : ∀ a x y, ⟪y,P a x⟫_ℂ = q (vec a x y)) (a : Space A) : P a ∈ M := by
  apply in_algebra
  intro s
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have e : q (ltTest A s.val (vec a x y) - rtTest A s.val (vec a x y)) = 0 :=
    hz _ (Submodule.subset_span ⟨s,vec a x y,rfl⟩)
  rw [map_sub,lt_vec,rt_vec,sub_eq_zero] at e
  change ⟪y,s.val (P a x)⟫_ℂ = ⟪y,P a (s.val x)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,he,he]
  exact e

omit [Nontrivial H] in
lemma fixes {q : Test A →L[ℂ] ℂ} {P : Maps A}
    (hw : ∀ w ∈ supported M A, q w = evaluation A w)
    (he : ∀ a x y, ⟪y,P a x⟫_ℂ = q (vec a x y))
    (a : Space A) (ha : a.val ∈ M) : P a = a.val := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [he,hw _ (vec_supported a ha x y)]
  rfl

lemma norm_fixed {P : Maps A} (h : M ≤ A) (hn : ‖P‖ ≤ 1)
    (hf : ∀ a : Space A, a.val ∈ M → P a = a.val) : ‖P‖ = 1 := by
  let a : Space A := ⟨1,h (one_mem M)⟩
  have e := P.le_opNorm a
  rw [hf a (one_mem M)] at e
  change ‖(1 : Op H)‖ ≤ ‖P‖ * ‖(1 : Op H)‖ at e
  rw [norm_one,mul_one] at e
  exact le_antisymm hn e

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}
variable [Nontrivial H]

theorem backward (h : M ≤ A) (hz : classZero M A (obstruction M A)) :
    hasProjection M A := by
  obtain ⟨q,hq,hw,hz'⟩ := lift_functional hz
  obtain ⟨P,hP,he⟩ := reconstruct (A := A) hq
  have hf := fixes (A := A) (M := M) (P := P) hw he
  exact ⟨P,norm_fixed h hP hf,in_range (P := P) hz' he,hf⟩

theorem general (h : M ≤ A) :
    derivation M A (obstruction M A) ∧
    (hasProjection M A ↔ classZero M A (obstruction M A)) :=
  ⟨valid_class M A,forward,backward h⟩

theorem answer {N : VonNeumannAlgebra H} {J : H ≃ₗᵢ⋆[ℂ] H}
    (hn : N ≤ M) (hb : basicConstruction M N A J) :
    derivation M A (obstruction M A) ∧
    (hasProjection M A ↔ classZero M A (obstruction M A)) := by
  apply general
  intro T ht
  exact (hb.2.2 T).mpr fun x hx => (hb.2.1 T).mp ht x (hn hx)

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}
variable [Nontrivial H]

/- The following quotient makes explicit the meaning of classZero.
The actions are linear and unital, preserve coefficients and satisfy
the three bimodule identities proved above. In the free vector space
on the monoid we can compute both differentials on basis elements. -/

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
def cycles (M A : VonNeumannAlgebra H) :
    Submodule ℂ (Symbols M → SeriesOf (Test A)) where
  carrier := {D | derivation M A D}
  zero_mem' := by
    refine ⟨fun _ => (coefficients _).zero_mem,fun s t => ?_⟩
    simp only [Pi.zero_apply,map_zero,add_zero]
  add_mem' := by
    rintro D E ⟨hd,hd'⟩ ⟨he,he'⟩
    refine ⟨fun s => (coefficients _).add_mem (hd s) (he s),fun s t => ?_⟩
    simp only [Pi.add_apply,hd',he',map_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' := by
    rintro c D ⟨hd,hd'⟩
    refine ⟨fun s => (coefficients _).smul_mem c (hd s),fun s t => ?_⟩
    simp only [Pi.smul_apply,hd',map_smul,smul_add]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
def boundaryMap (M A : VonNeumannAlgebra H) :
    ↥(coefficients (supported M A)) →ₗ[ℂ] ↥(cycles M A) where
  toFun F := ⟨delta M A F.val,inner_derivation F.property⟩
  map_add' := by
    intro F G
    apply Subtype.ext
    funext s
    change delta M A (F.val + G.val) s = delta M A F.val s + delta M A G.val s
    unfold delta
    rw [map_add,map_add,add_sub_add_comm]
  map_smul' := by
    intro c F
    apply Subtype.ext
    funext s
    change delta M A (c • F.val) s = c • delta M A F.val s
    unfold delta
    rw [map_smul,map_smul,smul_sub]

abbrev factorSpace {V : Type*} [AddCommGroup V] [Module ℂ V] (B : Submodule ℂ V) := V ⧸ B

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
/-- First Hochschild cohomology, computed on the monoid basis. -/
abbrev H1 (M A : VonNeumannAlgebra H) :=
  factorSpace (V := ↥(cycles M A)) (by exact LinearMap.range (boundaryMap M A))

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
def cls (M A : VonNeumannAlgebra H) : H1 M A :=
  Submodule.Quotient.mk (⟨obstruction M A,valid_class M A⟩ : cycles M A)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
lemma quotient_zero (M A : VonNeumannAlgebra H) :
    cls M A = 0 ↔ classZero M A (obstruction M A) := by
  unfold cls
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨G,hg⟩
    exact ⟨G.val,G.property,congrArg Subtype.val hg.symm⟩
  · rintro ⟨G,hg,e⟩
    exact ⟨⟨G,hg⟩,Subtype.ext e.symm⟩

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
theorem criterion (h : M ≤ A) : hasProjection M A ↔ cls M A = 0 :=
  (general h).2.trans (quotient_zero M A).symm

end

section
/- Extend the computation on the monoid to arbitrary elements of
the complex monoid algebra. This also proves that the basis test
for a coboundary uses exactly the usual inner derivations. -/
variable {S V : Type*} [Monoid S] [AddCommGroup V] [Module ℂ V]

def linearize (f : S → V) : MonoidAlgebra ℂ S →ₗ[ℂ] V :=
  (MonoidAlgebra.basis S ℂ).constr ℂ f

lemma on_generator (f : S → V) (s : S) :
    linearize f (MonoidAlgebra.of ℂ S s) = f s := by
  rw [MonoidAlgebra.of_apply,← MonoidAlgebra.basis_apply]
  exact Module.Basis.constr_basis _ _ _ _

lemma linearize_mem (W : Submodule ℂ V) {f : S → V}
    (hf : ∀ s, f s ∈ W) (x : MonoidAlgebra ℂ S) :
    linearize f x ∈ W := by
  induction x using MonoidAlgebra.induction_on with
  | of s => rw [on_generator]; exact hf s
  | add x y hx hy => rw [map_add]; exact W.add_mem hx hy
  | smul c x hx => rw [map_smul]; exact W.smul_mem c hx

lemma extend_derivation (L R : S → V →ₗ[ℂ] V) (D : S → V)
    (hd : ∀ s t, D (s*t) = L s (D t) + R t (D s)) (x y : MonoidAlgebra ℂ S) :
    linearize D (x*y) =
      linearize L x (linearize D y) + linearize R y (linearize D x) := by
  induction x using MonoidAlgebra.induction_on with
  | of s =>
    induction y using MonoidAlgebra.induction_on with
    | of t => rw [← map_mul]; simp only [on_generator,hd]
    | add y z hy hz =>
      rw [mul_add,map_add,hy,hz,map_add,map_add,map_add,LinearMap.add_apply,add_add_add_comm]
    | smul c y hy =>
      rw [mul_smul_comm,map_smul,hy,map_smul,map_smul,map_smul,LinearMap.smul_apply,smul_add]
  | add x z hx hz =>
    rw [add_mul,map_add,hx,hz,map_add,LinearMap.add_apply,map_add,map_add,add_add_add_comm]
  | smul c x hx =>
    rw [smul_mul_assoc,map_smul,hx,map_smul,LinearMap.smul_apply,map_smul,map_smul,smul_add]

lemma extend_inner (L R : S → V →ₗ[ℂ] V) (D : S → V) (F : V) :
    D = (fun s => L s F - R s F) ↔
      ∀ x : MonoidAlgebra ℂ S, linearize D x = linearize L x F - linearize R x F := by
  constructor
  · intro e x
    induction x using MonoidAlgebra.induction_on with
    | of s => rw [on_generator,on_generator,on_generator]; exact congrFun e s
    | add x y hx hy =>
      rw [map_add,hx,hy,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,add_sub_add_comm]
    | smul c x hx =>
      rw [map_smul,hx,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_sub]
  · intro h
    funext s
    simpa only [on_generator] using h (MonoidAlgebra.of ℂ S s)

end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A M : VonNeumannAlgebra H}
variable [Nontrivial H]

/-- On the whole monoid algebra this really is a linear derivation
with values in the prescribed submodule. -/
theorem algebra_cocycle (M A : VonNeumannAlgebra H) :
    (∀ x : MonoidAlgebra ℂ (Symbols M), linearize (obstruction M A) x ∈
      coefficients (supported M A)) ∧
    ∀ x y : MonoidAlgebra ℂ (Symbols M), linearize (obstruction M A) (x*y) =
      linearize (left M A) x (linearize (obstruction M A) y) +
      linearize (right M A) y (linearize (obstruction M A) x) :=
  ⟨linearize_mem _ (valid_class M A).1,extend_derivation _ _ _ (valid_class M A).2⟩

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 155000 in
theorem algebra_criterion (h : M ≤ A) :
    hasProjection M A ↔
      ∃ F ∈ coefficients (supported M A), ∀ x : MonoidAlgebra ℂ (Symbols M),
        linearize (obstruction M A) x = linearize (left M A) x F - linearize (right M A) x F := by
  rw [(general h).2]
  exact exists_congr (fun F => and_congr_right fun _ =>
    extend_inner (left M A) (right M A) (obstruction M A) F)

end

end
end Relative

theorem OMA.solution : type_of% @OMA.S_mo_284467.main := by
  intro H _ _ _ _ M N A J _ hn hb
  exact Relative.answer hn hb
