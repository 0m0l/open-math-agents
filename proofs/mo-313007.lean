import OMAStatements.S_mo_313007

open CategoryTheory

namespace MO313007

abbrev K := ZMod 2

lemma zmod2_eq_one_of_ne_zero : ∀ z : K, z ≠ 0 → z = 1 := by decide

/-- Rank function on the 6-element poset {0} < {1,2} < {3,4} < {5}. -/
def rk : Fin 6 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 3

/-- Poset order a ≤ b iff a = b or rk a < rk b. -/
def leP (a b : Fin 6) : Bool :=
  (a == b) || decide (rk a < rk b)

lemma leP_refl : ∀ a : Fin 6, leP a a = true := by decide

lemma leP_trans : ∀ a b c : Fin 6, leP a b = true → leP b c = true → leP a c = true := by
  decide

lemma leP_antisymm : ∀ a b : Fin 6, leP a b = true → leP b a = true → a = b := by decide

lemma leP_rk_le : ∀ a b : Fin 6, leP a b = true → rk a ≤ rk b := by decide

lemma leP_false_of_rk_le_ne : ∀ a b : Fin 6, rk b ≤ rk a → a ≠ b → leP a b = false := by
  decide

lemma leP_zero : ∀ i : Fin 6, leP 0 i = true := by decide

lemma leP_five : ∀ i : Fin 6, leP i 5 = true := by decide

/-- Incidence subalgebra of the 6-vertex poset inside M_6(ZMod 2). -/
def incSubalg : Subalgebra K (Matrix (Fin 6) (Fin 6) K) where
  carrier := {M | ∀ i j : Fin 6, M i j ≠ 0 → leP j i = true}
  mul_mem' {A B} hA hB i j hij := by
    rw [Matrix.mul_apply] at hij
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    exact leP_trans j l i (hB l j (right_ne_zero_of_mul hl)) (hA i l (left_ne_zero_of_mul hl))
  one_mem' i j hij := by
    by_cases h : i = j
    · subst h; exact leP_refl i
    · exfalso; exact hij (by simp [h])
  add_mem' {A B} hA hB i j hij := by
    by_cases h1 : A i j = 0
    · apply hB i j
      intro h2
      exact hij (by simp [h1, h2])
    · exact hA i j h1
  zero_mem' i j hij := by simp at hij
  algebraMap_mem' c i j hij := by
    by_cases h : i = j
    · subst h; exact leP_refl i
    · exfalso; exact hij (by simp [Algebra.algebraMap_eq_smul_one, h])

abbrev Alg := incSubalg

instance : FiniteDimensional K Alg := inferInstance

lemma alg_ext {A B : Alg} (h : ∀ i j, A.val i j = B.val i j) : A = B :=
  Subtype.ext (Matrix.ext h)

/-- Matrix unit E_{i, j} in Alg for j ≤_P i. -/
def E (i j : Fin 6) (h : leP j i = true) : Alg :=
  ⟨Matrix.single i j (1 : K), fun a b hab => by
    by_cases h1 : i = a ∧ j = b
    · rcases h1 with ⟨rfl, rfl⟩; exact h
    · exfalso; exact hab (by simp [Matrix.single, h1])⟩

/-- Diagonal vertex idempotent e_k = E_{k, k}. -/
def eIdem (k : Fin 6) : Alg := E k k (leP_refl k)

lemma E_val (i j : Fin 6) (h : leP j i = true) (a b : Fin 6) :
    (E i j h).val a b = if i = a ∧ j = b then 1 else 0 := by
  simp [E, Matrix.single]

lemma E_mul_val (i j : Fin 6) (h : leP j i = true) (M : Alg) (a b : Fin 6) :
    (E i j h * M).val a b = if a = i then M.val j b else 0 := by
  change (Matrix.single i j (1 : K) * M.val) a b = _
  rw [Matrix.mul_apply]
  by_cases ha : a = i
  · subst ha
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro l _ hlj
      simp [Matrix.single, Ne.symm hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro l _
    simp [Matrix.single, Ne.symm ha]

lemma mul_E_val (M : Alg) (i j : Fin 6) (h : leP j i = true) (a b : Fin 6) :
    (M * E i j h).val a b = if b = j then M.val a i else 0 := by
  change (M.val * Matrix.single i j (1 : K)) a b = _
  rw [Matrix.mul_apply]
  by_cases hb : b = j
  · subst hb
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp [Matrix.single]
    · intro l _ hli
      simp [Matrix.single, Ne.symm hli]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hb]
    apply Finset.sum_eq_zero
    intro l _
    simp [Matrix.single, Ne.symm hb]

lemma E_mul_E (i j k l : Fin 6) (h1 : leP j i = true) (h2 : leP l k = true) :
    E i j h1 * E k l h2 =
      if hjk : j = k then E i l (leP_trans l k i h2 (hjk ▸ h1)) else 0 := by
  apply alg_ext
  intro a b
  rw [E_mul_val]
  by_cases hjk : j = k
  · subst hjk
    rw [dif_pos rfl, E_val, E_val]
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  · rw [dif_neg hjk]
    simp [E_val, Ne.symm hjk]

lemma sum_eIdem : (∑ k : Fin 6, eIdem k) = (1 : Alg) := by
  apply alg_ext
  intro a b
  have hv : (∑ k : Fin 6, eIdem k).val = ∑ k : Fin 6, (eIdem k).val :=
    AddSubmonoidClass.coe_finsetSum _ _
  rw [hv, Matrix.sum_apply]
  change (∑ k : Fin 6, (eIdem k).val a b) = (1 : Matrix (Fin 6) (Fin 6) K) a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq, Finset.sum_eq_single a]
    · simp [eIdem, E_val]
    · intro k _ hka; simp [eIdem, E_val, hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [Matrix.one_apply_ne hab]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hka : k = a
    · subst hka; simp [eIdem, E_val, hab]
    · simp [eIdem, E_val, hka]

lemma E_mul_decomp (k i : Fin 6) (h : leP i k = true) (M : Alg) :
    E k i h * M =
      ∑ j : Fin 6, if hj : leP j k = true then (M.val i j) • E k j hj else 0 := by
  apply alg_ext
  intro a b
  rw [E_mul_val]
  have hv : (∑ j : Fin 6, if hj : leP j k = true then (M.val i j) • E k j hj else 0).val =
      ∑ j : Fin 6, (if hj : leP j k = true then (M.val i j) • E k j hj else 0).val :=
    AddSubmonoidClass.coe_finsetSum _ _
  rw [hv, Matrix.sum_apply]
  rw [Finset.sum_eq_single b]
  · by_cases hbk : leP b k = true
    · rw [dif_pos hbk]
      change (if a = k then M.val i b else 0) = M.val i b * (E k b hbk).val a b
      rw [E_val]
      by_cases ha : a = k
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    · rw [dif_neg hbk]
      change (if a = k then M.val i b else 0) = 0
      by_cases ha : a = k
      · rw [if_pos ha]
        by_contra hM
        exact hbk (leP_trans b i k (M.prop i b hM) h)
      · rw [if_neg ha]
  · intro j _ hjb
    by_cases hjk : leP j k = true
    · rw [dif_pos hjk]
      change M.val i j * (E k j hjk).val a b = 0
      rw [E_val]
      simp [hjb]
    · rw [dif_neg hjk]; rfl
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Left projective column module P_k = {v : Fin 6 -> K | supp v ⊆ ↑k}. -/
structure ProjMod (k : Fin 6) where
  val : Fin 6 → K
  supp : ∀ i : Fin 6, val i ≠ 0 → leP k i = true

lemma ProjMod.ext {k : Fin 6} {u v : ProjMod k} (h : ∀ i, u.val i = v.val i) : u = v := by
  cases u; cases v; congr; exact funext h

instance (k : Fin 6) : Zero (ProjMod k) where
  zero := ⟨0, fun _ h => absurd rfl h⟩

instance (k : Fin 6) : Add (ProjMod k) where
  add u v := ⟨u.val + v.val, fun i hi => by
    by_cases hu : u.val i = 0
    · apply v.supp i
      intro hv; exact hi (by simp [hu, hv])
    · exact u.supp i hu⟩

instance (k : Fin 6) : Neg (ProjMod k) where
  neg u := ⟨-u.val, fun i hi => u.supp i (by simpa using hi)⟩

instance (k : Fin 6) : Sub (ProjMod k) where
  sub u v := ⟨u.val - v.val, fun i hi => by
    by_cases hu : u.val i = 0
    · apply v.supp i
      intro hv; exact hi (by simp [hu, hv])
    · exact u.supp i hu⟩

instance (k : Fin 6) : AddCommGroup (ProjMod k) where
  add_assoc a b c := ProjMod.ext fun i => add_assoc (a.val i) (b.val i) (c.val i)
  zero_add a := ProjMod.ext fun i => zero_add (a.val i)
  add_zero a := ProjMod.ext fun i => add_zero (a.val i)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ProjMod.ext fun i => neg_add_cancel (a.val i)
  add_comm a b := ProjMod.ext fun i => add_comm (a.val i) (b.val i)
  sub_eq_add_neg a b := ProjMod.ext fun i => sub_eq_add_neg (a.val i) (b.val i)

instance (k : Fin 6) : SMul Alg (ProjMod k) where
  smul M v := ⟨M.val.mulVec v.val, fun i hi => by
    rw [Matrix.mulVec, dotProduct] at hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact leP_trans k j i (v.supp j (right_ne_zero_of_mul hj)) (M.prop i j (left_ne_zero_of_mul hj))⟩

instance (k : Fin 6) : Module Alg (ProjMod k) where
  one_smul v := ProjMod.ext fun i => by
    change (1 : Matrix (Fin 6) (Fin 6) K).mulVec v.val i = v.val i
    simp
  mul_smul M N v := ProjMod.ext fun i => by
    change (M.val * N.val).mulVec v.val i = M.val.mulVec (N.val.mulVec v.val) i
    rw [Matrix.mulVec_mulVec]
  smul_zero M := ProjMod.ext fun i => by
    change M.val.mulVec 0 i = 0
    simp
  smul_add M u v := ProjMod.ext fun i => by
    change M.val.mulVec (u.val + v.val) i = M.val.mulVec u.val i + M.val.mulVec v.val i
    rw [Matrix.mulVec_add]; rfl
  add_smul M N v := ProjMod.ext fun i => by
    change (M.val + N.val).mulVec v.val i = M.val.mulVec v.val i + N.val.mulVec v.val i
    rw [Matrix.add_mulVec]; rfl
  zero_smul v := ProjMod.ext fun i => by
    change (0 : Matrix (Fin 6) (Fin 6) K).mulVec v.val i = 0
    simp

/-- Decomposition of the regular module Alg into the 6 projective column modules. -/
def algEquivProj : Alg ≃ₗ[Alg] (∀ k : Fin 6, ProjMod k) where
  toFun M k := ⟨fun i => M.val i k, fun i hi => M.prop i k hi⟩
  invFun f := ⟨fun i k => (f k).val i, fun i k hi => (f k).supp i hi⟩
  left_inv M := alg_ext fun _ _ => rfl
  right_inv f := funext fun k => ProjMod.ext fun _ => rfl
  map_add' _ _ := funext fun _ => ProjMod.ext fun _ => rfl
  map_smul' M N := funext fun k => ProjMod.ext fun i => by
    change (M.val * N.val) i k = (M.val.mulVec fun j => N.val j k) i
    rfl

/-- Inclusion of ProjMod k into Alg as the k-th column. -/
def projInclAlg (k : Fin 6) : ProjMod k →ₗ[Alg] Alg :=
  algEquivProj.symm.toLinearMap.comp (LinearMap.single Alg ProjMod k)

/-- Projection of Alg onto the k-th column ProjMod k. -/
def algProjCol (k : Fin 6) : Alg →ₗ[Alg] ProjMod k :=
  (LinearMap.proj k).comp algEquivProj.toLinearMap

lemma algProjCol_comp_projInclAlg (k : Fin 6) :
    (algProjCol k).comp (projInclAlg k) = LinearMap.id := by
  ext v
  simp [algProjCol, projInclAlg]

instance instProjectiveProjMod (k : Fin 6) : Module.Projective Alg (ProjMod k) :=
  Module.Projective.of_split (projInclAlg k) (algProjCol k) (algProjCol_comp_projInclAlg k)

/-- Canonical generator of ProjMod k supported at k. -/
def projGen (k : Fin 6) : ProjMod k :=
  ⟨fun i => if i = k then 1 else 0, fun i hi => by
    by_cases hik : i = k
    · subst hik; exact leP_refl i
    · simp [hik] at hi⟩

lemma projMod_smul_gen (k : Fin 6) (M : Alg) (i : Fin 6) :
    (M • projGen k).val i = M.val i k := by
  change (M.val.mulVec (projGen k).val) i = M.val i k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp [projGen]
  · intro j _ hjk; simp [projGen, hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma eIdem_smul_projMod (a k : Fin 6) (v : ProjMod k) (i : Fin 6) :
    (eIdem a • v).val i = if i = a then v.val a else 0 := by
  change ((eIdem a).val.mulVec v.val) i = _
  rw [Matrix.mulVec, dotProduct]
  by_cases hia : i = a
  · subst hia
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp [eIdem, E_val]
    · intro j _ hji; simp [eIdem, E_val, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hia]
    apply Finset.sum_eq_zero
    intro j _
    simp [eIdem, E_val, Ne.symm hia]

/-- Evaluation map from ProjMod k into any Alg-module X sending projGen k to eIdem k • x. -/
def projToMod {X : Type} [AddCommGroup X] [Module Alg X] (k : Fin 6) (x : X) :
    ProjMod k →ₗ[Alg] X where
  toFun v := (projInclAlg k v) • x
  map_add' u v := by rw [map_add, add_smul]
  map_smul' M v := by rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul]

lemma projToMod_gen {X : Type} [AddCommGroup X] [Module Alg X] (k : Fin 6) (x : X) :
    projToMod k x (projGen k) = eIdem k • x := by
  change (projInclAlg k (projGen k)) • x = eIdem k • x
  congr 1
  apply alg_ext
  intro i j
  change (algEquivProj.symm (Pi.single k (projGen k))).val i j = (eIdem k).val i j
  by_cases hjk : j = k
  · subst hjk
    change (Pi.single (M := ProjMod) j (projGen j) j).val i = (eIdem j).val i j
    rw [Pi.single_eq_same]
    by_cases hij : i = j
    · subst hij; simp [projGen, eIdem, E_val]
    · simp [projGen, eIdem, E_val, hij, Ne.symm hij]
  · have h0 : (Pi.single (M := ProjMod) k (projGen k) j) = 0 := Pi.single_eq_of_ne hjk _
    change (Pi.single (M := ProjMod) k (projGen k) j).val i = (eIdem k).val i j
    rw [h0]
    simp [eIdem, E_val, Ne.symm hjk]
    rfl

/-- Left injective module J_k = {v : Fin 6 -> K | supp v ⊆ ↓k}. -/
structure InjMod (k : Fin 6) where
  val : Fin 6 → K
  supp : ∀ i : Fin 6, val i ≠ 0 → leP i k = true

lemma InjMod.ext {k : Fin 6} {u v : InjMod k} (h : ∀ i, u.val i = v.val i) : u = v := by
  cases u; cases v; congr; exact funext h

instance (k : Fin 6) : Zero (InjMod k) where
  zero := ⟨0, fun _ h => absurd rfl h⟩

instance (k : Fin 6) : Add (InjMod k) where
  add u v := ⟨u.val + v.val, fun i hi => by
    by_cases hu : u.val i = 0
    · apply v.supp i
      intro hv; exact hi (by simp [hu, hv])
    · exact u.supp i hu⟩

instance (k : Fin 6) : Neg (InjMod k) where
  neg u := ⟨-u.val, fun i hi => u.supp i (by simpa using hi)⟩

instance (k : Fin 6) : Sub (InjMod k) where
  sub u v := ⟨u.val - v.val, fun i hi => by
    by_cases hu : u.val i = 0
    · apply v.supp i
      intro hv; exact hi (by simp [hu, hv])
    · exact u.supp i hu⟩

instance (k : Fin 6) : AddCommGroup (InjMod k) where
  add_assoc a b c := InjMod.ext fun i => add_assoc (a.val i) (b.val i) (c.val i)
  zero_add a := InjMod.ext fun i => zero_add (a.val i)
  add_zero a := InjMod.ext fun i => add_zero (a.val i)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := InjMod.ext fun i => neg_add_cancel (a.val i)
  add_comm a b := InjMod.ext fun i => add_comm (a.val i) (b.val i)
  sub_eq_add_neg a b := InjMod.ext fun i => sub_eq_add_neg (a.val i) (b.val i)

instance (k : Fin 6) : SMul Alg (InjMod k) where
  smul M v := ⟨fun i => if leP i k = true then M.val.mulVec v.val i else 0,
    fun i hi => by
      by_cases hik : leP i k = true
      · exact hik
      · simp [hik] at hi⟩

lemma injMod_zero_val (k i : Fin 6) : (0 : InjMod k).val i = 0 := rfl

lemma injMod_add_val {k : Fin 6} (u v : InjMod k) (i : Fin 6) :
    (u + v).val i = u.val i + v.val i := rfl

lemma injMod_sum_val {ι : Type*} {k : Fin 6} (s : Finset ι) (f : ι → InjMod k) (i : Fin 6) :
    (∑ a ∈ s, f a).val i = ∑ a ∈ s, (f a).val i := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, injMod_add_val, ih]

lemma injMod_smul_val (k : Fin 6) (M : Alg) (v : InjMod k) (i : Fin 6) :
    (M • v).val i = if leP i k = true then M.val.mulVec v.val i else 0 := rfl

instance (k : Fin 6) : Module Alg (InjMod k) where
  one_smul v := InjMod.ext fun i => by
    rw [injMod_smul_val]
    by_cases hik : leP i k = true
    · rw [if_pos hik]
      change (1 : Matrix (Fin 6) (Fin 6) K).mulVec v.val i = v.val i
      simp
    · rw [if_neg hik]
      symm
      by_contra hv
      exact hik (v.supp i hv)
  mul_smul M N v := InjMod.ext fun i => by
    rw [injMod_smul_val, injMod_smul_val]
    by_cases hik : leP i k = true
    · rw [if_pos hik, if_pos hik]
      change (M.val * N.val).mulVec v.val i =
        M.val.mulVec (fun l => if leP l k = true then N.val.mulVec v.val l else 0) i
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hM : M.val i l = 0
      · simp [hM]
      · have hlk : leP l k = true := leP_trans l i k (M.prop i l hM) hik
        rw [if_pos hlk]
    · rw [if_neg hik, if_neg hik]
  smul_zero M := InjMod.ext fun i => by
    rw [injMod_smul_val]
    by_cases hik : leP i k = true
    · rw [if_pos hik]; change M.val.mulVec 0 i = 0; simp
    · rw [if_neg hik]; rfl
  smul_add M u v := InjMod.ext fun i => by
    change (if leP i k = true then M.val.mulVec (u.val + v.val) i else 0) =
      (if leP i k = true then M.val.mulVec u.val i else 0) +
      (if leP i k = true then M.val.mulVec v.val i else 0)
    by_cases hik : leP i k = true
    · rw [if_pos hik, if_pos hik, if_pos hik, Matrix.mulVec_add]; rfl
    · simp [hik]
  add_smul M N v := InjMod.ext fun i => by
    change (if leP i k = true then (M.val + N.val).mulVec v.val i else 0) =
      (if leP i k = true then M.val.mulVec v.val i else 0) +
      (if leP i k = true then N.val.mulVec v.val i else 0)
    by_cases hik : leP i k = true
    · rw [if_pos hik, if_pos hik, if_pos hik, Matrix.add_mulVec]; rfl
    · simp [hik]
  zero_smul v := InjMod.ext fun i => by
    rw [injMod_smul_val]
    by_cases hik : leP i k = true
    · rw [if_pos hik]; change (0 : Matrix (Fin 6) (Fin 6) K).mulVec v.val i = 0; simp
    · rw [if_neg hik]; rfl

lemma E_smul_injMod_k (k i : Fin 6) (h : leP i k = true) (v : InjMod k) :
    (E k i h • v).val k = v.val i := by
  rw [injMod_smul_val, if_pos (leP_refl k), Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [E_val]
  · intro j _ hji; simp [E_val, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma E_smul_injMod_val (k a b : Fin 6) (hab : leP b a = true) (v : InjMod k) (i : Fin 6) :
    (E a b hab • v).val i = if leP i k = true ∧ i = a then v.val b else 0 := by
  rw [injMod_smul_val]
  by_cases hik : leP i k = true
  · rw [if_pos hik]
    by_cases hia : i = a
    · subst hia
      rw [if_pos ⟨hik, rfl⟩, Matrix.mulVec, dotProduct, Finset.sum_eq_single b]
      · simp [E_val]
      · intro j _ hjb; simp [E_val, Ne.symm hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · rw [if_neg (fun h => hia h.2), Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      simp [E_val, Ne.symm hia]
  · rw [if_neg hik, if_neg (fun h => hik h.1)]

/-- Every InjMod k is an injective Alg-module via K-linear extension of the k-th coordinate. -/
instance instInjectiveInjMod (k : Fin 6) : Module.Injective Alg (InjMod k) := by
  refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
  let : Module K X := Module.compHom X (algebraMap K Alg)
  let : Module K Y := Module.compHom Y (algebraMap K Alg)
  have hsmulY : ∀ (c : K) (M : Alg) (y : Y), (c • M) • y = c • (M • y) := by
    intro c M y
    rw [Algebra.smul_def, mul_smul]
    rfl
  let fK : X →ₗ[K] Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => f.map_smul (algebraMap K Alg c) x }
  have hfK : Function.Injective fK := hf
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective fK (LinearMap.ker_eq_bot.mpr hfK)
  let ellX : X →ₗ[K] K :=
    { toFun := fun x => (g x).val k
      map_add' := fun x₁ x₂ => by rw [map_add]; rfl
      map_smul' := fun c x => by
        change (g (algebraMap K Alg c • x)).val k = c * (g x).val k
        rw [map_smul, injMod_smul_val, if_pos (leP_refl k), Matrix.mulVec, dotProduct,
          Finset.sum_eq_single k]
        · simp [Algebra.algebraMap_eq_smul_one]
        · intro j _ hjk
          simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne (Ne.symm hjk)]
        · intro hk; exact absurd (Finset.mem_univ k) hk }
  let ellY : Y →ₗ[K] K := ellX.comp r
  have hellY : ∀ x : X, ellY (f x) = (g x).val k := fun x => by
    change ellX (r (fK x)) = (g x).val k
    have hrx : r (fK x) = x := LinearMap.congr_fun hr x
    rw [hrx]
    rfl
  refine ⟨{
    toFun := fun y => ⟨fun i => if h : leP i k = true then ellY (E k i h • y) else 0,
      fun i hi => by
        by_cases h : leP i k = true
        · exact h
        · simp [h] at hi⟩
    map_add' := fun y₁ y₂ => InjMod.ext fun i => by
      rw [injMod_add_val]
      dsimp only
      by_cases h : leP i k = true
      · rw [dif_pos h, dif_pos h, dif_pos h, smul_add, map_add]
      · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
    map_smul' := fun M y => InjMod.ext fun i => by
      rw [RingHom.id_apply, injMod_smul_val]
      dsimp only
      by_cases h : leP i k = true
      · rw [dif_pos h, if_pos h, ← mul_smul, E_mul_decomp k i h M, Finset.sum_smul, map_sum]
        rw [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : leP j k = true
        · rw [dif_pos hj, dif_pos hj, hsmulY, map_smul, smul_eq_mul]
        · rw [dif_neg hj, dif_neg hj, zero_smul, map_zero, mul_zero]
      · rw [dif_neg h, if_neg h]
  }, ?_⟩
  intro x
  apply InjMod.ext
  intro i
  change (if h : leP i k = true then ellY (E k i h • f x) else 0) = (g x).val i
  by_cases h : leP i k = true
  · rw [dif_pos h, ← map_smul, hellY, map_smul, E_smul_injMod_k]
  · rw [dif_neg h]
    symm
    by_contra hg
    exact h ((g x).supp i hg)

/-- Equivalence ProjMod 0 ≃ₗ[Alg] InjMod 5. -/
def proj0EquivInj5 : ProjMod 0 ≃ₗ[Alg] InjMod 5 where
  toFun v := ⟨v.val, fun i _ => leP_five i⟩
  invFun v := ⟨v.val, fun i _ => leP_zero i⟩
  left_inv _ := ProjMod.ext fun _ => rfl
  right_inv _ := InjMod.ext fun _ => rfl
  map_add' _ _ := InjMod.ext fun _ => rfl
  map_smul' M v := InjMod.ext fun i => by
    rw [injMod_smul_val, if_pos (leP_five i)]
    rfl

instance instProjectiveInjMod5 : Module.Projective Alg (InjMod 5) :=
  Module.Projective.of_equiv proj0EquivInj5

/-- Restriction map InjMod k₁ →ₗ[Alg] InjMod k₂ for k₂ ≤_P k₁. -/
def resInj (k₁ k₂ : Fin 6) (h : leP k₂ k₁ = true) : InjMod k₁ →ₗ[Alg] InjMod k₂ where
  toFun v := ⟨fun i => if leP i k₂ = true then v.val i else 0, fun i hi => by
    by_cases h2 : leP i k₂ = true
    · exact h2
    · simp [h2] at hi⟩
  map_add' u v := InjMod.ext fun i => by
    rw [injMod_add_val]
    dsimp only
    by_cases h2 : leP i k₂ = true
    · rw [if_pos h2, if_pos h2, if_pos h2, injMod_add_val]
    · rw [if_neg h2, if_neg h2, if_neg h2, add_zero]
  map_smul' M v := InjMod.ext fun i => by
    rw [RingHom.id_apply]
    change (if leP i k₂ = true then (M • v).val i else 0) = _
    rw [injMod_smul_val, injMod_smul_val]
    by_cases h2 : leP i k₂ = true
    · rw [if_pos h2, if_pos h2, if_pos (leP_trans i k₂ k₁ h2 h)]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hM : M.val i j = 0
      · simp [hM]
      · rw [if_pos (leP_trans j i k₂ (M.prop i j hM) h2)]
    · rw [if_neg h2, if_neg h2]

/-- Inclusion ProjMod k →ₗ[Alg] InjMod 5. -/
def projInclInj5 (k : Fin 6) : ProjMod k →ₗ[Alg] InjMod 5 where
  toFun v := ⟨v.val, fun i _ => leP_five i⟩
  map_add' _ _ := InjMod.ext fun _ => rfl
  map_smul' M v := InjMod.ext fun i => by
    rw [injMod_smul_val, if_pos (leP_five i)]
    rfl

lemma projInclInj5_injective (k : Fin 6) : Function.Injective (projInclInj5 k) := by
  intro u v huv
  apply ProjMod.ext
  intro i
  exact congrArg (fun w => w.val i) huv

/-- Socle generator of InjMod k supported at k. -/
def socVec (k : Fin 6) : InjMod k :=
  ⟨fun i => if i = k then 1 else 0, fun i hi => by
    by_cases hik : i = k
    · subst hik; exact leP_refl i
    · simp [hik] at hi⟩

/-- Socle-containment criterion for IsEssential in any finite product of InjMod's. -/
lemma isEssential_pi_injMod {r : ℕ} (ks : Fin r → Fin 6)
    (S : Submodule Alg (∀ m : Fin r, InjMod (ks m)))
    (hsoc : ∀ m : Fin r, Pi.single m (socVec (ks m)) ∈ S) :
    OMA.S_mo_313007.IsEssential S := by
  classical
  intro N hN
  have hex : ∃ x : ∀ m : Fin r, InjMod (ks m), x ∈ N ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hN
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ N.zero_mem⟩
  rcases hex with ⟨x, hxN, hx0⟩
  let active : Finset (Fin r) := Finset.univ.filter fun m => x m ≠ 0
  have hact : active.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hx0
    ext m
    by_contra hm
    have hm_in : m ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
    rw [hne] at hm_in
    exact Finset.notMem_empty m hm_in
  obtain ⟨m0, hm0_mem, hm0_max⟩ := Finset.exists_max_image active (fun m => rk (ks m)) hact
  have hm0_ne : x m0 ≠ 0 := (Finset.mem_filter.mp hm0_mem).2
  have hj_ex : ∃ j : Fin 6, (x m0).val j ≠ 0 := by
    by_contra hj
    push Not at hj
    exact hm0_ne (InjMod.ext hj)
  rcases hj_ex with ⟨j, hj_ne⟩
  let k := ks m0
  have hjk : leP j k = true := (x m0).supp j hj_ne
  let y := E k j hjk • x
  have hyN : y ∈ N := N.smul_mem (E k j hjk) hxN
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmk : (y m0).val k = 0 := congrArg (fun f => (f m0).val k) hy0
    change (E k j hjk • x m0).val k = 0 at hmk
    rw [E_smul_injMod_k] at hmk
    exact hj_ne hmk
  have hyS : y ∈ S := by
    have hy_eq : y = ∑ m : Fin r,
        if ks m = k then (if (x m).val j = 0 then 0 else Pi.single m (socVec (ks m))) else 0 := by
      funext m
      apply InjMod.ext
      intro i
      change (E k j hjk • x m).val i =
        ((∑ m' : Fin r,
          if ks m' = k then (if (x m').val j = 0 then 0 else Pi.single m' (socVec (ks m'))) else 0) m).val i
      rw [Finset.sum_apply, injMod_sum_val, Finset.sum_eq_single m]
      · rw [E_smul_injMod_val]
        by_cases hmk : ks m = k
        · rw [if_pos hmk]
          by_cases hxj : (x m).val j = 0
          · rw [if_pos hxj]
            by_cases hcond : leP i (ks m) = true ∧ i = k
            · rw [if_pos hcond, hxj]; rfl
            · rw [if_neg hcond]; rfl
          · rw [if_neg hxj, Pi.single_eq_same]
            have hxj1 : (x m).val j = 1 := zmod2_eq_one_of_ne_zero _ hxj
            by_cases hik : i = k
            · subst hik
              rw [if_pos ⟨hmk ▸ leP_refl k, rfl⟩, hxj1]
              simp [socVec, hmk]
            · rw [if_neg (fun h => hik h.2)]
              simp [socVec, hmk, hik]
        · rw [if_neg hmk]
          by_cases hxm : x m = 0
          · simp [hxm, injMod_zero_val]
          · have hmem : m ∈ active := by simp [active, hxm]
            have hrk : rk (ks m) ≤ rk k := hm0_max m hmem
            have hfalse : leP k (ks m) = false := leP_false_of_rk_le_ne k (ks m) hrk (Ne.symm hmk)
            have hnot : ¬ (leP i (ks m) = true ∧ i = k) := by
              rintro ⟨h1, rfl⟩
              rw [hfalse] at h1
              exact Bool.false_ne_true h1
            rw [if_neg hnot]; rfl
      · intro m' _ hm'
        by_cases hmk' : ks m' = k
        · rw [if_pos hmk']
          by_cases hxj' : (x m').val j = 0
          · rw [if_pos hxj']; rfl
          · rw [if_neg hxj', Pi.single_eq_of_ne (Ne.symm hm')]; rfl
        · rw [if_neg hmk']; rfl
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hy_eq]
    apply S.sum_mem
    intro m _
    by_cases hmk : ks m = k
    · rw [if_pos hmk]
      by_cases hxj : (x m).val j = 0
      · rw [if_pos hxj]; exact S.zero_mem
      · rw [if_neg hxj]; exact hsoc m
    · rw [if_neg hmk]; exact S.zero_mem
  intro hbot
  have hy_mem : y ∈ N ⊓ S := ⟨hyN, hyS⟩
  rw [hbot, Submodule.mem_bot] at hy_mem
  exact hy_ne hy_mem

open CategoryTheory CategoryTheory.Limits OMA.S_mo_313007

/-! ## Section 1: Generic Abelian.Ext Helpers -/

section ExtHelpers

variable {R : Type} [Ring R]

lemma subsingleton_ext_of_iso_left {X X' Y : ModuleCat.{0} R} (e : X ≅ X') (n : ℕ)
    (h : Subsingleton (Abelian.Ext.{0} X' Y n)) :
    Subsingleton (Abelian.Ext.{0} X Y n) := by
  refine subsingleton_iff_forall_eq 0 |>.2 fun α => ?_
  have h0 : (Abelian.Ext.mk₀ e.inv).comp α (zero_add n) = 0 := Subsingleton.elim _ _
  have h1 := congrArg (fun β => (Abelian.Ext.mk₀ e.hom).comp β (zero_add n)) h0
  rw [Abelian.Ext.comp_zero,
    ← Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ e.hom) (Abelian.Ext.mk₀ e.inv) α
      (zero_add 0) (zero_add n) (zero_add n),
    Abelian.Ext.mk₀_comp_mk₀, e.hom_inv_id, Abelian.Ext.mk₀_id_comp] at h1
  exact h1

def shortComplexOfSurjective {P M : ModuleCat.{0} R} (p : P ⟶ M) :
    ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker p.hom).subtype) p (by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact x.2)

lemma shortExact_of_surjective {P M : ModuleCat.{0} R} (p : P ⟶ M)
    (hp : Function.Surjective p.hom) :
    (shortComplexOfSurjective p).ShortExact := by
  have : Mono (shortComplexOfSurjective p).f :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  have : Epi (shortComplexOfSurjective p).g := (ModuleCat.epi_iff_surjective p).2 hp
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  exact ⟨⟨x, hx⟩, rfl⟩

lemma contravariant_ext_shift {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{0} R) (n : ℕ)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y (n + 1))) :
    Subsingleton (Abelian.Ext.{0} S.X₃ Y (n + 2)) := by
  refine subsingleton_iff_forall_eq 0 |>.2 fun x₃ => ?_
  have : Subsingleton (Abelian.Ext.{0} S.X₂ Y (n + 2)) :=
    Abelian.Ext.subsingleton_of_projective S.X₂ Y (n + 1)
  have hg0 : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add (n + 2)) = 0 := Subsingleton.elim _ _
  rcases Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hg0 (n₀ := n + 1) (by omega) with ⟨x₁, hx₁⟩
  have hx1_0 : x₁ = 0 := Subsingleton.elim _ _
  rw [← hx₁, hx1_0, Abelian.Ext.comp_zero]

lemma split_of_subsingleton_ext1 {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₃ S.X₁ 1)) :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  have hcomp : hS.extClass.comp (Abelian.Ext.mk₀ (𝟙 S.X₁)) (add_zero 1) = 0 :=
    Subsingleton.elim _ _
  rcases Abelian.Ext.contravariant_sequence_exact₁ hS S.X₁ (Abelian.Ext.mk₀ (𝟙 S.X₁))
      (add_zero 1) hcomp with ⟨x₂, hx₂⟩
  let r : S.X₂ ⟶ S.X₁ := Abelian.Ext.homEquiv₀ x₂
  have hx2_eq : Abelian.Ext.mk₀ r = x₂ := Abelian.Ext.homEquiv₀.symm_apply_apply x₂
  rw [← hx2_eq, Abelian.Ext.mk₀_comp_mk₀] at hx₂
  exact ⟨r, (Abelian.Ext.mk₀_bijective S.X₁ S.X₁).1 hx₂⟩

end ExtHelpers

/-! ## Section 2: Finite Global Dimension (gldim Alg ≤ 3) -/

/-- A module X is supported on rank ≥ r if e_k • x = 0 whenever rk k < r. -/
def SuppRankGE (r : ℕ) (X : Type) [AddCommGroup X] [Module Alg X] : Prop :=
  ∀ k : Fin 6, rk k < r → ∀ x : X, eIdem k • x = 0

lemma eIdem_mul_eIdem (a b : Fin 6) :
    eIdem a * eIdem b = if a = b then eIdem a else 0 := by
  by_cases h : a = b
  · subst h; simp [eIdem, E_mul_E]
  · simp [eIdem, E_mul_E, h]

/-- Noncommutative Alg-linear sum out of Finsupp without SMulCommClass. -/
def finsuppSumLin {ι M N : Type} [AddCommMonoid M] [Module Alg M] [AddCommMonoid N] [Module Alg N]
    (g : ι → (M →ₗ[Alg] N)) : (ι →₀ M) →ₗ[Alg] N where
  toFun f := f.sum fun i v => g i v
  map_add' _ _ := Finsupp.sum_add_index' (fun i => map_zero (g i)) (fun i _ _ => map_add (g i) _ _)
  map_smul' r f := by
    rw [RingHom.id_apply, Finsupp.smul_sum, Finsupp.sum_smul_index' (fun i => map_zero (g i))]
    apply Finset.sum_congr rfl
    intro i _; exact map_smul (g i) r (f i)

lemma finsuppSumLin_single {ι M N : Type} [AddCommMonoid M] [Module Alg M]
    [AddCommMonoid N] [Module Alg N] (g : ι → (M →ₗ[Alg] N)) (i : ι) (v : M) :
    finsuppSumLin g (Finsupp.single i v) = g i v :=
  Finsupp.sum_single_index (map_zero (g i))

lemma eIdem_smul_eIdem {X : Type} [AddCommGroup X] [Module Alg X] (a b : Fin 6) (x : X) :
    eIdem a • (eIdem b • x) = if a = b then eIdem a • x else 0 := by
  rw [← mul_smul, eIdem_mul_eIdem]
  split_ifs <;> simp

lemma finsum_eIdem_smul {X : Type} [AddCommGroup X] [Module Alg X] (x : X) :
    (∑ k : Fin 6, eIdem k • x) = x := by
  rw [← Finset.sum_smul, sum_eIdem, one_smul]

/-- Helper: finite Pi of Finsupps of ProjMod is projective over Alg. -/
lemma projective_pi_finsupp_proj {ι : Type} [Fintype ι] [DecidableEq ι]
    (ks : ι → Fin 6) (I : ι → Type) :
    Module.Projective Alg (∀ a : ι, I a →₀ ProjMod (ks a)) := by
  let F := (Σ a : ι, I a) →₀ Alg
  let inclA : ∀ a : ι, (I a →₀ ProjMod (ks a)) →ₗ[Alg] F := fun a =>
    finsuppSumLin fun i => (Finsupp.lsingle (⟨a, i⟩ : Σ a : ι, I a)).comp (projInclAlg (ks a))
  let incl : (∀ a : ι, I a →₀ ProjMod (ks a)) →ₗ[Alg] F :=
    { toFun := fun f => ∑ a : ι, inclA a (f a)
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _; exact map_add (inclA a) (f a) (g a)
      map_smul' := fun M f => by
        rw [RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro a _; exact map_smul (inclA a) M (f a) }
  let proj : F →ₗ[Alg] (∀ a : ι, I a →₀ ProjMod (ks a)) :=
    finsuppSumLin fun p =>
      (LinearMap.single Alg (fun a => I a →₀ ProjMod (ks a)) p.1).comp
        ((Finsupp.lsingle p.2).comp (algProjCol (ks p.1)))
  have hcomp : proj.comp incl = LinearMap.id := by
    apply LinearMap.ext
    intro f
    funext a
    change (proj (∑ b : ι, inclA b (f b))) a = f a
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single a]
    · induction (f a) using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add, map_add, Pi.add_apply, ih₁, ih₂]
      | single i v =>
        simp only [inclA, finsuppSumLin_single, LinearMap.comp_apply, Finsupp.lsingle_apply]
        dsimp only [proj]
        rw [finsuppSumLin_single]
        simp only [LinearMap.comp_apply, LinearMap.single_apply, Pi.single_eq_same, Finsupp.lsingle_apply]
        have hv : algProjCol (ks a) (projInclAlg (ks a) v) = v :=
          LinearMap.congr_fun (algProjCol_comp_projInclAlg (ks a)) v
        rw [hv]
    · intro b _ hba
      induction (f b) using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ ih₁ ih₂ =>
        rw [map_add, map_add, Pi.add_apply, ih₁, ih₂, add_zero]
      | single i v =>
        simp only [inclA, finsuppSumLin_single, LinearMap.comp_apply, Finsupp.lsingle_apply]
        dsimp only [proj]
        rw [finsuppSumLin_single]
        simp [Pi.single_eq_of_ne (Ne.symm hba)]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  exact Module.Projective.of_split incl proj hcomp

/-- One rank-lowering projective cover step for any Alg-module supported on rank ≥ r. -/
lemma exists_proj_step (r : ℕ) (X : Type) [AddCommGroup X] [Module Alg X]
    (hX : SuppRankGE r X) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module Alg Q) (_ : Module.Projective Alg Q)
      (π : Q →ₗ[Alg] X), Function.Surjective π ∧ SuppRankGE (r + 1) (LinearMap.ker π) := by
  classical
  let : Module K X := Module.compHom X (algebraMap K Alg)
  have hsmulK : ∀ (c : K) (M : Alg) (x : X), (c • M) • x = c • (M • x) := by
    intro c M x
    rw [Algebra.smul_def, mul_smul]
    rfl
  let V : Fin 6 → Submodule K X := fun k =>
    { carrier := {x : X | eIdem k • x = x}
      add_mem' := fun {x y} hx hy => by
        change eIdem k • (x + y) = x + y
        rw [smul_add]; exact congrArg₂ (· + ·) hx hy
      zero_mem' := by change eIdem k • (0 : X) = 0; simp
      smul_mem' := fun c {x} hx => by
        change eIdem k • (algebraMap K Alg c • x) = algebraMap K Alg c • x
        rw [← mul_smul, ← Algebra.commutes, mul_smul]
        exact congrArg (algebraMap K Alg c • ·) hx }
  let I : Fin 6 → Type := fun k => Module.Free.ChooseBasisIndex K (V k)
  let b : ∀ k : Fin 6, Module.Basis (I k) K (V k) := fun k => Module.Free.chooseBasis K (V k)
  let ι := {k : Fin 6 // r ≤ rk k}
  let Q := ∀ a : ι, I a.1 →₀ ProjMod a.1
  have hQproj : Module.Projective Alg Q := projective_pi_finsupp_proj (fun a : ι => a.1) (fun a => I a.1)
  let πk : ∀ a : ι, (I a.1 →₀ ProjMod a.1) →ₗ[Alg] X :=
    fun a => finsuppSumLin fun α => projToMod a.1 (b a.1 α).val
  let π : Q →ₗ[Alg] X :=
    { toFun := fun f => ∑ a : ι, πk a (f a)
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _; exact map_add (πk a) (f a) (g a)
      map_smul' := fun M f => by
        rw [RingHom.id_apply, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro a _; exact map_smul (πk a) M (f a) }
  have hsurj : Function.Surjective π := by
    intro x
    let rep : ∀ a : ι, I a.1 →₀ K := fun a =>
      (b a.1).repr ⟨eIdem a.1 • x, by simp [V, eIdem_smul_eIdem]⟩
    let q : Q := fun a => (rep a).sum fun α c =>
      Finsupp.single α (if c = 0 then 0 else projGen a.1)
    refine ⟨q, ?_⟩
    have hq_a : ∀ a : ι, πk a (q a) = eIdem a.1 • x := by
      intro a
      have hlin : (b a.1).repr.symm (rep a) = ⟨eIdem a.1 • x, by simp [V, eIdem_smul_eIdem]⟩ :=
        (b a.1).repr.symm_apply_apply _
      have hsum : ((rep a).sum fun α c => c • (b a.1 α).val) = eIdem a.1 • x := by
        have h1 := congrArg Subtype.val hlin
        dsimp only at h1
        rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply] at h1
        rw [← h1]
        change ((rep a).sum fun α c => c • (b a.1 α).val) =
          (Finsupp.sum (rep a) fun α c => c • b a.1 α).val
        rw [Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [← hsum]
      change πk a ((rep a).sum fun α c => Finsupp.single α (if c = 0 then 0 else projGen a.1)) = _
      rw [Finsupp.sum, map_sum, Finsupp.sum]
      apply Finset.sum_congr rfl
      intro α _
      change finsuppSumLin _ (Finsupp.single α (if rep a α = 0 then 0 else projGen a.1)) = _
      rw [finsuppSumLin_single]
      by_cases hc : rep a α = 0
      · simp [hc]
      · have hc1 : rep a α = 1 := zmod2_eq_one_of_ne_zero _ hc
        rw [if_neg hc, hc1, one_smul, projToMod_gen]
        exact (b a.1 α).2
    change (∑ a : ι, πk a (q a)) = x
    simp_rw [hq_a]
    conv_rhs => rw [← finsum_eIdem_smul x]
    symm
    calc ∑ k : Fin 6, eIdem k • x
        = ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => r ≤ rk k), eIdem k • x := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k _ hnot
          have hlt : rk k < r := Nat.lt_of_not_ge (by simpa using hnot)
          exact hX k hlt x
      _ = ∑ a : ι, eIdem a.1 • x := by
          refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro a _; exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
          · intro _ _; rfl
  have hker : SuppRankGE (r + 1) (LinearMap.ker π) := by
    intro k hk ⟨q, hq⟩
    apply Subtype.ext
    change eIdem k • q = 0
    have hkr : rk k ≤ r := Nat.lt_succ_iff.mp hk
    have hcomp_ne : ∀ (a : ι), a.1 ≠ k → eIdem k • q a = 0 := by
      intro a hne
      ext α
      apply ProjMod.ext
      intro i
      change (eIdem k • q a α).val i = 0
      rw [eIdem_smul_projMod]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl]
        by_contra hnz
        have hle : leP a.1 i = true := (q a α).supp i hnz
        have hfalse : leP a.1 i = false :=
          leP_false_of_rk_le_ne a.1 i (le_trans hkr a.2) hne
        rw [hfalse] at hle
        exact Bool.false_ne_true hle
      · rw [if_neg hik]
    by_cases hmem : r ≤ rk k
    · let ak : ι := ⟨k, hmem⟩
      have hpi0 : π (eIdem k • q) = 0 := by
        rw [map_smul, hq, smul_zero]
      have hsum0 : πk ak (eIdem k • q ak) = 0 := by
        change (∑ a : ι, πk a (eIdem k • q a)) = 0 at hpi0
        rw [Finset.sum_eq_single ak] at hpi0
        · exact hpi0
        · intro a _ ha
          have hne : a.1 ≠ k := fun h => ha (Subtype.ext h)
          rw [hcomp_ne a hne, map_zero]
        · intro hak; exact absurd (Finset.mem_univ ak) hak
      let coeffs : I k →₀ K := (q ak).mapRange (fun v => v.val k) rfl
      have hterm : ∀ α : I k, eIdem k • q ak α =
          if coeffs α = 0 then 0 else projGen k := by
        intro α
        apply ProjMod.ext
        intro i
        rw [eIdem_smul_projMod]
        have hca : coeffs α = (q ak α).val k := rfl
        rw [hca]
        by_cases h0 : (q ak α).val k = 0
        · rw [if_pos h0, h0]; simp; rfl
        · rw [if_neg h0, zmod2_eq_one_of_ne_zero _ h0]
          simp [projGen]
      have hcomb0 : Finsupp.linearCombination K (b k) coeffs = 0 := by
        apply Subtype.ext
        change (Finsupp.linearCombination K (b k) coeffs).val = 0
        rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
        have hsum_eq : (∑ α ∈ coeffs.support, (coeffs α • b k α).val) = πk ak (eIdem k • q ak) := by
          change (∑ α ∈ coeffs.support, coeffs α • (b k α).val) =
            (eIdem k • q ak).sum fun α v => projToMod k (b k α).val v
          rw [Finsupp.sum]
          have hsupp : (eIdem k • q ak).support = coeffs.support := by
            ext α
            simp only [Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply]
            rw [hterm α]
            by_cases h0 : coeffs α = 0
            · simp [h0]
            · simp only [ne_eq, h0, not_false_eq_true, iff_true, ite_false]
              intro hpg
              have h1 : (projGen k).val k = 0 := congrArg (fun v => v.val k) hpg
              simp [projGen] at h1
          rw [hsupp]
          apply Finset.sum_congr rfl
          intro α hα
          have h0 : coeffs α ≠ 0 := Finsupp.mem_support_iff.mp hα
          have h1 : coeffs α = 1 := zmod2_eq_one_of_ne_zero _ h0
          change coeffs α • (b k α).val = projToMod k (b k α).val (eIdem k • q ak α)
          rw [hterm α, if_neg h0, h1, one_smul, projToMod_gen]
          exact ((b k α).2).symm
        rw [hsum_eq, hsum0]
      have hcoeffs0 : coeffs = 0 := (b k).linearIndependent (by rw [hcomb0, map_zero])
      funext a
      by_cases ha : a = ak
      · subst ha
        ext α
        change eIdem k • q ak α = 0
        rw [hterm α]
        have hα0 : coeffs α = 0 := congrArg (fun f => f α) hcoeffs0
        rw [if_pos hα0]
      · exact hcomp_ne a (fun h => ha (Subtype.ext h))
    · funext a
      exact hcomp_ne a (fun h => hmem (h ▸ a.2))
  exact ⟨Q, inferInstance, inferInstance, hQproj, π, hsurj, hker⟩

lemma subsingleton_of_suppRankGE4 (X : Type) [AddCommGroup X] [Module Alg X]
    (hX : SuppRankGE 4 X) : Subsingleton X := by
  refine subsingleton_iff_forall_eq 0 |>.2 fun x => ?_
  rw [← finsum_eIdem_smul x]
  apply Finset.sum_eq_zero
  intro k _
  have hlt : rk k < 4 := by fin_cases k <;> decide
  exact hX k hlt x

lemma ext_subsingleton_of_suppRankGE :
    ∀ (d : ℕ) (X : Type) [AddCommGroup X] [Module Alg X],
      SuppRankGE (4 - d) X →
      ∀ (Y : ModuleCat.{0} Alg) (n : ℕ),
        Subsingleton (Abelian.Ext.{0} (ModuleCat.of Alg X) Y (d + n + 1)) := by
  intro d
  induction d with
  | zero =>
    intro X _ _ hX Y n
    have hsub : Subsingleton X := subsingleton_of_suppRankGE4 X hX
    have hproj : Module.Projective Alg X := by
      refine Module.Projective.of_split (0 : X →ₗ[Alg] Alg) (0 : Alg →ₗ[Alg] X) ?_
      ext x
      exact Subsingleton.elim _ _
    have : Projective (ModuleCat.of Alg X) :=
      ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg X)
    rw [zero_add]
    exact Abelian.Ext.subsingleton_of_projective (ModuleCat.of Alg X) Y n
  | succ d ih =>
    intro X _ _ hX Y n
    obtain ⟨Q, _, _, hQproj, π, hsurj, hker⟩ := exists_proj_step (4 - (d + 1)) X hX
    let S := shortComplexOfSurjective (ModuleCat.ofHom π : ModuleCat.of Alg Q ⟶ ModuleCat.of Alg X)
    have hS : S.ShortExact := shortExact_of_surjective _ hsurj
    have : Projective S.X₂ :=
      ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg Q)
    have hker' : SuppRankGE (4 - d) (LinearMap.ker π) := by
      intro k hk x
      have hlt : rk k < (4 - (d + 1)) + 1 := by omega
      exact hker k hlt x
    have h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y (d + n + 1)) := ih (LinearMap.ker π) hker' Y n
    have h2 := contravariant_ext_shift hS Y (d + n) h1
    have hdeg : d + n + 2 = d + 1 + n + 1 := by omega
    rw [← hdeg]
    exact h2

lemma finiteGlobalDim_alg : FiniteGlobalDim Alg := by
  refine ⟨4, fun X Y => ?_⟩
  have h0 : SuppRankGE (4 - 4) X := fun k hk _ => by omega
  exact ext_subsingleton_of_suppRankGE 4 X h0 Y 0

/-! ## Section 3: Explicit Minimal Injective Coresolution of Alg -/

abbrev dims : ℕ → ℕ
  | 0 => 6
  | 1 => 6
  | 2 => 2
  | 3 => 1
  | _ + 4 => 0

abbrev ks : (j : ℕ) → Fin (dims j) → Fin 6
  | 0, _ => 5
  | 1, ⟨0, _⟩ => 2
  | 1, ⟨1, _⟩ => 1
  | 1, ⟨2, _⟩ => 4
  | 1, ⟨3, _⟩ => 3
  | 1, ⟨4, _⟩ => 3
  | 1, ⟨5, _⟩ => 4
  | 2, ⟨0, _⟩ => 1
  | 2, ⟨1, _⟩ => 2
  | 3, _ => 0
  | _ + 4, m => m.elim0

abbrev InjTermCarrier (j : ℕ) : Type :=
  ∀ m : Fin (dims j), InjMod (ks j m)

abbrev InjTerm (j : ℕ) : ModuleCat.{0} Alg :=
  ModuleCat.of Alg (InjTermCarrier j)

instance instInjectiveInjTerm (j : ℕ) : Module.Injective Alg (InjTerm j) := by
  refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
  have hlift : ∀ m : Fin (dims j), ∃ gm : Y →ₗ[Alg] InjMod (ks j m),
      ∀ x : X, gm (f x) = g x m := by
    intro m
    exact Module.Injective.out f hf ((LinearMap.proj m).comp g)
  choose gm hgm using hlift
  refine ⟨{
    toFun := fun y m => gm m y
    map_add' := fun y₁ y₂ => funext fun m => map_add (gm m) y₁ y₂
    map_smul' := fun M y => funext fun m => map_smul (gm m) M y
  }, fun x => funext fun m => hgm m x⟩

/-- Embedding ι : Alg →ₗ[Alg] InjTerm 0 sending M to its 6 columns in InjMod 5. -/
def iotaMap : Alg →ₗ[Alg] InjTerm 0 where
  toFun M m := projInclInj5 m (algEquivProj M m)
  map_add' _ _ := funext fun _ => InjMod.ext fun _ => rfl
  map_smul' M N := funext fun m => InjMod.ext fun i => by
    change ((M.val * N.val) i m) = (M • projInclInj5 m (algEquivProj N m)).val i
    rw [injMod_smul_val, if_pos (leP_five i)]
    rfl

lemma iotaMap_injective : Function.Injective iotaMap := by
  intro M N h
  apply alg_ext
  intro i j
  exact congrArg (fun f => (f j).val i) h

/-- First differential d 0 : InjTerm 0 →ₗ[Alg] InjTerm 1. -/
def d0Map : InjTerm 0 →ₗ[Alg] InjTerm 1 where
  toFun f m :=
    match m with
    | ⟨0, _⟩ => resInj 5 2 (by decide) (f 1)
    | ⟨1, _⟩ => resInj 5 1 (by decide) (f 2)
    | ⟨2, _⟩ => resInj 5 4 (by decide) (f 3)
    | ⟨3, _⟩ => resInj 5 3 (by decide) (f 4)
    | ⟨4, _⟩ => resInj 5 3 (by decide) (f 5)
    | ⟨5, _⟩ => resInj 5 4 (by decide) (f 5)
  map_add' f g := funext fun m => by
    fin_cases m <;> exact map_add (resInj _ _ _) _ _
  map_smul' M f := funext fun m => by
    rw [RingHom.id_apply]
    fin_cases m <;> exact map_smul (resInj _ _ _) M _

/-- Second differential d 1 : InjTerm 1 →ₗ[Alg] InjTerm 2. -/
def d1Map : InjTerm 1 →ₗ[Alg] InjTerm 2 where
  toFun g m :=
    match m with
    | ⟨0, _⟩ => resInj 3 1 (by decide) (g 4) + resInj 4 1 (by decide) (g 5)
    | ⟨1, _⟩ => resInj 3 2 (by decide) (g 4) + resInj 4 2 (by decide) (g 5)
  map_add' g₁ g₂ := funext fun m => by
    fin_cases m <;> simp only [Pi.add_apply, map_add] <;> abel
  map_smul' M g := funext fun m => by
    fin_cases m <;> simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_add]

/-- Third differential d 2 : InjTerm 2 →ₗ[Alg] InjTerm 3. -/
def d2Map : InjTerm 2 →ₗ[Alg] InjTerm 3 where
  toFun h _ := resInj 1 0 (by decide) (h 0) + resInj 2 0 (by decide) (h 1)
  map_add' h₁ h₂ := funext fun _ => by
    simp only [Pi.add_apply, map_add]; abel
  map_smul' M h := funext fun _ => by
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, smul_add]

/-- All differentials d j : InjTerm j →ₗ[Alg] InjTerm (j + 1). -/
def dMap : ∀ j : ℕ, InjTerm j →ₗ[Alg] InjTerm (j + 1)
  | 0 => d0Map
  | 1 => d1Map
  | 2 => d2Map
  | _ + 3 => 0

lemma zmod2_add_eq_zero_iff (a b : K) : a + b = 0 ↔ a = b := by
  revert a b; decide

lemma leP_complement_check :
    (∀ i : Fin 6, leP i 2 = false ↔ leP 1 i = true) ∧
    (∀ i : Fin 6, leP i 1 = false ↔ leP 2 i = true) ∧
    (∀ i : Fin 6, leP i 4 = false ↔ leP 3 i = true) ∧
    (∀ i : Fin 6, leP i 3 = false ↔ leP 4 i = true) ∧
    (∀ i : Fin 6, (leP i 3 = false ∧ leP i 4 = false) ↔ leP 5 i = true) := by
  decide

lemma exact_iota_d0 : Function.Exact iotaMap (dMap 0) := by
  intro f
  constructor
  · intro hf
    have h1 : ∀ i, leP i 2 = true → (f 1).val i = 0 := fun i hi => by
      have h0 : (dMap 0 f 0).val i = 0 := congrArg (fun w => (w 0).val i) hf
      simpa [dMap, d0Map, resInj, hi] using h0
    have h2 : ∀ i, leP i 1 = true → (f 2).val i = 0 := fun i hi => by
      have h0 : (dMap 0 f 1).val i = 0 := congrArg (fun w => (w 1).val i) hf
      simpa [dMap, d0Map, resInj, hi] using h0
    have h3 : ∀ i, leP i 4 = true → (f 3).val i = 0 := fun i hi => by
      have h0 : (dMap 0 f 2).val i = 0 := congrArg (fun w => (w 2).val i) hf
      simpa [dMap, d0Map, resInj, hi] using h0
    have h4 : ∀ i, leP i 3 = true → (f 4).val i = 0 := fun i hi => by
      have h0 : (dMap 0 f 3).val i = 0 := congrArg (fun w => (w 3).val i) hf
      simpa [dMap, d0Map, resInj, hi] using h0
    have h53 : ∀ i, leP i 3 = true → (f 5).val i = 0 := fun i hi => by
      have h0 : (dMap 0 f 4).val i = 0 := congrArg (fun w => (w 4).val i) hf
      simpa [dMap, d0Map, resInj, hi] using h0
    have h54 : ∀ i, leP i 4 = true → (f 5).val i = 0 := fun i hi => by
      have h0 : (dMap 0 f 5).val i = 0 := congrArg (fun w => (w 5).val i) hf
      simpa [dMap, d0Map, resInj, hi] using h0
    let M : Alg := ⟨fun i j => (f j).val i, fun i j hij => by
      fin_cases j
      · exact leP_zero i
      · apply leP_complement_check.1 i |>.mp
        cases hb : leP i 2
        · rfl
        · exact absurd (h1 i hb) hij
      · apply leP_complement_check.2.1 i |>.mp
        cases hb : leP i 1
        · rfl
        · exact absurd (h2 i hb) hij
      · apply leP_complement_check.2.2.1 i |>.mp
        cases hb : leP i 4
        · rfl
        · exact absurd (h3 i hb) hij
      · apply leP_complement_check.2.2.2.1 i |>.mp
        cases hb : leP i 3
        · rfl
        · exact absurd (h4 i hb) hij
      · apply leP_complement_check.2.2.2.2 i |>.mp
        constructor
        · cases hb : leP i 3
          · rfl
          · exact absurd (h53 i hb) hij
        · cases hb : leP i 4
          · rfl
          · exact absurd (h54 i hb) hij⟩
    exact ⟨M, funext fun m => InjMod.ext fun i => rfl⟩
  · rintro ⟨M, rfl⟩
    funext m
    apply InjMod.ext
    intro i
    fin_cases m
    · change (if leP i 2 = true then M.val i 1 else 0) = 0
      by_cases hi : leP i 2 = true
      · rw [if_pos hi]; by_contra hM
        have := leP_complement_check.1 i |>.mpr (M.prop i 1 hM)
        rw [hi] at this; exact Bool.false_ne_true this.symm
      · rw [if_neg hi]
    · change (if leP i 1 = true then M.val i 2 else 0) = 0
      by_cases hi : leP i 1 = true
      · rw [if_pos hi]; by_contra hM
        have := leP_complement_check.2.1 i |>.mpr (M.prop i 2 hM)
        rw [hi] at this; exact Bool.false_ne_true this.symm
      · rw [if_neg hi]
    · change (if leP i 4 = true then M.val i 3 else 0) = 0
      by_cases hi : leP i 4 = true
      · rw [if_pos hi]; by_contra hM
        have := leP_complement_check.2.2.1 i |>.mpr (M.prop i 3 hM)
        rw [hi] at this; exact Bool.false_ne_true this.symm
      · rw [if_neg hi]
    · change (if leP i 3 = true then M.val i 4 else 0) = 0
      by_cases hi : leP i 3 = true
      · rw [if_pos hi]; by_contra hM
        have := leP_complement_check.2.2.2.1 i |>.mpr (M.prop i 4 hM)
        rw [hi] at this; exact Bool.false_ne_true this.symm
      · rw [if_neg hi]
    · change (if leP i 3 = true then M.val i 5 else 0) = 0
      by_cases hi : leP i 3 = true
      · rw [if_pos hi]; by_contra hM
        have := (leP_complement_check.2.2.2.2 i |>.mpr (M.prop i 5 hM)).1
        rw [hi] at this; exact Bool.false_ne_true this.symm
      · rw [if_neg hi]
    · change (if leP i 4 = true then M.val i 5 else 0) = 0
      by_cases hi : leP i 4 = true
      · rw [if_pos hi]; by_contra hM
        have := (leP_complement_check.2.2.2.2 i |>.mpr (M.prop i 5 hM)).2
        rw [hi] at this; exact Bool.false_ne_true this.symm
      · rw [if_neg hi]

lemma exact_d0_d1 : Function.Exact (dMap 0) (dMap 1) := by
  intro g
  constructor
  · intro hg
    have h01 : ∀ i, leP i 1 = true → (g 4).val i = (g 5).val i := fun i hi => by
      have h := congrArg (fun w => (w 0).val i) hg
      change (if leP i 1 = true then (g 4).val i else 0) +
        (if leP i 1 = true then (g 5).val i else 0) = 0 at h
      rw [if_pos hi, if_pos hi, zmod2_add_eq_zero_iff] at h
      exact h
    have h02 : ∀ i, leP i 2 = true → (g 4).val i = (g 5).val i := fun i hi => by
      have h := congrArg (fun w => (w 1).val i) hg
      change (if leP i 2 = true then (g 4).val i else 0) +
        (if leP i 2 = true then (g 5).val i else 0) = 0 at h
      rw [if_pos hi, if_pos hi, zmod2_add_eq_zero_iff] at h
      exact h
    let f : InjTerm 0 := fun m =>
      match m with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => ⟨(g 0).val, fun i _ => leP_five i⟩
      | ⟨2, _⟩ => ⟨(g 1).val, fun i _ => leP_five i⟩
      | ⟨3, _⟩ => ⟨(g 2).val, fun i _ => leP_five i⟩
      | ⟨4, _⟩ => ⟨(g 3).val, fun i _ => leP_five i⟩
      | ⟨5, _⟩ => ⟨fun i => if i = 4 then (g 5).val 4 else (g 4).val i, fun i _ => leP_five i⟩
    refine ⟨f, funext fun m => InjMod.ext fun i => ?_⟩
    fin_cases m
    · change (if leP i 2 = true then (g 0).val i else 0) = (g 0).val i
      by_cases hi : leP i 2 = true
      · rw [if_pos hi]
      · rw [if_neg hi]; symm; by_contra hnz; exact hi ((g 0).supp i hnz)
    · change (if leP i 1 = true then (g 1).val i else 0) = (g 1).val i
      by_cases hi : leP i 1 = true
      · rw [if_pos hi]
      · rw [if_neg hi]; symm; by_contra hnz; exact hi ((g 1).supp i hnz)
    · change (if leP i 4 = true then (g 2).val i else 0) = (g 2).val i
      by_cases hi : leP i 4 = true
      · rw [if_pos hi]
      · rw [if_neg hi]; symm; by_contra hnz; exact hi ((g 2).supp i hnz)
    · change (if leP i 3 = true then (g 3).val i else 0) = (g 3).val i
      by_cases hi : leP i 3 = true
      · rw [if_pos hi]
      · rw [if_neg hi]; symm; by_contra hnz; exact hi ((g 3).supp i hnz)
    · change (if leP i 3 = true then (if i = 4 then (g 5).val 4 else (g 4).val i) else 0) = (g 4).val i
      by_cases hi : leP i 3 = true
      · rw [if_pos hi]
        have hi4 : i ≠ 4 := by
          intro h4; subst h4; exact absurd hi (by decide)
        rw [if_neg hi4]
      · rw [if_neg hi]; symm; by_contra hnz; exact hi ((g 4).supp i hnz)
    · change (if leP i 4 = true then (if i = 4 then (g 5).val 4 else (g 4).val i) else 0) = (g 5).val i
      by_cases hi : leP i 4 = true
      · rw [if_pos hi]
        by_cases hi4 : i = 4
        · subst hi4; rw [if_pos rfl]
        · rw [if_neg hi4]
          have h12 : leP i 1 = true ∨ leP i 2 = true := by
            fin_cases i <;> simp_all [leP, rk]
          rcases h12 with h1 | h2
          · exact h01 i h1
          · exact h02 i h2
      · rw [if_neg hi]; symm; by_contra hnz; exact hi ((g 5).supp i hnz)
  · rintro ⟨f, rfl⟩
    funext m
    apply InjMod.ext
    intro i
    fin_cases m
    · change (if leP i 1 = true then (if leP i 3 = true then (f 5).val i else 0) else 0) +
        (if leP i 1 = true then (if leP i 4 = true then (f 5).val i else 0) else 0) = 0
      by_cases hi : leP i 1 = true
      · have h3 : leP i 3 = true := leP_trans i 1 3 hi (by decide)
        have h4 : leP i 4 = true := leP_trans i 1 4 hi (by decide)
        rw [if_pos hi, if_pos hi, if_pos h3, if_pos h4, zmod2_add_eq_zero_iff]
      · simp [hi]
    · change (if leP i 2 = true then (if leP i 3 = true then (f 5).val i else 0) else 0) +
        (if leP i 2 = true then (if leP i 4 = true then (f 5).val i else 0) else 0) = 0
      by_cases hi : leP i 2 = true
      · have h3 : leP i 3 = true := leP_trans i 2 3 hi (by decide)
        have h4 : leP i 4 = true := leP_trans i 2 4 hi (by decide)
        rw [if_pos hi, if_pos hi, if_pos h3, if_pos h4, zmod2_add_eq_zero_iff]
      · simp [hi]

lemma exact_d1_d2 : Function.Exact (dMap 1) (dMap 2) := by
  intro h
  constructor
  · intro hh
    have h0eq : (h 0).val 0 = (h 1).val 0 := by
      have h0 := congrArg (fun w => (w 0).val 0) hh
      change (if leP 0 0 = true then (h 0).val 0 else 0) +
        (if leP 0 0 = true then (h 1).val 0 else 0) = 0 at h0
      rw [if_pos (leP_refl 0), if_pos (leP_refl 0), zmod2_add_eq_zero_iff] at h0
      exact h0
    let g4 : InjMod 3 :=
      ⟨fun i => if i = 0 then (h 0).val 0 else if i = 1 then (h 0).val 1 else if i = 2 then (h 1).val 2 else 0,
        fun i hi => by fin_cases i <;> simp_all [leP, rk]⟩
    let g : InjTerm 1 := Pi.single (M := fun a => InjMod (ks 1 a)) 4 g4
    have hg4 : g 4 = g4 := Pi.single_eq_same (M := fun a => InjMod (ks 1 a)) 4 g4
    have hg5 : g 5 = 0 := Pi.single_eq_of_ne (M := fun a => InjMod (ks 1 a)) (by decide : (5 : Fin 6) ≠ 4) g4
    refine ⟨g, funext fun m => InjMod.ext fun i => ?_⟩
    fin_cases m
    · change (if leP i 1 = true then (g 4).val i else 0) +
        (if leP i 1 = true then (g 5).val i else 0) = (h 0).val i
      rw [hg4, hg5]
      simp only [injMod_zero_val, ite_self, add_zero]
      fin_cases i
      · simp [g4, leP, rk]
      · simp [g4, leP, rk]
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 0).supp 2 hnz) (by decide)
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 0).supp 3 hnz) (by decide)
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 0).supp 4 hnz) (by decide)
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 0).supp 5 hnz) (by decide)
    · change (if leP i 2 = true then (g 4).val i else 0) +
        (if leP i 2 = true then (g 5).val i else 0) = (h 1).val i
      rw [hg4, hg5]
      simp only [injMod_zero_val, ite_self, add_zero]
      fin_cases i
      · simp [g4, leP, rk, h0eq]
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 1).supp 1 hnz) (by decide)
      · simp [g4, leP, rk]
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 1).supp 3 hnz) (by decide)
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 1).supp 4 hnz) (by decide)
      · simp only [leP, rk]; symm; by_contra hnz; exact absurd ((h 1).supp 5 hnz) (by decide)
  · rintro ⟨g, rfl⟩
    funext m
    apply InjMod.ext
    intro i
    change (if leP i 0 = true then
        (if leP i 1 = true then (g 4).val i else 0) + (if leP i 1 = true then (g 5).val i else 0)
      else 0) + (if leP i 0 = true then
        (if leP i 2 = true then (g 4).val i else 0) + (if leP i 2 = true then (g 5).val i else 0)
      else 0) = 0
    by_cases hi : leP i 0 = true
    · have h1 : leP i 1 = true := leP_trans i 0 1 hi (by decide)
      have h2 : leP i 2 = true := leP_trans i 0 2 hi (by decide)
      rw [if_pos hi, if_pos hi, if_pos h1, if_pos h1, if_pos h2, if_pos h2, zmod2_add_eq_zero_iff]
    · simp [hi]

lemma exact_d2_d3 : Function.Exact (dMap 2) (dMap 3) := by
  intro q
  constructor
  · intro _
    let h0 : InjMod 1 := ⟨fun i => if i = 0 then (q 0).val 0 else 0, fun i hi => by
      by_cases h0 : i = 0
      · subst h0; decide
      · simp [h0] at hi⟩
    let h : InjTerm 2 := Pi.single (M := fun a => InjMod (ks 2 a)) 0 h0
    have hh0 : h 0 = h0 := Pi.single_eq_same (M := fun a => InjMod (ks 2 a)) 0 h0
    have hh1 : h 1 = 0 := Pi.single_eq_of_ne (M := fun a => InjMod (ks 2 a)) (by decide : (1 : Fin 2) ≠ 0) h0
    refine ⟨h, funext fun m => InjMod.ext fun i => ?_⟩
    fin_cases m
    change (if leP i 0 = true then (h 0).val i else 0) +
      (if leP i 0 = true then (h 1).val i else 0) = (q 0).val i
    rw [hh0, hh1]
    simp only [injMod_zero_val, ite_self, add_zero]
    by_cases hi : leP i 0 = true
    · have hi0 : i = 0 := leP_antisymm i 0 hi (leP_zero i)
      subst hi0; simp [h0, leP_refl]
    · rw [if_neg hi]; symm; by_contra hnz; exact hi ((q 0).supp i hnz)
  · intro _; rfl

lemma exact_d_ge3 (j : ℕ) : Function.Exact (dMap (j + 3)) (dMap (j + 4)) := by
  intro x
  constructor
  · intro _
    refine ⟨0, ?_⟩
    funext m
    exact m.elim0
  · intro _; rfl

lemma essential_iota : IsEssential (LinearMap.range iotaMap) := by
  apply isEssential_pi_injMod (ks 0)
  intro m
  refine ⟨E 5 m (leP_five m), funext fun j => InjMod.ext fun i => ?_⟩
  change (E 5 m (leP_five m)).val i j = (Pi.single (M := fun a => InjMod (ks 0 a)) m (socVec 5) j).val i
  by_cases hjm : j = m
  · subst hjm
    rw [Pi.single_eq_same, E_val]
    by_cases hi5 : i = 5
    · subst hi5; simp [socVec]
    · simp [socVec, hi5, Ne.symm hi5]
  · rw [Pi.single_eq_of_ne hjm, E_val]
    simp [Ne.symm hjm, injMod_zero_val]

lemma essential_d0 : IsEssential (LinearMap.range (dMap 0)) := by
  apply isEssential_pi_injMod (ks 1)
  intro m
  fin_cases m
  · refine ⟨Pi.single 1 ⟨(socVec 2).val, fun i _ => leP_five i⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide
  · refine ⟨Pi.single 2 ⟨(socVec 1).val, fun i _ => leP_five i⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide
  · refine ⟨Pi.single 3 ⟨(socVec 4).val, fun i _ => leP_five i⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide
  · refine ⟨Pi.single 4 ⟨(socVec 3).val, fun i _ => leP_five i⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide
  · refine ⟨Pi.single 5 ⟨(socVec 3).val, fun i _ => leP_five i⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide
  · refine ⟨Pi.single 5 ⟨(socVec 4).val, fun i _ => leP_five i⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide

lemma essential_d1 : IsEssential (LinearMap.range (dMap 1)) := by
  apply isEssential_pi_injMod (ks 2)
  intro m
  fin_cases m
  · refine ⟨Pi.single 4 ⟨(socVec 1).val, fun i hi => by
        by_cases h1 : i = 1
        · subst h1; decide
        · simp [socVec, h1] at hi⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide
  · refine ⟨Pi.single 4 ⟨(socVec 2).val, fun i hi => by
        by_cases h2 : i = 2
        · subst h2; decide
        · simp [socVec, h2] at hi⟩, funext fun j => InjMod.ext fun i => ?_⟩
    fin_cases j <;> fin_cases i <;> decide

lemma essential_d2 : IsEssential (LinearMap.range (dMap 2)) := by
  apply isEssential_pi_injMod (ks 3)
  intro m
  fin_cases m
  refine ⟨Pi.single 0 ⟨(socVec 0).val, fun i hi => by
      by_cases h0 : i = 0
      · subst h0; decide
      · simp [socVec, h0] at hi⟩, funext fun j => InjMod.ext fun i => ?_⟩
  fin_cases j
  fin_cases i <;> decide

lemma isMinInjCoresolution_alg : IsMinInjCoresolution Alg InjTerm iotaMap dMap := by
  refine ⟨iotaMap_injective, exact_iota_d0, ?_, instInjectiveInjTerm, essential_iota, ?_⟩
  · intro j
    match j with
    | 0 => exact exact_d0_d1
    | 1 => exact exact_d1_d2
    | 2 => exact exact_d2_d3
    | k + 3 => exact exact_d_ge3 k
  · intro j
    match j with
    | 0 => exact essential_d0
    | 1 => exact essential_d1
    | 2 => exact essential_d2
    | k + 3 =>
      apply isEssential_pi_injMod (ks (k + 4))
      intro m; exact m.elim0

/-! ## Section 4: PdLE Alg (InjTerm 0) 0, PdEqOne Alg (InjTerm 2), and Disproof -/

lemma pdLE_injTerm0 : PdLE Alg (InjTerm 0) 0 := by
  have hproj : Module.Projective Alg (InjTerm 0) := by
    let e : InjTermCarrier 0 ≃ₗ[Alg] (Fin 6 → ProjMod 0) :=
      LinearEquiv.piCongrRight fun _ => proj0EquivInj5.symm
    have hP : Module.Projective Alg (Fin 6 → ProjMod 0) := by
      let incl : (Fin 6 → ProjMod 0) →ₗ[Alg] (Fin 6 → Alg) :=
        { toFun := fun f m => projInclAlg 0 (f m)
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun M f => funext fun m => by
            rw [RingHom.id_apply]; exact map_smul (projInclAlg 0) M (f m) }
      let proj : (Fin 6 → Alg) →ₗ[Alg] (Fin 6 → ProjMod 0) :=
        { toFun := fun f m => algProjCol 0 (f m)
          map_add' := fun _ _ => funext fun _ => map_add _ _ _
          map_smul' := fun M f => funext fun m => by
            rw [RingHom.id_apply]; exact map_smul (algProjCol 0) M (f m) }
      have hcomp : proj.comp incl = LinearMap.id := by
        apply LinearMap.ext
        intro f
        funext m
        exact LinearMap.congr_fun (algProjCol_comp_projInclAlg 0) (f m)
      exact Module.Projective.of_split incl proj hcomp
    exact Module.Projective.of_equiv e.symm
  have : Projective (InjTerm 0) :=
    ModuleCat.projective_of_categoryTheory_projective (InjTerm 0)
  intro Y
  exact Abelian.Ext.subsingleton_of_projective (InjTerm 0) Y 0

/-- Surjection p : (ProjMod 0 × ProjMod 0) →ₗ[Alg] InjTerm 2. -/
def coverI2 : (ProjMod 0 × ProjMod 0) →ₗ[Alg] InjTerm 2 where
  toFun uv m :=
    match m with
    | ⟨0, _⟩ => resInj 5 1 (by decide) (proj0EquivInj5 uv.1)
    | ⟨1, _⟩ => resInj 5 2 (by decide) (proj0EquivInj5 uv.2)
  map_add' _ _ := funext fun m => by fin_cases m <;> simp [map_add]
  map_smul' _ _ := funext fun m => by fin_cases m <;> simp [map_smul]

lemma coverI2_surjective : Function.Surjective coverI2 := by
  intro h
  let u : ProjMod 0 := ⟨(h 0).val, fun i _ => leP_zero i⟩
  let v : ProjMod 0 := ⟨(h 1).val, fun i _ => leP_zero i⟩
  refine ⟨(u, v), funext fun m => InjMod.ext fun i => ?_⟩
  fin_cases m
  · change (if leP i 1 = true then (h 0).val i else 0) = (h 0).val i
    by_cases hi : leP i 1 = true
    · rw [if_pos hi]
    · rw [if_neg hi]; symm; by_contra hnz; exact hi ((h 0).supp i hnz)
  · change (if leP i 2 = true then (h 1).val i else 0) = (h 1).val i
    by_cases hi : leP i 2 = true
    · rw [if_pos hi]
    · rw [if_neg hi]; symm; by_contra hnz; exact hi ((h 1).supp i hnz)

def kerCoverI2Equiv : LinearMap.ker coverI2 ≃ₗ[Alg] (ProjMod 2 × ProjMod 1) where
  toFun x :=
    (⟨x.1.1.val, fun i hi => by
        apply leP_complement_check.2.1 i |>.mp
        cases hb : leP i 1
        · rfl
        · exfalso
          have h0 := congrArg (fun w => (w 0).val i) x.2
          change (if leP i 1 = true then x.1.1.val i else 0) = 0 at h0
          rw [if_pos hb] at h0
          exact hi h0⟩,
     ⟨x.1.2.val, fun i hi => by
        apply leP_complement_check.1 i |>.mp
        cases hb : leP i 2
        · rfl
        · exfalso
          have h1 := congrArg (fun w => (w 1).val i) x.2
          change (if leP i 2 = true then x.1.2.val i else 0) = 0 at h1
          rw [if_pos hb] at h1
          exact hi h1⟩)
  invFun uv :=
    ⟨(⟨uv.1.val, fun i _ => leP_zero i⟩, ⟨uv.2.val, fun i _ => leP_zero i⟩), by
      funext m
      apply InjMod.ext
      intro i
      fin_cases m
      · change (if leP i 1 = true then uv.1.val i else 0) = 0
        by_cases hi : leP i 1 = true
        · rw [if_pos hi]; by_contra hnz
          have := leP_complement_check.2.1 i |>.mpr (uv.1.supp i hnz)
          rw [hi] at this; exact Bool.false_ne_true this.symm
        · rw [if_neg hi]
      · change (if leP i 2 = true then uv.2.val i else 0) = 0
        by_cases hi : leP i 2 = true
        · rw [if_pos hi]; by_contra hnz
          have := leP_complement_check.1 i |>.mpr (uv.2.supp i hnz)
          rw [hi] at this; exact Bool.false_ne_true this.symm
        · rw [if_neg hi]⟩
  left_inv x := Subtype.ext (Prod.ext (ProjMod.ext fun _ => rfl) (ProjMod.ext fun _ => rfl))
  right_inv uv := Prod.ext (ProjMod.ext fun _ => rfl) (ProjMod.ext fun _ => rfl)
  map_add' _ _ := Prod.ext (ProjMod.ext fun _ => rfl) (ProjMod.ext fun _ => rfl)
  map_smul' _ _ := Prod.ext (ProjMod.ext fun _ => rfl) (ProjMod.ext fun _ => rfl)

lemma projective_prod_projMod (a b : Fin 6) :
    Module.Projective Alg (ProjMod a × ProjMod b) := by
  let incl : (ProjMod a × ProjMod b) →ₗ[Alg] (Alg × Alg) :=
    LinearMap.prodMap (projInclAlg a) (projInclAlg b)
  let proj : (Alg × Alg) →ₗ[Alg] (ProjMod a × ProjMod b) :=
    LinearMap.prodMap (algProjCol a) (algProjCol b)
  have hcomp : proj.comp incl = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · exact LinearMap.congr_fun (algProjCol_comp_projInclAlg a) x.1
    · exact LinearMap.congr_fun (algProjCol_comp_projInclAlg b) x.2
  exact Module.Projective.of_split incl proj hcomp

lemma pdEqOne_injTerm2 : PdEqOne Alg (InjTerm 2) := by
  let S := shortComplexOfSurjective
    (ModuleCat.ofHom coverI2 : ModuleCat.of Alg (ProjMod 0 × ProjMod 0) ⟶ InjTerm 2)
  have hS : S.ShortExact := shortExact_of_surjective _ coverI2_surjective
  have : Module.Projective Alg (ProjMod 0 × ProjMod 0) := projective_prod_projMod 0 0
  have : Projective S.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg (ProjMod 0 × ProjMod 0))
  have : Module.Projective Alg (ProjMod 2 × ProjMod 1) := projective_prod_projMod 2 1
  have : Module.Projective Alg (LinearMap.ker coverI2) :=
    Module.Projective.of_equiv kerCoverI2Equiv.symm
  have : Projective S.X₁ :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Alg (LinearMap.ker coverI2))
  constructor
  · intro Y
    have h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y 1) :=
      Abelian.Ext.subsingleton_of_projective S.X₁ Y 0
    exact contravariant_ext_shift hS Y 0 h1
  · intro hpd0
    have h1 : Subsingleton (Abelian.Ext.{0} S.X₃ S.X₁ 1) := hpd0 S.X₁
    obtain ⟨r, hr⟩ := split_of_subsingleton_ext1 hS h1
    let rlin : (ProjMod 0 × ProjMod 0) →ₗ[Alg] LinearMap.ker coverI2 := r.hom
    let w : ProjMod 2 × ProjMod 1 := kerCoverI2Equiv (rlin (projGen 0, 0))
    have hw0 : w.1.val 0 = 0 := by
      by_contra hnz
      exact absurd (w.1.supp 0 hnz) (by decide)
    let M : Alg := E 2 0 (by decide)
    let p2 : LinearMap.ker coverI2 := kerCoverI2Equiv.symm (projGen 2, 0)
    have hMp0 : M • (projGen 0, (0 : ProjMod 0)) = p2.1 := by
      apply Prod.ext
      · apply ProjMod.ext
        intro i
        change (M • projGen 0).val i = (projGen 2).val i
        rw [projMod_smul_gen]
        change (E 2 0 (by decide)).val i 0 = if i = 2 then 1 else 0
        rw [E_val]
        by_cases hi : i = 2
        · subst hi; simp
        · simp [hi, Ne.symm hi]
      · apply ProjMod.ext; intro i; rfl
    have hret : rlin p2.1 = p2 := by
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hr) p2
    have hlhs : (kerCoverI2Equiv (rlin (M • (projGen 0, (0 : ProjMod 0))))).1.val 2 = 1 := by
      rw [hMp0, hret, kerCoverI2Equiv.apply_symm_apply]
      simp [projGen]
    have hrhs : (kerCoverI2Equiv (rlin (M • (projGen 0, (0 : ProjMod 0))))).1.val 2 = 0 := by
      rw [map_smul, map_smul]
      change (M • w.1).val 2 = 0
      change (M.val.mulVec w.1.val) 2 = 0
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
      · simp [M, E_val, hw0]
      · intro j _ hj0; simp [M, E_val, Ne.symm hj0]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    rw [hlhs] at hrhs
    exact one_ne_zero hrhs

theorem disproof_mo_313007 : ¬ (type_of% @OMA.S_mo_313007.main) := by
  intro hmain
  have h2 := hmain.2.1 K Alg inferInstance finiteGlobalDim_alg InjTerm iotaMap dMap
    isMinInjCoresolution_alg pdLE_injTerm0 2 (by decide)
  exact h2 pdEqOne_injTerm2

end MO313007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313007.main) :=
  MO313007.disproof_mo_313007
