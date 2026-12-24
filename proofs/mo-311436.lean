import OMAStatements.S_mo_311436

namespace OMA.S_mo_311436

noncomputable def deg0 (k : Type) [CommRing k] (S : Type) [Ring S] [Algebra k S] : DGA k where
  R := S
  instRing := inferInstance
  instAlg := inferInstance
  proj n := if n = 0 then LinearMap.id else 0
  proj_idem m n x := by
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn] <;> omega
  degBound _ := 1
  proj_eq_zero_of_le x n h := by
    have : n ≠ 0 := by omega
    simp [this]
  sum_proj x := by simp
  proj_one n := by by_cases hn : n = 0 <;> simp [hn]
  proj_mul m n r a b := by
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> by_cases hr : r = 0 <;> simp [hm, hn, hr] <;> omega
  d := 0
  d_proj_zero a := rfl
  d_proj_succ n r a := by simp
  d_d x := rfl
  d_mul m n a b := by simp

def Conc0 {k : Type} [CommRing k] (X : DGA k) : Prop := ∀ x : X.R, X.proj 0 x = x

lemma conc0_deg0 (k : Type) [CommRing k] (S : Type) [Ring S] [Algebra k S] :
    Conc0 (deg0 k S) := fun x => by
  show (if (0:ℕ) = 0 then (LinearMap.id : S →ₗ[k] S) else 0) x = x
  rw [if_pos rfl]; rfl

lemma Conc0.proj_succ {k : Type} [CommRing k] {X : DGA k} (h : Conc0 X) (n : ℕ) (x : X.R) :
    X.proj (n+1) x = 0 := by
  rw [← h x, X.proj_idem]; simp

lemma Conc0.d_eq {k : Type} [CommRing k] {X : DGA k} (h : Conc0 X) (x : X.R) :
    X.d x = 0 := by
  rw [← h x, X.d_proj_zero]

lemma proj_succ_of_proj0 {k : Type} [CommRing k] {X : DGA k} (n : ℕ) (x : X.R)
    (h : X.proj 0 x = x) : X.proj (n+1) x = 0 := by
  rw [← h, X.proj_idem]; simp

lemma d_of_proj0 {k : Type} [CommRing k] {X : DGA k} (x : X.R)
    (h : X.proj 0 x = x) : X.d x = 0 := by
  rw [← h, X.d_proj_zero]

def mkHom {k : Type} [CommRing k] {X Y : DGA k} (hX : Conc0 X) (f : X.R →ₐ[k] Y.R)
    (hf : ∀ x, Y.proj 0 (f x) = f x) : DGAHom X Y where
  toAlgHom := f
  proj_map n x := by
    cases n with
    | zero => rw [hX x, hf]
    | succ n => rw [hX.proj_succ, map_zero, proj_succ_of_proj0 _ _ (hf x)]
  d_map x := by rw [hX.d_eq, map_zero, d_of_proj0 _ (hf x)]

lemma DGAHom.ext' {k : Type} [CommRing k] {X Y : DGA k} {f g : DGAHom X Y}
    (h : f.toAlgHom = g.toAlgHom) : f = g := by
  cases f; cases g; cases h; rfl


section tens
variable {k : Type} [CommRing k] {X Y : DGA k}

lemma mulMap_tmul0 (hX : Conc0 X) (hY : Conc0 Y) (a a' : X.R) (b b' : Y.R) :
    mulMap X Y (a ⊗ₜ[k] b) (a' ⊗ₜ[k] b') = (a * a') ⊗ₜ[k] (b * b') := by
  have := mulMap_homog X Y 0 0 0 0 a b a' b'
  rw [hX a, hX a', hY b, hY b'] at this
  simpa using this

lemma conc0_tensor (hX : Conc0 X) (hY : Conc0 Y) : Conc0 (tensor X Y) := by
  intro x
  rcases x with ⟨v⟩
  show (⟨tProj X Y 0 v⟩ : GradedTensor k X Y) = ⟨v⟩
  congr 1
  refine TensorProduct.induction_on v (by simp) (fun a b => ?_) (fun x y hx hy => by
    rw [map_add, hx, hy])
  have := tProj_tmul_homog X Y 0 0 0 a b
  rw [hX a, hY b] at this
  simpa using this

def W (X Y : DGA k) : TensorProduct k X.R Y.R →ₗ[k] (tensor X Y).R where
  toFun v := (⟨v⟩ : GradedTensor k X Y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def U (X Y : DGA k) : (tensor X Y).R →ₗ[k] TensorProduct k X.R Y.R where
  toFun v := (v : GradedTensor k X Y).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tmul_mul0 (hX : Conc0 X) (hY : Conc0 Y) (a a' : X.R) (b b' : Y.R) :
    W X Y (a ⊗ₜ[k] b) * W X Y (a' ⊗ₜ[k] b') = W X Y ((a * a') ⊗ₜ[k] (b * b')) := by
  show (⟨mulMap X Y (a ⊗ₜ[k] b) (a' ⊗ₜ[k] b')⟩ : GradedTensor k X Y) = _
  rw [mulMap_tmul0 hX hY]; rfl

noncomputable def incL (hX : Conc0 X) (hY : Conc0 Y) : X.R →ₐ[k] (tensor X Y).R :=
  AlgHom.ofLinearMap (W X Y ∘ₗ (TensorProduct.mk k X.R Y.R).flip 1) rfl (fun a a' => by
    show W X Y ((a * a') ⊗ₜ[k] (1 : Y.R)) = W X Y (a ⊗ₜ[k] (1 : Y.R)) * W X Y (a' ⊗ₜ[k] (1 : Y.R))
    rw [tmul_mul0 hX hY, mul_one])

noncomputable def incR (hX : Conc0 X) (hY : Conc0 Y) : Y.R →ₐ[k] (tensor X Y).R :=
  AlgHom.ofLinearMap (W X Y ∘ₗ (TensorProduct.mk k X.R Y.R) 1) rfl (fun b b' => by
    show W X Y ((1 : X.R) ⊗ₜ[k] (b * b')) = W X Y ((1 : X.R) ⊗ₜ[k] b) * W X Y ((1 : X.R) ⊗ₜ[k] b')
    rw [tmul_mul0 hX hY, mul_one])

lemma incL_apply (hX : Conc0 X) (hY : Conc0 Y) (a : X.R) :
    incL hX hY a = W X Y (a ⊗ₜ[k] (1 : Y.R)) := rfl
lemma incR_apply (hX : Conc0 X) (hY : Conc0 Y) (b : Y.R) :
    incR hX hY b = W X Y ((1 : X.R) ⊗ₜ[k] b) := rfl

lemma tensor_algHom_ext {S : Type} [Ring S] [Algebra k S] (hX : Conc0 X) (hY : Conc0 Y)
    {φ ψ : (tensor X Y).R →ₐ[k] S}
    (hL : φ.comp (incL hX hY) = ψ.comp (incL hX hY))
    (hR : φ.comp (incR hX hY) = ψ.comp (incR hX hY)) : φ = ψ := by
  ext x
  rcases x with ⟨v⟩
  show φ (W X Y v) = ψ (W X Y v)
  refine TensorProduct.induction_on v ?_ (fun a b => ?_) (fun x y hx hy => ?_)
  · simp
  · have e : W X Y (a ⊗ₜ[k] b) = incL hX hY a * incR hX hY b := by
      rw [incL_apply, incR_apply, tmul_mul0 hX hY, mul_one, one_mul]
    rw [e, map_mul, map_mul]
    have h1 := congrArg (fun f => f a) hL
    have h2 := congrArg (fun f => f b) hR
    simp only [AlgHom.comp_apply] at h1 h2
    rw [h1, h2]
  · rw [map_add, map_add, map_add, hx, hy]

noncomputable def tLift {S : Type} [Ring S] [Algebra k S] (hX : Conc0 X) (hY : Conc0 Y)
    (f : X.R →ₐ[k] S) (g : Y.R →ₐ[k] S) (hc : ∀ a b, Commute (f a) (g b)) :
    (tensor X Y).R →ₐ[k] S :=
  AlgHom.ofLinearMap
    (TensorProduct.lift ((LinearMap.mul k S).compl₁₂ f.toLinearMap g.toLinearMap) ∘ₗ U X Y)
    (by show f 1 * g 1 = 1; simp) (fun x y => by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      show TensorProduct.lift ((LinearMap.mul k S).compl₁₂ f.toLinearMap g.toLinearMap)
          (mulMap X Y x y) = TensorProduct.lift ((LinearMap.mul k S).compl₁₂ f.toLinearMap g.toLinearMap) x *
          TensorProduct.lift ((LinearMap.mul k S).compl₁₂ f.toLinearMap g.toLinearMap) y
      refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x₁ x₂ h₁ h₂ => by
        simp only [map_add, LinearMap.add_apply, add_mul] at h₁ h₂ ⊢; rw [h₁, h₂])
      refine TensorProduct.induction_on y (by simp) (fun a' b' => ?_) (fun y₁ y₂ h₁ h₂ => by
        simp only [map_add, mul_add] at h₁ h₂ ⊢; rw [h₁, h₂])
      rw [mulMap_tmul0 hX hY]
      simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        AlgHom.toLinearMap_apply, map_mul]
      rw [mul_assoc, mul_assoc, ← mul_assoc (g b), ← (hc a' b).eq, mul_assoc])

lemma tLift_apply {S : Type} [Ring S] [Algebra k S] (hX : Conc0 X) (hY : Conc0 Y)
    (f : X.R →ₐ[k] S) (g : Y.R →ₐ[k] S) (hc : ∀ a b, Commute (f a) (g b)) (a : X.R) (b : Y.R) :
    tLift hX hY f g hc (W X Y (a ⊗ₜ[k] b)) = f a * g b := by
  show TensorProduct.lift ((LinearMap.mul k S).compl₁₂ f.toLinearMap g.toLinearMap) (a ⊗ₜ[k] b) = _
  simp

end tens


section acyc

variable (k : Type) [CommRing k]

open TrivSqZeroExt

abbrev DN := DualNumber k

def l0 : DN k →ₗ[k] DN k where
  toFun z := inl z.fst
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def l1 : DN k →ₗ[k] DN k where
  toFun z := inr z.snd
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

def ld : DN k →ₗ[k] DN k where
  toFun z := inl z.snd
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

@[simp] lemma l0_apply (z : DN k) : l0 k z = inl z.fst := rfl
@[simp] lemma l1_apply (z : DN k) : l1 k z = inr z.snd := rfl
@[simp] lemma ld_apply (z : DN k) : ld k z = inl z.snd := rfl

abbrev MR := Matrix (Fin 2) (Fin 2) (DN k)

def projR (n : ℕ) : MR k →ₗ[k] MR k :=
  if n = 0 then (l0 k).mapMatrix else if n = 1 then (l1 k).mapMatrix else 0

lemma projR_apply (n : ℕ) (M : MR k) (i j : Fin 2) :
    projR k n M i j = if n = 0 then inl (M i j).fst else if n = 1 then inr (M i j).snd else 0 := by
  unfold projR
  split_ifs <;> rfl

lemma dR_apply (M : MR k) (i j : Fin 2) :
    (ld k).mapMatrix M i j = inl (M i j).snd := rfl



lemma fst_projR (n : ℕ) (M : MR k) (i j : Fin 2) :
    (projR k n M i j).fst = if n = 0 then (M i j).fst else 0 := by
  rw [projR_apply]; split_ifs <;> simp

lemma snd_projR (n : ℕ) (M : MR k) (i j : Fin 2) :
    (projR k n M i j).snd = if n = 1 then (M i j).snd else 0 := by
  rw [projR_apply]; (all_goals (try split_ifs) <;> (try intros) <;> (try subst_vars) <;> (try simp_all) <;> (try omega))

lemma fst_dR (M : MR k) (i j : Fin 2) : ((ld k).mapMatrix M i j).fst = (M i j).snd := by
  rw [dR_apply]; simp

lemma snd_dR (M : MR k) (i j : Fin 2) : ((ld k).mapMatrix M i j).snd = 0 := by
  rw [dR_apply]; simp

lemma fst_mulR (M N : MR k) (i j : Fin 2) :
    ((M * N) i j).fst = ∑ l, (M i l).fst * (N l j).fst := by
  rw [Matrix.mul_apply, TrivSqZeroExt.fst_sum]; simp

lemma snd_mulR (M N : MR k) (i j : Fin 2) :
    ((M * N) i j).snd = ∑ l, ((M i l).fst * (N l j).snd + (M i l).snd * (N l j).fst) := by
  rw [Matrix.mul_apply, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [TrivSqZeroExt.snd_mul]; simp [mul_comm]

lemma mext (M N : MR k) (h1 : ∀ i j, (M i j).fst = (N i j).fst)
    (h2 : ∀ i j, (M i j).snd = (N i j).snd) : M = N :=
  Matrix.ext fun i j => TrivSqZeroExt.ext (h1 i j) (h2 i j)

def Racyc : DGA k where
  R := MR k
  instRing := inferInstance
  instAlg := inferInstance
  proj := projR k
  proj_idem m n x := by
    apply mext <;> intro i j <;>
      by_cases hmn : m = n <;> simp [hmn, fst_projR, snd_projR] <;> (all_goals (try split_ifs) <;> (try intros) <;> (try subst_vars) <;> (try simp_all) <;> (try omega))
  degBound _ := 2
  proj_eq_zero_of_le x n h := by
    apply mext <;> intro i j <;> simp [fst_projR, snd_projR] <;> omega
  sum_proj x := by
    apply mext <;> intro i j <;> simp [Finset.sum_range_succ, fst_projR, snd_projR, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, Matrix.sum_apply]
  proj_one n := by
    apply mext <;> intro i j <;> by_cases hn : n = 0 <;>
      simp [hn, fst_projR, snd_projR, Matrix.one_apply] <;> (all_goals (try split_ifs) <;> (try intros) <;> (try subst_vars) <;> (try simp_all) <;> (try omega))
  proj_mul m n r a b := by
    apply mext <;> intro i j
    · by_cases hr : r = m + n
      · simp only [hr, if_true]
        rw [fst_projR]; split_ifs with h0
        · rfl
        · rw [fst_mulR]; simp [fst_projR]; omega
      · simp only [hr, if_false]
        rw [fst_projR, fst_mulR]; simp [fst_projR]; (all_goals (try split_ifs) <;> (try intros) <;> (try subst_vars) <;> (try simp_all) <;> (try omega))
    · by_cases hr : r = m + n
      · simp only [hr, if_true]
        rw [snd_projR]; split_ifs with h0
        · rfl
        · rw [snd_mulR]; simp [fst_projR, snd_projR]; (all_goals (try split_ifs) <;> (try intros) <;> (try subst_vars) <;> (try simp_all) <;> (try omega))
      · simp only [hr, if_false]
        rw [snd_projR, snd_mulR]; simp [fst_projR, snd_projR]; (all_goals (try split_ifs) <;> (try intros) <;> (try subst_vars) <;> (try simp_all) <;> (try omega))
  d := (ld k).mapMatrix
  d_proj_zero a := by
    apply mext <;> intro i j <;> simp [fst_dR, snd_dR, snd_projR]
  d_proj_succ n r a := by
    apply mext <;> intro i j <;> by_cases hr : r = n <;>
      simp [hr, fst_dR, snd_dR, snd_projR, fst_projR] <;> (all_goals (try split_ifs) <;> (try intros) <;> (try subst_vars) <;> (try simp_all) <;> (try omega))
  d_d x := by apply mext <;> intro i j <;> simp [fst_dR, snd_dR]
  d_mul m n a b := by
    apply mext <;> intro i j
    · rw [fst_dR, snd_mulR]
      simp [fst_mulR, fst_projR, snd_projR, fst_dR]
      split_ifs <;> subst_vars <;> simp_all <;> ring
    · simp [snd_dR, snd_mulR, fst_projR, snd_projR, fst_dR]
      split_ifs <;> subst_vars <;> simp_all <;> ring
end acyc

section main
variable {k : Type} [CommRing k]

lemma algHom_k_ext {S : Type} [Ring S] [Algebra k S] (f g : k →ₐ[k] S) : f = g :=
  AlgHom.ext fun c => by
    have h1 := f.commutes c
    have h2 := g.commutes c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
    rw [h1, h2]

lemma deg0_mul (Y : DGA k) (a b : Y.R) (ha : Y.proj 0 a = a) (hb : Y.proj 0 b = b) :
    Y.proj 0 (a * b) = a * b := by
  have := Y.proj_mul 0 0 0 a b
  rw [ha, hb] at this
  simpa using this

lemma deg0_alg (Y : DGA k) (c : k) : Y.proj 0 (algebraMap k Y.R c) = algebraMap k Y.R c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Y.proj_one]; simp

lemma freeLift_deg0 {X : Type} (Y : DGA k) (f : FreeAlgebra k X →ₐ[k] Y.R)
    (hg : ∀ x, Y.proj 0 (f (FreeAlgebra.ι k x)) = f (FreeAlgebra.ι k x)) (z : FreeAlgebra k X) :
    Y.proj 0 (f z) = f z := by
  induction z using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact deg0_alg Y r
  | grade1 x => exact hg x
  | mul a b ha hb => rw [map_mul]; exact deg0_mul Y _ _ ha hb
  | add a b ha hb => rw [map_add, map_add, ha, hb]

lemma hom_deg0 {X Y : DGA k} (hX : Conc0 X) (f : DGAHom X Y) (x : X.R) :
    Y.proj 0 (f.toAlgHom x) = f.toAlgHom x := by
  rw [← f.proj_map, hX x]


noncomputable abbrev Kd (k : Type) [CommRing k] : DGA k := deg0 k k
noncomputable abbrev Bd (k : Type) [CommRing k] : DGA k := deg0 k (FreeAlgebra k Unit)
noncomputable abbrev Pd (k : Type) [CommRing k] : DGA k := deg0 k (FreeAlgebra k Bool)

lemma hK : Conc0 (Kd k) := conc0_deg0 k k
lemma hB : Conc0 (Bd k) := conc0_deg0 k _
lemma hP : Conc0 (Pd k) := conc0_deg0 k _

noncomputable def iK : DGAHom (Kd k) (Bd k) := mkHom hK (Algebra.ofId k (FreeAlgebra k Unit)) (fun x => hB _)

lemma lift_deg0 {R T : DGA k} (p : DGAHom R T) (hq : IsQuasiIso p) (hf : IsFibration p)
    (t : T.R) (ht : T.proj 0 t = t) : ∃ r : R.R, R.proj 0 r = r ∧ p.toAlgHom r = t := by
  have hdt : T.d t = 0 := by rw [← ht, T.d_proj_zero]
  obtain ⟨a, b', ha, _, hb', hab⟩ := hq.1 0 t ht hdt
  obtain ⟨r', hr', hpr'⟩ := hf 0 b' hb'
  refine ⟨a + R.d r', ?_, ?_⟩
  · rw [map_add, ha]
    congr 1
    rw [← hr', R.d_proj_succ 0 0 r']; simp
  · rw [map_add, p.d_map, hpr', hab]

lemma iK_cof : IsCofibration (iK (k := k)) := by
  intro R T p hq hf u v huv
  obtain ⟨r, hr, hpr⟩ := lift_deg0 p hq hf (v.toAlgHom (FreeAlgebra.ι k ())) (hom_deg0 hB v _)
  let f : FreeAlgebra k Unit →ₐ[k] R.R := FreeAlgebra.lift k (fun _ => r)
  refine ⟨mkHom hB f (freeLift_deg0 R f (fun x => by simp [f, hr])), ?_, ?_⟩
  · exact DGAHom.ext' (algHom_k_ext _ _)
  · refine DGAHom.ext' (FreeAlgebra.hom_ext ?_)
    funext x
    cases x
    show p.toAlgHom (f (FreeAlgebra.ι k ())) = v.toAlgHom (FreeAlgebra.ι k ())
    simp [f, hpr]

noncomputable def fGen (b : Bool) : (Bd k).R →ₐ[k] (Pd k).R :=
  FreeAlgebra.lift k (fun _ => (FreeAlgebra.ι k b : FreeAlgebra k Bool))

noncomputable def xB : (Bd k).R := FreeAlgebra.ι k ()
noncomputable def xP (b : Bool) : (Pd k).R := FreeAlgebra.ι k b

lemma fGen_ι (b : Bool) : fGen (k := k) b xB = xP b :=
  FreeAlgebra.lift_ι_apply _ _

noncomputable def kGen : (Kd k).R →ₐ[k] (Pd k).R := Algebra.ofId k (FreeAlgebra k Bool)

lemma kGen_apply (c : (Kd k).R) : kGen c = algebraMap k (Pd k).R c := rfl

lemma hcL : ∀ (a : (Bd k).R) (c : (Kd k).R), Commute (fGen false a) (kGen c) := fun a c => by
  rw [kGen_apply]; exact (Algebra.commutes (R := k) (A := (Pd k).R) (show k from c) _).symm

lemma hcR : ∀ (c : (Kd k).R) (a : (Bd k).R), Commute (kGen c) (fGen true a) := fun c a => by
  rw [kGen_apply]; exact (Algebra.commutes (R := k) (A := (Pd k).R) (show k from c) _)

noncomputable def inlP : DGAHom (tensor (Bd k) (Kd k)) (Pd k) :=
  mkHom (conc0_tensor hB hK) (tLift hB hK (fGen false) kGen hcL) (fun x => hP _)

noncomputable def inrP : DGAHom (tensor (Kd k) (Bd k)) (Pd k) :=
  mkHom (conc0_tensor hK hB) (tLift hK hB kGen (fGen true) hcR) (fun x => hP _)

lemma inlP_gen : (inlP (k := k)).toAlgHom (incL hB hK (xB)) = xP false := by
  show tLift hB hK (fGen false) kGen hcL (W _ _ (xB ⊗ₜ[k] (1 : (Kd k).R))) = _
  rw [tLift_apply, fGen_ι, map_one, mul_one]

lemma inrP_gen : (inrP (k := k)).toAlgHom (incR hK hB (xB)) = xP true := by
  show tLift hK hB kGen (fGen true) hcR (W _ _ ((1 : (Kd k).R) ⊗ₜ[k] xB)) = _
  rw [tLift_apply, fGen_ι, map_one, one_mul]

lemma pushout_P : IsPushout (tensorHom (iK (k := k)) (DGAHom.id (Kd k)))
    (tensorHom (DGAHom.id (Kd k)) iK) inlP inrP := by
  refine ⟨DGAHom.ext' (tensor_algHom_ext hK hK (algHom_k_ext _ _) (algHom_k_ext _ _)), ?_⟩
  intro Q u v huv
  let g : Bool → Q.R := fun b => if b then v.toAlgHom (incR hK hB (xB))
    else u.toAlgHom (incL hB hK (xB))
  let f : FreeAlgebra k Bool →ₐ[k] Q.R := FreeAlgebra.lift k g
  have hg : ∀ b, Q.proj 0 (f (FreeAlgebra.ι k b)) = f (FreeAlgebra.ι k b) := by
    intro b
    simp only [f, FreeAlgebra.lift_ι_apply, g]
    cases b
    · exact hom_deg0 (conc0_tensor hB hK) u _
    · exact hom_deg0 (conc0_tensor hK hB) v _
  have hfx : ∀ b, f (xP b) = g b := fun b => FreeAlgebra.lift_ι_apply _ _
  refine ⟨mkHom hP f (freeLift_deg0 Q f hg), ⟨?_, ?_⟩, ?_⟩
  · refine DGAHom.ext' (tensor_algHom_ext hB hK ?_ (algHom_k_ext _ _))
    refine FreeAlgebra.hom_ext ?_
    funext x; cases x
    show f (inlP.toAlgHom (incL hB hK (xB))) = u.toAlgHom (incL hB hK xB)
    rw [inlP_gen, hfx]; rfl
  · refine DGAHom.ext' (tensor_algHom_ext hK hB (algHom_k_ext _ _) ?_)
    refine FreeAlgebra.hom_ext ?_
    funext x; cases x
    show f (inrP.toAlgHom (incR hK hB (xB))) = v.toAlgHom (incR hK hB xB)
    rw [inrP_gen, hfx]; rfl
  · rintro h' ⟨e1, e2⟩
    refine DGAHom.ext' (FreeAlgebra.hom_ext ?_)
    funext b
    cases b
    · show h'.toAlgHom (xP false) = f (xP false)
      have := congrArg (fun φ : DGAHom _ _ => φ.toAlgHom (incL hB hK (xB))) e1
      simp only [DGAHom.comp, AlgHom.comp_apply, inlP_gen] at this
      rw [this, hfx]; rfl
    · show h'.toAlgHom (xP true) = f (xP true)
      have := congrArg (fun φ : DGAHom _ _ => φ.toAlgHom (incR hK hB (xB))) e2
      simp only [DGAHom.comp, AlgHom.comp_apply, inrP_gen] at this
      rw [this, hfx]; rfl

noncomputable def mGen : Bool → (tensor (Bd k) (Bd k)).R := fun b =>
  if b then incR hB hB xB else incL hB hB xB

noncomputable def mAlg : (Pd k).R →ₐ[k] (tensor (Bd k) (Bd k)).R := FreeAlgebra.lift k mGen

lemma mAlg_x (b : Bool) : mAlg (k := k) (xP b) = mGen b := FreeAlgebra.lift_ι_apply _ _

noncomputable def mP : DGAHom (Pd k) (tensor (Bd k) (Bd k)) :=
  mkHom hP mAlg (fun x => conc0_tensor hB hB _)

lemma mP_inl : DGAHom.comp mP inlP = tensorHom (DGAHom.id (Bd k)) iK := by
  refine DGAHom.ext' (tensor_algHom_ext hB hK ?_ (algHom_k_ext _ _))
  refine FreeAlgebra.hom_ext ?_
  funext x; cases x
  show mAlg (inlP.toAlgHom (incL hB hK xB)) = (tensorHom (DGAHom.id (Bd k)) iK).toAlgHom (incL hB hK xB)
  rw [inlP_gen, mAlg_x]
  show incL hB hB xB = ⟨TensorProduct.map _ _ (xB ⊗ₜ[k] (1 : (Kd k).R))⟩
  rw [TensorProduct.map_tmul]
  show incL hB hB xB = W _ _ (xB ⊗ₜ[k] iK.toAlgHom 1)
  rw [map_one]; rfl

lemma mP_inr : DGAHom.comp mP inrP = tensorHom iK (DGAHom.id (Bd k)) := by
  refine DGAHom.ext' (tensor_algHom_ext hK hB (algHom_k_ext _ _) ?_)
  refine FreeAlgebra.hom_ext ?_
  funext x; cases x
  show mAlg (inrP.toAlgHom (incR hK hB xB)) = (tensorHom iK (DGAHom.id (Bd k))).toAlgHom (incR hK hB xB)
  rw [inrP_gen, mAlg_x]
  show incR hB hB xB = ⟨TensorProduct.map _ _ ((1 : (Kd k).R) ⊗ₜ[k] xB)⟩
  rw [TensorProduct.map_tmul]
  show incR hB hB xB = W _ _ (iK.toAlgHom 1 ⊗ₜ[k] xB)
  rw [map_one]; rfl

lemma mGen_comm : mGen (k := k) false * mGen true = mGen true * mGen false := by
  show incL hB hB xB * incR hB hB xB = incR hB hB xB * incL hB hB xB
  rw [incL_apply, incR_apply, tmul_mul0 hB hB, tmul_mul0 hB hB, mul_one, one_mul]

noncomputable abbrev Zd (k : Type) [CommRing k] : DGA k := deg0 k PUnit

def toZ (S : Type) [Ring S] [Algebra k S] : S →ₐ[k] PUnit where
  toFun _ := PUnit.unit
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def homZ (X : DGA k) : DGAHom X (Zd k) where
  toAlgHom := toZ X.R
  proj_map _ _ := rfl
  d_map _ := rfl

lemma homZ_qiso : IsQuasiIso (homZ (Racyc k)) := by
  constructor
  · intro n b _ _
    exact ⟨0, 0, map_zero _, map_zero _, map_zero _, rfl⟩
  · intro n a b' ha hda _ _
    change projR k n a = a at ha
    change (ld k).mapMatrix a = 0 at hda
    have hsnd : ∀ i j, (a i j).snd = 0 := fun i j => by
      have := congrArg (fun M : MR k => (M i j).fst) hda
      have h2 := (fst_dR k a i j).symm.trans this
      simpa using h2
    cases n with
    | zero =>
      refine ⟨Matrix.of fun i j => TrivSqZeroExt.inr (a i j).fst, ?_, ?_⟩
      · change projR k 1 _ = _
        apply mext <;> intro i j <;> simp [fst_projR, snd_projR]
      · change a = (ld k).mapMatrix _
        apply mext <;> intro i j <;> simp [fst_dR, snd_dR, hsnd]
    | succ n =>
      refine ⟨0, map_zero _, ?_⟩
      change a = (ld k).mapMatrix 0
      rw [map_zero]
      apply mext <;> intro i j
      · have := congrArg (fun M : MR k => (M i j).fst) ha
        have h2 := (fst_projR k (n+1) a i j).symm.trans this
        simp at h2
        simpa using h2.symm
      · simp [hsnd]

lemma homZ_fib : IsFibration (homZ (Racyc k)) := fun _ _ _ => ⟨0, map_zero _, rfl⟩

def E11 : MR k := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
def E12 : MR k := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

noncomputable def uAlg : (Pd k).R →ₐ[k] (Racyc k).R :=
  FreeAlgebra.lift k (fun b => if b then (E12 : MR k) else E11)

lemma uAlg_x (b : Bool) : uAlg (k := k) (xP b) = if b then (E12 : MR k) else E11 :=
  FreeAlgebra.lift_ι_apply _ _

noncomputable def uR : DGAHom (Pd k) (Racyc k) :=
  mkHom hP uAlg (freeLift_deg0 (Racyc k) uAlg (fun b => by
    change projR k 0 (uAlg (xP b)) = uAlg (xP b)
    rw [uAlg_x]
    cases b <;> apply mext <;> intro i j <;> simp [fst_projR, snd_projR, E11, E12] <;> split_ifs <;> simp))

lemma E_noncomm [Nontrivial k] : (E11 : MR k) * E12 ≠ E12 * E11 := by
  intro h
  have := congrArg (fun M : MR k => (M 0 1).fst) h
  simp [fst_mulR, Fin.sum_univ_two, E11, E12] at this

lemma not_ppa [Nontrivial k] : ¬ PushoutProductAxiom k := by
  intro H
  have hm : IsCofibration (mP (k := k)) := H iK iK iK_cof iK_cof (Pd k) inlP inrP pushout_P mP mP_inl mP_inr
  obtain ⟨h, hh1, -⟩ := hm (homZ (Racyc k)) homZ_qiso homZ_fib uR (homZ _)
    (DGAHom.ext' (AlgHom.ext fun _ => rfl))
  have hu : ∀ z, h.toAlgHom (mAlg z) = uAlg z := fun z =>
    congrArg (fun φ : DGAHom _ _ => φ.toAlgHom z) hh1
  apply E_noncomm (k := k)
  have key : uAlg (k := k) (xP false * xP true) = uAlg (xP true * xP false) := by
    rw [← hu, ← hu, map_mul mAlg, map_mul mAlg, mAlg_x, mAlg_x, mGen_comm]
  rw [map_mul, map_mul, uAlg_x, uAlg_x] at key
  simp only [if_true, if_false, Bool.false_eq_true] at key
  exact key
end main
end OMA.S_mo_311436

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311436.main) := by
  intro H
  exact OMA.S_mo_311436.not_ppa (H ℚ)
