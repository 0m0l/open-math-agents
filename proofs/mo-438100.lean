import OMAStatements.S_mo_438100
import Mathlib

-- Problem: mo-438100
-- Upstream: https://mathoverflow.net/questions/438100
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P438100
universe u
open CategoryTheory OMA.S_mo_438100
noncomputable section

theorem lin_gen {α : Type u} {M : Type*} [AddCommGroup M] [Module ℤ M] (f : α → M) (s : α) :
    lin f (gen s) = f s := by
  simp only [lin, gen, Finsupp.linearCombination_single]
  exact @MulAction.one_smul ℤ M _ (‹Module ℤ M›.toDistribMulAction.toMulAction) (f s)

theorem fext {α : Type u} {M : Type*} [AddCommGroup M] [Module ℤ M]
    (A B : (α →₀ ℤ) →ₗ[ℤ] M) (h : ∀ s, A (gen s) = B (gen s)) (x) : A x = B x := by
  have : A = B := Finsupp.lhom_ext' fun s => LinearMap.ext_ring (h s)
  rw [this]

def R {n : ℕ} (S : Fin n → Bool) : C(Box n, Box n) :=
  ⟨fun x i => if S i then 1 else x i, continuous_pi fun i => by
    by_cases h : S i = true
    · simp only [h, if_true]; exact continuous_const
    · simp only [h]; exact continuous_apply i⟩

def sg {n : ℕ} (S : Fin n → Bool) : ℤ := ∏ i, if S i then -1 else 1

def J (X : TopCat.{u}) (n : ℕ) : Q X n →ₗ[ℤ] Q X n :=
  lin fun s => ∑ S : Fin n → Bool, sg S • gen (s.comp (R S))

theorem split {n : ℕ} {M : Type*} [AddCommGroup M] (i : Fin (n+1)) (f : (Fin (n+1) → Bool) → M) :
    ∑ S, f S = ∑ S' : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) i true S') +
      ∑ S' : Fin n → Bool, f (Fin.insertNth (α := fun _ => Bool) i false S') := by
  rw [← (Fin.insertNthEquiv (fun _ => Bool) i).sum_comp, Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv]

theorem sg_ins {n : ℕ} (i : Fin (n+1)) (b : Bool) (S : Fin n → Bool) :
    sg (Fin.insertNth (α := fun _ => Bool) i b S) = (if b then -1 else 1) * sg S := by
  unfold sg
  rw [Fin.prod_univ_succAbove _ i]
  simp

theorem J_gen {X : TopCat.{u}} {n : ℕ} (s : Cube X n) : J X n (gen s) =
    ∑ S : Fin n → Bool, sg S • gen (s.comp (R S)) := lin_gen _ _

theorem J_deg {X : TopCat.{u}} {n : ℕ} (s : Cube X n) (h : Deg s) : J X n (gen s) = 0 := by
  obtain ⟨i, hi⟩ := h
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [J_gen, split i, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S _ => ?_
    have : s.comp (R (Fin.insertNth (α := fun _ => Bool) i true S)) =
        s.comp (R (Fin.insertNth (α := fun _ => Bool) i false S)) := by
      ext x
      refine hi _ _ fun j hj => ?_
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [R]
    rw [this, sg_ins, sg_ins]
    simp

theorem face_true {X : TopCat.{u}} {n : ℕ} (s : Cube X (n+1)) (i : Fin (n+1)) (S : Fin n → Bool) (b : I) :
    face i b (s.comp (R (Fin.insertNth (α := fun _ => Bool) i true S))) =
    face i 0 (s.comp (R (Fin.insertNth (α := fun _ => Bool) i true S))) := by
  ext x
  refine congrArg s (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp [R]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [R, facePoint]

theorem face_false {X : TopCat.{u}} {n : ℕ} (s : Cube X (n+1)) (i : Fin (n+1)) (S : Fin n → Bool) (b : I) :
    face i b (s.comp (R (Fin.insertNth (α := fun _ => Bool) i false S))) =
    (face i b s).comp (R S) := by
  ext x
  refine congrArg s (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; simp [R, facePoint]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [R, facePoint]

theorem qD_gen {X : TopCat.{u}} {n : ℕ} (s : Cube X (n+1)) : qD X n (gen s) =
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • (gen (face i 0 s) - gen (face i 1 s)) := lin_gen _ _

theorem qD_J (X : TopCat.{u}) (n : ℕ) (x) : qD X n (J X (n+1) x) = J X n (qD X n x) := by
  refine fext ((qD X n).comp (J X (n+1))) ((J X n).comp (qD X n)) (fun s => ?_) x
  simp only [LinearMap.comp_apply]
  rw [J_gen, qD_gen]
  simp only [map_sum, map_smul, map_sub, qD_gen, J_gen, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [split i]
  simp only [face_true _ _ _ 1, face_false, sub_self, smul_zero, Finset.sum_const_zero, zero_add,
    sg_ins]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Bool.false_eq_true, if_false, one_mul]
  rw [← smul_sub, smul_comm]

theorem proj_gen {X : TopCat.{u}} {n : ℕ} (s : Cube X n) : proj X n (gen s) = πgen s := lin_gen _ _
theorem proj_deg {X : TopCat.{u}} {n : ℕ} (s : Cube X n) (h : Deg s) : proj X n (gen s) = 0 := by
  rw [proj_gen, πgen, dif_neg (not_not.2 h)]
theorem proj_nd {X : TopCat.{u}} {n : ℕ} (s : {s : Cube X n // ¬ Deg s}) :
    proj X n (gen s.val) = gen s := by
  rw [proj_gen, πgen, dif_pos s.2]

def jN (X : TopCat.{u}) (n : ℕ) : N X n →ₗ[ℤ] Q X n := lin fun s => J X n (gen s.val)

theorem jN_proj (X : TopCat.{u}) (n : ℕ) (x) : jN X n (proj X n x) = J X n x := by
  refine fext ((jN X n).comp (proj X n)) (J X n) (fun s => ?_) x
  simp only [LinearMap.comp_apply]
  by_cases h : Deg s
  · rw [proj_deg s h, J_deg s h, map_zero]
  · rw [proj_nd ⟨s, h⟩, jN, lin_gen]

theorem proj_jN (X : TopCat.{u}) (n : ℕ) (x) : proj X n (jN X n x) = x := by
  refine fext ((proj X n).comp (jN X n)) LinearMap.id (fun s => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [jN, lin_gen, J_gen, map_sum, Finset.sum_eq_single (fun _ => false)]
  · have : s.val.comp (R fun _ => false) = s.val := by ext x; simp [R]
    rw [this, map_smul, proj_nd]; simp [sg]
  · intro S _ hS
    rw [map_smul, proj_deg, smul_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hS
    refine ⟨i, fun x y hxy => congrArg s.val (funext fun j => ?_)⟩
    by_cases hj : j = i
    · subst hj; simp at hi; simp [R, hi]
    · simp [R, hxy j hj]
  · simp

theorem jN_inj {X : TopCat.{u}} {n : ℕ} {a b : N X n} (h : jN X n a = jN X n b) : a = b := by
  rw [← proj_jN X n a, h, proj_jN]

theorem nD_proj (X : TopCat.{u}) (n : ℕ) (x) : nD X n (proj X (n+1) x) = proj X n (qD X n x) := by
  refine fext ((nD X n).comp (proj X (n+1))) ((proj X n).comp (qD X n)) (fun s => ?_) x
  simp only [LinearMap.comp_apply]
  by_cases h : Deg s
  · rw [proj_deg s h, map_zero]
    apply jN_inj
    rw [jN_proj, ← qD_J, J_deg s h, map_zero, map_zero]
  · rw [proj_nd ⟨s, h⟩, nD, lin_gen]

theorem qD_jN (X : TopCat.{u}) (n : ℕ) (a) : qD X n (jN X (n+1) a) = jN X n (nD X n a) := by
  obtain ⟨x, rfl⟩ : ∃ x, proj X (n+1) x = a := ⟨_, proj_jN X _ a⟩
  rw [nD_proj, jN_proj, jN_proj, qD_J]

theorem ins_comm {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) (b c : I) (x : Box n) :
    Fin.insertNth (α := fun _ => I) (i.succAbove j) b
      (Fin.insertNth (α := fun _ => I) (j.predAbove i) c x) =
    Fin.insertNth (α := fun _ => I) i c (Fin.insertNth (α := fun _ => I) j b x) := by
  funext k
  by_cases hk : k = i.succAbove j
  · subst hk; simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove]
    by_cases hl : l = j.predAbove i
    · subst hl
      rw [Fin.succAbove_succAbove_predAbove]; simp
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
      rw [Fin.succAbove_succAbove_succAbove_predAbove]; simp

theorem face_comm {X : TopCat.{u}} {n : ℕ} (s : Cube X (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) (b c : I) :
    face (j.predAbove i) c (face (i.succAbove j) b s) = face j b (face i c s) := by
  ext x
  exact congrArg s (ins_comm i j b c x)

theorem qDD (X : TopCat.{u}) (n : ℕ) (x) : qD X n (qD X (n+1) x) = 0 := by
  refine fext ((qD X n).comp (qD X (n+1))) 0 (fun s => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [qD_gen]
  simp only [map_sum, map_smul, map_sub, qD_gen, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ -
    simp only [face_comm]
    have h : (-1 : ℤ) ^ (i.succAbove j).val * (-1) ^ (j.predAbove i).val = - ((-1) ^ i.val * (-1) ^ j.val) := by
      rw [← pow_add, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove]
    simp only [← smul_sub, smul_smul, h]
    module
  · rintro ⟨i, j⟩ - - h
    exact Fin.succAbove_ne i j (congrArg Prod.fst h)
  · simp
  · rintro ⟨i, j⟩ -
    simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

theorem nDD (X : TopCat.{u}) (n : ℕ) (x) : nD X n (nD X (n+1) x) = 0 := by
  rw [← proj_jN X _ x, nD_proj, nD_proj, qDD, map_zero]

theorem qMap_gen {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (s : Cube X n) :
    qMap f n (gen s) = gen (f.hom.comp s) := lin_gen _ _

theorem qMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x) :
    qMap (f ≫ g) n x = qMap g n (qMap f n x) := by
  refine fext (qMap (f ≫ g) n) ((qMap g n).comp (qMap f n)) (fun s => ?_) x
  simp only [LinearMap.comp_apply, qMap_gen]; rfl

theorem qMap_D {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x) :
    qMap f n (qD X n x) = qD Y n (qMap f (n+1) x) := by
  refine fext ((qMap f n).comp (qD X n)) ((qD Y n).comp (qMap f (n+1))) (fun s => ?_) x
  simp only [LinearMap.comp_apply, qMap_gen, qD_gen, map_sum, map_smul, map_sub]; rfl

theorem qMap_J {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x) :
    qMap f n (J X n x) = J Y n (qMap f n x) := by
  refine fext ((qMap f n).comp (J X n)) ((J Y n).comp (qMap f n)) (fun s => ?_) x
  simp only [LinearMap.comp_apply, qMap_gen, J_gen, map_sum, map_smul]; rfl

theorem nMap_proj {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x) :
    nMap f n (proj X n x) = proj Y n (qMap f n x) := by
  refine fext ((nMap f n).comp (proj X n)) ((proj Y n).comp (qMap f n)) (fun s => ?_) x
  simp only [LinearMap.comp_apply, qMap_gen]
  by_cases h : Deg s
  · rw [proj_deg s h, map_zero, proj_deg]
    obtain ⟨i, hi⟩ := h
    exact ⟨i, fun x y hxy => congrArg f.hom (hi x y hxy)⟩
  · rw [proj_nd ⟨s, h⟩, nMap, lin_gen, proj_gen]

theorem nMap_jN {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (a) :
    qMap f n (jN X n a) = jN Y n (nMap f n a) := by
  obtain ⟨x, rfl⟩ : ∃ x, proj X n x = a := ⟨_, proj_jN X n a⟩
  rw [nMap_proj, jN_proj, jN_proj, qMap_J]

theorem nMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (a) :
    nMap (f ≫ g) n a = nMap g n (nMap f n a) := by
  rw [← proj_jN X n a, nMap_proj, nMap_proj, nMap_proj, qMap_comp]

theorem nMap_D {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (a) :
    nMap f n (nD X n a) = nD Y n (nMap f (n+1) a) := by
  rw [← proj_jN X _ a, nMap_proj, nD_proj, nD_proj, nMap_proj, qMap_D]

def hop {X : TopCat.{u}} (F : C(X × I, X)) {n : ℕ} (s : Cube X n) : Cube X (n+1) :=
  ⟨fun x => F (s (fun i => x i.castSucc), x (Fin.last n)), by fun_prop⟩

def endp {X : TopCat.{u}} (F : C(X × I, X)) (t : I) {n : ℕ} (s : Cube X n) : Cube X n :=
  ⟨fun x => F (s x, t), by fun_prop⟩

def T {X : TopCat.{u}} (F : C(X × I, X)) (n : ℕ) : Q X n →ₗ[ℤ] Q X (n+1) :=
  lin fun s => gen (hop F s)

theorem T_gen {X : TopCat.{u}} (F : C(X × I, X)) {n : ℕ} (s : Cube X n) :
    T F n (gen s) = gen (hop F s) := lin_gen _ _

theorem face_last {X : TopCat.{u}} (F : C(X × I, X)) {n : ℕ} (s : Cube X n) (b : I) :
    face (Fin.last n) b (hop F s) = endp F b s := by
  ext x
  change F (s (fun i => Fin.insertNth (α := fun _ => I) (Fin.last n) b x i.castSucc),
    Fin.insertNth (α := fun _ => I) (Fin.last n) b x (Fin.last n)) = F (s x, b)
  have : (fun i : Fin n => Fin.insertNth (α := fun _ => I) (Fin.last n) b x i.castSucc) = x := by
    funext i
    rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]
  rw [this, Fin.insertNth_apply_same]

theorem face_cast {X : TopCat.{u}} (F : C(X × I, X)) {n : ℕ} (s : Cube X (n+1)) (i : Fin (n+1)) (b : I) :
    face i.castSucc b (hop F s) = hop F (face i b s) := by
  ext x
  change F (s (fun j => Fin.insertNth (α := fun _ => I) i.castSucc b x j.castSucc),
    Fin.insertNth (α := fun _ => I) i.castSucc b x (Fin.last (n+1))) =
    F (s (Fin.insertNth (α := fun _ => I) i b (fun j => x j.castSucc)), x (Fin.last n))
  have e1 : (fun j : Fin (n+1) => Fin.insertNth (α := fun _ => I) i.castSucc b x j.castSucc) =
      Fin.insertNth (α := fun _ => I) i b (fun j => x j.castSucc) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [← Fin.castSucc_succAbove_castSucc, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have e2 : Fin.last (n+1) = i.castSucc.succAbove (Fin.last n) := by
    rw [Fin.succAbove_of_le_castSucc]
    · simp
    · exact Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i)
  rw [e1, e2, Fin.insertNth_apply_succAbove]

theorem T_zero {X : TopCat.{u}} (F : C(X × I, X)) (s : Cube X 0) :
    qD X 0 (T F 0 (gen s)) = gen (endp F 0 s) - gen (endp F 1 s) := by
  rw [T_gen, qD_gen, Fin.sum_univ_castSucc]
  simp only [face_last]
  simp

theorem T_succ {X : TopCat.{u}} (F : C(X × I, X)) {n : ℕ} (s : Cube X (n+1)) :
    qD X (n+1) (T F (n+1) (gen s)) = T F n (qD X n (gen s)) +
      (-1 : ℤ)^(n+1) • (gen (endp F 0 s) - gen (endp F 1 s)) := by
  rw [T_gen, qD_gen, Fin.sum_univ_castSucc, qD_gen]
  simp only [face_last, face_cast, map_sum, map_smul, map_sub, T_gen, Fin.val_castSucc, Fin.val_last]

def τ (X : TopCat.{u}) (n : ℕ) : Q X n →ₗ[ℤ] Q X (n+1) := T ⟨Prod.fst, continuous_fst⟩ n

theorem τ_zero (X : TopCat.{u}) (x) : qD X 0 (τ X 0 x) = 0 := by
  refine fext ((qD X 0).comp (τ X 0)) 0 (fun s => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, τ, T_zero]
  exact sub_self _

theorem τ_succ (X : TopCat.{u}) (n : ℕ) (x) : qD X (n+1) (τ X (n+1) x) = τ X n (qD X n x) := by
  refine fext ((qD X (n+1)).comp (τ X (n+1))) ((τ X n).comp (qD X n)) (fun s => ?_) x
  simp only [LinearMap.comp_apply, τ, T_succ]
  refine (congrArg _ (congrArg _ (sub_self _))).trans ?_
  rw [smul_zero, add_zero]

theorem τ_map {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x) :
    qMap f (n+1) (τ X n x) = τ Y n (qMap f n x) := by
  refine fext ((qMap f (n+1)).comp (τ X n)) ((τ Y n).comp (qMap f n)) (fun s => ?_) x
  simp only [LinearMap.comp_apply, qMap_gen, τ, T_gen]; rfl

def g (X : TopCat.{u}) : (n : ℕ) → Shifted X n →ₗ[ℤ] Q X n
  | 0 => jN X 0
  | n + 1 => (jN X (n+1)).coprod ((τ X n).comp (g X n))

theorem g_succ (X : TopCat.{u}) (n : ℕ) (a : N X (n+1)) (b : Shifted X n) :
    g X (n+1) (a, b) = jN X (n+1) a + τ X n (g X n b) := rfl

theorem g_D (X : TopCat.{u}) : ∀ (n : ℕ) (x : Shifted X (n+1)), qD X n (g X (n+1) x) = g X n (shiftedD X n x)
  | 0, (a, b) => by
    rw [g_succ, map_add, τ_zero, add_zero, qD_jN]; rfl
  | n+1, (a, b) => by
    rw [g_succ, map_add, τ_succ, qD_jN, g_D X n b]; rfl

theorem g_map {X Y : TopCat.{u}} (f : X ⟶ Y) : ∀ (n : ℕ) (x : Shifted X n),
    qMap f n (g X n x) = g Y n (shiftedMap f n x)
  | 0, a => nMap_jN f 0 a
  | n+1, (a, b) => by
    rw [g_succ, map_add, τ_map, nMap_jN, g_map f n b]; rfl

theorem sDD (X : TopCat.{u}) : ∀ (n : ℕ) (x : Shifted X (n+2)), shiftedD X n (shiftedD X (n+1) x) = 0
  | 0, (a, _) => nDD X 0 a
  | n+1, (a, b) => Prod.ext (nDD X (n+1) a) (sDD X n b)

theorem sMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (h : Y ⟶ Z) : ∀ (n : ℕ) (x : Shifted X n),
    shiftedMap (f ≫ h) n x = shiftedMap h n (shiftedMap f n x)
  | 0, a => nMap_comp f h 0 a
  | n+1, (a, b) => Prod.ext (nMap_comp f h (n+1) a) (sMap_comp f h n b)

theorem sMap_D {X Y : TopCat.{u}} (f : X ⟶ Y) : ∀ (n : ℕ) (x : Shifted X (n+1)),
    shiftedMap f n (shiftedD X n x) = shiftedD Y n (shiftedMap f (n+1) x)
  | 0, (a, _) => nMap_D f 0 a
  | n+1, (a, b) => Prod.ext (nMap_D f (n+1) a) (sMap_D f n b)

def Cyc (G : Data.{u}) (X : TopCat.{u}) : (m : ℕ) → G.C X m → Prop
  | 0, _ => True
  | m+1, z => G.d X m z = 0

section contr
variable {X : TopCat.{u}} (F : C(X × I, X)) (x0 : X) (h0 : ∀ x, F (x, 0) = x) (h1 : ∀ x, F (x, 1) = x0)

def cst : X ⟶ X := TopCat.ofHom (ContinuousMap.const X x0)

include h0 h1 in
theorem hq : ∀ (m : ℕ) (z : Q X m), Cyc cubical X m z → ∃ y, qD X m y = z - qMap (cst x0) m z := by
  have e0 : ∀ {n} (s : Cube X n), endp F 0 s = s := fun s => by ext x; exact h0 _
  have e1 : ∀ {n} (s : Cube X n), endp F 1 s = (cst x0).hom.comp s := fun s => by ext x; exact h1 _
  intro m z hz
  cases m with
  | zero =>
    refine ⟨T F 0 z, ?_⟩
    refine fext ((qD X 0).comp (T F 0)) (LinearMap.id - qMap (cst x0) 0) (fun s => ?_) z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, T_zero, e0, e1, qMap_gen]
  | succ n =>
    have key : qD X (n+1) (T F (n+1) z) = T F n (qD X n z) + (-1 : ℤ)^(n+1) • (z - qMap (cst x0) _ z) := by
      refine fext ((qD X (n+1)).comp (T F (n+1))) ((T F n).comp (qD X n) +
        (-1 : ℤ)^(n+1) • (LinearMap.id - qMap (cst x0) _)) (fun s => ?_) z
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
        LinearMap.smul_apply, T_succ, e0, e1, qMap_gen]
    have hz' : qD X n z = 0 := hz
    refine ⟨(-1 : ℤ)^(n+1) • T F (n+1) z, ?_⟩
    rw [map_smul, key, hz', map_zero, zero_add, smul_smul, ← mul_pow]
    simp

include h0 h1 in
theorem hn (m : ℕ) (z : N X m) (hz : Cyc cubical X m (jN X m z)) :
    ∃ y, nD X m y = z - nMap (cst x0) m z := by
  obtain ⟨y, hy⟩ := hq F x0 h0 h1 m (jN X m z) hz
  exact ⟨proj X (m+1) y, by rw [nD_proj, hy, map_sub, proj_jN, ← nMap_proj, proj_jN]⟩

theorem cj (n : ℕ) (a : N X (n+1)) (h : nD X n a = 0) : Cyc cubical X (n+1) (jN X (n+1) a) := by
  change qD X n _ = 0
  rw [qD_jN, h, map_zero]

include h0 h1 in
theorem hs : ∀ (m : ℕ) (z : Shifted X m), Cyc shifted X m z →
    ∃ y, shiftedD X m y = z - shiftedMap (cst x0) m z
  | 0, z, _ => by
    obtain ⟨y, hy⟩ := hn F x0 h0 h1 0 z trivial
    exact ⟨(y, (0 : Shifted X 0)), hy⟩
  | 1, (a, b), hz => by
    obtain ⟨y, hy⟩ := hn F x0 h0 h1 1 a (cj 0 a hz)
    obtain ⟨w, hw⟩ := hs 0 b trivial
    exact ⟨(y, w), Prod.ext hy hw⟩
  | n+2, (a, b), hz => by
    obtain ⟨y, hy⟩ := hn F x0 h0 h1 (n+2) a (cj (n+1) a (congrArg Prod.fst hz))
    obtain ⟨w, hw⟩ := hs (n+1) b (congrArg Prod.snd hz)
    exact ⟨(y, w), Prod.ext hy hw⟩

def cc (n : ℕ) : Cube X n := ContinuousMap.const _ x0

def p : (n : ℕ) → Shifted X n
  | 0 => proj X 0 (gen (cc x0 0))
  | n+1 => ((0 : N X (n+1)), p n)

theorem g_p : ∀ n, g X n (p x0 n) = gen (cc x0 n)
  | 0 => by
    change jN X 0 (proj X 0 _) = _
    rw [jN_proj, J_gen]
    simp [sg]
    rfl
  | n+1 => by
    rw [p, g_succ, map_zero, zero_add, g_p n, τ, T_gen]; rfl

theorem d_p : ∀ n, shiftedD X n (p x0 (n+1)) = 0
  | 0 => map_zero (nD X 0)
  | n+1 => Prod.ext (map_zero (nD X (n+1))) (d_p n)

theorem cyc_p (n : ℕ) (k : ℤ) : Cyc shifted X n (k • p x0 n) := by
  cases n with
  | zero => trivial
  | succ n =>
    change shiftedD X n _ = 0
    rw [map_zsmul, d_p]
    exact zsmul_zero _

theorem q_cst (n : ℕ) (x : Q X n) : ∃ k : ℤ, qMap (cst x0) n x = k • gen (cc x0 n) := by
  refine ⟨lin (fun _ => (1:ℤ)) x, ?_⟩
  refine fext (qMap (cst x0) n) ((LinearMap.toSpanSingleton ℤ _ (gen (cc x0 n))).comp
    (lin (fun _ => (1:ℤ)))) (fun s => ?_) x
  simp only [LinearMap.comp_apply, lin_gen, qMap_gen, LinearMap.toSpanSingleton_apply, one_smul]
  rfl

theorem s_cst : ∀ (n : ℕ) (x : Shifted X n), ∃ k : ℤ, shiftedMap (cst x0) n x = k • p x0 n
  | 0, a => by
    obtain ⟨k, hk⟩ := q_cst x0 0 (jN X 0 a)
    refine ⟨k, ?_⟩
    have h := congrArg (proj X 0) hk
    rw [← nMap_proj, map_zsmul] at h
    exact (congrArg (nMap (cst x0) 0) (proj_jN X 0 a)).symm.trans h
  | n+1, (a, b) => by
    obtain ⟨k, hk⟩ := s_cst n b
    refine ⟨k, Prod.ext ?_ hk⟩
    change nMap (cst x0) (n+1) a = k • (0 : N X (n+1))
    obtain ⟨l, hl⟩ := q_cst x0 (n+1) (jN X (n+1) a)
    rw [smul_zero, ← proj_jN X _ a, nMap_proj, hl, map_smul, proj_deg, smul_zero]
    exact ⟨0, fun _ _ _ => rfl⟩

theorem d_cc (n : ℕ) : qD X n (gen (cc x0 (n+1))) = 0 := by
  rw [← g_p, g_D, d_p, map_zero]

include h0 h1 in
theorem L1 (m : ℕ) (q : Q X m) (hz : Cyc cubical X m q) :
    ∃ (s : Shifted X m) (y : Q X (m+1)), Cyc shifted X m s ∧ g X m s + qD X m y = q := by
  obtain ⟨y, hy⟩ := hq F x0 h0 h1 m q hz
  obtain ⟨k, hk⟩ := q_cst x0 m q
  refine ⟨k • p x0 m, y, cyc_p x0 m k, ?_⟩
  rw [map_zsmul, g_p, hy, hk]
  exact add_sub_cancel _ _

include h0 h1 in
theorem L2 (m : ℕ) (s : Shifted X m) (hz : Cyc shifted X m s) (y : Q X (m+1))
    (h : g X m s + qD X m y = 0) : ∃ s', shiftedD X m s' = s := by
  obtain ⟨w, hw⟩ := hs F x0 h0 h1 m s hz
  obtain ⟨k, hk⟩ := s_cst x0 m s
  obtain ⟨l, hl⟩ := q_cst x0 (m+1) y
  have e : qMap (cst x0) m (g X m s + qD X m y) = 0 := by rw [h, map_zero]
  rw [map_add, g_map, hk, qMap_D, hl, map_zsmul, map_zsmul, d_cc, zsmul_zero, add_zero, g_p] at e
  have k0 : k = 0 := by
    have := DFunLike.congr_fun e (cc x0 m)
    simpa [gen] using this
  refine ⟨w, ?_⟩
  rw [hw, hk, k0, zero_smul, sub_zero]
end contr

def KC (X : TopCat.{u}) : ℕ → ModuleCat.{u} ℤ
  | 0 => ModuleCat.of ℤ (Q X 0)
  | n + 1 => @ModuleCat.of ℤ _ (Shifted X n × Q X (n+1)) _ Prod.instModule

def KM {X Y : TopCat.{u}} (f : X ⟶ Y) : (n : ℕ) → KC X n →ₗ[ℤ] KC Y n
  | 0 => qMap f 0
  | n + 1 => (shiftedMap f n).prodMap (qMap f (n+1))

def shear {S A B C D : Type*} [CommRing S]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module S A] [Module S B] [Module S C] [Module S D]
    (a : A →ₗ[S] C) (v : A →ₗ[S] D) (w : B →ₗ[S] D) : (A × B) →ₗ[S] (C × D) :=
  LinearMap.mk
    ⟨fun x => (-(a x.1), v x.1 + w x.2), fun x y => Prod.ext
      (by change -(a (x.1 + y.1)) = -(a x.1) + -(a y.1); rw [map_add]; abel)
      (by
        change v (x.1 + y.1) + w (x.2 + y.2) = (v x.1 + w x.2) + (v y.1 + w y.2)
        rw [map_add, map_add]; abel)⟩
    (fun k x => Prod.ext
      (by change -(a (k • x.1)) = k • -(a x.1); rw [LinearMap.map_smul, smul_neg])
      (by
        change v (k • x.1) + w (k • x.2) = k • (v x.1 + w x.2)
        rw [LinearMap.map_smul, LinearMap.map_smul, smul_add]))

def KD (X : TopCat.{u}) : (n : ℕ) → KC X (n + 1) →ₗ[ℤ] KC X n
  | 0 => (g X 0).coprod (qD X 0)
  | n + 1 => shear (shiftedD X n) (g X (n+1)) (qD X (n+1))

abbrev K :Data.{u} := ⟨KC, KM, KD⟩

theorem KDD (X : TopCat.{u}) : ∀ (n : ℕ) (x : KC X (n+2)), KD X n (KD X (n+1) x) = 0
  | 0, (s, q) => by
    change g X 0 (-(shiftedD X 0 s)) + qD X 0 (g X 1 s + qD X 1 q) = 0
    rw [map_neg, map_add, g_D, qDD]; abel
  | n+1, (s, q) => by
    refine Prod.ext ?_ ?_
    · change -(shiftedD X n (-(shiftedD X (n+1) s))) = 0
      rw [map_neg, sDD, neg_zero, neg_zero]
    · change g X (n+1) (-(shiftedD X (n+1) s)) + qD X (n+1) (g X (n+2) s + qD X (n+2) q) = 0
      rw [map_neg, map_add, g_D, qDD]; abel

theorem KM_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (h : Y ⟶ Z) : ∀ (n : ℕ) (x : KC X n),
    KM (f ≫ h) n x = KM h n (KM f n x)
  | 0, q => qMap_comp f h 0 q
  | n+1, (s, q) => Prod.ext (sMap_comp f h n s) (qMap_comp f h (n+1) q)

theorem KM_D {X Y : TopCat.{u}} (f : X ⟶ Y) : ∀ (n : ℕ) (x : KC X (n+1)),
    KM f n (KD X n x) = KD Y n (KM f (n+1) x)
  | 0, (s, q) => by
    change qMap f 0 (g X 0 s + qD X 0 q) = g Y 0 (shiftedMap f 0 s) + qD Y 0 (qMap f 1 q)
    rw [map_add, g_map, qMap_D]
  | n+1, (s, q) => by
    refine Prod.ext ?_ ?_
    · change shiftedMap f n (-(shiftedD X n s)) = -(shiftedD Y n (shiftedMap f (n+1) s))
      rw [map_neg, sMap_D]
    · change qMap f (n+1) (g X (n+1) s + qD X (n+1) q) =
        g Y (n+1) (shiftedMap f (n+1) s) + qD Y (n+1) (qMap f (n+2) q)
      rw [map_add, g_map, qMap_D]

theorem K_exact {X : TopCat.{u}} (F : C(X × I, X)) (x0 : X) (h0 : ∀ x, F (x, 0) = x)
    (h1 : ∀ x, F (x, 1) = x0) : ∀ (m : ℕ) (z : KC X m), Cyc K X m z → ∃ y, KD X m y = z
  | 0, q, _ => by
    obtain ⟨s, y, -, h⟩ := L1 F x0 h0 h1 0 q trivial
    exact ⟨(s, y), h⟩
  | m+1, (s, q), hz => by
    have hs : Cyc shifted X m s ∧ g X m s + qD X m q = 0 := by
      cases m with
      | zero => exact ⟨trivial, hz⟩
      | succ m => exact ⟨neg_eq_zero.1 (congrArg Prod.fst hz), congrArg Prod.snd hz⟩
    obtain ⟨s', hs'⟩ := L2 F x0 h0 h1 m s hs.1 q hs.2
    obtain ⟨t, y, ht, h⟩ := L1 F x0 h0 h1 (m+1) (q + g X (m+1) s') (by
      change qD X m _ = 0
      rw [map_add, g_D, hs', add_comm]; exact hs.2)
    refine ⟨(t - s', y), ?_⟩
    have ht' : shiftedD X m t = 0 := ht
    refine Prod.ext ?_ ?_
    · change -(shiftedD X m (t - s')) = s
      rw [map_sub, ht', hs']; abel
    · change g X (m+1) (t - s') + qD X (m+1) y = q
      rw [map_sub, sub_add_eq_add_sub, h]; abel

def LiftP (G : Data.{u}) (n : ℕ) : Prop := ∀ (m : ℕ) (t : Op G K n m),
  (∀ X c, Cyc K X m (t.app X c)) → ∃ v : Op G K n (m+1), ∀ X c, KD X m (v.app X c) = t.app X c

abbrev B (n : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (Box n))

def BF (n : ℕ) : C(B.{u} n × I, B.{u} n) :=
  ⟨fun x => ULift.up fun i => x.1.down i * unitInterval.symm x.2, by fun_prop⟩

theorem B_exact (n m : ℕ) (z : KC (B.{u} n) m) (hz : Cyc K _ m z) : ∃ y, KD (B.{u} n) m y = z :=
  K_exact (BF n) (ULift.up fun _ => 0) (fun x => by simp [BF]) (fun x => by simp [BF]) m z hz

def ch {X : TopCat.{u}} {n : ℕ} (s : Cube X n) : B.{u} n ⟶ X :=
  TopCat.ofHom (s.comp ⟨ULift.down, continuous_uliftDown⟩)

def idc (n : ℕ) : Cube (B.{u} n) n := ⟨ULift.up, continuous_uliftUp⟩

theorem lift_q (n : ℕ) : LiftP cubical.{u} n := by
  intro m t ht
  obtain ⟨e, he⟩ := B_exact n m (t.app (B n) (gen (idc n))) (ht _ _)
  refine ⟨⟨fun X => lin fun s : Cube X n => KM (ch s) (m+1) e, ?_⟩, ?_⟩
  · intro X Y f c
    refine fext ((KM f (m+1)).comp (lin fun s : Cube X n => KM (ch s) (m+1) e))
      ((lin fun s : Cube Y n => KM (ch s) (m+1) e).comp (qMap f n)) (fun s => ?_) c
    simp only [LinearMap.comp_apply, qMap_gen, lin_gen]
    rw [← KM_comp]; rfl
  · intro X c
    refine fext ((KD X m).comp (lin fun s : Cube X n => KM (ch s) (m+1) e)) (t.app X) (fun s => ?_) c
    simp only [LinearMap.comp_apply, lin_gen]
    rw [← KM_D, he]
    refine (t.natural (ch s) (gen (idc n))).trans ?_
    exact congrArg (t.app X) (qMap_gen (ch s) (idc n))

def nrm : Data.{u} := ⟨fun X n => ModuleCat.of ℤ (N X n), nMap, nD⟩

theorem lift_n (n : ℕ) : LiftP nrm.{u} n := by
  intro m t ht
  obtain ⟨v, hv⟩ := lift_q n m ⟨fun X => (t.app X).comp (proj X n), fun {X Y} f c =>
    (t.natural f (proj X n c)).trans (congrArg (t.app Y) (nMap_proj f n c))⟩ (fun X c => ht _ _)
  refine ⟨⟨fun X => (v.app X).comp (jN X n), fun {X Y} f c =>
    (v.natural f (jN X n c)).trans (congrArg (v.app Y) (nMap_jN f n c))⟩, fun X c => ?_⟩
  exact (hv X (jN X n c)).trans (congrArg (t.app X) (proj_jN X n c))

theorem lift_s : ∀ n : ℕ, LiftP shifted.{u} n
  | 0 => fun m t ht => by
    obtain ⟨v, hv⟩ := lift_n 0 m ⟨t.app, t.natural⟩ ht
    exact ⟨⟨v.app, v.natural⟩, hv⟩
  | n+1 => fun m t ht => by
    obtain ⟨v, hv⟩ := lift_n (n+1) m ⟨fun X => (t.app X).comp (LinearMap.inl ℤ (N X (n+1)) (Shifted X n)),
      fun {X Y} f c => (t.natural f (c, (0 : Shifted X n))).trans (congrArg (t.app Y)
        (Prod.ext rfl (map_zero (shiftedMap f n))))⟩ (fun X c => ht _ _)
    obtain ⟨w, hw⟩ := lift_s n m ⟨fun X => (t.app X).comp (LinearMap.inr ℤ (N X (n+1)) (Shifted X n)),
      fun {X Y} f c => (t.natural f ((0 : N X (n+1)), c)).trans (congrArg (t.app Y)
        (Prod.ext (map_zero (nMap f (n+1))) rfl))⟩ (fun X c => ht _ _)
    refine ⟨⟨fun X => LinearMap.coprod (M := N X (n+1)) (M₂ := Shifted X n) (v.app X) (w.app X), ?_⟩, ?_⟩
    · rintro X Y f ⟨a, b⟩
      change KM f (m+1) (v.app X a + w.app X b) = v.app Y (nMap f (n+1) a) + w.app Y (shiftedMap f n b)
      rw [map_add]
      exact congrArg₂ (· + ·) (v.natural f a) (w.natural f b)
    · rintro X ⟨a, b⟩
      change KD X m (v.app X a + w.app X b) = _
      refine (map_add (KD X m) _ _).trans ((congrArg₂ (· + ·) (hv X a) (hw X b)).trans ?_)
      refine (map_add (t.app X) (a, (0 : Shifted X n)) ((0 : N X (n+1)), b)).symm.trans ?_
      exact congrArg (t.app X) (Prod.ext (add_zero a) (zero_add b))

theorem lift_K : ∀ n : ℕ, LiftP K.{u} n
  | 0 => fun m t ht => by
    obtain ⟨v, hv⟩ := lift_q 0 m ⟨t.app, t.natural⟩ ht
    exact ⟨⟨v.app, v.natural⟩, hv⟩
  | n+1 => fun m t ht => by
    obtain ⟨v, hv⟩ := lift_s n m ⟨fun X => (t.app X).comp (LinearMap.inl ℤ (Shifted X n) (Q X (n+1))),
      fun {X Y} f c => (t.natural f (c, (0 : Q X (n+1)))).trans (congrArg (t.app Y)
        (Prod.ext rfl (map_zero (qMap f (n+1)))))⟩ (fun X c => ht _ _)
    obtain ⟨w, hw⟩ := lift_q (n+1) m ⟨fun X => (t.app X).comp (LinearMap.inr ℤ (Shifted X n) (Q X (n+1))),
      fun {X Y} f c => (t.natural f ((0 : Shifted X n), c)).trans (congrArg (t.app Y)
        (Prod.ext (map_zero (shiftedMap f n)) rfl))⟩ (fun X c => ht _ _)
    refine ⟨⟨fun X => LinearMap.coprod (M := Shifted X n) (M₂ := Q X (n+1)) (v.app X) (w.app X), ?_⟩, ?_⟩
    · rintro X Y f ⟨a, b⟩
      change KM f (m+1) (v.app X a + w.app X b) = v.app Y (shiftedMap f n a) + w.app Y (qMap f (n+1) b)
      rw [map_add]
      exact congrArg₂ (· + ·) (v.natural f a) (w.natural f b)
    · rintro X ⟨a, b⟩
      change KD X m (v.app X a + w.app X b) = _
      refine (map_add (KD X m) _ _).trans ((congrArg₂ (· + ·) (hv X a) (hw X b)).trans ?_)
      refine (map_add (t.app X) (a, (0 : Q X (n+1))) ((0 : Shifted X n), b)).symm.trans ?_
      exact congrArg (t.app X) (Prod.ext (add_zero a) (zero_add b))

theorem start : ∃ H : Op K.{u} K.{u} 0 1, ∀ X c, KD X 0 (H.app X c) = c :=
  lift_K 0 0 ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩ (fun _ _ => trivial)

theorem step (n : ℕ) (H : Op K.{u} K.{u} n (n+1))
    (hH : ∀ X c, KD X n (H.app X (KD X n c)) = KD X n c) :
    ∃ H2 : Op K.{u} K.{u} (n+1) (n+2), ∀ X c, KD X (n+1) (H2.app X c) + H.app X (KD X n c) = c := by
  obtain ⟨v, hv⟩ := lift_K (n+1) (n+1) ⟨fun X => LinearMap.id - (H.app X).comp (KD X n), fun {X Y} f c => by
    change KM f (n+1) (c - H.app X (KD X n c)) = KM f (n+1) c - H.app Y (KD Y n (KM f (n+1) c))
    rw [map_sub, ← KM_D]
    exact congrArg _ (H.natural f _)⟩ (fun X c => by
      change KD X n (c - H.app X (KD X n c)) = 0
      rw [map_sub, hH, sub_self])
  refine ⟨v, fun X c => ?_⟩
  rw [hv]
  exact sub_add_cancel _ _

theorem next (n : ℕ) (H : Op K.{u} K.{u} (n+1) (n+2)) (H' : Op K.{u} K.{u} n (n+1))
    (h : ∀ X c, KD X (n+1) (H.app X c) + H'.app X (KD X n c) = c) (X c) :
    KD X (n+1) (H.app X (KD X (n+1) c)) = KD X (n+1) c := by
  have := h X (KD X (n+1) c)
  rwa [KDD, map_zero, add_zero] at this

def Hs : (n : ℕ) → {H : Op K.{u} K.{u} n (n+1) // ∀ X c, KD X n (H.app X (KD X n c)) = KD X n c}
  | 0 => ⟨start.choose, fun X c => start.choose_spec X _⟩
  | n+1 => ⟨(step n (Hs n).1 (Hs n).2).choose, next n _ _ (step n (Hs n).1 (Hs n).2).choose_spec⟩

theorem Hs0 (X : TopCat.{u}) (c) : KD X 0 ((Hs 0).1.app X c) = c := start.choose_spec X c
theorem HsS (n : ℕ) (X : TopCat.{u}) (c) :
    KD X (n+1) ((Hs (n+1)).1.app X c) + (Hs n).1.app X (KD X n c) = c :=
  (step n (Hs n).1 (Hs n).2).choose_spec X c

def iQ (X : TopCat.{u}) : (n : ℕ) → Q X n →ₗ[ℤ] KC X n
  | 0 => LinearMap.id
  | n+1 => LinearMap.inr ℤ (Shifted X n) (Q X (n+1))

theorem iQ_map {X Y : TopCat.{u}} (f : X ⟶ Y) : ∀ (n : ℕ) (q), KM f n (iQ X n q) = iQ Y n (qMap f n q)
  | 0, _ => rfl
  | n+1, _ => Prod.ext (map_zero (shiftedMap f n)) rfl

theorem iQ_D (X : TopCat.{u}) : ∀ (n : ℕ) (q), KD X n (iQ X (n+1) q) = iQ X n (qD X n q)
  | 0, q => by
    change g X 0 0 + qD X 0 q = qD X 0 q
    rw [map_zero, zero_add]
  | n+1, q => by
    refine Prod.ext ?_ ?_
    · change -(shiftedD X n 0) = 0
      rw [map_zero, neg_zero]
    · change g X (n+1) 0 + qD X (n+1) q = qD X (n+1) q
      rw [map_zero, zero_add]

def iS (X : TopCat.{u}) (n : ℕ) : Shifted X n →ₗ[ℤ] KC X (n+1) :=
  LinearMap.inl ℤ (Shifted X n) (Q X (n+1))
def pS (X : TopCat.{u}) (n : ℕ) : KC X (n+1) →ₗ[ℤ] Shifted X n :=
  LinearMap.fst ℤ (Shifted X n) (Q X (n+1))
def pQ (X : TopCat.{u}) (n : ℕ) : KC X (n+1) →ₗ[ℤ] Q X (n+1) :=
  LinearMap.snd ℤ (Shifted X n) (Q X (n+1))

def fw (n : ℕ) : Op cubical.{u} shifted.{u} n n :=
  ⟨fun X => (pS X n).comp (((Hs n).1.app X).comp (iQ X n)), fun {X Y} f c =>
    congrArg (pS Y n) (((Hs n).1.natural f (iQ X n c)).trans (congrArg _ (iQ_map f n c)))⟩

def lh (n : ℕ) : Op cubical.{u} cubical.{u} n (n+1) :=
  ⟨fun X => -((pQ X n).comp (((Hs n).1.app X).comp (iQ X n))), fun {X Y} f c =>
    (map_neg (qMap f (n+1)) _).trans (congrArg Neg.neg
    (congrArg (pQ Y n) (((Hs n).1.natural f (iQ X n c)).trans (congrArg _ (iQ_map f n c)))))⟩

def rh (n : ℕ) : Op shifted.{u} shifted.{u} n (n+1) :=
  ⟨fun X => (pS X (n+1)).comp (((Hs (n+1)).1.app X).comp (iS X n)), fun {X Y} f c =>
    congrArg (pS Y (n+1)) (((Hs (n+1)).1.natural f (iS X n c)).trans (congrArg _
      (Prod.ext rfl (map_zero (qMap f (n+1))))))⟩

theorem pS_D (X : TopCat.{u}) (n) (z : KC X (n+2)) :
    pS X n (KD X (n+1) z) = -(shiftedD X n (pS X (n+1) z)) := rfl
theorem pQ_D (X : TopCat.{u}) (n) (z : KC X (n+2)) :
    pQ X n (KD X (n+1) z) = g X (n+1) (pS X (n+1) z) + qD X (n+1) (pQ X (n+1) z) := rfl

theorem iS_D0 (X : TopCat.{u}) (s) : KD X 0 (iS X 0 s) = iQ X 0 (g X 0 s) := by
  change g X 0 s + qD X 0 0 = g X 0 s
  rw [map_zero, add_zero]
theorem iS_D (X : TopCat.{u}) (n s) : KD X (n+1) (iS X (n+1) s) =
    iQ X (n+1) (g X (n+1) s) - iS X n (shiftedD X n s) := by
  refine Prod.ext ?_ ?_
  · change -(shiftedD X n s) = 0 - shiftedD X n s
    rw [zero_sub]
  · change g X (n+1) s + qD X (n+1) 0 = g X (n+1) s - 0
    rw [map_zero, add_zero, sub_zero]

theorem ar1 {A : Type*} [AddCommGroup A] {a b c : A} (h : a + b = c) : -b = a - c := by
  rw [← h]; abel
theorem ar2 {A : Type*} [AddCommGroup A] {a b c : A} (h : -a + b = c) : a = b - c := by
  rw [← h]; abel
theorem ar3 {A : Type*} [AddCommGroup A] {a b c d : A} (h : a + b + d = c) : -b + -d = a - c := by
  rw [← h]; abel
theorem ar4 {A : Type*} [AddCommGroup A] {a b c d : A} (h : -a + (b - d) = c) : a + d = b - c := by
  rw [← h]; abel

def equiv : ChainEquivalence cubical.{u} shifted.{u} where
  forward := ⟨fw, fun X n c => by
    change Q X (n+1) at c
    have h := congrArg (pS X n) (HsS n X (iQ X (n+1) c))
    rw [map_add, pS_D, iQ_D] at h
    exact neg_add_eq_zero.1 (h.trans rfl)⟩
  inverse := ⟨fun n => ⟨fun X => g X n, fun f c => g_map f n c⟩, fun X n c => g_D X n c⟩
  leftHomotopy := lh
  rightHomotopy := rh
  leftZero X c := by
    have h : g X 0 (pS X 0 ((Hs 0).1.app X (iQ X 0 c))) + qD X 0 (pQ X 0 ((Hs 0).1.app X (iQ X 0 c))) = c :=
      Hs0 X (iQ X 0 c)
    exact (map_neg (qD X 0) _).trans (ar1 h)
  rightZero X c := by
    change Shifted X 0 at c
    have h := congrArg (pS X 0) (HsS 0 X (iS X 0 c))
    rw [map_add, pS_D, iS_D0] at h
    exact ar2 h
  leftSucc X n c := by
    change Q X (n+1) at c
    have h := congrArg (pQ X n) (HsS n X (iQ X (n+1) c))
    rw [map_add, pQ_D, iQ_D] at h
    exact (congrArg₂ (fun a b : Q X (n+1) => a + b) (map_neg (qD X (n+1)) _) rfl).trans (ar3 h)
  rightSucc X n c := by
    change Shifted X (n+1) at c
    have h := congrArg (pS X (n+1)) (HsS (n+1) X (iS X (n+1) c))
    rw [map_add, pS_D, iS_D, map_sub, map_sub] at h
    exact ar4 h

end
end OMA.P438100

theorem OMA.solution : type_of% @OMA.S_mo_438100.main := ⟨OMA.P438100.equiv⟩
