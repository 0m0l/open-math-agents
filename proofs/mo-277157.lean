import OMAStatements.S_mo_277157
import Mathlib

-- Credit: @pankajarm
-- Proof: encode the Bool chain complexes as ZMod 2 linear maps, reduce Betti sums to ranks,
-- and prove the Smith inequality via a per-degree rank inequality for tau = 1 + sigma.

open Module OMA.S_mo_277157

namespace OMA.X321W2C


section Abstract
variable {K : Type} [Field K] {V W U X : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X]
  [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K U] [FiniteDimensional K X]

lemma rn (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K (S.map f) + finrank K (S ⊓ LinearMap.ker f : Submodule K V) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict] at h
  rw [← h]
  congr 1
  rw [LinearMap.ker_domRestrict]
  have e : (Submodule.comap S.subtype (LinearMap.ker f)) ≃ₗ[K] (S ⊓ LinearMap.ker f : Submodule K V) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq.symm

lemma map_mono_diff (f : V →ₗ[K] W) {S S' : Submodule K V} (h : S' ≤ S) :
    finrank K (S.map f) + finrank K S' ≤ finrank K (S'.map f) + finrank K S := by
  have h1 := rn f S
  have h2 := rn f S'
  have h3 : finrank K (S' ⊓ LinearMap.ker f : Submodule K V) ≤
      finrank K (S ⊓ LinearMap.ker f : Submodule K V) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  omega

/-- Per-level Smith inequality. -/
lemma level (d1 : V →ₗ[K] X) (d2 : U →ₗ[K] V) (hdd : d1.comp d2 = 0)
    (tX : X →ₗ[K] X) (tV : V →ₗ[K] V) (tU : U →ₗ[K] U)
    (h1 : d1.comp tV = tX.comp d1) (h2 : d2.comp tU = tV.comp d2)
    (F : Submodule K V) (hker : LinearMap.ker tV ≤ F ⊔ LinearMap.range tV) :
    finrank K (LinearMap.range d1) + finrank K ((LinearMap.range tU).map d2) ≤
      finrank K (F.map d1) + finrank K ((LinearMap.range tV).map d1) +
        finrank K (LinearMap.range tV) := by
  set T := LinearMap.range tV
  set Wb := (LinearMap.ker d1).comap tV
  set W' := LinearMap.ker tV ⊔ LinearMap.range d2
  have hW'W : W' ≤ Wb := by
    apply sup_le
    · intro x hx; simp only [Wb, Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢; simp [hx]
    · rintro _ ⟨y, rfl⟩
      simp only [Wb, Submodule.mem_comap, LinearMap.mem_ker]
      have : d1 (tV (d2 y)) = tX (d1 (d2 y)) := LinearMap.congr_fun h1 (d2 y)
      rw [this]
      have : d1 (d2 y) = 0 := LinearMap.congr_fun hdd y
      simp [this]
  -- (1)
  have s1 := rn tX (LinearMap.range d1)
  have e2 : (LinearMap.range d1).map tX = T.map d1 := by
    rw [← LinearMap.range_comp, ← h1, LinearMap.range_comp]
  have e3 : (LinearMap.range d1 ⊓ LinearMap.ker tX : Submodule K X) = Wb.map d1 := by
    ext y
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_map, Wb,
      Submodule.mem_comap]
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, ?_, rfl⟩
      rw [show d1 (tV x) = tX (d1 x) from LinearMap.congr_fun h1 x]; exact hx
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      rw [← show d1 (tV x) = tX (d1 x) from LinearMap.congr_fun h1 x]; exact hx
  have s5 := map_mono_diff d1 hW'W
  have s6 : finrank K (W'.map d1) ≤ finrank K (F.map d1) + finrank K (T.map d1) := by
    have : W'.map d1 ≤ F.map d1 ⊔ T.map d1 := by
      rw [← Submodule.map_sup]
      apply Submodule.map_le_iff_le_comap.mpr
      apply sup_le
      · exact hker.trans (Submodule.le_comap_map _ _)
      · rintro _ ⟨y, rfl⟩
        simp only [Submodule.mem_comap]
        rw [show d1 (d2 y) = 0 from LinearMap.congr_fun hdd y]
        exact Submodule.zero_mem _
    exact (Submodule.finrank_mono this).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have hkW' : LinearMap.ker tV ≤ W' := le_sup_left
  have s7a := rn tV Wb
  have s7b := rn tV W'
  rw [inf_eq_right.mpr (hkW'.trans hW'W)] at s7a
  rw [inf_eq_right.mpr hkW'] at s7b
  have s7c : finrank K (Wb.map tV) ≤ finrank K (T ⊓ LinearMap.ker d1 : Submodule K V) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hx⟩
  have s7d := rn d1 T
  have s7e : finrank K ((LinearMap.range tU).map d2) ≤ finrank K (W'.map tV) := by
    apply Submodule.finrank_mono
    rw [← LinearMap.range_comp, h2, LinearMap.range_comp]
    exact Submodule.map_mono le_sup_right
  rw [e2, e3] at s1
  omega

end Abstract

abbrev E (d : ℕ) : Type := Fin d → ZMod 2

def toE {d : ℕ} (v : Vec d) : E d := fun i => if v i then 1 else 0
def ofE {d : ℕ} (x : E d) : Vec d := fun i => decide (x i = 1)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) a with h | h <;> simp [h]

lemma ofE_toE {d : ℕ} (v : Vec d) : ofE (toE v) = v :=
  funext fun i => by cases h : v i <;> simp [toE, ofE, h]

lemma toE_ofE {d : ℕ} (x : E d) : toE (ofE x) = x :=
  funext fun i => by
    unfold toE ofE; rcases zmod2_cases (x i) with h | h <;> simp [h]

lemma toE_injective {d : ℕ} : Function.Injective (@toE d) := fun u v h => by
  rw [← ofE_toE u, h, ofE_toE]

lemma bool_xor_aux (a b : Bool) : (if (a ^^ b) = true then (1 : ZMod 2) else 0) =
    (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

lemma toE_add {d : ℕ} (u v : Vec d) : toE (vecAdd u v) = toE u + toE v :=
  funext fun i => by
    simp only [toE, vecAdd, Pi.add_apply]; exact bool_xor_aux (u i) (v i)

lemma toE_zero {d : ℕ} : toE (vecZero d) = 0 := funext fun i => by simp [toE, vecZero]

lemma toE_apply_eq_zero {d : ℕ} (v : Vec d) (i : Fin d) : toE v i = 0 ↔ v i = false := by
  cases h : v i <;> simp [toE, h]

lemma ofE_add {d : ℕ} (x y : E d) : ofE (x + y) = vecAdd (ofE x) (ofE y) :=
  toE_injective (by rw [toE_add, toE_ofE, toE_ofE, toE_ofE])

lemma vecEq_iff : ∀ {d : ℕ} (u v : Vec d), vecEq u v = true ↔ u = v
  | 0, u, v => by simp only [vecEq, true_iff]; exact funext (fun i => i.elim0)
  | d + 1, u, v => by
    simp only [vecEq, Bool.and_eq_true, beq_iff_eq, vecEq_iff]
    constructor
    · rintro ⟨h0, hs⟩; funext i; exact Fin.cases h0 (fun j => congrFun hs j) i
    · rintro rfl; exact ⟨rfl, rfl⟩

lemma vecCons_eq {d : ℕ} (b : Bool) (v : Vec d) : vecCons b v = Fin.cons b v := by
  funext i; rcases i with ⟨_ | k, hk⟩ <;> rfl

lemma existsVec_iff : ∀ (d : ℕ) (P : Vec d → Bool), existsVec d P = true ↔ ∃ v, P v = true
  | 0, P => by
    simp only [existsVec]
    constructor
    · intro h; exact ⟨_, h⟩
    · rintro ⟨v, hv⟩; convert hv
  | d + 1, P => by
    simp only [existsVec, Bool.or_eq_true, existsVec_iff d, vecCons_eq, Fin.exists_fin_succ_pi,
      Bool.exists_bool]

lemma countVec_eq : ∀ (d : ℕ) (P : Vec d → Bool),
    countVec d P = ∑ v : Vec d, if P v = true then 1 else 0
  | 0, P => by
    simp only [countVec]
    rw [Fintype.sum_unique]
    congr 2
  | d + 1, P => by
    simp only [countVec, countVec_eq d, vecCons_eq]
    rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [add_comm]; rfl


/-- The equivalence between Bool vectors and `ZMod 2` vectors. -/
def eqvE (d : ℕ) : Vec d ≃ E d where
  toFun := toE
  invFun := ofE
  left_inv := ofE_toE
  right_inv := toE_ofE

lemma count_sub {d : ℕ} (P : Vec d → Bool) (S : Submodule (ZMod 2) (E d))
    (h : ∀ v, P v = true ↔ toE v ∈ S) : countVec d P = 2 ^ finrank (ZMod 2) S := by
  classical
  rw [countVec_eq]
  have h1 : (∑ v : Vec d, if P v = true then 1 else 0) =
      ∑ x : E d, if x ∈ S then 1 else 0 := by
    rw [← (eqvE d).sum_comp]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have h' : P v = true ↔ eqvE d v ∈ S := h v
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (h'.mp h1) h2
    · exact absurd (h'.mpr h2) h1
    · rfl
  rw [h1, Finset.sum_boole, Nat.cast_id]
  have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := S)
  rw [ZMod.card] at h2
  rw [← h2, Fintype.card_subtype]

lemma log2Nat_step (n : ℕ) (hn : 2 ≤ n) : log2Nat n = 1 + log2Nat (n / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [log2Nat]

lemma log2Nat_pow (m : ℕ) : log2Nat (2 ^ m) = m := by
  induction m with
  | zero => rw [pow_zero, log2Nat]
  | succ m ih =>
    rw [log2Nat_step _ (by have := Nat.one_le_two_pow (n := m); rw [pow_succ]; omega)]
    rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), ih]; omega

lemma go_iff (f p : ℕ) (v : Vec (f + p + p)) : ∀ (k : ℕ) (hk : k ≤ f + p + p),
    isFixedVec.go f p v k hk = true ↔ ∀ i : Fin (f + p + p), i.1 < k → f ≤ i.1 → v i = false
  | 0, _ => by simp [isFixedVec.go]
  | k + 1, hk => by
    simp only [isFixedVec.go, Bool.and_eq_true, go_iff f p v k (by omega)]
    constructor
    · rintro ⟨h1, h2⟩ i hi hfi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h2 i hi hfi
      · have : i = ⟨k, by omega⟩ := Fin.ext hi
        rw [this]
        rw [if_neg (by omega)] at h1
        simpa using h1
    · intro h
      refine ⟨?_, fun i hi hfi => h i (by omega) hfi⟩
      by_cases hkf : k < f
      · rw [if_pos hkf]
      · rw [if_neg hkf, h ⟨k, by omega⟩ (by simp) (by simp; omega)]; rfl

lemma isFixedVec_iff (f p : ℕ) (v : Vec (f + p + p)) :
    isFixedVec f p v = true ↔ ∀ i : Fin (f + p + p), f ≤ i.1 → v i = false := by
  unfold isFixedVec
  rw [go_iff]
  exact ⟨fun h i hfi => h i i.2 hfi, fun h i _ hfi => h i hfi⟩

/-- The fixed subspace. -/
def Fsub (f p : ℕ) : Submodule (ZMod 2) (E (f + p + p)) where
  carrier := {x | ∀ i : Fin (f + p + p), f ≤ i.1 → x i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun i _ => rfl
  smul_mem' := fun c x hx i hi => by simp [hx i hi]

lemma mem_Fsub_toE (f p : ℕ) (v : Vec (f + p + p)) :
    toE v ∈ Fsub f p ↔ isFixedVec f p v = true := by
  rw [isFixedVec_iff]
  exact forall_congr' fun i => imp_congr_right fun _ => toE_apply_eq_zero v i

/-- Extension by zero. -/
def extZ (f p : ℕ) : E f →ₗ[ZMod 2] E (f + p + p) where
  toFun a := fun i => if h : i.1 < f then a ⟨i.1, h⟩ else 0
  map_add' a b := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma finrank_Fsub (f p : ℕ) : finrank (ZMod 2) (Fsub f p) = f := by
  have hinj : Function.Injective (extZ f p) := by
    intro a b hab
    funext j
    have := congrFun hab ⟨j.1, by omega⟩
    simpa [extZ, j.2] using this
  have hr : LinearMap.range (extZ f p) = Fsub f p := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩ i hi
      simp [extZ, show ¬ i.1 < f by omega]
    · intro hx
      refine ⟨fun j => x ⟨j.1, by omega⟩, ?_⟩
      funext i
      simp only [extZ, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · rfl
      · exact (hx i (by omega)).symm
  rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]


/-- The involution. -/
def sigE (f p : ℕ) : E (f + p + p) →ₗ[ZMod 2] E (f + p + p) where
  toFun x := fun i => if h1 : i.1 < f then x i else if h2 : i.1 < f + p then
    x ⟨i.1 + p, by omega⟩ else x ⟨i.1 - p, by omega⟩
  map_add' a b := by funext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' c a := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

lemma toE_invMap (f p : ℕ) (v : Vec (f + p + p)) :
    toE (invMap f p v) = sigE f p (toE v) := by
  funext i
  simp only [toE, invMap, sigE, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> rfl

/-- `1 + sigma`. -/
def tauE (f p : ℕ) : E (f + p + p) →ₗ[ZMod 2] E (f + p + p) := LinearMap.id + sigE f p

lemma fin_congr_val {n : ℕ} (x : E n) {i j : Fin n} (h : i.1 = j.1) : x i = x j := by
  rw [Fin.ext h]

lemma zmod2_eq_of_add (a b : ZMod 2) (h : a + b = 0) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp_all

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma ker_tau_le (f p : ℕ) :
    LinearMap.ker (tauE f p) ≤ Fsub f p ⊔ LinearMap.range (tauE f p) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hx' : ∀ i : Fin (f + p + p), x i + sigE f p x i = 0 := fun i => congrFun hx i
  let a : E (f + p + p) := fun i => if f ≤ i.1 ∧ i.1 < f + p then x i else 0
  let b : E (f + p + p) := fun i => if i.1 < f then x i else 0
  have hb : b ∈ Fsub f p := fun i hi => by simp only [b]; rw [if_neg (by omega)]
  have hab : x = b + tauE f p a := by
    funext i
    simp only [tauE, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply, sigE,
      LinearMap.coe_mk, AddHom.coe_mk, a, b]
    by_cases h1 : i.1 < f
    · rw [if_pos h1, if_neg (by omega), dif_pos h1]; simp
    by_cases h2 : i.1 < f + p
    · rw [if_neg h1, if_pos ⟨by omega, h2⟩, dif_neg h1, dif_pos h2, if_neg (by omega)]; simp
    · rw [if_neg h1, if_neg (by omega), dif_neg h1, dif_neg h2, if_pos ⟨by omega, by omega⟩]
      have := hx' ⟨i.1 - p, by omega⟩
      simp only [sigE, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [dif_neg (by first | omega | (simp; omega)), dif_pos (by first | omega | (simp; omega))] at this
      have := zmod2_eq_of_add _ _ this
      rw [this, zero_add, zero_add]
      exact fin_congr_val x (by simp; omega)
  rw [hab]
  exact Submodule.add_mem_sup hb ⟨a, rfl⟩

/-- Embedding of the diagonal block. -/
def jE (f p : ℕ) : E p →ₗ[ZMod 2] E (f + p + p) where
  toFun a := fun i => if h1 : i.1 < f then 0 else if h2 : i.1 < f + p then
    a ⟨i.1 - f, by omega⟩ else a ⟨i.1 - f - p, by omega⟩
  map_add' a b := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

lemma finrank_range_tau_le (f p : ℕ) : finrank (ZMod 2) (LinearMap.range (tauE f p)) ≤ p := by
  have hle : LinearMap.range (tauE f p) ≤ LinearMap.range (jE f p) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun m => x ⟨f + m.1, by omega⟩ + x ⟨f + p + m.1, by omega⟩, ?_⟩
    funext i
    simp only [tauE, LinearMap.add_apply, LinearMap.id_apply, Pi.add_apply, sigE, jE,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : i.1 < f
    · simp only [h1, dite_true]; exact (zmod2_add_self _).symm
    by_cases h2 : i.1 < f + p
    · simp only [h1, h2, dite_false, dite_true]
      congr 1
      · exact fin_congr_val x (by simp; omega)
      · exact fin_congr_val x (by simp; omega)
    · simp only [h1, h2, dite_false]
      rw [add_comm]
      congr 1
      · exact fin_congr_val x (by simp; omega)
      · exact fin_congr_val x (by simp; omega)
  calc finrank (ZMod 2) (LinearMap.range (tauE f p))
      ≤ finrank (ZMod 2) (LinearMap.range (jE f p)) := Submodule.finrank_mono hle
    _ ≤ finrank (ZMod 2) (E p) := LinearMap.finrank_range_le _
    _ = p := Module.finrank_fin_fun _


section Complex

variable {N : ℕ}

/-- The boundary map as a linear map. -/
def Lmap (C : Z2ChainComplex N) (k : ℕ) :
    E (totalDim C (k + 1)) →ₗ[ZMod 2] E (totalDim C k) :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (fun x => toE (C.bdry k (ofE x))) (by
    intro x y; rw [ofE_add, C.bdry_lin, toE_add]))

lemma Lmap_toE (C : Z2ChainComplex N) (k : ℕ) (v : Vec (totalDim C (k + 1))) :
    Lmap C k (toE v) = toE (C.bdry k v) := by
  show toE (C.bdry k (ofE (toE v))) = _
  rw [ofE_toE]

/-- tau in degree k. -/
abbrev tau (C : Z2ChainComplex N) (k : ℕ) : E (totalDim C k) →ₗ[ZMod 2] E (totalDim C k) :=
  tauE (C.fDim k) (C.pDim k)

/-- fixed subspace in degree k. -/
abbrev Fs (C : Z2ChainComplex N) (k : ℕ) : Submodule (ZMod 2) (E (totalDim C k)) :=
  Fsub (C.fDim k) (C.pDim k)

lemma Lmap_comp (C : Z2ChainComplex N) (k : ℕ) : (Lmap C k).comp (Lmap C (k + 1)) = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, ← toE_ofE x, Lmap_toE, Lmap_toE, C.bdry_sq, toE_zero]
  rfl

lemma Lmap_sig (C : Z2ChainComplex N) (k : ℕ) (x : E (totalDim C (k + 1))) :
    Lmap C k (sigE (C.fDim (k + 1)) (C.pDim (k + 1)) x) =
      sigE (C.fDim k) (C.pDim k) (Lmap C k x) := by
  rw [← toE_ofE x, ← toE_invMap, Lmap_toE, Lmap_toE, C.bdry_equiv, toE_invMap]

lemma Lmap_tau (C : Z2ChainComplex N) (k : ℕ) :
    (Lmap C k).comp (tau C (k + 1)) = (tau C k).comp (Lmap C k) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, tau, tauE, LinearMap.add_apply, LinearMap.id_apply, map_add,
    Lmap_sig]

lemma Lmap_Fs (C : Z2ChainComplex N) (k : ℕ) : (Fs C (k + 1)).map (Lmap C k) ≤ Fs C k := by
  rintro _ ⟨x, hx, rfl⟩
  rw [← toE_ofE x] at hx ⊢
  rw [Lmap_toE]
  exact (mem_Fsub_toE _ _ _).mpr (C.bdry_fixed k _ ((mem_Fsub_toE _ _ (ofE x)).mp hx))

lemma isBoundary_iff (C : Z2ChainComplex N) (k : ℕ) (v : Vec (totalDim C k)) :
    isBoundary C k v = true ↔ toE v ∈ LinearMap.range (Lmap C k) := by
  unfold isBoundary
  rw [existsVec_iff]
  simp only [vecEq_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨toE w, by rw [Lmap_toE, hw]⟩
  · rintro ⟨x, hx⟩
    refine ⟨ofE x, toE_injective ?_⟩
    rw [← Lmap_toE, toE_ofE, hx]

lemma isFixedBoundary_iff (C : Z2ChainComplex N) (k : ℕ) (v : Vec (totalDim C k)) :
    isFixedBoundary C k v = true ↔ toE v ∈ (Fs C (k + 1)).map (Lmap C k) := by
  unfold isFixedBoundary
  rw [existsVec_iff]
  simp only [Bool.and_eq_true, vecEq_iff, Submodule.mem_map]
  constructor
  · rintro ⟨w, hf, hw⟩
    exact ⟨toE w, (mem_Fsub_toE _ _ w).mpr hf, by rw [Lmap_toE, hw]⟩
  · rintro ⟨x, hxF, hx⟩
    refine ⟨ofE x, ?_, toE_injective ?_⟩
    · rw [← mem_Fsub_toE, toE_ofE]; exact hxF
    · rw [← Lmap_toE, toE_ofE, hx]

lemma isCycle_succ_iff (C : Z2ChainComplex N) (k : ℕ) (v : Vec (totalDim C (k + 1))) :
    isCycle C (k + 1) v = true ↔ toE v ∈ LinearMap.ker (Lmap C k) := by
  show vecEq (C.bdry k v) (vecZero _) = true ↔ _
  rw [vecEq_iff, LinearMap.mem_ker, Lmap_toE, ← toE_zero]
  exact ⟨fun h => by rw [h], fun h => toE_injective h⟩

/-- rank of the boundary. -/
noncomputable abbrev rC (C : Z2ChainComplex N) (k : ℕ) : ℕ :=
  finrank (ZMod 2) (LinearMap.range (Lmap C k))

/-- rank of the boundary on the fixed part. -/
noncomputable abbrev rF (C : Z2ChainComplex N) (k : ℕ) : ℕ :=
  finrank (ZMod 2) ((Fs C (k + 1)).map (Lmap C k))

/-- rank of the boundary on the tau-image. -/
noncomputable abbrev rT (C : Z2ChainComplex N) (k : ℕ) : ℕ :=
  finrank (ZMod 2) ((LinearMap.range (tau C (k + 1))).map (Lmap C k))

/-- dimension of the tau-image. -/
noncomputable abbrev tT (C : Z2ChainComplex N) (k : ℕ) : ℕ :=
  finrank (ZMod 2) (LinearMap.range (tau C k))

lemma bettiTotal_zero (C : Z2ChainComplex N) : bettiTotal C 0 + rC C 0 = totalDim C 0 := by
  unfold bettiTotal
  rw [count_sub (isCycle C 0) ⊤ (fun v => by simp [isCycle]),
    count_sub (isBoundary C 0) _ (isBoundary_iff C 0), log2Nat_pow, log2Nat_pow, finrank_top,
    Module.finrank_fin_fun]
  have := Submodule.finrank_le (LinearMap.range (Lmap C 0))
  rw [Module.finrank_fin_fun] at this
  dsimp only [rC] at *
  omega

lemma bettiTotal_succ (C : Z2ChainComplex N) (k : ℕ) :
    bettiTotal C (k + 1) + rC C (k + 1) + rC C k = totalDim C (k + 1) := by
  unfold bettiTotal
  rw [count_sub (isCycle C (k + 1)) _ (isCycle_succ_iff C k),
    count_sub (isBoundary C (k + 1)) _ (isBoundary_iff C (k + 1)), log2Nat_pow, log2Nat_pow]
  have h1 := LinearMap.finrank_range_add_finrank_ker (Lmap C k)
  rw [Module.finrank_fin_fun] at h1
  have h2 : rC C (k + 1) ≤ finrank (ZMod 2) (LinearMap.ker (Lmap C k)) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, Lmap_comp]; rfl
  dsimp only [rC] at *
  omega

lemma bettiFixed_zero (C : Z2ChainComplex N) : bettiFixed C 0 + rF C 0 = C.fDim 0 := by
  unfold bettiFixed
  rw [count_sub _ (Fs C 0) (fun v => by simp [isCycle, mem_Fsub_toE]),
    count_sub (isFixedBoundary C 0) _ (isFixedBoundary_iff C 0), log2Nat_pow, log2Nat_pow,
    finrank_Fsub]
  have := Submodule.finrank_mono (Lmap_Fs C 0)
  rw [finrank_Fsub] at this
  dsimp only [rF] at *
  omega

lemma bettiFixed_succ (C : Z2ChainComplex N) (k : ℕ) :
    bettiFixed C (k + 1) + rF C (k + 1) + rF C k = C.fDim (k + 1) := by
  unfold bettiFixed
  rw [count_sub _ (Fs C (k + 1) ⊓ LinearMap.ker (Lmap C k)) (fun v => by
      rw [Bool.and_eq_true, isCycle_succ_iff, Submodule.mem_inf]
      exact ⟨fun h => ⟨(mem_Fsub_toE _ _ v).mpr h.1, h.2⟩,
        fun h => ⟨(mem_Fsub_toE _ _ v).mp h.1, h.2⟩⟩),
    count_sub (isFixedBoundary C (k + 1)) _ (isFixedBoundary_iff C (k + 1)), log2Nat_pow,
    log2Nat_pow]
  have h1 := rn (Lmap C k) (Fs C (k + 1))
  rw [finrank_Fsub] at h1
  have h2 : rF C (k + 1) ≤ finrank (ZMod 2) (Fs C (k + 1) ⊓ LinearMap.ker (Lmap C k) :
      Submodule (ZMod 2) _) := by
    apply Submodule.finrank_mono
    apply le_inf (Lmap_Fs C (k + 1))
    rintro _ ⟨x, _, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, Lmap_comp]; rfl
  dsimp only [rF] at *
  omega

lemma level_C (C : Z2ChainComplex N) (k : ℕ) :
    rC C k + rT C (k + 1) ≤ rF C k + rT C k + tT C (k + 1) :=
  level (Lmap C k) (Lmap C (k + 1)) (Lmap_comp C k) (tau C k) (tau C (k + 1)) (tau C (k + 2))
    (Lmap_tau C k) (Lmap_tau C (k + 1)) (Fs C (k + 1)) (ker_tau_le _ _)

lemma rT_le (C : Z2ChainComplex N) (k : ℕ) : rT C k ≤ tT C k := by
  apply Submodule.finrank_mono
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨Lmap C k x, ?_⟩
  rw [← LinearMap.comp_apply, ← Lmap_tau]; rfl

lemma rF_le (C : Z2ChainComplex N) (k : ℕ) : rF C k ≤ rC C k := by
  apply Submodule.finrank_mono
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

lemma rC_top (C : Z2ChainComplex N) : rC C N = 0 := by
  have h := C.dim_zero_gt (N + 1) (by omega)
  have h0 : totalDim C (N + 1) = 0 := by simp [totalDim, h.1, h.2]
  have := LinearMap.finrank_range_le (Lmap C N)
  exact Nat.le_zero.mp (this.trans (by rw [Module.finrank_fin_fun, h0]))

lemma sumNat_succ_int (n : ℕ) (g : ℕ → ℕ) :
    ((sumNat (n + 1) g : ℕ) : ℤ) = sumNat n g + g (n + 1) := by
  simp [sumNat]

lemma sumNat_mono : ∀ (n : ℕ) (a b : ℕ → ℕ), (∀ k, a k ≤ b k) → sumNat n a ≤ sumNat n b
  | 0, a, b, h => h 0
  | n + 1, a, b, h => Nat.add_le_add (sumNat_mono n a b h) (h (n + 1))

lemma sumNat_add3 : ∀ (n : ℕ) (a b c : ℕ → ℕ),
    sumNat n (fun k => a k + b k + c k) = sumNat n a + sumNat n b + sumNat n c
  | 0, a, b, c => rfl
  | n + 1, a, b, c => by
    simp only [sumNat, sumNat_add3 n a b c]; ring

lemma sumNat_zero_fun : ∀ (n : ℕ) (a : ℕ → ℕ), (∀ k, a k = 0) → sumNat n a = 0
  | 0, a, h => h 0
  | n + 1, a, h => by simp only [sumNat, sumNat_zero_fun n a h, h (n + 1)]

lemma sumT (C : Z2ChainComplex N) : ∀ n : ℕ, (sumNat n (bettiTotal C) : ℤ) +
    2 * (sumNat n (rC C) : ℤ) = (sumNat n (totalDim C) : ℤ) + rC C n
  | 0 => by
    have := bettiTotal_zero C
    simp only [sumNat]; omega
  | n + 1 => by
    have ih := sumT C n
    have := bettiTotal_succ C n
    rw [sumNat_succ_int, sumNat_succ_int, sumNat_succ_int]
    omega

lemma sumF (C : Z2ChainComplex N) : ∀ n : ℕ, (sumNat n (bettiFixed C) : ℤ) +
    2 * (sumNat n (rF C) : ℤ) = (sumNat n C.fDim : ℤ) + rF C n
  | 0 => by
    have := bettiFixed_zero C
    simp only [sumNat]; omega
  | n + 1 => by
    have ih := sumF C n
    have := bettiFixed_succ C n
    rw [sumNat_succ_int, sumNat_succ_int, sumNat_succ_int]
    omega

lemma sumL (C : Z2ChainComplex N) : ∀ n : ℕ, sumNat n (rC C) + rT C (n + 1) + tT C 0 ≤
    sumNat n (rF C) + rT C 0 + sumNat (n + 1) (tT C)
  | 0 => by
    have := level_C C 0
    simp only [sumNat]; omega
  | n + 1 => by
    have ih := sumL C n
    have := level_C C (n + 1)
    simp only [sumNat] at ih ⊢
    omega

theorem smith (C : Z2ChainComplex N) : ∃ m : ℕ, m ≤ sumNat N C.pDim ∧
    (sumNat N (bettiTotal C) : ℤ) = sumNat N (bettiFixed C) + 2 * m := by
  have h1 := sumT C N
  have h2 := sumF C N
  have h3 := sumL C N
  have h4 := rC_top C
  have h5 := rF_le C N
  have h6 : rT C 0 ≤ tT C 0 := rT_le C 0
  have h7 : tT C (N + 1) = 0 := by
    exact Nat.le_zero.mp ((finrank_range_tau_le _ _).trans_eq (C.dim_zero_gt (N + 1) (by omega)).2)
  have h8 : sumNat N (tT C) ≤ sumNat N C.pDim :=
    sumNat_mono N _ _ (fun k => finrank_range_tau_le _ _)
  have h9 : sumNat N (totalDim C) = sumNat N C.fDim + sumNat N C.pDim + sumNat N C.pDim :=
    sumNat_add3 N _ _ _
  have h10 : sumNat (N + 1) (tT C) = sumNat N (tT C) + tT C (N + 1) := rfl
  have h11 : sumNat N (rF C) ≤ sumNat N (rC C) := sumNat_mono N _ _ (rF_le C)
  refine ⟨sumNat N C.pDim + sumNat N (rF C) - sumNat N (rC C), by omega, ?_⟩
  push_cast [show sumNat N (rC C) ≤ sumNat N C.pDim + sumNat N (rF C) by omega]
  omega

end Complex


lemma part1a (bP bM : ℕ → ℕ) : ∀ N : ℕ,
    -((sumNat N (fun k => bP k + bM k) : ℕ) : ℤ) ≤ altSumInt N (fun k => (bP k : ℤ) - bM k) ∧
    altSumInt N (fun k => (bP k : ℤ) - bM k) ≤ ((sumNat N (fun k => bP k + bM k) : ℕ) : ℤ)
  | 0 => by simp only [altSumInt, sumNat]; push_cast; omega
  | N + 1 => by
    have ih := part1a bP bM N
    simp only [altSumInt, sumNat]
    push_cast
    split_ifs <;> omega

lemma part1b (bP bM : ℕ → ℕ) : ∀ N : ℕ, ∃ m : ℤ,
    altSumInt N (fun k => (bP k : ℤ) - bM k) - altSumInt N (fun k => (bP k : ℤ) + bM k) = 2 * m
  | 0 => ⟨-(bM 0 : ℤ), by simp only [altSumInt]; ring⟩
  | N + 1 => by
    obtain ⟨m, hm⟩ := part1b bP bM N
    simp only [altSumInt]
    split_ifs
    · exact ⟨m - bM (N + 1), by rw [← sub_eq_zero]; linear_combination hm⟩
    · exact ⟨m + bM (N + 1), by rw [← sub_eq_zero]; linear_combination hm⟩

lemma altParity (g h : ℕ → ℕ) : ∀ N : ℕ, ∃ m : ℤ,
    (altSumInt N (fun k => (g k : ℤ)) - altSumInt N (fun k => (h k : ℤ))) -
      ((sumNat N g : ℤ) - sumNat N h) = 2 * m
  | 0 => ⟨0, by simp only [altSumInt, sumNat]; ring⟩
  | N + 1 => by
    obtain ⟨m, hm⟩ := altParity g h N
    simp only [altSumInt]
    rw [sumNat_succ_int, sumNat_succ_int]
    split_ifs
    · exact ⟨m, by linear_combination hm⟩
    · exact ⟨m - g (N + 1) + h (N + 1), by linear_combination hm⟩

theorem solution' :
    (∀ (N : Nat) (bPlus bMinus : Nat → Nat),
      let L := altSumInt N (fun k => (bPlus k : Int) - (bMinus k : Int))
      let chiC := altSumInt N (fun k => (bPlus k : Int) + (bMinus k : Int))
      let totalB := (sumNat N (fun k => bPlus k + bMinus k) : Int)
      (-totalB ≤ L ∧ L ≤ totalB) ∧ (2 : Int) ∣ (L - chiC)) ∧
    (∀ (N : Nat) (C : Z2ChainComplex N),
      sumNat N (bettiFixed C) ≤ sumNat N (bettiTotal C) ∧
      2 ∣ (sumNat N (bettiTotal C) - sumNat N (bettiFixed C)) ∧
      (2 : Int) ∣ (altSumInt N (fun k => (bettiTotal C k : Int)) -
        altSumInt N (fun k => (bettiFixed C k : Int)))) ∧
    ((∀ (g c : Nat) (C : Z2ChainComplex 2),
        sumNat 2 (bettiFixed C) = 2 * c →
        sumNat 2 (bettiTotal C) = 2 + 2 * g →
        c ≤ g + 1) ∧
     (∀ (N : Nat) (C : Z2ChainComplex N),
        (∀ k : Nat, C.pDim k = 0) →
        sumNat N (bettiFixed C) = sumNat N (bettiTotal C))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N bP bM
    exact ⟨part1a bP bM N, (part1b bP bM N).imp fun m hm => hm⟩
  · intro N C
    obtain ⟨m, -, hm⟩ := smith C
    obtain ⟨m', hm'⟩ := altParity (bettiTotal C) (bettiFixed C) N
    refine ⟨by omega, ⟨m, by omega⟩, ⟨m' + m, by rw [mul_add, ← hm', hm]; ring⟩⟩
  · intro g c C h1 h2
    obtain ⟨m, -, hm⟩ := smith C
    omega
  · intro N C hp
    obtain ⟨m, hm1, hm⟩ := smith C
    rw [sumNat_zero_fun N _ hp] at hm1
    omega

end OMA.X321W2C

theorem OMA.solution : type_of% @OMA.S_mo_277157.main := OMA.X321W2C.solution'
