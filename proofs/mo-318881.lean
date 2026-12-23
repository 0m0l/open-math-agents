import OMAStatements.S_mo_318881
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_318881

section X318a
variable {K A M I : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
  [Module K M] [IsScalarTower K A M] [Module.Finite K M]

theorem x318_greedy (ι : M →ₗ[A] (I → A)) (hι : Function.Injective ι) :
    ∀ (d : ℕ) (T : Submodule A M), Module.finrank K (T.restrictScalars K) ≤ d →
      ∃ (r : ℕ) (s : Fin r → I), r ≤ d ∧ ∀ v ∈ T, (∀ j, ι v (s j) = 0) → v = 0 := by
  intro d
  induction d with
  | zero =>
    intro T hT
    refine ⟨0, Fin.elim0, le_refl _, fun v hv _ => ?_⟩
    have h0 : T.restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hT)
    have : v ∈ T.restrictScalars K := hv
    rw [h0] at this
    exact (Submodule.mem_bot K).mp this
  | succ d ih =>
    intro T hT
    by_cases hall : ∀ v ∈ T, v = 0
    · exact ⟨0, Fin.elim0, Nat.zero_le _, fun v hv _ => hall v hv⟩
    push_neg at hall
    obtain ⟨t, htT, ht0⟩ := hall
    have hιt : ι t ≠ 0 := by
      intro h; apply ht0; apply hι; rw [h, map_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hιt
    let T' : Submodule A M := T ⊓ LinearMap.ker ((LinearMap.proj i).comp ι)
    have hlt : T'.restrictScalars K < T.restrictScalars K := by
      refine lt_of_le_of_ne (fun v hv => hv.1) ?_
      intro heq
      have : t ∈ T'.restrictScalars K := by rw [heq]; exact htT
      exact hi this.2
    have hfin := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨r, s, hr, hs⟩ := ih T' (by omega)
    refine ⟨r + 1, Fin.cons i s, by omega, fun v hv hvs => ?_⟩
    apply hs v ⟨hv, ?_⟩
    · intro j
      have := hvs j.succ
      simpa using this
    · have := hvs 0
      simpa using this

theorem x318_embed (ι : M →ₗ[A] (I → A)) (hι : Function.Injective ι) (T : Submodule A M)
    (hess : ∀ N : Submodule A M, N ≠ ⊥ → N ⊓ T ≠ ⊥) (D : ℕ)
    (hD : Module.finrank K (T.restrictScalars K) ≤ D) :
    ∃ f : M →ₗ[A] (Fin D → A), Function.Injective f := by
  classical
  obtain ⟨r, s, hr, hs⟩ := x318_greedy (K := K) ι hι D T hD
  let f : M →ₗ[A] (Fin D → A) := LinearMap.pi (fun k : Fin D =>
    if h : k.1 < r then (LinearMap.proj (s ⟨k.1, h⟩)).comp ι else 0)
  refine ⟨f, ?_⟩
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have h2 := hess _ hne
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp h2
  apply hw0
  apply hs w hw.2
  intro j
  have := congrFun (LinearMap.mem_ker.mp hw.1) ⟨j.1, lt_of_lt_of_le j.2 hr⟩
  simpa [f, j.2] using this

end X318a

theorem x318_part1 (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] (I : Type) (ι : M →ₗ[A] (I → A)) (hι : Function.Injective ι) :
    (∀ S : Submodule A M,
        (∀ N : Submodule A M, N ≠ ⊥ → N ⊓ S ≠ ⊥) →
        ∃ f : M →ₗ[A] (Fin (Module.finrank K (S.restrictScalars K)) → A),
          Function.Injective f) ∧
    (∃ f : M →ₗ[A] (Fin (Module.finrank K M) → A), Function.Injective f) := by
  refine ⟨fun S hS => x318_embed ι hι S hS _ le_rfl, ?_⟩
  refine x318_embed (K := K) ι hι ⊤ (fun N hN => by rwa [inf_top_eq]) _ ?_
  rw [Submodule.restrictScalars_top, finrank_top]

theorem x318_part1' (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (P : Type) [AddCommGroup P] [Module A P] [Module K P] [IsScalarTower K A P]
    (I : Type) (p : (I → A) →ₗ[A] P) (s : P →ₗ[A] (I → A)) (hps : p.comp s = LinearMap.id)
    (M : Submodule A P) [Module.Finite K (M.restrictScalars K)] :
    ∃ f : M →ₗ[A] (Fin (Module.finrank K (M.restrictScalars K)) → A),
      Function.Injective f := by
  let e : (M.restrictScalars K) ≃ₗ[K] M :=
    (Submodule.restrictScalarsEquiv K A P M).restrictScalars K
  have : Module.Finite K M := Module.Finite.equiv e
  have hinj : Function.Injective (s.comp M.subtype) := by
    intro a b hab
    have h1 := congrArg p hab
    have h2 : ∀ z, p (s z) = z := fun z => by
      have := LinearMap.congr_fun hps z; simpa using this
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
    rw [h2, h2] at h1
    exact Subtype.ext h1
  refine x318_embed (K := K) (s.comp M.subtype) hinj ⊤ (fun N hN => by rwa [inf_top_eq]) _ ?_
  rw [Submodule.restrictScalars_top, finrank_top, e.finrank_eq]

def x318annM (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M] (J : Set A) :
    Submodule K M :=
          { carrier := {x : M | ∀ a ∈ J, a • x = 0}
            add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
            zero_mem' := fun a _ => smul_zero a
            smul_mem' := fun c x hx a ha => by
              rw [← algebraMap_smul A c x, ← mul_smul, ← Algebra.commutes, mul_smul,
                hx a ha, smul_zero] }

def x318annA (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] (J : Set A) : Submodule K A :=
          { carrier := {r : A | ∀ a ∈ J, a * r = 0}
            add_mem' := fun hx hy a ha => by rw [mul_add, hx a ha, hy a ha, add_zero]
            zero_mem' := fun a _ => mul_zero a
            smul_mem' := fun c r hr a ha => by
              rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc,
                hr a ha, mul_zero] }

theorem x318_part2' (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] (J : Set A) (n : ℕ) (f : M →ₗ[A] (Fin n → A))
    (hf : Function.Injective f) :
    Module.finrank K (x318annM K A M J) ≤ n * Module.finrank K (x318annA K A J) := by
  have hmem : ∀ (x : x318annM K A M J) (i : Fin n), f x.1 i ∈ x318annA K A J := by
    intro x i a ha
    have h1 := congrFun (f.map_smul a x.1) i
    have h2 : a • x.1 = 0 := x.2 a ha
    rw [h2, map_zero] at h1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    exact h1.symm
  let g : x318annM K A M J →ₗ[K] (Fin n → x318annA K A J) :=
    { toFun := fun x i => ⟨f x.1 i, hmem x i⟩
      map_add' := fun x y => by
        funext i; apply Subtype.ext
        simp
      map_smul' := fun c x => by
        funext i; apply Subtype.ext
        simp [LinearMap.map_smul_of_tower] }
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply hf
    funext i
    have := congrArg Subtype.val (congrFun hxy i)
    exact this
  have := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_pi_fintype] at this
  simpa using this

end OMA.S_mo_318881

namespace OMA.S_mo_318881
section X318b
variable {K : Type} [Field K]

abbrev x318A (K : Type) [Field K] := DualNumber (DualNumber K)

def x318c0 (a : x318A K) : K := a.fst.fst
def x318α (a : x318A K) : K := a.fst.snd
def x318β (a : x318A K) : K := a.snd.fst
def x318γ (a : x318A K) : K := a.snd.snd

def x318mk (c α β γ : K) : x318A K := ((c, α), (β, γ))

theorem x318_ext {a b : x318A K} (h0 : x318c0 a = x318c0 b) (h1 : x318α a = x318α b)
    (h2 : x318β a = x318β b) (h3 : x318γ a = x318γ b) : a = b :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h0 h1) (TrivSqZeroExt.ext h2 h3)

@[simp] theorem x318_c0_mul (r a : x318A K) : x318c0 (r * a) = x318c0 r * x318c0 a := by
  simp [x318c0]
@[simp] theorem x318_α_mul (r a : x318A K) :
    x318α (r * a) = x318c0 r * x318α a + x318α r * x318c0 a := by
  simp [x318c0, x318α]
@[simp] theorem x318_β_mul (r a : x318A K) :
    x318β (r * a) = x318c0 r * x318β a + x318β r * x318c0 a := by
  simp [x318c0, x318β]
@[simp] theorem x318_γ_mul (r a : x318A K) :
    x318γ (r * a) = x318c0 r * x318γ a + x318α r * x318β a + x318β r * x318α a +
      x318γ r * x318c0 a := by
  simp [x318c0, x318α, x318β, x318γ]; ring

@[simp] theorem x318_c0_add (a b : x318A K) : x318c0 (a + b) = x318c0 a + x318c0 b := rfl
@[simp] theorem x318_α_add (a b : x318A K) : x318α (a + b) = x318α a + x318α b := rfl
@[simp] theorem x318_β_add (a b : x318A K) : x318β (a + b) = x318β a + x318β b := rfl
@[simp] theorem x318_γ_add (a b : x318A K) : x318γ (a + b) = x318γ a + x318γ b := rfl
@[simp] theorem x318_c0_sub (a b : x318A K) : x318c0 (a - b) = x318c0 a - x318c0 b := rfl
@[simp] theorem x318_α_sub (a b : x318A K) : x318α (a - b) = x318α a - x318α b := rfl
@[simp] theorem x318_β_sub (a b : x318A K) : x318β (a - b) = x318β a - x318β b := rfl
@[simp] theorem x318_γ_sub (a b : x318A K) : x318γ (a - b) = x318γ a - x318γ b := rfl
@[simp] theorem x318_c0_zero : x318c0 (0 : x318A K) = 0 := rfl
@[simp] theorem x318_α_zero : x318α (0 : x318A K) = 0 := rfl
@[simp] theorem x318_β_zero : x318β (0 : x318A K) = 0 := rfl
@[simp] theorem x318_γ_zero : x318γ (0 : x318A K) = 0 := rfl
@[simp] theorem x318_c0_smul (c : K) (a : x318A K) : x318c0 (c • a) = c * x318c0 a := rfl
@[simp] theorem x318_α_smul (c : K) (a : x318A K) : x318α (c • a) = c * x318α a := rfl
@[simp] theorem x318_β_smul (c : K) (a : x318A K) : x318β (c • a) = c * x318β a := rfl
@[simp] theorem x318_γ_smul (c : K) (a : x318A K) : x318γ (c • a) = c * x318γ a := rfl
@[simp] theorem x318_c0_mk (c α β γ : K) : x318c0 (x318mk c α β γ) = c := rfl
@[simp] theorem x318_α_mk (c α β γ : K) : x318α (x318mk c α β γ) = α := rfl
@[simp] theorem x318_β_mk (c α β γ : K) : x318β (x318mk c α β γ) = β := rfl
@[simp] theorem x318_γ_mk (c α β γ : K) : x318γ (x318mk c α β γ) = γ := rfl
@[simp] theorem x318_c0_alg (c : K) : x318c0 (algebraMap K (x318A K) c) = c := rfl
@[simp] theorem x318_α_alg (c : K) : x318α (algebraMap K (x318A K) c) = 0 := rfl
@[simp] theorem x318_β_alg (c : K) : x318β (algebraMap K (x318A K) c) = 0 := rfl
@[simp] theorem x318_γ_alg (c : K) : x318γ (algebraMap K (x318A K) c) = 0 := rfl

theorem x318_finrankA : Module.finrank K (x318A K) = 4 := by
  let e : x318A K ≃ₗ[K] (K × K) × (K × K) :=
    { toFun := fun a => ((x318c0 a, x318α a), (x318β a, x318γ a))
      invFun := fun p => x318mk p.1.1 p.1.2 p.2.1 p.2.2
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl
      left_inv := fun a => rfl
      right_inv := fun p => rfl }
  rw [e.finrank_eq]
  simp

theorem x318_c0_sum {ι : Type} (s : Finset ι) (f : ι → x318A K) :
    x318c0 (∑ i ∈ s, f i) = ∑ i ∈ s, x318c0 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, x318_c0_add, ih]
theorem x318_α_sum {ι : Type} (s : Finset ι) (f : ι → x318A K) :
    x318α (∑ i ∈ s, f i) = ∑ i ∈ s, x318α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, x318_α_add, ih]
theorem x318_β_sum {ι : Type} (s : Finset ι) (f : ι → x318A K) :
    x318β (∑ i ∈ s, f i) = ∑ i ∈ s, x318β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, x318_β_add, ih]
theorem x318_γ_sum {ι : Type} (s : Finset ι) (f : ι → x318A K) :
    x318γ (∑ i ∈ s, f i) = ∑ i ∈ s, x318γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, x318_γ_add, ih]

variable (K) in
def x318vA (m : ℕ) (v : Fin m → x318A K) (k : ℕ) : K :=
  if h : k < m then x318α (v ⟨k, h⟩) else 0
variable (K) in
def x318vB (m : ℕ) (v : Fin m → x318A K) (k : ℕ) : K :=
  if h : k < m then x318β (v ⟨k, h⟩) else 0
variable (K) in
def x318vG (m : ℕ) (v : Fin m → x318A K) (k : ℕ) : K :=
  if h : k < m then x318γ (v ⟨k, h⟩) else 0
variable (K) in
def x318T (m : ℕ) (v : Fin m → x318A K) (k : ℕ) : K :=
  if k < m then x318vA K m v k else x318vB K m v (m - 1)

variable (K) in
def x318M (m : ℕ) : Submodule (x318A K) (Fin m → x318A K) where
  carrier := {v | (∀ i, x318c0 (v i) = 0) ∧
    ∀ k, k + 1 < m → x318vB K m v k = x318vA K m v (k + 1)}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    refine ⟨fun i => by simp [ha0 i, hb0 i], fun k hk => ?_⟩
    have h1 := ha1 k hk
    have h2 := hb1 k hk
    simp only [x318vA, x318vB, dif_pos hk, dif_pos (show k < m by omega)] at h1 h2 ⊢
    simp [h1, h2]
  zero_mem' := by
    refine ⟨fun i => rfl, fun k hk => ?_⟩
    simp [x318vA, x318vB]
  smul_mem' := by
    rintro r a ⟨ha0, ha1⟩
    refine ⟨fun i => by simp [ha0 i], fun k hk => ?_⟩
    have h1 := ha1 k hk
    simp only [x318vA, x318vB, dif_pos hk, dif_pos (show k < m by omega)] at h1 ⊢
    simp [ha0, h1]

variable (K) in
def x318MK (m : ℕ) : Submodule K (Fin m → x318A K) where
  carrier := {v | (∀ i, x318c0 (v i) = 0) ∧
    ∀ k, k + 1 < m → x318vB K m v k = x318vA K m v (k + 1)}
  add_mem' := (x318M K m).add_mem'
  zero_mem' := (x318M K m).zero_mem'
  smul_mem' := by
    rintro c a ⟨ha0, ha1⟩
    refine ⟨fun i => by simp [ha0 i], fun k hk => ?_⟩
    have h1 := ha1 k hk
    simp only [x318vA, x318vB, dif_pos hk, dif_pos (show k < m by omega)] at h1 ⊢
    simp [h1]

theorem x318_finrankM (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank K (x318MK K m) = 2 * m + 1 := by
  have hlast : m - 1 < m := by omega
  let e : (x318MK K m) ≃ₗ[K] (Fin m → K) × K × (Fin m → K) :=
    { toFun := fun v => (fun i => x318α (v.1 i), x318β (v.1 ⟨m - 1, hlast⟩),
        fun i => x318γ (v.1 i))
      invFun := fun p => ⟨fun i => x318mk 0 (p.1 i)
          (if h : i.1 + 1 < m then p.1 ⟨i.1 + 1, h⟩ else p.2.1) (p.2.2 i), by
        refine ⟨fun i => rfl, fun k hk => ?_⟩
        simp [x318vA, x318vB, hk, show k < m by omega]⟩
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl
      left_inv := by
        rintro ⟨v, hv0, hv1⟩
        apply Subtype.ext
        funext i
        apply x318_ext
        · simp [hv0 i]
        · simp
        · simp only [x318_β_mk]
          split_ifs with h
          · have := hv1 i.1 h
            simp only [x318vA, x318vB, dif_pos h, dif_pos i.2] at this
            exact this.symm
          · have : i = ⟨m - 1, hlast⟩ := Fin.ext (by simp; omega)
            rw [this]
        · simp
      right_inv := by
        rintro ⟨a, b, c⟩
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        simp only
        rw [dif_neg (by simp; omega)]
        rfl }
  rw [e.finrank_eq]
  simp [Module.finrank_prod]
  ring

variable (K) in
def x318g (m j : ℕ) : Fin m → x318A K := fun i =>
  x318mk 0 (if i.1 = j then 1 else 0) (if i.1 + 1 = j then 1 else 0) 0

variable (K) in
def x318s (m k : ℕ) : Fin m → x318A K := fun i => x318mk 0 0 0 (if i.1 = k then 1 else 0)

theorem x318_g_mem (m j : ℕ) : x318g K m j ∈ x318M K m := by
  refine ⟨fun i => rfl, fun k hk => ?_⟩
  simp [x318vA, x318vB, x318g, hk, show k < m by omega]

theorem x318_s_mem (m k : ℕ) : x318s K m k ∈ x318M K m := by
  refine ⟨fun i => rfl, fun k hk => ?_⟩
  simp [x318vA, x318vB, x318s, hk, show k < m by omega]

variable (K) in
def x318x : x318A K := x318mk 0 1 0 0
variable (K) in
def x318y : x318A K := x318mk 0 0 1 0

theorem x318_y_smul {m : ℕ} (w : Fin m → x318A K) (hw : ∀ i, x318c0 (w i) = 0) :
    x318y K • w = fun i => x318mk 0 0 0 (x318α (w i)) := by
  funext i
  apply x318_ext <;> simp [x318y, hw i]

theorem x318_x_smul {m : ℕ} (w : Fin m → x318A K) (hw : ∀ i, x318c0 (w i) = 0) :
    x318x K • w = fun i => x318mk 0 0 0 (x318β (w i)) := by
  funext i
  apply x318_ext <;> simp [x318x, hw i]

theorem x318_T_lt {m : ℕ} (v : Fin m → x318A K) {k : ℕ} (hk : k < m) :
    x318T K m v k = x318vA K m v k := by simp [x318T, hk]

theorem x318_T_succ {m : ℕ} (v : Fin m → x318A K) (hv : v ∈ x318M K m) {k : ℕ} (hk : k < m) :
    x318T K m v (k + 1) = x318vB K m v k := by
  by_cases h : k + 1 < m
  · rw [x318_T_lt v h, hv.2 k h]
  · simp only [x318T, if_neg h]
    congr 1; omega

theorem x318_T_g {m : ℕ} (hm : 1 ≤ m) {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) :
    x318T K m (x318g K m j) k = if j = k then 1 else 0 := by
  by_cases h : k < m
  · rw [x318_T_lt _ h]; simp [x318vA, x318g, h, eq_comm]
  · have hkm : k = m := by omega
    subst hkm
    simp only [x318T, if_neg h, x318vB, dif_pos (show k - 1 < k by omega), x318g, x318_β_mk]
    by_cases hjk : j = k
    · simp [hjk]; omega
    · rw [if_neg hjk, if_neg (by omega)]

theorem x318_decomp {m : ℕ} (hm : 1 ≤ m) (v : Fin m → x318A K) (hv : v ∈ x318M K m) :
    v = ∑ j ∈ Finset.range (m + 1), x318T K m v j • x318g K m j +
      ∑ k ∈ Finset.range m, x318vG K m v k • x318s K m k := by
  funext i
  have hi := i.2
  apply x318_ext
  · simp [Finset.sum_apply, x318_c0_sum, x318g, x318s, hv.1 i]
  · simp only [Pi.add_apply, Finset.sum_apply, x318_α_add, x318_α_sum, Pi.smul_apply,
      x318_α_smul, x318g, x318s, x318_α_mk, mul_zero, Finset.sum_const_zero, add_zero,
      mul_ite, mul_one]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega)), x318_T_lt _ hi]
    simp [x318vA, hi]
  · simp only [Pi.add_apply, Finset.sum_apply, x318_β_add, x318_β_sum, Pi.smul_apply,
      x318_β_smul, x318g, x318s, x318_β_mk, mul_zero, Finset.sum_const_zero, add_zero,
      mul_ite, mul_one]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega)), x318_T_succ _ hv hi]
    simp [x318vB, hi]
  · simp only [Pi.add_apply, Finset.sum_apply, x318_γ_add, x318_γ_sum, Pi.smul_apply,
      x318_γ_smul, x318g, x318s, x318_γ_mk, mul_zero, Finset.sum_const_zero, zero_add,
      mul_ite, mul_one]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hi)]
    simp [x318vG, hi]

instance (priority := high) x318instS (m : ℕ) : SMul (x318A K) (x318M K m) :=
  @SMulZeroClass.toSMul _ _ _ (@SMulWithZero.toSMulZeroClass _ _ _ _
    (@MulActionWithZero.toSMulWithZero _ _ _ _
      (@Module.toMulActionWithZero _ _ _ _ (x318M K m).module)))

variable (K) in
def x318G (m j : ℕ) : x318M K m := ⟨x318g K m j, x318_g_mem m j⟩
variable (K) in
def x318S (m k : ℕ) : x318M K m := ⟨x318s K m k, x318_s_mem m k⟩

theorem x318_R1 {m k : ℕ} (hk : k < m) : x318y K • x318G K m k = x318S K m k := by
  apply Subtype.ext
  show x318y K • x318g K m k = x318s K m k
  rw [x318_y_smul _ (x318_g_mem m k).1]
  funext i; simp [x318g, x318s]

theorem x318_R2 {m k : ℕ} (hk : k < m) : x318x K • x318G K m (k + 1) = x318S K m k := by
  apply Subtype.ext
  show x318x K • x318g K m (k + 1) = x318s K m k
  rw [x318_x_smul _ (x318_g_mem m (k + 1)).1]
  funext i; simp [x318g, x318s]

theorem x318_R3 {m : ℕ} : x318x K • x318G K m 0 = 0 := by
  apply Subtype.ext
  show x318x K • x318g K m 0 = 0
  rw [x318_x_smul _ (x318_g_mem m 0).1]
  funext i; apply x318_ext <;> simp [x318g]

theorem x318_R4 {m : ℕ} : x318y K • x318G K m m = 0 := by
  apply Subtype.ext
  show x318y K • x318g K m m = 0
  rw [x318_y_smul _ (x318_g_mem m m).1]
  funext i; apply x318_ext <;> simp [x318g, Nat.ne_of_lt i.2]

section X318c
variable {m : ℕ} (hm : 1 ≤ m) (E : x318M K m →ₗ[x318A K] x318M K m)

include hm in
theorem x318_toeplitz :
    ∀ j k, j ≤ m → k ≤ m → x318T K m (E (x318G K m j)).1 k =
      if j = k then x318T K m (E (x318G K m 0)).1 0 else 0 := by
  set a : ℕ → ℕ → K := fun j k => x318T K m (E (x318G K m j)).1 k with ha
  have F1 : ∀ j k, j < m → k < m → a j k = a (j + 1) (k + 1) := by
    intro j k hj hk
    have h := congrArg (fun w : x318M K m => w.1) (show E (x318y K • x318G K m j) =
      E (x318x K • x318G K m (j + 1)) by rw [x318_R1 hj, x318_R2 hj])
    simp only [LinearMap.map_smul, Submodule.coe_smul] at h
    rw [x318_y_smul _ (E (x318G K m j)).2.1, x318_x_smul _ (E (x318G K m (j + 1))).2.1] at h
    have h2 := congrArg (fun f => x318γ (f ⟨k, hk⟩)) h
    simp only [x318_γ_mk] at h2
    simp only [ha]
    rw [x318_T_lt _ hk, x318_T_succ _ (E (x318G K m (j + 1))).2 hk]
    simp only [x318vA, x318vB, dif_pos hk]
    exact h2
  have F2 : ∀ k, k < m → a 0 (k + 1) = 0 := by
    intro k hk
    have h := congrArg (fun w : x318M K m => w.1) (show E (x318x K • x318G K m 0) = 0 by
      rw [x318_R3, map_zero])
    simp only [LinearMap.map_smul, Submodule.coe_smul, Submodule.coe_zero] at h
    rw [x318_x_smul _ (E (x318G K m 0)).2.1] at h
    have h2 := congrArg (fun f => x318γ (f ⟨k, hk⟩)) h
    simp only [x318_γ_mk, Pi.zero_apply, x318_γ_zero] at h2
    simp only [ha]
    rw [x318_T_succ _ (E (x318G K m 0)).2 hk]
    simp only [x318vB, dif_pos hk]
    exact h2
  have F3 : ∀ k, k < m → a m k = 0 := by
    intro k hk
    have h := congrArg (fun w : x318M K m => w.1) (show E (x318y K • x318G K m m) = 0 by
      rw [x318_R4, map_zero])
    simp only [LinearMap.map_smul, Submodule.coe_smul, Submodule.coe_zero] at h
    rw [x318_y_smul _ (E (x318G K m m)).2.1] at h
    have h2 := congrArg (fun f => x318γ (f ⟨k, hk⟩)) h
    simp only [x318_γ_mk, Pi.zero_apply, x318_γ_zero] at h2
    simp only [ha]
    rw [x318_T_lt _ hk]
    simp only [x318vA, dif_pos hk]
    exact h2
  have shift : ∀ d j k, j + d ≤ m → k + d ≤ m → a j k = a (j + d) (k + d) := by
    intro d
    induction d with
    | zero => intro j k _ _; rfl
    | succ d ih =>
      intro j k hj hk
      rw [ih j k (by omega) (by omega), F1 (j + d) (k + d) (by omega) (by omega)]
      rfl
  intro j k hj hk
  show a j k = if j = k then a 0 0 else 0
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · rw [if_neg (by omega)]
    have := shift j 0 (k - j) (by omega) (by omega)
    rw [zero_add, Nat.sub_add_cancel (le_of_lt hjk)] at this
    rw [← this]
    obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
    rw [hd]
    exact F2 d (by omega)
  · subst hjk
    rw [if_pos rfl]
    have := shift j 0 0 (by omega) (by omega)
    simpa using this.symm
  · rw [if_neg (by omega)]
    rw [shift (m - j) j k (by omega) (by omega), show j + (m - j) = m by omega]
    exact F3 _ (by omega)

end X318c

theorem x318_T_add {m : ℕ} (v w : Fin m → x318A K) (k : ℕ) :
    x318T K m (v + w) k = x318T K m v k + x318T K m w k := by
  unfold x318T x318vA x318vB
  split_ifs <;> simp

theorem x318_T_zero {m : ℕ} (k : ℕ) : x318T K m (0 : Fin m → x318A K) k = 0 := by
  unfold x318T x318vA x318vB
  split_ifs <;> simp

theorem x318_T_asmul {m : ℕ} (c : K) (w : Fin m → x318A K) (k : ℕ) :
    x318T K m (algebraMap K (x318A K) c • w) k = c * x318T K m w k := by
  unfold x318T x318vA x318vB
  split_ifs <;> simp

theorem x318_T_ksmul {m : ℕ} (c : K) (w : Fin m → x318A K) (k : ℕ) :
    x318T K m (c • w) k = c * x318T K m w k := by
  unfold x318T x318vA x318vB
  split_ifs <;> simp

theorem x318_T_sum {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → Fin m → x318A K) (k : ℕ) :
    x318T K m (∑ i ∈ s, f i) k = ∑ i ∈ s, x318T K m (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [x318_T_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, x318_T_add, ih]

theorem x318_T_s {m : ℕ} (k j : ℕ) : x318T K m (x318s K m k) j = 0 := by
  unfold x318T x318vA x318vB
  split_ifs <;> simp [x318s]

section X318d
variable {m : ℕ} (hm : 1 ≤ m)

variable (K) in
def x318lam (E : x318M K m →ₗ[x318A K] x318M K m) : K := x318T K m (E (x318G K m 0)).1 0

include hm in
theorem x318_ES (E : x318M K m →ₗ[x318A K] x318M K m) {k : ℕ} (hk : k < m) :
    (E (x318S K m k)).1 = x318lam K E • x318s K m k := by
  rw [← x318_R1 hk, LinearMap.map_smul, Submodule.coe_smul, x318_y_smul _ (E _).2.1]
  funext i
  have h := x318_toeplitz hm E k i.1 (by omega) (by omega)
  rw [x318_T_lt _ i.2] at h
  simp only [x318vA, dif_pos i.2] at h
  apply x318_ext
  · simp [x318s]
  · simp [x318s]
  · simp [x318s]
  · simp only [x318_γ_mk, Pi.smul_apply, x318_γ_smul, x318s, h, x318lam]
    by_cases hki : k = i.1
    · rw [if_pos hki, if_pos hki.symm]; simp
    · rw [if_neg hki, if_neg (Ne.symm hki)]; simp

include hm in
theorem x318_dsub (v : x318M K m) :
    v = ∑ j ∈ Finset.range (m + 1), algebraMap K (x318A K) (x318T K m v.1 j) • x318G K m j +
      ∑ k ∈ Finset.range m, algebraMap K (x318A K) (x318vG K m v.1 k) • x318S K m k := by
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
  simp only [Submodule.coe_smul, algebraMap_smul]
  exact x318_decomp hm v.1 v.2

include hm in
theorem x318_Tlin (E : x318M K m →ₗ[x318A K] x318M K m) (v : x318M K m) {k : ℕ} (hk : k ≤ m) :
    x318T K m (E v).1 k = x318lam K E * x318T K m v.1 k := by
  conv_lhs => rw [x318_dsub hm v]
  rw [map_add, map_sum, map_sum, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum,
    x318_T_add, x318_T_sum, x318_T_sum]
  simp only [LinearMap.map_smul, Submodule.coe_smul, x318_T_asmul]
  rw [Finset.sum_eq_zero (s := Finset.range m) (fun k' hk' => by
    rw [x318_ES hm E (Finset.mem_range.1 hk'), x318_T_ksmul, x318_T_s]; simp), add_zero]
  rw [Finset.sum_congr rfl (fun j hj => by
    rw [x318_toeplitz hm E j k (by have := Finset.mem_range.1 hj; omega) hk])]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
  simp only [x318lam]; ring

include hm in
theorem x318_lam01 (E : x318M K m →ₗ[x318A K] x318M K m) (hE : E.comp E = E) :
    x318lam K E = 0 ∨ x318lam K E = 1 := by
  have h := x318_Tlin hm E (E (x318G K m 0)) (k := 0) (by omega)
  have h2 : E (E (x318G K m 0)) = E (x318G K m 0) := LinearMap.congr_fun hE _
  rw [h2] at h
  have h3 : x318lam K E * (x318lam K E - 1) = 0 := by
    have : x318T K m (E (x318G K m 0)).1 0 = x318lam K E := rfl
    rw [this] at h; linear_combination -h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact Or.inl h4
  · exact Or.inr (by linear_combination h4)

include hm in
theorem x318_zero (E : x318M K m →ₗ[x318A K] x318M K m) (hE : E.comp E = E)
    (h0 : x318lam K E = 0) : E = 0 := by
  ext1 v
  have h2 : E (E v) = E v := LinearMap.congr_fun hE _
  rw [← h2, LinearMap.zero_apply]
  conv_lhs => rw [x318_dsub hm (E v)]
  apply Subtype.ext
  rw [map_add, map_sum, map_sum, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum]
  simp only [LinearMap.map_smul, Submodule.coe_smul, Submodule.coe_zero]
  rw [Finset.sum_eq_zero (s := Finset.range m) (fun k' hk' => by
    rw [x318_ES hm E (Finset.mem_range.1 hk'), h0, zero_smul, smul_zero]), add_zero]
  apply Finset.sum_eq_zero
  intro j hj
  rw [x318_Tlin hm E v (by have := Finset.mem_range.1 hj; omega), h0, zero_mul, map_zero,
    zero_smul]

include hm in
theorem x318_idem (E : x318M K m →ₗ[x318A K] x318M K m) (hE : E.comp E = E) :
    E = 0 ∨ E = LinearMap.id := by
  rcases x318_lam01 hm E hE with h | h
  · exact Or.inl (x318_zero hm E hE h)
  · right
    have hF : (LinearMap.id - E).comp (LinearMap.id - E) = LinearMap.id - E := by
      ext1 v
      have h2 : E (E v) = E v := LinearMap.congr_fun hE _
      simp [h2]
    have hl : x318lam K (LinearMap.id - E) = 0 := by
      simp only [x318lam, LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub]
      have := x318_T_add (x318G K m 0).1 (-(E (x318G K m 0)).1) 0
      rw [← sub_eq_add_neg] at this
      rw [this]
      have h5 : x318T K m (-(E (x318G K m 0)).1) 0 = -x318T K m (E (x318G K m 0)).1 0 := by
        have := x318_T_ksmul (-1) (E (x318G K m 0)).1 0
        simpa using this
      rw [h5]
      have h6 : x318T K m (x318G K m 0).1 0 = 1 := by
        rw [x318G]; simp only; rw [x318_T_g hm (by omega) (by omega)]; simp
      rw [h6]
      have : x318T K m (E (x318G K m 0)).1 0 = x318lam K E := rfl
      rw [this, h]; ring
    have := x318_zero hm _ hF hl
    exact (sub_eq_zero.1 this).symm

end X318d

variable (K) in
def x318sc (m : ℕ) (c : Fin m → K) : Fin m → x318A K := fun i => x318mk 0 0 0 (c i)

theorem x318_sc_mem (m : ℕ) (c : Fin m → K) : x318sc K m c ∈ x318M K m := by
  refine ⟨fun i => rfl, fun k hk => ?_⟩
  simp [x318vA, x318vB, x318sc, hk, show k < m by omega]

theorem x318_noemb {m n : ℕ} (hn : n < m) (f : x318M K m →ₗ[x318A K] (Fin n → x318A K)) :
    ¬ Function.Injective f := by
  intro hf
  let sc : (Fin m → K) → x318M K m := fun c => ⟨x318sc K m c, x318_sc_mem m c⟩
  have hx : ∀ c, x318x K • sc c = 0 := by
    intro c; apply Subtype.ext
    show x318x K • x318sc K m c = 0
    rw [x318_x_smul _ (x318_sc_mem m c).1]
    funext i; apply x318_ext <;> simp [x318sc]
  have hy : ∀ c, x318y K • sc c = 0 := by
    intro c; apply Subtype.ext
    show x318y K • x318sc K m c = 0
    rw [x318_y_smul _ (x318_sc_mem m c).1]
    funext i; apply x318_ext <;> simp [x318sc]
  have hf0 : ∀ c i, x318c0 (f (sc c) i) = 0 ∧ x318α (f (sc c) i) = 0 ∧
      x318β (f (sc c) i) = 0 := by
    intro c i
    have h1 := congrFun (f.map_smul (x318x K) (sc c)) i
    have h2 := congrFun (f.map_smul (x318y K) (sc c)) i
    rw [hx, map_zero] at h1
    rw [hy, map_zero] at h2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    have a1 := congrArg x318α h1
    have a2 := congrArg x318γ h1
    have a3 := congrArg x318γ h2
    simp [x318x, x318y] at a1 a2 a3
    exact ⟨a1.symm, a3.symm, a2.symm⟩
  have hadd : ∀ c d, sc (c + d) = sc c + sc d := by
    intro c d; apply Subtype.ext; funext i; apply x318_ext <;> simp [sc, x318sc]
  have hsmul : ∀ (a : K) c, sc (a • c) = algebraMap K (x318A K) a • sc c := by
    intro a c; apply Subtype.ext
    show x318sc K m (a • c) = algebraMap K (x318A K) a • x318sc K m c
    funext i; apply x318_ext <;> simp [x318sc]
  let φ : (Fin m → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun c i => x318γ (f (sc c) i)
      map_add' := fun c d => by
        funext i; simp only [hadd, map_add, Pi.add_apply, x318_γ_add]
      map_smul' := fun a c => by
        funext i
        simp only [hsmul, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, x318_γ_mul,
          x318_c0_alg, x318_α_alg, x318_β_alg, x318_γ_alg, RingHom.id_apply]
        simp }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h3 : f (sc c) = f 0 := by
      rw [map_zero]; funext i
      apply x318_ext
      · simp [(hf0 c i).1]
      · simp [(hf0 c i).2.1]
      · simp [(hf0 c i).2.2]
      · rw [Pi.zero_apply, x318_γ_zero]; exact congrFun hc i
    have h4 := congrArg Subtype.val (hf h3)
    funext i
    have := congrArg x318γ (congrFun h4 i)
    simpa [sc, x318sc] using this
  have := LinearMap.finrank_le_finrank_of_injective hφ
  simp at this
  omega

theorem x318_part3 (K : Type) [Field K] :
    let A := DualNumber (DualNumber K)
    Module.finrank K A = 4 ∧
    ∀ m : ℕ, 1 ≤ m →
      ∃ (M : Submodule A (Fin m → A)) (M_K : Submodule K (Fin m → A)),
        (M_K : Set (Fin m → A)) = (M : Set (Fin m → A)) ∧
        Module.finrank K M_K = 2 * m + 1 ∧
        (∀ e : M →ₗ[A] M, e.comp e = e → e = 0 ∨ e = LinearMap.id) ∧
        (∀ n : ℕ, n < m → ¬ ∃ f : M →ₗ[A] (Fin n → A), Function.Injective f) := by
  intro A
  refine ⟨x318_finrankA, fun m hm => ⟨x318M K m, x318MK K m, rfl, x318_finrankM m hm,
    fun e he => x318_idem hm e he, fun n hn => ?_⟩⟩
  rintro ⟨f, hf⟩
  exact x318_noemb hn f hf

end X318b
end OMA.S_mo_318881

namespace OMA.S_mo_318881

theorem x318_all : type_of% @OMA.S_mo_318881.main := by
  refine ⟨fun K _ A _ _ M _ _ _ _ _ I ι hι => x318_part1 K A M I ι hι,
    fun K _ A _ _ P _ _ _ _ I p s hps M _ => x318_part1' K A P I p s hps M,
    fun K _ A _ _ _ M _ _ _ _ _ J n f hf => ?_, fun K _ => x318_part3 K⟩
  intro annM annA
  exact x318_part2' K A M J n f hf

end OMA.S_mo_318881

theorem OMA.solution : type_of% @OMA.S_mo_318881.main := OMA.S_mo_318881.x318_all
