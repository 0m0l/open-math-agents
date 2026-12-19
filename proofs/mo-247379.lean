import OMAStatements.S_mo_247379

open MvPolynomial Filter
namespace Plue

abbrev R := MvPolynomial (Fin 4) ℂ
abbrev W := Fin 4 → R
abbrev Proj := ℤ → W →ₗ[ℂ] W

def dif (a : ℤ) (f : ℤ → ℤ) (n : ℤ) : ℤ := f (n + a) - f n

def fd : ℕ → (ℤ → ℤ) → ℤ → ℤ
  | 0, f => f
  | k+1, f => fd k (dif 1 f)
def sh (a : ℤ) (f : ℤ → ℤ) (n : ℤ) : ℤ := f (n+a)

lemma shift_ev {P : ℤ → Prop} (h : ∀ᶠ n in atTop, P n) (a : ℤ) :
    ∀ᶠ n in atTop, P (n + a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨N-a, fun n hn => hN _ (by omega)⟩

lemma dif_congr {f g : ℤ → ℤ} (h : f =ᶠ[atTop] g) (a : ℤ) :
    dif a f =ᶠ[atTop] dif a g := by
  filter_upwards [h, shift_ev h a] with n h0 h1
  simp [dif, h0, h1]

lemma dif_roll (a b : ℤ) (f : ℤ → ℤ) : dif a (dif b f) = dif b (dif a f) := by
  funext n
  simp only [dif, add_assoc, add_comm a b]
  ring

lemma fd_congr (k : ℕ) {f g : ℤ → ℤ} (h : f =ᶠ[atTop] g) : fd k f =ᶠ[atTop] fd k g := by
  induction k generalizing f g with
  | zero => exact h
  | succ k ih => exact ih (dif_congr h 1)

lemma fd_roll (k : ℕ) (a : ℤ) (f : ℤ → ℤ) : fd k (dif a f) = dif a (fd k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [fd, fd, dif_roll 1 a, ih]

lemma fd_succ (k : ℕ) (f : ℤ → ℤ) : fd (k+1) f = dif 1 (fd k f) := fd_roll k 1 f

@[simp] lemma dif_zero (a : ℤ) : dif a 0 = 0 := by funext n; simp [dif]
@[simp] lemma fd_zero (k : ℕ) : fd k 0 = 0 := by induction k <;> simp [fd, *]
@[simp] lemma dif_sub (a : ℤ) (f g : ℤ → ℤ) : dif a (f-g) = dif a f - dif a g := by funext n; simp [dif]; ring
@[simp] lemma dif_add (a : ℤ) (f g : ℤ → ℤ) : dif a (f+g) = dif a f + dif a g := by funext n; simp [dif]; ring
@[simp] lemma dif_sh (a b : ℤ) (f : ℤ → ℤ) : dif a (sh b f) = sh b (dif a f) := by
  funext n
  simp only [dif, sh, add_assoc, add_comm a b]
@[simp] lemma fd_sub (k : ℕ) (f g : ℤ → ℤ) : fd k (f-g) = fd k f - fd k g := by
  induction k generalizing f g <;> simp [fd, *]
@[simp] lemma fd_add (k : ℕ) (f g : ℤ → ℤ) : fd k (f+g) = fd k f + fd k g := by
  induction k generalizing f g <;> simp [fd, *]
@[simp] lemma fd_sh (k : ℕ) (b : ℤ) (f : ℤ → ℤ) : fd k (sh b f) = sh b (fd k f) := by
  induction k generalizing f <;> simp [fd, *]
@[simp] lemma dif_smul (a c : ℤ) (f : ℤ → ℤ) : dif a (c • f) = c • dif a f := by
  funext n
  simp [dif, mul_sub]
@[simp] lemma fd_smul (k : ℕ) (c : ℤ) (f : ℤ → ℤ) : fd k (c • f) = c • fd k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [fd, dif_smul, ih, fd]

lemma dif_const (f : ℤ → ℤ) (c : ℤ) (h : dif 1 f =ᶠ[atTop] fun _ => c)
    (k : ℕ) : dif k f =ᶠ[atTop] fun _ => (k : ℤ) * c := by
  induction k with
  | zero => exact Eventually.of_forall (by intro n; simp [dif])
  | succ k ih =>
    filter_upwards [ih, shift_ev h k] with n h0 h1
    change dif (k : ℤ) f n = (k : ℤ) * c at h0
    change dif 1 f (n + k) = c at h1
    simp only [dif] at *
    push_cast
    rw [← add_assoc]
    linarith

lemma dif_flat (f : ℤ → ℤ) (h : dif 1 f =ᶠ[atTop] 0) : ∃ c : ℤ, f =ᶠ[atTop] fun _ => c := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨f N, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  have step (k : ℕ) : f (N + k) = f N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hN (N+k) (by omega)
      change dif 1 f (N+k) = 0 at hk
      simpa [dif, Nat.cast_succ, ← add_assoc, ih] using sub_eq_zero.mp hk
  have hk : N + ((n-N).toNat : ℤ) = n := by omega
  simpa only [hk] using step (n-N).toNat

lemma drop_one (f : ℤ → ℤ) (d : ℕ) (hd : 0 < d)
    (h : dif 1 (dif 1 f) =ᶠ[atTop] 0) (hz : dif d f =ᶠ[atTop] 0) : dif 1 f =ᶠ[atTop] 0 := by
  obtain ⟨c, hc⟩ := dif_flat _ h
  have hh := (dif_const f c hc d).symm.trans hz
  have hdc : (d : ℤ) * c = 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hh
    exact hN N le_rfl
  have hc0 : c = 0 := (mul_eq_zero.mp hdc).resolve_left (by exact_mod_cast hd.ne')
  filter_upwards [hc] with n hn
  exact hn.trans hc0

lemma dvd_eventual (f : ℤ → ℤ) (d : ℕ) (hd : 0 < d) (c : ℤ)
    (hf : fd 4 f =ᶠ[atTop] 0) (h : dif d f =ᶠ[atTop] fun _ => c) : (d : ℤ) ∣ c := by
  have hz : ∀ k : ℕ, dif d (fd (k+1) f) =ᶠ[atTop] 0 := by
    intro k
    rw [← fd_roll, fd]
    apply (fd_congr k (dif_congr h 1)).trans
    have h0 : dif 1 (fun _ => c) = 0 := by funext n; simp [dif]
    rw [h0, fd_zero]
  have h3 : fd 3 f =ᶠ[atTop] 0 := by
    rw [fd_succ 2]
    apply drop_one _ d hd _ (hz 1)
    rwa [← fd_succ, ← fd_succ]
  have h2 : fd 2 f =ᶠ[atTop] 0 := by
    rw [fd_succ 1]
    apply drop_one _ d hd _ (hz 0)
    rwa [← fd_succ, ← fd_succ]
  obtain ⟨m,hm⟩ := dif_flat (dif 1 f) h2
  have hh := h.symm.trans (dif_const f m hm d)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  exact ⟨m,hN N le_rfl⟩

noncomputable def P (n : ℤ) : R →ₗ[ℂ] R :=
  if 0 ≤ n then homogeneousComponent n.toNat else 0

lemma P_hom {k : ℕ} {p : R} (h : p.IsHomogeneous k) (n : ℤ) :
    P n p = if n = k then p else 0 := by
  unfold P
  split_ifs with hn he he
  · subst n
    simpa using homogeneousComponent_eq_self h
  · rw [homogeneousComponent_of_mem h, if_neg]
    omega
  · omega
  · rfl

lemma P_idem (n : ℤ) (p : R) : P n (P n p) = P n p := by
  by_cases hn : 0 ≤ n
  · simp only [P, if_pos hn, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)]
  · simp [P, hn]

lemma P_mul {a : R} {k : ℕ} (ha : a.IsHomogeneous k) (p : R) (n : ℤ) :
    P n (a * p) = a * P (n-k) p := by
  conv => lhs; arg 2; arg 2; rw [← sum_homogeneousComponent p]
  conv => rhs; arg 2; arg 2; rw [← sum_homogeneousComponent p]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := homogeneousComponent_isHomogeneous i p
  rw [P_hom (ha.mul hh), P_hom hh, Nat.cast_add]
  by_cases h : n - (k : ℤ) = i
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h, mul_zero]

noncomputable def V (s : Fin 4 → ℤ) (n : ℤ) : W →ₗ[ℂ] W :=
  LinearMap.pi fun i => (P (n+s i)).comp (LinearMap.proj i)

@[simp] lemma V_apply (s : Fin 4 → ℤ) (n : ℤ) (x : W) (i : Fin 4) :
    V s n x i = P (n+s i) (x i) := rfl

lemma V_mul (s : Fin 4 → ℤ) (a : R) (k : ℕ) (ha : a.IsHomogeneous k) (n : ℤ) (x : W) :
    V s n (a • x) = a • V s (n-k) x := by
  funext i
  simp only [V_apply, Pi.smul_apply, smul_eq_mul, P_mul ha]
  rw [show n+s i-k = n-k+s i by omega]

lemma P_bound (p : R) (n : ℤ) (hn : p.totalDegree < n) : P n p = 0 := by
  rw [P, if_pos (by omega), homogeneousComponent_eq_zero]
  omega

lemma V_bound (s : Fin 4 → ℤ) (x : W) : ∀ᶠ n in atTop, V s n x = 0 := by
  refine eventually_atTop.mpr ⟨1 + ∑ i, ((x i).totalDegree : ℤ) + ∑ i, |s i|, fun n hn => ?_⟩
  funext i
  simp only [V_apply, Pi.zero_apply]
  apply P_bound
  have h1 : ((x i).totalDegree : ℤ) ≤ ∑ i, ((x i).totalDegree : ℤ) :=
    Finset.single_le_sum (f := fun j => ((x j).totalDegree : ℤ)) (fun j _ => by positivity) (Finset.mem_univ i)
  have h2 : |s i| ≤ ∑ i, |s i| :=
    Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := neg_abs_le (s i)
  linarith

lemma P_rank (n : ℤ) (hn : 0 ≤ n) : Module.finrank ℂ (LinearMap.range (P n)) = (n.toNat+3).choose 3 := by
  classical
  let S : Set (Fin 4 →₀ ℕ) := {m | m.degree = n.toNat}
  let e : Sym (Fin 4) n.toNat ≃ S := Sym.equivNatSum _ _
  letI : Fintype S := Fintype.ofEquiv _ e
  let g : R →ₗ[ℂ] ((Fin 4 →₀ ℕ) →₀ ℂ) :=
    { toFun := AddMonoidAlgebra.coeff
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hS : (LinearMap.range (P n)).map g = Finsupp.supported ℂ ℂ S := by
    ext p
    rw [Finsupp.mem_supported, Submodule.mem_map]
    constructor
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩ m hm
      have h := Finsupp.mem_support_iff.mp hm
      change MvPolynomial.coeff m (P n q) ≠ 0 at h
      rw [P, if_pos hn] at h
      change m.degree = n.toNat
      rw [Finsupp.degree_eq_weight_one]
      exact homogeneousComponent_isHomogeneous n.toNat q h
    · intro hp
      let q : R := AddMonoidAlgebra.ofCoeff p
      refine ⟨q, ⟨q, ?_⟩, rfl⟩
      rw [P, if_pos hn]
      apply homogeneousComponent_eq_self
      intro m hm
      have h : m.degree = n.toNat := hp (Finsupp.mem_support_iff.mpr hm)
      rwa [Finsupp.degree_eq_weight_one] at h
  have hg : Function.Injective g := fun p q h => by cases p; cases q; cases h; rfl
  have hf : Module.finrank ℂ ((LinearMap.range (P n)).map g) = Module.finrank ℂ (LinearMap.range (P n)) := by
    let m := g.domRestrict (LinearMap.range (P n))
    have h := (LinearEquiv.ofInjective m (hg.comp Subtype.val_injective)).finrank_eq
    rw [LinearMap.range_domRestrict] at h
    exact h.symm
  rw [← hf, hS]
  let f := Finsupp.supportedEquivFinsupp (R := ℂ) (M := ℂ) S
  rw [f.finrank_eq, Module.finrank_finsupp_self, Fintype.card_congr e.symm, Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [← Nat.choose_symm (by omega : 3 ≤ n.toNat+3)]
  congr 1 <;> omega

lemma P_finite (n : ℤ) : FiniteDimensional ℂ (LinearMap.range (P n)) := by
  by_cases hn : 0 ≤ n
  · apply Module.finite_of_finrank_pos
    rw [P_rank n hn]
    exact Nat.choose_pos (by omega)
  · rw [P, if_neg hn, LinearMap.range_zero]
    infer_instance

noncomputable def V_equiv (s : Fin 4 → ℤ) (n : ℤ) :
    (LinearMap.range (V s n)) ≃ₗ[ℂ] ((i : Fin 4) → LinearMap.range (P (n+s i))) := by
  let f : (LinearMap.range (V s n)) →ₗ[ℂ] ((i : Fin 4) → LinearMap.range (P (n+s i))) :=
    { toFun := fun x i => ⟨x.1 i, by
        obtain ⟨y,hy⟩ := x.2
        exact ⟨y i, congrFun hy i⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  apply LinearEquiv.ofBijective f
  refine ⟨fun x y h => Subtype.ext (funext (fun i => congrArg (fun z => (z i).1) h)), fun x => ?_⟩
  classical
  choose y hy using fun i => (x i).2
  exact ⟨⟨fun i => (x i).1, ⟨y, funext hy⟩⟩, funext fun _ => Subtype.ext rfl⟩

lemma V_finite (s : Fin 4 → ℤ) (n : ℤ) : FiniteDimensional ℂ (LinearMap.range (V s n)) := by
  letI : ∀ i : Fin 4, FiniteDimensional ℂ (LinearMap.range (P (n+s i))) := fun i => P_finite _
  exact FiniteDimensional.of_injective (V_equiv s n).toLinearMap (V_equiv s n).injective

noncomputable def H (n : ℤ) : ℤ := Module.finrank ℂ (LinearMap.range (P n))
def cube (n : ℤ) := (n+1)*(n+2)*(n+3)

lemma H_cube : (6 : ℤ) • H =ᶠ[atTop] cube := by
  refine eventually_atTop.mpr ⟨0, fun n hn => ?_⟩
  have h := Nat.descFactorial_eq_factorial_mul_choose (n.toNat+3) 3
  norm_num [Nat.descFactorial_succ, show n.toNat+3-1 = n.toNat+2 by omega,
    show n.toNat+3-2 = n.toNat+1 by omega] at h
  have h' := congrArg (fun k : ℕ => (k : ℤ)) h
  push_cast at h'
  rw [Int.toNat_of_nonneg hn] at h'
  change 6 * H n = cube n
  unfold H cube
  rw [P_rank n hn, ← h', mul_assoc]

lemma H_fd : fd 4 H =ᶠ[atTop] 0 := by
  have h := fd_congr 4 H_cube
  have h0 : fd 4 cube = 0 := by funext n; simp [fd, dif, cube]; ring
  rw [fd_smul, h0] at h
  filter_upwards [h] with n hn
  change 6 * fd 4 H n = 0 at hn
  change fd 4 H n = 0
  omega

lemma H_dif (u v w : ℤ) : dif u (dif v (dif w H)) =ᶠ[atTop] fun _ => u*v*w := by
  have h := dif_congr (dif_congr (dif_congr H_cube w) v) u
  have h0 : dif u (dif v (dif w cube)) = fun _ => 6 * (u*v*w) := by
    funext n; simp [dif, cube]; ring
  simp only [dif_smul, h0] at h
  filter_upwards [h] with n hn
  change 6 * dif u (dif v (dif w H)) n = 6 * (u*v*w) at hn
  omega

def Idem (P : Proj) : Prop := ∀ n x, P n (P n x) = P n x
def Stable (P : Proj) (U : Submodule R W) : Prop := ∀ n x, x ∈ U → P n x ∈ U
def Smooth (P Q : Proj) (f : W →ₗ[R] W) (d : ℤ) : Prop := ∀ n x, Q (n+d) (f x) = f (P n x)

lemma V_idem (s : Fin 4 → ℤ) : Idem (V s) := by
  intro n x
  ext i : 1
  simp [P_idem]

noncomputable def slice (P : Proj) (U : Submodule R W) (n : ℤ) : Submodule ℂ W :=
  U.restrictScalars ℂ ⊓ LinearMap.range (P n)

lemma slice_mem {P : Proj} (hP : Idem P) {U : Submodule R W} {n : ℤ} {x : W} :
    x ∈ slice P U n ↔ x ∈ U ∧ P n x = x := by
  change (_ ∧ ∃ y, P n y = x) ↔ _
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact ⟨hx, hP n y⟩
  · rintro ⟨hx, he⟩
    exact ⟨hx, x, he⟩

lemma slice_top (P : Proj) (n : ℤ) : slice P ⊤ n = LinearMap.range (P n) := by simp [slice]
lemma slice_bot (P : Proj) (n : ℤ) : slice P ⊥ n = ⊥ := by simp [slice]

lemma slice_eq {P : Proj} (hP : Idem P) {U L : Submodule R W} (hle : L ≤ U) (n : ℤ)
    (h : ∀ x ∈ U, P n x ∈ L) : slice P U n = slice P L n := by
  ext x
  rw [slice_mem hP, slice_mem hP]
  exact ⟨fun ⟨hx,he⟩ => ⟨he ▸ h x hx,he⟩, fun ⟨hx,he⟩ => ⟨hle hx,he⟩⟩

lemma stable_top (P : Proj) : Stable P ⊤ := fun _ _ _ => Submodule.mem_top
lemma stable_bot (P : Proj) : Stable P ⊥ := by
  intro n x hx
  have hh : x = 0 := by simpa using hx
  subst x
  simp

lemma stable_map {P Q : Proj} {U : Submodule R W} (hU : Stable P U) {f : W →ₗ[R] W} {d : ℤ}
    (hf : Smooth P Q f d) : Stable Q (U.map f) := by
  rintro n _ ⟨x,hx,rfl⟩
  have h := hf (n-d) x
  rw [sub_add_cancel] at h
  exact ⟨P (n-d) x, hU _ _ hx, h.symm⟩

lemma stable_comap {P Q : Proj} {U : Submodule R W} (hU : Stable Q U) {f : W →ₗ[R] W} {d : ℤ}
    (hf : Smooth P Q f d) : Stable P (U.comap f) := by
  intro n x hx
  change f (P n x) ∈ U
  rw [← hf]
  exact hU _ _ hx

lemma stable_range {P Q : Proj} {f : W →ₗ[R] W} {d : ℤ} (hf : Smooth P Q f d) : Stable Q f.range := by
  rw [← Submodule.map_top]
  exact stable_map (stable_top P) hf

lemma stable_sup {P : Proj} {U L : Submodule R W} (hU : Stable P U) (hL : Stable P L) :
    Stable P (U ⊔ L) := by
  intro n x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  exact map_add (P n) u v ▸ Submodule.mem_sup.mpr ⟨_, hU _ _ hu, _, hL _ _ hv, rfl⟩

lemma stable_inf {P : Proj} {U L : Submodule R W} (hU : Stable P U) (hL : Stable P L) :
    Stable P (U ⊓ L) := fun n x hx => ⟨hU _ _ hx.1, hL _ _ hx.2⟩

lemma slice_map {P Q : Proj} (hP : Idem P) (hQ : Idem Q) {U : Submodule R W} (hU : Stable P U)
    {f : W →ₗ[R] W} {d : ℤ} (hf : Smooth P Q f d) (n : ℤ) :
    slice Q (U.map f) (n+d) = (slice P U n).map (f.restrictScalars ℂ) := by
  ext x
  rw [slice_mem hQ, Submodule.mem_map]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩, hx⟩
    exact ⟨P n y, (slice_mem hP).2 ⟨hU _ _ hy, hP _ _⟩, (hf _ _).symm.trans hx⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hy,he⟩ := (slice_mem hP).1 hy
    exact ⟨⟨y,hy,rfl⟩, (hf _ _).trans (congrArg f he)⟩

lemma slice_sup {P : Proj} (hP : Idem P) {U L : Submodule R W} (hU : Stable P U) (hL : Stable P L) (n : ℤ) :
    slice P (U ⊔ L) n = slice P U n ⊔ slice P L n := by
  ext x
  rw [slice_mem hP]
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨P n u, (slice_mem hP).2 ⟨hU _ _ hu,hP _ _⟩,
      P n v, (slice_mem hP).2 ⟨hL _ _ hv,hP _ _⟩, (map_add (P n) u v).symm.trans he⟩
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨hu,he⟩ := (slice_mem hP).1 hu
    obtain ⟨hv,hf⟩ := (slice_mem hP).1 hv
    exact ⟨Submodule.mem_sup.mpr ⟨_,hu,_,hv,rfl⟩, by rw [map_add, he, hf]⟩

lemma slice_inf_comap {P Q : Proj} (hP : Idem P) (hQ : Idem Q) (U L : Submodule R W)
    {f : W →ₗ[R] W} {d : ℤ} (hf : Smooth P Q f d) (n : ℤ) :
    slice P (U ⊓ L.comap f) n = slice P U n ⊓ (slice Q L (n+d)).comap (f.restrictScalars ℂ) := by
  ext x
  change x ∈ slice P (U ⊓ L.comap f) n ↔ x ∈ slice P U n ∧ f x ∈ slice Q L (n+d)
  rw [slice_mem hP, slice_mem hP, slice_mem hQ]
  change (x ∈ U ∧ f x ∈ L) ∧ P n x = x ↔ (x ∈ U ∧ P n x = x) ∧ f x ∈ L ∧ Q (n+d) (f x) = f x
  rw [hf]
  constructor
  · rintro ⟨⟨hu,hl⟩,he⟩; exact ⟨⟨hu,he⟩,hl,congrArg f he⟩
  · rintro ⟨⟨hu,he⟩,hl,_⟩; exact ⟨⟨hu,hl⟩,he⟩

section Linear
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

lemma rank_map_ker (E : Submodule ℂ A) [FiniteDimensional ℂ E] (f : A →ₗ[ℂ] B) :
    Module.finrank ℂ (E.map f) + Module.finrank ℂ (E ⊓ f.ker : Submodule ℂ A) = Module.finrank ℂ E := by
  let h := f.domRestrict E
  have hk : Module.finrank ℂ h.ker = Module.finrank ℂ (E ⊓ f.ker : Submodule ℂ A) := by
    let l : h.ker →ₗ[ℂ] (E ⊓ f.ker : Submodule ℂ A) :=
      (E.subtype.comp h.ker.subtype).codRestrict _ fun x => ⟨x.1.2, x.2⟩
    apply (LinearEquiv.ofBijective l ⟨?_,?_⟩).finrank_eq
    · intro x y hxy
      have hval := congrArg (fun z : (E ⊓ f.ker : Submodule ℂ A) => (z : A)) hxy
      exact Subtype.ext (Subtype.ext hval)
    · rintro ⟨x,hx,hfx⟩
      exact ⟨⟨⟨x,hx⟩,hfx⟩, rfl⟩
  have hr := h.finrank_range_add_finrank_ker
  rw [hk] at hr
  dsimp only [h] at hr
  rwa [LinearMap.range_domRestrict] at hr

lemma dim_rel (E : Submodule ℂ A) [FiniteDimensional ℂ E] (f : A →ₗ[ℂ] B)
    (L : Submodule ℂ B) [FiniteDimensional ℂ L] :
    (Module.finrank ℂ (L ⊔ E.map f : Submodule ℂ B) : ℤ) - Module.finrank ℂ L =
      (Module.finrank ℂ E : ℤ) - Module.finrank ℂ (E ⊓ L.comap f : Submodule ℂ A) := by
  let g := L.mkQ.comp f
  have hg : g.ker = L.comap f := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have he := rank_map_ker E g
  rw [hg] at he
  let T := L ⊔ E.map f
  have hL : L ≤ T := le_sup_left
  have : FiniteDimensional ℂ (E.map f) := by rw [← LinearMap.range_domRestrict]; infer_instance
  have : FiniteDimensional ℂ T := inferInstanceAs (FiniteDimensional ℂ (L ⊔ E.map f : Submodule ℂ B))
  have hr : T.map L.mkQ = E.map g := by
    simp [T, Submodule.map_sup, Submodule.map_comp, g]
  have hT := rank_map_ker T L.mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.mpr hL, hr] at hT
  change (Module.finrank ℂ T : ℤ) - _ = _
  omega

end Linear

noncomputable def D (P : Proj) (U : Submodule R W) (n : ℤ) : ℤ := Module.finrank ℂ (slice P U n)

lemma D_top (s : Fin 4 → ℤ) (n : ℤ) : D (V s) ⊤ n = ∑ i, H (n+s i) := by
  letI : ∀ i : Fin 4, FiniteDimensional ℂ (LinearMap.range (P (n+s i))) := fun i => P_finite _
  unfold D H
  rw [slice_top, (V_equiv s n).finrank_eq, Module.finrank_pi_fintype]
  push_cast <;> rfl

lemma rank_smooth {P Q : Proj} (hP : Idem P) (hQ : Idem Q) {f : W →ₗ[R] W} {d : ℤ}
    (hf : Smooth P Q f d) (hfin : ∀ n, FiniteDimensional ℂ (LinearMap.range (P n))) (n : ℤ) :
    D P ⊤ n = D Q f.range (n+d) + D P f.ker n := by
  have : FiniteDimensional ℂ (slice P ⊤ n) := by rw [slice_top]; exact hfin n
  have h := rank_map_ker (slice P ⊤ n) (f.restrictScalars ℂ)
  have hm := slice_map hP hQ (stable_top P) hf n
  rw [Submodule.map_top] at hm
  have he : slice P f.ker n = slice P ⊤ n ⊓ (f.restrictScalars ℂ).ker := by
    ext x
    change x ∈ slice P f.ker n ↔ x ∈ slice P ⊤ n ∧ f x = 0
    simp only [slice_mem hP, LinearMap.mem_ker, Submodule.mem_top, true_and, and_comm]
  rw [← hm, ← he] at h
  unfold D
  omega

lemma hstep {P : Proj} (hP : Idem P) (hfin : ∀ n, FiniteDimensional ℂ (LinearMap.range (P n)))
    (U L : Submodule R W) (f : W →ₗ[R] W) (hf : Smooth P P f 1)
    (hU : Stable P U) (hL : Stable P L) :
    dif 1 (D P U - D P L) = sh 1 (D P U - D P (L ⊔ U.map f)) - (D P (U ⊓ L.comap f) - D P L) := by
  funext n
  have (T : Submodule R W) (m : ℤ) : FiniteDimensional ℂ (slice P T m) :=
    letI := hfin m
    Submodule.finiteDimensional_of_le (show slice P T m ≤ LinearMap.range (P m) from inf_le_right)
  have h := dim_rel (slice P U n) (f.restrictScalars ℂ) (slice P L (n+1))
  rw [← slice_map hP hP hU hf, ← slice_sup hP hL (stable_map hU hf), ← slice_inf_comap hP hP U L hf] at h
  simp only [dif, sh, Pi.sub_apply, D]
  omega

lemma largeMon (m : Fin 4 →₀ ℕ) (N : ℕ) (h : 4*N < m.degree) : ∃ i, N ≤ m i := by
  by_contra! hc
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at h
  have := hc 0; have := hc 1; have := hc 2; have := hc 3; omega

lemma pow_dvd_mon (m : Fin 4 →₀ ℕ) (c : ℂ) (i : Fin 4) (N : ℕ) (h : N ≤ m i) :
    (X i : R)^N ∣ monomial m c := by
  let e : Fin 4 →₀ ℕ := Finsupp.single i N
  have he : e ≤ m := by
    intro j
    by_cases hj : j = i <;> simp [e, hj, h]
  refine ⟨monomial (m-e) c, ?_⟩
  rw [X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le he]

lemma stable_vanish (s : Fin 4 → ℤ) (U L : Submodule R W) (hL : Stable (V s) L)
    (N : ℕ) (hN : ∀ (i : Fin 4) x, x ∈ U → ((X i : R)^N) • x ∈ L) :
    ∀ᶠ n in atTop, ∀ x ∈ U, V s n x ∈ L := by
  obtain ⟨T,hT⟩ := IsNoetherian.noetherian U
  have hb : ∀ᶠ n in atTop, ∀ y ∈ T, ∀ m : ℕ, m ≤ 4*N → V s (n-m) y = 0 := by
    have hy (y : W) : ∀ᶠ n in atTop, ∀ m : ℕ, m ≤ 4*N → V s (n-m) y = 0 := by
      obtain ⟨B,hB⟩ := eventually_atTop.mp (V_bound s y)
      exact eventually_atTop.mpr ⟨B + 4*N, fun n hn m hm => hB _ (by omega)⟩
    exact (Filter.eventually_all_finset T).2 fun y _ => hy y
  filter_upwards [hb] with n hn x hx
  have hgen (y : W) (hy : y ∈ T) (a : R) : V s n (a • y) ∈ L := by
    induction a using MvPolynomial.induction_on' with
    | monomial m c =>
      by_cases hm : m.degree ≤ 4*N
      · rw [V_mul s _ _ (isHomogeneous_monomial _ rfl), hn y hy _ hm, smul_zero]
        exact L.zero_mem
      · obtain ⟨i,hi⟩ := largeMon m N (by omega)
        obtain ⟨r,hr⟩ := pow_dvd_mon m c i N hi
        rw [hr, mul_comm, mul_smul]
        apply hL
        apply L.smul_mem
        exact hN i y (hT ▸ Submodule.subset_span hy)
    | add p q hp hq =>
      simpa only [add_smul, map_add] using L.add_mem hp hq
  let K : Submodule R W :=
    { carrier := {y | ∀ a : R, V s n (a • y) ∈ L}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb c; simpa only [smul_add, map_add] using L.add_mem (ha c) (hb c)
      smul_mem' := by intro a y hy b; simpa only [smul_smul] using hy (b*a) }
  have hUK : U ≤ K := by
    rw [← hT, Submodule.span_le]
    exact fun y hy a => hgen y hy a
  have hh : ∀ a : R, V s n (a • x) ∈ L := hUK hx
  simpa using hh 1

noncomputable def xm (i : Fin 4) : W →ₗ[R] W := LinearMap.lsmul R W (X i : R)
lemma xm_val (i : Fin 4) (x : W) : xm i x = (X i : R) • x := rfl

lemma xm_smooth (s : Fin 4 → ℤ) (i : Fin 4) : Smooth (V s) (V s) (xm i) 1 := by
  intro n x
  rw [xm_val, xm_val, V_mul s _ 1 (isHomogeneous_X ℂ i)]
  simp

set_option maxHeartbeats 800000 in
lemma hilbert (s : Fin 4 → ℤ) (l : List (Fin 4)) (U L : Submodule R W)
    (hL : Stable (V s) L) (hU : Stable (V s) U) (hle : L ≤ U)
    (hl : ∀ i ∉ l, ∀ x ∈ U, xm i x ∈ L) : fd l.length (D (V s) U - D (V s) L) =ᶠ[atTop] 0 := by
  induction l generalizing U L with
  | nil =>
    change D (V s) U - D (V s) L =ᶠ[atTop] 0
    have h := stable_vanish s U L hL 1 (by simpa [pow_one, xm_val] using hl)
    filter_upwards [h] with n hn
    change D (V s) U n - D (V s) L n = 0
    unfold D
    rw [slice_eq (V_idem s) hle n hn, sub_self]
  | cons i l ih =>
    let T := L ⊔ U.map (xm i)
    let K := U ⊓ L.comap (xm i)
    have hv := xm_smooth s i
    have hT : Stable (V s) T := stable_sup hL (stable_map hU hv)
    have hK : Stable (V s) K := stable_inf hU (stable_comap hL hv)
    have hTU : T ≤ U := sup_le hle (by rintro _ ⟨x,hx,rfl⟩; rw [xm_val]; exact U.smul_mem _ hx)
    have hLK : L ≤ K := le_inf hle (fun x hx => by change xm i x ∈ L; rw [xm_val]; exact L.smul_mem _ hx)
    have h1 := ih U T hT hU hTU (by
      intro j hj x hx
      by_cases hji : j = i
      · subst j
        exact (le_sup_right : U.map (xm i) ≤ T) ⟨x,hx,rfl⟩
      · exact (le_sup_left : L ≤ T) (hl j (by simp [hj,hji]) x hx))
    have h2 := ih K L hL hK hLK (by
      intro j hj x hx
      by_cases hji : j = i
      · subst j; exact hx.2
      · exact hl j (by simp [hj,hji]) x hx.1)
    change fd l.length (dif 1 (D (V s) U - D (V s) L)) =ᶠ[atTop] 0
    rw [hstep (V_idem s) (V_finite s) U L (xm i) hv hU hL, fd_sub, fd_sh]
    change (sh 1 (fd l.length (D (V s) U - D (V s) T)) - fd l.length (D (V s) K - D (V s) L)) =ᶠ[atTop] 0
    filter_upwards [shift_ev h1 1,h2] with n hn hm
    change fd l.length (D (V s) U - D (V s) T) (n+1) - fd l.length (D (V s) K - D (V s) L) n = 0
    change fd l.length (D (V s) U - D (V s) T) (n+1) = 0 at hn
    change fd l.length (D (V s) K - D (V s) L) n = 0 at hm
    omega

lemma hilbert_full (s : Fin 4 → ℤ) (U : Submodule R W) (hU : Stable (V s) U) : fd 4 (D (V s) U) =ᶠ[atTop] 0 := by
  have h := hilbert s [0,1,2,3] U ⊥ (stable_bot _) hU bot_le (by
    intro i hi
    exfalso
    apply hi
    fin_cases i <;> simp)
  have hb : D (V s) ⊥ = 0 := by
    funext n
    unfold D
    rw [slice_bot]
    simp
  simpa only [List.length_cons, List.length_nil, hb, sub_zero] using h

noncomputable def Fm (p : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![p 0, -p 4, -p 5, 0; p 1, p 3, 0, -p 5; p 2, 0, p 3, p 4; 0, p 2, -p 1, p 0]

noncomputable def Gm (p : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![p 3, p 4, p 5, 0; -p 1, p 0, 0, p 5; -p 2, 0, p 0, -p 4; 0, -p 2, p 1, p 3]

noncomputable def F (p : Fin 6 → R) : W →ₗ[R] W := (Fm p).mulVecLin
noncomputable def G (p : Fin 6 → R) : W →ₗ[R] W := (Gm p).mulVecLin

lemma FG (p : Fin 6 → R) (x : W) :
    F p (G p x) = (p 0*p 3 + p 1*p 4 + p 2*p 5) • x := by
  funext i
  fin_cases i <;> simp [F, G, Fm, Gm, dotProduct, Fin.sum_univ_four] <;> ring

lemma GF (p : Fin 6 → R) (x : W) :
    G p (F p x) = (p 0*p 3 + p 1*p 4 + p 2*p 5) • x := by
  funext i
  fin_cases i <;> simp [F, G, Fm, Gm, dotProduct, Fin.sum_univ_four] <;> ring

lemma homot (p : Fin 6 → R) (x : W) (i : Fin 6) :
    ∃ q : Fin 6 → R,
      F p (G q x) + F q (G p x) = p i • x ∧
      G p (F q x) + G q (F p x) = p i • x := by
  let q : Fin 6 → R := Pi.single (i + 3) 1
  refine ⟨q, ?_, ?_⟩ <;> funext j <;> fin_cases i <;> fin_cases j <;>
    simp [F, G, Fm, Gm, dotProduct, Fin.sum_univ_four, q, Fin.add_def] <;> ring

lemma annihilates (p : Fin 6 → R) (f g : W →ₗ[R] W)
    (hs : ∀ i, ∀ x ∈ LinearMap.ker f, p i • x ∈ LinearMap.range g)
    (hn : ∀ x : Fin 4 → ℂ, (∀ i, eval x (p i) = 0) → x = 0) :
    ∃ N : ℕ, ∀ j, ∀ x ∈ LinearMap.ker f, (X j : R) ^ N • x ∈ LinearMap.range g := by
  let J : Ideal R := {carrier := {r | ∀ x ∈ LinearMap.ker f, r • x ∈ LinearMap.range g}
                      zero_mem' := by intro x hx; simpa only [zero_smul] using (LinearMap.range g).zero_mem
                      add_mem' := by intro a b ha hb x hx; exact add_smul a b x ▸ (LinearMap.range g).add_mem (ha x hx) (hb x hx)
                      smul_mem' := by intro a b hb x hx; exact smul_assoc a b x ▸ (LinearMap.range g).smul_mem a (hb x hx) }
  let I := Ideal.span (Set.range p)
  have hIJ : I ≤ J := Ideal.span_le.mpr (Set.range_subset_iff.mpr hs)
  have hX (i : Fin 4) : X i ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro x hx
    have hx0 := hn x (fun j => by
      simpa using hx (p j) (Ideal.subset_span ⟨j,rfl⟩))
    simp [hx0]
  have hr (i : Fin 4) : ∃ k : ℕ, (X i : R)^k ∈ I := hX i
  choose k hk using hr
  refine ⟨∑ i, k i, fun i x hx => hIJ ?_ x hx⟩
  have hi : k i ≤ ∑ j, k j := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.add_sub_of_le hi, pow_add]
  exact I.mul_mem_right _ (hk i)

lemma exact_ev (s t : Fin 4 → ℤ) (p : Fin 6 → R) (d : ℤ)
    (hF : Smooth (V s) (V t) (F p) 0) (hG : Smooth (V t) (V s) (G p) d)
    (hr : p 0*p 3 + p 1*p 4 + p 2*p 5 = 0)
    (hn : ∀ x : Fin 4 → ℂ, (∀ i, eval x (p i) = 0) → x = 0) :
    slice (V s) (F p).ker =ᶠ[atTop] slice (V s) (G p).range ∧
    slice (V t) (G p).ker =ᶠ[atTop] slice (V t) (F p).range := by
  constructor
  · obtain ⟨N,hN⟩ := annihilates p (F p) (G p) (fun i x hx => by
      obtain ⟨q,_,hq⟩ := homot p x i
      have hx' : F p x = 0 := hx
      refine ⟨F q x, ?_⟩
      simpa [hx'] using hq) hn
    filter_upwards [stable_vanish s (F p).ker (G p).range (stable_range hG) N hN] with n he
    apply slice_eq (V_idem s) _ n he
    rintro _ ⟨x,rfl⟩
    change F p (G p x) = 0
    rw [FG, hr, zero_smul]
  · obtain ⟨N,hN⟩ := annihilates p (G p) (F p) (fun i x hx => by
      obtain ⟨q,hq,_⟩ := homot p x i
      have hx' : G p x = 0 := hx
      refine ⟨G q x, ?_⟩
      simpa [hx'] using hq) hn
    filter_upwards [stable_vanish t (G p).ker (F p).range (stable_range hF) N hN] with n he
    apply slice_eq (V_idem t) _ n he
    rintro _ ⟨x,rfl⟩
    change G p (F p x) = 0
    rw [GF, hr, zero_smul]

def sft (u v w d : ℤ) : Fin 4 → ℤ := ![0, u+v-d, u+w-d, v+w-d]
def tft (u v w d : ℤ) : Fin 4 → ℤ := ![u,v,w,u+v+w-d]

lemma matrix_smooth (M : Matrix (Fin 4) (Fin 4) R) (s t : Fin 4 → ℤ) (d : ℤ)
    (h : ∀ i j, M i j = 0 ∨ ∃ k : ℕ, (M i j).IsHomogeneous k ∧ (k : ℤ) = d+t i-s j) :
    Smooth (V s) (V t) M.mulVecLin d := by
  intro n x
  funext i
  simp only [V_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rcases h i j with hz | ⟨k,hk,hks⟩
  · simp [hz]
  · rw [P_mul hk, hks, show n+d+t i-(d+t i-s j) = n+s j by omega]

set_option maxHeartbeats 800000 in
lemma smooth_FG (p : Fin 6 → R) (u v w d : ℕ)
    (hs : ∀ i, (p i).IsHomogeneous (![u,v,w,d-u,d-v,d-w] i))
    (hu : u ≤ d) (hv : v ≤ d) (hw : w ≤ d) :
    Smooth (V (sft u v w d)) (V (tft u v w d)) (F p) 0 ∧
      Smooth (V (tft u v w d)) (V (sft u v w d)) (G p) d := by
  have h0 : (p 0).IsHomogeneous u := hs 0
  have h1 : (p 1).IsHomogeneous v := hs 1
  have h2 : (p 2).IsHomogeneous w := hs 2
  have h3 : (p 3).IsHomogeneous (d-u) := hs 3
  have h4 : (p 4).IsHomogeneous (d-v) := hs 4
  have h5 : (p 5).IsHomogeneous (d-w) := hs 5
  constructor
  · apply matrix_smooth
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact Or.inl rfl | refine Or.inr ⟨_,h0,?_⟩ | refine Or.inr ⟨_,h1,?_⟩ |
        refine Or.inr ⟨_,h2,?_⟩ | refine Or.inr ⟨_,h3,?_⟩ |
        refine Or.inr ⟨_,h4,?_⟩ | refine Or.inr ⟨_,h5,?_⟩ |
        refine Or.inr ⟨_,h4.neg,?_⟩ | refine Or.inr ⟨_,h5.neg,?_⟩ | refine Or.inr ⟨_,h1.neg,?_⟩
    all_goals simp [sft,tft] <;> omega
  · apply matrix_smooth
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact Or.inl rfl | refine Or.inr ⟨_,h0,?_⟩ | refine Or.inr ⟨_,h1,?_⟩ |
        refine Or.inr ⟨_,h2,?_⟩ | refine Or.inr ⟨_,h3,?_⟩ |
        refine Or.inr ⟨_,h4,?_⟩ | refine Or.inr ⟨_,h5,?_⟩ |
        refine Or.inr ⟨_,h1.neg,?_⟩ | refine Or.inr ⟨_,h2.neg,?_⟩ | refine Or.inr ⟨_,h4.neg,?_⟩
    all_goals simp [sft,tft] <;> omega

lemma euler (s t : Fin 4 → ℤ) (f g : W →ₗ[R] W) (d : ℤ)
    (hf : Smooth (V s) (V t) f 0) (hg : Smooth (V t) (V s) g d)
    (he1 : slice (V s) f.ker =ᶠ[atTop] slice (V s) g.range)
    (he2 : slice (V t) g.ker =ᶠ[atTop] slice (V t) f.range) :
    dif d (D (V s) g.range) =ᶠ[atTop] D (V t) ⊤ - D (V s) ⊤ := by
  filter_upwards [he1,he2] with n hn hm
  have h1 := rank_smooth (V_idem s) (V_idem t) hf (V_finite s) n
  have h2 := rank_smooth (V_idem t) (V_idem s) hg (V_finite t) n
  have ee1 : D (V s) f.ker n = D (V s) g.range n := by unfold D; rw [hn]
  have ee2 : D (V t) g.ker n = D (V t) f.range n := by unfold D; rw [hm]
  change D (V s) g.range (n+d) - D (V s) g.range n = D (V t) ⊤ n - D (V s) ⊤ n
  simp only [add_zero] at h1
  omega

lemma final_num (u v w d : ℕ) (hd : 0 < d) (B : ℤ → ℤ)
    (hB : fd 4 B =ᶠ[atTop] 0)
    (hEq : ∀ᶠ n in atTop, dif d B n =
      H (n+u)+H (n+v)+H (n+w)+H (n+((u:ℤ)+v+w-d)) -
      (H n+H (n+((u:ℤ)+v-d))+H (n+((u:ℤ)+w-d))+H (n+((v:ℤ)+w-d)))) : d ∣ u*v*w := by
  let a : ℤ := u
  let b : ℤ := v
  let c : ℤ := w
  let e : ℤ := d
  let J := B + sh (a+b+c-e) H - sh (a+b-e) H - sh (a+c-e) H - sh (b+c-e) H
  have hJ : fd 4 J =ᶠ[atTop] 0 := by
    simp only [J, fd_add, fd_sub, fd_sh]
    filter_upwards [hB, shift_ev H_fd (a+b+c-e), shift_ev H_fd (a+b-e), shift_ev H_fd (a+c-e), shift_ev H_fd (b+c-e)] with n h0 h1 h2 h3 h4
    change fd 4 B n + fd 4 H (n+(a+b+c-e)) - fd 4 H (n+(a+b-e)) - fd 4 H (n+(a+c-e)) - fd 4 H (n+(b+c-e)) = 0
    change fd 4 B n = 0 at h0
    change fd 4 H (n+(a+b+c-e)) = 0 at h1
    change fd 4 H (n+(a+b-e)) = 0 at h2
    change fd 4 H (n+(a+c-e)) = 0 at h3
    change fd 4 H (n+(b+c-e)) = 0 at h4
    omega
  have hJD : dif d J =ᶠ[atTop] fun _ => a*b*c := by
    filter_upwards [hEq, H_dif a b c] with n hn hc
    change dif e B n = H (n+a)+H (n+b)+H (n+c)+H (n+(a+b+c-e)) - (H n+H (n+(a+b-e))+H (n+(a+c-e))+H (n+(b+c-e))) at hn
    change dif e J n = a*b*c
    simp only [J, dif, sh, Pi.add_apply, Pi.sub_apply] at *
    ring_nf at *
    linarith
  have hh := dvd_eventual J d hd (a*b*c) hJ hJD
  change (d : ℤ) ∣ (u : ℤ)*v*w at hh
  exact_mod_cast hh

lemma criterion (p : Fin 6 → R) (u v w d : ℕ) (hd : 0 < d)
    (hs : ∀ i, (p i).IsHomogeneous (![u,v,w,d-u,d-v,d-w] i))
    (hu : u ≤ d) (hv : v ≤ d) (hw : w ≤ d)
    (hr : p 0*p 3 + p 1*p 4 + p 2*p 5 = 0)
    (hn : ∀ x : Fin 4 → ℂ, (∀ i, eval x (p i) = 0) → x = 0) : d ∣ u*v*w := by
  let s := sft u v w d
  let t := tft u v w d
  obtain ⟨hF,hG⟩ := smooth_FG p u v w d hs hu hv hw
  have hF' : Smooth (V s) (V t) (F p) 0 := hF
  have hG' : Smooth (V t) (V s) (G p) d := hG
  obtain ⟨he1,he2⟩ := exact_ev s t p d hF' hG' hr hn
  have hb := euler s t (F p) (G p) d hF' hG' he1 he2
  apply final_num u v w d hd (D (V s) (G p).range) (hilbert_full s _ (stable_range hG'))
  filter_upwards [hb] with n hh
  change dif d (D (V s) (G p).range) n = D (V t) ⊤ n - D (V s) ⊤ n at hh
  simpa [D_top, s, t, sft, tft, Fin.sum_univ_four] using hh

end Plue

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_247379.main := by
  intro S dg hs hp hz h1 h2
  let d := dg 0 + dg 5
  change d = dg 1 + dg 4 at h1
  change d = dg 2 + dg 3 at h2
  change d ∣ dg 0 * dg 1 * dg 2
  by_cases hd : 0 < d
  · let p : Fin 6 → Plue.R := ![S 0, S 1, S 2, S 5, -S 4, S 3]
    have h0 : d = dg 0 + dg 5 := rfl
    refine Plue.criterion p (dg 0) (dg 1) (dg 2) d hd ?_ (by omega) (by omega) (by omega) ?_ ?_
    · intro i
      have hd3 : d - dg 0 = dg 5 := by omega
      have hd4 : d - dg 1 = dg 4 := by omega
      have hd5 : d - dg 2 = dg 3 := by omega
      fin_cases i <;> simp only [p, Matrix.cons_val_zero, Matrix.cons_val_succ, hd3, hd4, hd5]
      · exact (hs 0).2
      · exact (hs 1).2
      · exact (hs 2).2
      · exact (hs 5).2
      · exact (hs 4).2.neg
      · exact (hs 3).2
    · simpa [p, sub_eq_add_neg] using hp
    · intro x hx
      by_contra h
      obtain ⟨i, hi⟩ := hz x h
      apply hi
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      have h3 := hx 3
      have h4 := hx 4
      have h5 := hx 5
      simp [p] at h0 h1 h2 h3 h4 h5
      fin_cases i <;> assumption
  · have hu : dg 0 = 0 := by dsimp [d] at hd; omega
    simp [hu]
