import OMAStatements.S_mo_498029
import Mathlib

namespace OMA.Aux498029
open Module

section alg

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- the defining conditions -/
def GoodWith (t u h e F : Module.End ℚ V) : Prop :=
  h = e * F - F * e ∧ h * e - e * h = 2 * e ∧ h * F - F * h = -(2 * F) ∧ IsNilpotent e ∧
    u = IsNilpotent.exp e ∧ (⨆ μ : ℚ, h.eigenspace μ) = ⊤ ∧
    ∀ (μ : ℚ) (v : V), h v = μ • v → v ≠ 0 → ∃ n : ℤ, μ = n ∧ t v = ((2 : ℚ) ^ n) • v

lemma LI (f : Module.End ℚ W) {ι : Type} (lam : ι → ℚ) (hlam : Function.Injective lam)
    (Wf : ι → Submodule ℚ W) (hW : ∀ i, Wf i ≤ f.eigenspace (lam i)) (j : ι) (z : W)
    (hz : z ∈ f.eigenspace (lam j)) (hz2 : z ∈ ⨆ i, Wf i) : z ∈ Wf j := by
  have hind : iSupIndep (fun i => f.eigenspace (lam i)) := (f.eigenspaces_iSupIndep).comp hlam
  rw [iSup_split_single Wf j, Submodule.mem_sup] at hz2
  obtain ⟨a, ha, b, hb, rfl⟩ := hz2
  have hb1 : b ∈ f.eigenspace (lam j) := by
    have : b = (a + b) - a := by abel
    rw [this]; exact Submodule.sub_mem _ hz (hW j ha)
  have hb2 : b ∈ ⨆ (i) (_ : i ≠ j), f.eigenspace (lam i) := by
    refine (iSup_mono fun i => iSup_mono fun _ => hW i) hb
  have := (hind j)
  rw [Submodule.disjoint_def] at this
  have hb0 := this b hb1 hb2
  simpa [hb0] using ha

lemma zpow_two_inj : Function.Injective (fun n : ℤ => (2 : ℚ) ^ n) := by
  intro a b hab
  exact zpow_right_injective₀ (by norm_num : (0:ℚ) < 2) (by norm_num) hab

lemma iSup_int_eq {t h : Module.End ℚ V}
    (hA : (⨆ μ : ℚ, h.eigenspace μ) = ⊤)
    (hB : ∀ (μ : ℚ) (v : V), h v = μ • v → v ≠ 0 → ∃ n : ℤ, μ = n ∧ t v = ((2 : ℚ) ^ n) • v) :
    (⨆ n : ℤ, h.eigenspace (n : ℚ)) = ⊤ := by
  rw [eq_top_iff, ← hA]
  refine iSup_le fun μ => ?_
  by_cases h0 : h.eigenspace μ = ⊥
  · rw [h0]; exact bot_le
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    obtain ⟨n, rfl, -⟩ := hB μ v (Module.End.mem_eigenspace_iff.mp hv) hv0
    exact le_iSup (fun n : ℤ => h.eigenspace (n : ℚ)) n

lemma L0 {t u h e F : Module.End ℚ V} (hG : GoodWith t u h e F) (n : ℤ) (w : V)
    (hw : t w = ((2 : ℚ) ^ n) • w) : h w = (n : ℚ) • w := by
  obtain ⟨-, -, -, -, -, hA, hB⟩ := hG
  have hsub : ∀ m : ℤ, h.eigenspace (m : ℚ) ≤ t.eigenspace ((2 : ℚ) ^ m) := by
    intro m v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    by_cases hv0 : v = 0
    · simp [hv0]
    obtain ⟨n', hn', ht⟩ := hB m v hv hv0
    have : m = n' := by exact_mod_cast hn'
    rw [this]; exact ht
  have := LI t (fun n : ℤ => (2 : ℚ) ^ n) zpow_two_inj (fun m : ℤ => h.eigenspace (m : ℚ)) hsub n w
    (Module.End.mem_eigenspace_iff.mpr hw) (by rw [iSup_int_eq hA hB]; trivial)
  exact Module.End.mem_eigenspace_iff.mp this

lemma L1 {tV uV hV eV FV : Module.End ℚ V} {tW uW hW eW FW : Module.End ℚ W}
    (gV : GoodWith tV uV hV eV FV) (gW : GoodWith tW uW hW eW FW) (f : V →ₗ[ℚ] W)
    (hf : ∀ v, f (tV v) = tW (f v)) : ∀ v, f (hV v) = hW (f v) := by
  intro v
  have hv : v ∈ (⨆ μ : ℚ, hV.eigenspace μ) := by rw [gV.2.2.2.2.2.1]; trivial
  refine Submodule.iSup_induction (fun μ : ℚ => hV.eigenspace μ)
    (motive := fun v => f (hV v) = hW (f v)) hv ?_ ?_ ?_
  · intro μ x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨n, rfl, ht⟩ := gV.2.2.2.2.2.2 _ x hx hx0
    have := L0 gW n (f x) (by rw [← hf, ht, map_smul])
    rw [this, hx, map_smul]
  · simp
  · intro x y hx hy
    simp [map_add, hx, hy]

end alg

section alg2
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

lemma exp_fix {M : Type} [AddCommGroup M] [Module ℚ M] (D : Module.End ℚ M) (hD : IsNilpotent D)
    (x : M) (hx : IsNilpotent.exp D x = x) : D x = 0 := by
  obtain ⟨N, hN⟩ := hD
  have hN2 : D ^ (N + 2) = 0 := pow_eq_zero_of_le (by omega) hN
  set r : Module.End ℚ M := ∑ i ∈ Finset.range N, (((i + 2).factorial : ℚ)⁻¹) • D ^ i with hr
  set w : Module.End ℚ M := ∑ i ∈ Finset.range (N + 1), (((i + 1).factorial : ℚ)⁻¹) • D ^ i
    with hw
  have hw1 : w = 1 + D * r := by
    rw [hw, Finset.sum_range_succ', hr, Finset.mul_sum]
    simp only [pow_zero, zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_succ']
  have hexp : IsNilpotent.exp D = 1 + D * w := by
    rw [IsNilpotent.exp_eq_sum hN2, Finset.sum_range_succ', hw, Finset.mul_sum]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, ← pow_succ']
  have hcomm : Commute D r := by
    rw [hr]
    exact Commute.sum_right _ _ _ fun i _ => (Commute.pow_right (Commute.refl D) i).smul_right _
  have hcw : Commute D w := by
    rw [hw1]; exact (Commute.one_right D).add_right ((Commute.refl D).mul_right hcomm)
  have hunit : IsUnit w := by
    rw [hw1]
    exact IsNilpotent.isUnit_one_add (hcomm.isNilpotent_mul_right ⟨N, hN⟩)
  have h1 : (D * w) x = 0 := by
    have := hx
    rw [hexp, LinearMap.add_apply, Module.End.one_apply] at this
    have h2 : x + (D * w) x - x = x - x := by rw [this]
    simpa using h2
  rw [hcw.eq] at h1
  obtain ⟨u, hu⟩ := hunit
  rw [← hu, Module.End.mul_apply] at h1
  have : (↑u⁻¹ * ↑u : Module.End ℚ M) (D x) = 0 := by
    rw [Module.End.mul_apply, h1, map_zero]
  simpa using this

lemma L2 (eV : Module.End ℚ V) (eW : Module.End ℚ W) (hV : IsNilpotent eV) (hW : IsNilpotent eW)
    (f : V →ₗ[ℚ] W) (hf : ∀ v, f (IsNilpotent.exp eV v) = IsNilpotent.exp eW (f v)) :
    ∀ v, f (eV v) = eW (f v) := by
  obtain ⟨N1, hN1⟩ := hV
  obtain ⟨N2, hN2⟩ := hW
  set N := N1 + N2
  have eVN : eV ^ N = 0 := pow_eq_zero_of_le (by omega) hN1
  have eWN : eW ^ N = 0 := pow_eq_zero_of_le (by omega) hN2
  let Lop : Module.End ℚ (V →ₗ[ℚ] W) := LinearMap.llcomp ℚ V W W eW
  let Rop : Module.End ℚ (V →ₗ[ℚ] W) := (LinearMap.llcomp ℚ V V W).flip eV
  have Lpow : ∀ k (g : V →ₗ[ℚ] W), (Lop ^ k) g = (eW ^ k) ∘ₗ g := by
    intro k; induction k with
    | zero => intro g; rfl
    | succ k ih => intro g; rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; rfl
  have Rpow : ∀ k (g : V →ₗ[ℚ] W), ((-Rop) ^ k) g = g ∘ₗ ((-eV) ^ k) := by
    intro k; induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g; rw [pow_succ', Module.End.mul_apply, ih, pow_succ]
      ext v; simp [Rop]
  have hLR : Commute Lop (-Rop) := by
    have : Commute Lop Rop := by
      ext g v; simp [Lop, Rop]
    exact this.neg_right
  have nL : IsNilpotent Lop := ⟨N, by ext g v; simp [Lpow, eWN]⟩
  have hVN : (-eV) ^ N = 0 := by rw [neg_pow eV N, eVN, mul_zero]
  have nR : IsNilpotent (-Rop) := ⟨N, by
    ext g v; rw [Rpow, hVN]; simp⟩
  have nE : IsNilpotent (Lop + -Rop) := hLR.isNilpotent_add nL nR
  have hexpL : ∀ g, IsNilpotent.exp Lop g = IsNilpotent.exp eW ∘ₗ g := by
    intro g
    have hLN : Lop ^ N = 0 := by ext g v; simp [Lpow, eWN]
    rw [IsNilpotent.exp_eq_sum hLN, IsNilpotent.exp_eq_sum eWN]
    ext v
    simp [LinearMap.sum_apply, Lpow]
  have hexpR : ∀ g, IsNilpotent.exp (-Rop) g = g ∘ₗ IsNilpotent.exp (-eV) := by
    intro g
    have hRN : (-Rop) ^ N = 0 := by
      ext g v; rw [Rpow, hVN]; simp
    rw [IsNilpotent.exp_eq_sum hRN, IsNilpotent.exp_eq_sum hVN]
    ext v
    simp [LinearMap.sum_apply, Rpow, map_sum]
  have hfix : IsNilpotent.exp (Lop + -Rop) f = f := by
    rw [IsNilpotent.exp_add_of_commute hLR nL nR, Module.End.mul_apply, hexpR, hexpL]
    ext v
    simp only [LinearMap.comp_apply]
    rw [← hf, ← Module.End.mul_apply, IsNilpotent.exp_mul_exp_neg_self ⟨N1, hN1⟩,
      Module.End.one_apply]
  have := exp_fix _ nE f hfix
  intro v
  have h2 := LinearMap.congr_fun this v
  simp [Lop, Rop] at h2
  rw [add_neg_eq_zero] at h2
  exact h2.symm

end alg2

section alg3
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]

lemma two_mul_eq_zero {M : Type} [AddCommGroup M] [Module ℚ M] (x : Module.End ℚ M)
    (h : -(2 * x) = 0) : x = 0 := by
  have : (2 : ℚ) • x = 0 := by rw [two_smul, ← two_mul]; simpa using h
  simpa using this

lemma L3 (hV eV FV : Module.End ℚ V) (hW eW FW : Module.End ℚ W)
    (r1 : hV = eV * FV - FV * eV) (r2 : hV * FV - FV * hV = -(2 * FV))
    (r3 : hV * eV - eV * hV = 2 * eV)
    (s1 : hW = eW * FW - FW * eW) (s2 : hW * FW - FW * hW = -(2 * FW))
    (s3 : hW * eW - eW * hW = 2 * eW)
    (f : V →ₗ[ℚ] W) (ce : ∀ v, f (eV v) = eW (f v)) (ch : ∀ v, f (hV v) = hW (f v)) :
    ∀ v, f (FV v) = FW (f v) := by
  have r1' : ∀ v, hV v = eV (FV v) - FV (eV v) := fun v => by
    rw [r1]; rfl
  have s1' : ∀ w, hW w = eW (FW w) - FW (eW w) := fun w => by
    rw [s1]; rfl
  have r2' : ∀ v, hV (FV v) - FV (hV v) = -(2 : ℚ) • FV v := fun v => by
    have := LinearMap.congr_fun r2 v
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply] at this
    rw [this]; simp [two_mul, two_smul, neg_add]
  have s2' : ∀ w, hW (FW w) - FW (hW w) = -(2 : ℚ) • FW w := fun w => by
    have := LinearMap.congr_fun s2 w
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply] at this
    rw [this]; simp [two_mul, two_smul, neg_add]
  let g : V →ₗ[ℚ] W := FW ∘ₗ f - f ∘ₗ FV
  let Dm : Module.End ℚ (V × W) := LinearMap.inr ℚ V W ∘ₗ g ∘ₗ LinearMap.fst ℚ V W
  let H : Module.End ℚ (V × W) := LinearMap.prodMap hV hW
  let E : Module.End ℚ (V × W) := LinearMap.prodMap eV eW
  let F : Module.End ℚ (V × W) := LinearMap.prodMap FV FW
  have hE : ⁅E, Dm⁆ = 0 := by
    rw [Ring.lie_def]
    ext v <;> simp [E, Dm, g]
    have key : eW (FW (f v)) - FW (eW (f v)) = f (eV (FV v)) - f (FV (eV v)) := by
      rw [← map_sub, ← r1', ← s1', ch]
    rw [← ce (FV v), ce v]
    linear_combination (norm := module) key
  have hH : ⁅H, Dm⁆ = (-2 : ℚ) • Dm := by
    rw [Ring.lie_def]
    ext v <;> simp [H, Dm, g]
    have k1 := s2' (f v)
    have k2 := r2' v
    rw [← ch (FV v), ch v]
    have k3 : f (hV (FV v)) - f (FV (hV v)) = -(2 : ℚ) • f (FV v) := by
      rw [← map_sub, k2, map_smul]
    linear_combination (norm := module) k1 - k3
  have hD : Dm = 0 := by
    by_cases hH0 : H = 0
    · have hV0 : hV = 0 := by
        ext v; have := LinearMap.congr_fun hH0 (v, 0); simpa [H] using congrArg Prod.fst this
      have hW0 : hW = 0 := by
        ext w; have := LinearMap.congr_fun hH0 (0, w); simpa [H] using congrArg Prod.snd this
      rw [hV0] at r2; rw [hW0] at s2
      have F1 : FV = 0 := two_mul_eq_zero FV (by simpa using r2.symm)
      have F2 : FW = 0 := two_mul_eq_zero FW (by simpa using s2.symm)
      ext v <;> simp [Dm, g, F1, F2]
    · let _ : LieRing (Module.End ℚ (V × W)) := LieRing.ofAssociativeRing
      have t : IsSl2Triple H E F :=
        { h_ne_zero := hH0
          lie_e_f := by
            rw [Ring.lie_def]; ext v <;> simp [H, E, F, r1', s1']
          lie_h_e_nsmul := by
            rw [Ring.lie_def]
            ext v <;> simp [H, E]
            · have := LinearMap.congr_fun r3 v
              simpa [two_mul, two_smul] using this
            · have := LinearMap.congr_fun s3 v
              simpa [two_mul, two_smul] using this
          lie_h_f_nsmul := by
            rw [Ring.lie_def]
            ext v <;> simp [H, F]
            · have := LinearMap.congr_fun r2 v
              simpa [two_mul, two_smul] using this
            · have := LinearMap.congr_fun s2 v
              simpa [two_mul, two_smul] using this }
      by_contra hne
      have P : t.HasPrimitiveVectorWith Dm (-2 : ℚ) :=
        { ne_zero := hne
          lie_h := hH
          lie_e := hE }
      obtain ⟨n, hn⟩ := P.exists_nat
      have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      linarith
  intro v
  have := LinearMap.congr_fun hD (v, 0)
  have h2 := congrArg Prod.snd this
  simp [Dm, g, sub_eq_zero] at h2
  exact h2.symm

end alg3

section transfer
variable {V K : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup K] [Module ℚ K]

lemma pow_inter (φ : K →ₗ[ℚ] V) (a : Module.End ℚ K) (b : Module.End ℚ V)
    (hab : ∀ x, φ (a x) = b (φ x)) : ∀ n x, φ ((a ^ n) x) = (b ^ n) (φ x) := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [pow_succ', Module.End.mul_apply, hab, ih, pow_succ',
      Module.End.mul_apply]

lemma exp_inter (φ : K →ₗ[ℚ] V) (a : Module.End ℚ K) (b : Module.End ℚ V) (N : ℕ)
    (ha : a ^ N = 0) (hb : b ^ N = 0)
    (hab : ∀ x, φ (a x) = b (φ x)) : ∀ x, φ (IsNilpotent.exp a x) = IsNilpotent.exp b (φ x) := by
  intro x
  rw [IsNilpotent.exp_eq_sum ha, IsNilpotent.exp_eq_sum hb]
  simp [LinearMap.sum_apply, map_sum, pow_inter φ a b hab]

lemma two_mul_smul {M : Type} [AddCommGroup M] [Module ℚ M] (x : Module.End ℚ M) :
    2 * x = (2 : ℚ) • x := by
  rw [two_mul, two_smul]

lemma two_mul_apply {M : Type} [AddCommGroup M] [Module ℚ M] (x : Module.End ℚ M) (v : M) :
    (2 * x) v = (2 : ℚ) • x v := by
  rw [two_mul, LinearMap.add_apply, two_smul]

lemma goodInj [FiniteDimensional ℚ V] (ι : K →ₗ[ℚ] V) (hι : Function.Injective ι)
    {t u h e F : Module.End ℚ V} {tK uK hK eK FK : Module.End ℚ K} (g : GoodWith t u h e F)
    (it : ∀ k, ι (tK k) = t (ι k)) (iu : ∀ k, ι (uK k) = u (ι k)) (ih : ∀ k, ι (hK k) = h (ι k))
    (ie : ∀ k, ι (eK k) = e (ι k)) (iF : ∀ k, ι (FK k) = F (ι k)) :
    GoodWith tK uK hK eK FK := by
  obtain ⟨g1, g2, g3, ⟨N, hN⟩, g5, g6, g7⟩ := g
  have eKN : eK ^ N = 0 := by
    ext k; apply hι; rw [pow_inter ι eK e ie, hN]; simp
  refine ⟨?_, ?_, ?_, ⟨N, eKN⟩, ?_, ?_, ?_⟩
  · ext k; apply hι
    simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, ih, ie, iF, g1]
  · rw [two_mul_smul]; rw [two_mul_smul] at g2
    ext k; apply hι
    have := LinearMap.congr_fun g2 (ι k)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this ⊢
    simp only [map_sub, map_smul, ih, ie, this]
  · rw [two_mul_smul]; rw [two_mul_smul] at g3
    ext k; apply hι
    have := LinearMap.congr_fun g3 (ι k)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.neg_apply] at this ⊢
    simp only [map_sub, map_smul, map_neg, ih, iF, this]
  · ext k; apply hι
    rw [iu, g5, exp_inter ι eK e N eKN hN ie]
  · rw [eq_top_iff]
    intro k _
    have hk : ι k ∈ LinearMap.range ι ⊓ ⨆ μ : ℚ, h.eigenspace μ := by
      rw [g6]; exact ⟨⟨k, rfl⟩, trivial⟩
    have hinv : ∀ x ∈ LinearMap.range ι, h x ∈ LinearMap.range ι := by
      rintro _ ⟨y, rfl⟩; exact ⟨hK y, ih y⟩
    rw [show (⨆ μ : ℚ, h.eigenspace μ) = ⨆ μ : ℚ, h.genEigenspace μ 1 from rfl,
      Submodule.inf_iSup_genEigenspace hinv] at hk
    have hle : (⨆ μ : ℚ, LinearMap.range ι ⊓ h.genEigenspace μ 1) ≤
        Submodule.map ι (⨆ μ : ℚ, hK.eigenspace μ) := by
      rw [Submodule.map_iSup]
      refine iSup_mono fun μ => ?_
      rintro _ ⟨⟨y, rfl⟩, hy⟩
      refine ⟨y, Module.End.mem_eigenspace_iff.mpr (hι ?_), rfl⟩
      rw [ih, map_smul]
      exact Module.End.mem_eigenspace_iff.mp hy
    obtain ⟨y, hy, hyk⟩ := hle hk
    rw [← hι hyk]; exact hy
  · intro μ k hk hk0
    obtain ⟨n, hn, ht⟩ := g7 μ (ι k) (by rw [← ih, hk, map_smul])
      (fun h0 => hk0 (hι (by rw [h0, map_zero])))
    refine ⟨n, hn, hι ?_⟩
    rw [it, ht, map_smul]

lemma goodSurj (π : V →ₗ[ℚ] K) (hπ : Function.Surjective π)
    {t u h e F : Module.End ℚ V} {tK uK hK eK FK : Module.End ℚ K} (g : GoodWith t u h e F)
    (it : ∀ k, π (t k) = tK (π k)) (iu : ∀ k, π (u k) = uK (π k)) (ih : ∀ k, π (h k) = hK (π k))
    (ie : ∀ k, π (e k) = eK (π k)) (iF : ∀ k, π (F k) = FK (π k)) :
    GoodWith tK uK hK eK FK := by
  obtain ⟨g1, g2, g3, ⟨N, hN⟩, g5, g6, g7⟩ := g
  have eKN : eK ^ N = 0 := by
    ext q; obtain ⟨k, rfl⟩ := hπ q; rw [← pow_inter π e eK ie, hN]; simp
  refine ⟨?_, ?_, ?_, ⟨N, eKN⟩, ?_, ?_, ?_⟩
  · ext q; obtain ⟨k, rfl⟩ := hπ q
    simp only [LinearMap.sub_apply, Module.End.mul_apply, ← ih, ← ie, ← iF, g1, map_sub]
  · rw [two_mul_smul]; rw [two_mul_smul] at g2
    ext q; obtain ⟨k, rfl⟩ := hπ q
    have := congrArg π (LinearMap.congr_fun g2 k)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this ⊢
    simp only [map_sub, map_smul, ih, ie] at this
    rw [this]
  · rw [two_mul_smul]; rw [two_mul_smul] at g3
    ext q; obtain ⟨k, rfl⟩ := hπ q
    have := congrArg π (LinearMap.congr_fun g3 k)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.neg_apply] at this ⊢
    simp only [map_sub, map_smul, map_neg, ih, iF] at this
    rw [this]
  · ext q; obtain ⟨k, rfl⟩ := hπ q
    rw [← iu, g5, exp_inter π e eK N hN eKN ie]
  · rw [eq_top_iff]
    have h1 : (⊤ : Submodule ℚ K) = Submodule.map π (⨆ μ : ℚ, h.eigenspace μ) := by
      rw [g6, Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
    rw [h1, Submodule.map_iSup]
    refine iSup_mono fun μ => ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : h y = μ • y := Module.End.mem_eigenspace_iff.mp hy
    exact Module.End.mem_eigenspace_iff.mpr (by rw [← ih, hy', map_smul])
  · intro μ q hq hq0
    have hW : ∀ ν : ℚ, Submodule.map π (h.eigenspace ν) ≤ hK.eigenspace ν := by
      intro ν; rintro _ ⟨y, hy, rfl⟩
      have hy' : h y = ν • y := Module.End.mem_eigenspace_iff.mp hy
      exact Module.End.mem_eigenspace_iff.mpr (by rw [← ih, hy', map_smul])
    have htop : q ∈ ⨆ ν : ℚ, Submodule.map π (h.eigenspace ν) := by
      rw [← Submodule.map_iSup, g6, Submodule.map_top, LinearMap.range_eq_top.mpr hπ]; trivial
    have := LI hK id Function.injective_id (fun ν => Submodule.map π (h.eigenspace ν)) hW μ q
      (Module.End.mem_eigenspace_iff.mpr hq) htop
    obtain ⟨y, hy, rfl⟩ := this
    obtain ⟨n, hn, ht⟩ := g7 μ y (Module.End.mem_eigenspace_iff.mp hy)
      (fun h0 => hq0 (by rw [h0, map_zero]))
    exact ⟨n, hn, by rw [← it, ht, map_smul]⟩

end transfer

section wint
variable {Z : Type} [AddCommGroup Z] [Module ℚ Z]

def Wint (h t : Module.End ℚ Z) (n : ℤ) : Submodule ℚ Z where
  carrier := {z | h z = (n : ℚ) • z ∧ t z = ((2 : ℚ) ^ n) • z}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨by rw [map_add, ha1, hb1, smul_add], by rw [map_add, ha2, hb2, smul_add]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨by rw [map_smul, ha1, smul_comm], by rw [map_smul, ha2, smul_comm]⟩

lemma mem_Wint {h t : Module.End ℚ Z} {n : ℤ} {z : Z} :
    z ∈ Wint h t n ↔ h z = (n : ℚ) • z ∧ t z = ((2 : ℚ) ^ n) • z := Iff.rfl

lemma AB_of_Wint (h t : Module.End ℚ Z) (hspan : (⨆ n : ℤ, Wint h t n) = ⊤) :
    (⨆ μ : ℚ, h.eigenspace μ) = ⊤ ∧
    ∀ (μ : ℚ) (v : Z), h v = μ • v → v ≠ 0 → ∃ n : ℤ, μ = n ∧ t v = ((2 : ℚ) ^ n) • v := by
  have hle : ∀ n : ℤ, Wint h t n ≤ h.eigenspace (n : ℚ) := fun n z hz =>
    Module.End.mem_eigenspace_iff.mpr hz.1
  constructor
  · rw [eq_top_iff, ← hspan]
    exact iSup_le fun n => (hle n).trans (le_iSup (fun μ : ℚ => h.eigenspace μ) _)
  · intro μ v hv hv0
    -- `Wq μ` collects the integer pieces with value μ
    let Wq : ℚ → Submodule ℚ Z := fun μ => ⨆ (n : ℤ) (_ : (n : ℚ) = μ), Wint h t n
    have hWq : ∀ μ, Wq μ ≤ h.eigenspace μ := by
      intro μ; refine iSup_le fun n => iSup_le fun hn => ?_
      rw [← hn]; exact hle n
    have htop : v ∈ ⨆ μ, Wq μ := by
      have : (⨆ μ, Wq μ) = ⊤ := by
        rw [eq_top_iff, ← hspan]
        refine iSup_le fun n => ?_
        exact (le_iSup₂ (f := fun (m : ℤ) (_ : (m : ℚ) = (n : ℚ)) => Wint h t m) n rfl).trans
          (le_iSup Wq (n : ℚ))
      rw [this]; trivial
    have hv' := LI h id Function.injective_id Wq hWq μ v
      (Module.End.mem_eigenspace_iff.mpr hv) htop
    have key : v = 0 ∨ ∃ n : ℤ, (n : ℚ) = μ ∧ v ∈ Wint h t n := by
      refine Submodule.iSup_induction (fun n : ℤ => ⨆ (_ : (n : ℚ) = μ), Wint h t n)
        (motive := fun v => v = 0 ∨ ∃ n : ℤ, (n : ℚ) = μ ∧ v ∈ Wint h t n) hv' ?_ ?_ ?_
      · intro n x hx
        by_cases hn : (n : ℚ) = μ
        · right; refine ⟨n, hn, ?_⟩
          have : (⨆ (_ : (n : ℚ) = μ), Wint h t n) = Wint h t n := iSup_pos hn
          rw [this] at hx; exact hx
        · left
          have : (⨆ (_ : (n : ℚ) = μ), Wint h t n) = ⊥ := by simp [hn]
          rw [this] at hx; exact (Submodule.mem_bot ℚ).mp hx
      · left; rfl
      · rintro x y (rfl | ⟨n, hn, hx⟩) (rfl | ⟨m, hm, hy⟩)
        · left; simp
        · right; exact ⟨m, hm, by simpa using hy⟩
        · right; exact ⟨n, hn, by simpa using hx⟩
        · right
          have : n = m := by exact_mod_cast hn.trans hm.symm
          subst this
          exact ⟨n, hn, Submodule.add_mem _ hx hy⟩
    rcases key with h0 | ⟨n, hn, hvn⟩
    · exact absurd h0 hv0
    · exact ⟨n, hn.symm, hvn.2⟩

lemma Wint_top {t u h e F : Module.End ℚ Z} (g : GoodWith t u h e F) :
    (⨆ n : ℤ, Wint h t n) = ⊤ := by
  obtain ⟨-, -, -, -, -, hA, hB⟩ := g
  rw [eq_top_iff, ← iSup_int_eq hA hB]
  refine iSup_mono fun n => ?_
  intro v hv
  have hv' := Module.End.mem_eigenspace_iff.mp hv
  by_cases hv0 : v = 0
  · rw [hv0]; exact Submodule.zero_mem _
  obtain ⟨m, hm, ht⟩ := hB n v hv' hv0
  have : n = m := by exact_mod_cast hm
  subst this
  exact ⟨hv', ht⟩

end wint

section tensor
open TensorProduct
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

lemma exp_rT (e : Module.End ℚ V) (N : ℕ) (hN : e ^ N = 0) (x : V) (y : W) :
    IsNilpotent.exp (e.rTensor W) (x ⊗ₜ y) = (IsNilpotent.exp e x) ⊗ₜ y := by
  have h2 : (e.rTensor W) ^ N = 0 := by rw [LinearMap.rTensor_pow, hN]; simp
  rw [IsNilpotent.exp_eq_sum h2, IsNilpotent.exp_eq_sum hN]
  simp [LinearMap.sum_apply, LinearMap.rTensor_pow, sum_tmul, smul_tmul']

lemma exp_lT (e : Module.End ℚ W) (N : ℕ) (hN : e ^ N = 0) (x : V) (y : W) :
    IsNilpotent.exp (e.lTensor V) (x ⊗ₜ y) = x ⊗ₜ (IsNilpotent.exp e y) := by
  have h2 : (e.lTensor V) ^ N = 0 := by rw [LinearMap.lTensor_pow, hN]; simp
  rw [IsNilpotent.exp_eq_sum h2, IsNilpotent.exp_eq_sum hN]
  simp [LinearMap.sum_apply, LinearMap.lTensor_pow, tmul_sum, tmul_smul]

lemma goodTensor {tV uV hV eV FV : Module.End ℚ V} {tW uW hW eW FW : Module.End ℚ W}
    (gV : GoodWith tV uV hV eV FV) (gW : GoodWith tW uW hW eW FW) :
    GoodWith (TensorProduct.map tV tW) (TensorProduct.map uV uW)
      (hV.rTensor W + hW.lTensor V) (eV.rTensor W + eW.lTensor V)
      (FV.rTensor W + FW.lTensor V) := by
  have spV := Wint_top gV
  have spW := Wint_top gW
  obtain ⟨r1, r2, r3, ⟨N1, hN1⟩, r5, -, -⟩ := gV
  obtain ⟨s1, s2, s3, ⟨N2, hN2⟩, s5, -, -⟩ := gW
  have r1' : ∀ v, hV v = eV (FV v) - FV (eV v) := fun v => by rw [r1]; rfl
  have s1' : ∀ w, hW w = eW (FW w) - FW (eW w) := fun w => by rw [s1]; rfl
  rw [two_mul_smul] at r2 r3 s2 s3
  have r2' : ∀ v, hV (FV v) = FV (hV v) + -((2 : ℚ) • FV v) := fun v => by
    have := LinearMap.congr_fun r3 v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply] at this
    rw [← this]; abel
  have r3' : ∀ v, hV (eV v) = eV (hV v) + (2 : ℚ) • eV v := fun v => by
    have := LinearMap.congr_fun r2 v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    rw [← this]; abel
  have s2' : ∀ v, hW (FW v) = FW (hW v) + -((2 : ℚ) • FW v) := fun v => by
    have := LinearMap.congr_fun s3 v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply,
      LinearMap.smul_apply] at this
    rw [← this]; abel
  have s3' : ∀ v, hW (eW v) = eW (hW v) + (2 : ℚ) • eW v := fun v => by
    have := LinearMap.congr_fun s2 v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at this
    rw [← this]; abel
  have hc : Commute (eV.rTensor W) (eW.lTensor V) := by
    ext x y; simp
  have n1 : IsNilpotent (eV.rTensor W) := ⟨N1, by rw [LinearMap.rTensor_pow, hN1]; simp⟩
  have n2 : IsNilpotent (eW.lTensor V) := ⟨N2, by rw [LinearMap.lTensor_pow, hN2]; simp⟩
  refine ⟨?_, ?_, ?_, hc.isNilpotent_add n1 n2, ?_, ?_⟩
  · apply TensorProduct.ext'; intro x y
    simp [Module.End.mul_apply, r1', s1', sub_tmul, tmul_sub, add_tmul, tmul_add]
    abel
  · rw [two_mul_smul]
    apply TensorProduct.ext'; intro x y
    simp [Module.End.mul_apply, r3', s3', add_tmul, tmul_add, smul_tmul', tmul_smul, smul_add]
    abel
  · rw [two_mul_smul]
    apply TensorProduct.ext'; intro x y
    simp [Module.End.mul_apply, r2', s2', add_tmul, tmul_add, smul_tmul', tmul_smul, smul_add,
      neg_tmul, tmul_neg]
    abel
  · rw [IsNilpotent.exp_add_of_commute hc n1 n2]
    apply TensorProduct.ext'; intro x y
    rw [Module.End.mul_apply, exp_lT eW N2 hN2, exp_rT eV N1 hN1, r5, s5]
    rfl
  · apply AB_of_Wint
    rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    have hx : x ∈ ⨆ n : ℤ, Wint hV tV n := by rw [spV]; trivial
    have hy : y ∈ ⨆ n : ℤ, Wint hW tW n := by rw [spW]; trivial
    refine Submodule.iSup_induction _ (motive := fun x => x ⊗ₜ y ∈ ⨆ n : ℤ,
      Wint (hV.rTensor W + hW.lTensor V) (TensorProduct.map tV tW) n) hx ?_ (by simp) ?_
    · intro a x hxa
      refine Submodule.iSup_induction _ (motive := fun y => x ⊗ₜ y ∈ ⨆ n : ℤ,
        Wint (hV.rTensor W + hW.lTensor V) (TensorProduct.map tV tW) n) hy ?_ (by simp) ?_
      · intro b y hyb
        refine Submodule.mem_iSup_of_mem (a + b) ⟨?_, ?_⟩
        · simp [hxa.1, hyb.1, smul_tmul', tmul_smul, add_smul]
        · simp [hxa.2, hyb.2, smul_tmul', tmul_smul]
          rw [smul_smul, ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0), add_comm]
      · intro y1 y2 h1 h2; rw [tmul_add]; exact Submodule.add_mem _ h1 h2
    · intro x1 x2 h1 h2; rw [add_tmul]; exact Submodule.add_mem _ h1 h2

end tensor

section more
variable {V : Type} [AddCommGroup V] [Module ℚ V]

lemma goodUnit : GoodWith (1 : Module.End ℚ ℚ) 1 0 0 0 := by
  refine ⟨by simp, by simp, by simp, ⟨1, by simp⟩, by rw [IsNilpotent.exp_zero], ?_⟩
  apply AB_of_Wint
  rw [eq_top_iff]
  intro x _
  exact Submodule.mem_iSup_of_mem (0 : ℤ) ⟨by simp, by simp⟩

lemma goodSub [Subsingleton V] (t u : Module.End ℚ V) : GoodWith t u 0 0 0 := by
  refine ⟨by simp, by simp, by simp, ⟨1, by simp⟩, Subsingleton.elim _ _, ?_⟩
  apply AB_of_Wint
  rw [eq_top_iff]
  intro x _
  rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _

lemma goodPi {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ j, AddCommGroup (X j)]
    [∀ j, Module ℚ (X j)] (t u h e F : ∀ j, Module.End ℚ (X j))
    (g : ∀ j, GoodWith (t j) (u j) (h j) (e j) (F j)) :
    GoodWith (LinearMap.piMap t) (LinearMap.piMap u) (LinearMap.piMap h) (LinearMap.piMap e)
      (LinearMap.piMap F) := by
  have hpow : ∀ (a : ∀ j, Module.End ℚ (X j)) (n : ℕ),
      (LinearMap.piMap a) ^ n = LinearMap.piMap (fun j => a j ^ n) := by
    intro a n; induction n with
    | zero => exact LinearMap.ext fun x => funext fun j => by simp
    | succ n ih => rw [pow_succ, ih]; exact LinearMap.ext fun x => funext fun j => by simp [pow_succ]
  choose N hN using fun j => (g j).2.2.2.1
  set M := ∑ j, N j
  have hM : ∀ j, e j ^ M = 0 := fun j =>
    pow_eq_zero_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (hN j)
  have hPM : (LinearMap.piMap e) ^ M = 0 := by
    rw [hpow]; exact LinearMap.ext fun x => funext fun j => by simp [hM]
  refine ⟨?_, ?_, ?_, ⟨M, hPM⟩, ?_, ?_⟩
  · refine LinearMap.ext fun x => funext fun j => ?_; simp [(g j).1]
  · refine LinearMap.ext fun x => funext fun j => ?_
    have := LinearMap.congr_fun (g j).2.1 (x j)
    simpa using this
  · refine LinearMap.ext fun x => funext fun j => ?_
    have := LinearMap.congr_fun (g j).2.2.1 (x j)
    simpa using this
  · rw [IsNilpotent.exp_eq_sum hPM]
    refine LinearMap.ext fun x => funext fun j => ?_
    simp only [LinearMap.coe_piMap, Pi.map_apply]
    rw [(g j).2.2.2.2.1, IsNilpotent.exp_eq_sum (hM j)]
    simp [LinearMap.sum_apply, hpow, Finset.sum_apply]
  · apply AB_of_Wint
    rw [eq_top_iff]
    intro x _
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hx : x j ∈ ⨆ n : ℤ, Wint (h j) (t j) n := by rw [Wint_top (g j)]; trivial
    refine Submodule.iSup_induction _ (motive := fun y => Pi.single j y ∈ ⨆ n : ℤ,
      Wint (LinearMap.piMap h) (LinearMap.piMap t) n) hx ?_ (by simp) ?_
    · intro n y hy
      refine Submodule.mem_iSup_of_mem n ⟨?_, ?_⟩
      · ext k; by_cases hk : k = j
        · subst hk; simp [hy.1]
        · simp [Pi.single_apply, hk]
      · ext k; by_cases hk : k = j
        · subst hk; simp [hy.2]
        · simp [Pi.single_apply, hk]
    · intro y1 y2 h1 h2; rw [Pi.single_add]; exact Submodule.add_mem _ h1 h2

end more

section dual
variable {V : Type} [AddCommGroup V] [Module ℚ V]

lemma dual_pow (a : Module.End ℚ V) (n : ℕ) (φ : Module.Dual ℚ V) (x : V) :
    (((-a.dualMap) ^ n) φ) x = φ (((-a) ^ n) x) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    simp [LinearMap.dualMap_apply]

lemma goodDual [FiniteDimensional ℚ V] {t u h e F : Module.End ℚ V} (g : GoodWith t u h e F)
    (s s' : Module.End ℚ V) (hs1 : ∀ x, s (t x) = x) (hs'1 : ∀ x, s' (u x) = x)
    (t' u' : Module.End ℚ (Module.Dual ℚ V)) (ht' : ∀ φ x, t' φ x = φ (s x))
    (hu' : ∀ φ x, u' φ x = φ (s' x)) :
    GoodWith t' u' (-h.dualMap) (-e.dualMap) (-F.dualMap) := by
  have sp := Wint_top g
  obtain ⟨r1, r2, r3, ⟨N, hN⟩, r5, -, -⟩ := g
  rw [two_mul_smul] at r2 r3
  have hN' : (-e) ^ N = 0 := by rw [neg_pow, hN, mul_zero]
  have hD : (-e.dualMap) ^ N = 0 := by
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    rw [dual_pow, hN']; simp
  refine ⟨?_, ?_, ?_, ⟨N, hD⟩, ?_, ?_⟩
  · refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    rw [r1]; simp [LinearMap.dualMap_apply]
  · rw [two_mul_smul]
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    have k := LinearMap.congr_fun r2 x
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at k
    have key : e (h x) - h (e x) = -((2:ℚ) • e x) := by rw [← k]; abel
    simp [LinearMap.dualMap_apply]
    rw [← map_sub, key]; simp
  · rw [two_mul_smul]
    refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    have k := LinearMap.congr_fun r3 x
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.neg_apply] at k
    have key : F (h x) - h (F x) = (2:ℚ) • F x := by
      rw [← neg_neg ((2:ℚ) • F x), ← k]; abel
    simp [LinearMap.dualMap_apply]
    rw [← map_sub, key]; simp
  · refine LinearMap.ext fun φ => LinearMap.ext fun x => ?_
    rw [hu', IsNilpotent.exp_eq_sum hD]
    have hs' : s' x = IsNilpotent.exp (-e) x := by
      have h1 : u (IsNilpotent.exp (-e) x) = x := by
        rw [r5, ← Module.End.mul_apply, IsNilpotent.exp_mul_exp_neg_self ⟨N, hN⟩]; rfl
      calc s' x = s' (u (IsNilpotent.exp (-e) x)) := by rw [h1]
        _ = _ := hs'1 _
    rw [hs', IsNilpotent.exp_eq_sum hN']
    simp [LinearMap.sum_apply, dual_pow, map_sum]
  · apply AB_of_Wint
    obtain ⟨S, hS⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup (Submodule ℚ V)
      ((Submodule.fg_iff_compact ⊤).mp Module.Finite.fg_top) (Wint h t) (by rw [sp])
    classical
    set S' := insert (0 : ℤ) S
    have hS' : (⊤ : Submodule ℚ V) ≤ ⨆ n ∈ S', Wint h t n :=
      hS.trans (biSup_mono fun n hn => Finset.mem_insert_of_mem hn)
    have hinj : Set.InjOn (fun n : ℤ => (n : ℚ)) (S' : Set ℤ) :=
      fun a _ b _ hab => Int.cast_injective hab
    let p : ℤ → Module.End ℚ V := fun m =>
      Polynomial.aeval h (Lagrange.basis S' (fun n : ℤ => (n : ℚ)) m)
    have hp : ∀ m, ∀ n ∈ S', ∀ y ∈ Wint h t n, p m y = if m = n then y else 0 := by
      intro m n hn y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      have hev : h.HasEigenvector (n : ℚ) y :=
        ⟨Module.End.mem_eigenspace_iff.mpr hy.1, hy0⟩
      simp only [p]
      rw [Module.End.aeval_apply_of_hasEigenvector hev]
      by_cases hmn : m = n
      · subst hmn; rw [Lagrange.eval_basis_self hinj hn]; simp
      · rw [Lagrange.eval_basis_of_ne hmn hn]; simp [hmn]
    have hext : ∀ {Z : Type} [AddCommGroup Z] [Module ℚ Z] (A B : V →ₗ[ℚ] Z),
        (∀ n ∈ S', ∀ y ∈ Wint h t n, A y = B y) → A = B := by
      intro Z _ _ A B hAB
      ext x
      have hx : x ∈ ⨆ n ∈ S', Wint h t n := hS' trivial
      have : (⨆ n ∈ S', Wint h t n) ≤ LinearMap.eqLocus A B :=
        iSup₂_le fun n hn y hy => hAB n hn y hy
      exact this hx
    have hsum : ∑ m ∈ S', p m = 1 := by
      apply hext
      intro n hn y hy
      rw [LinearMap.sum_apply]
      simp_rw [hp _ n hn y hy]
      rw [Finset.sum_ite_eq' S' n (fun _ => y)]
      simp [hn]
    have hph : ∀ m, p m * h = (m : ℚ) • p m := by
      intro m; apply hext; intro n hn y hy
      rw [Module.End.mul_apply, hy.1, map_smul, LinearMap.smul_apply, hp m n hn y hy]
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn]
    have hsy : ∀ n : ℤ, ∀ y ∈ Wint h t n, s y = ((2 : ℚ) ^ (-n)) • y := by
      intro n y hy
      have h2 : ((2 : ℚ) ^ n) • s y = y := by rw [← map_smul, ← hy.2, hs1]
      calc s y = ((2 : ℚ) ^ (-n)) • (((2 : ℚ) ^ n) • s y) := by
            rw [smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ two_ne_zero), one_smul]
        _ = _ := by rw [h2]
    have hps : ∀ m, p m * s = ((2 : ℚ) ^ (-m)) • p m := by
      intro m; apply hext; intro n hn y hy
      rw [Module.End.mul_apply, hsy n y hy, map_smul, LinearMap.smul_apply, hp m n hn y hy]
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn]
    rw [eq_top_iff]
    intro φ _
    have hφ : φ = ∑ m ∈ S', φ ∘ₗ p m := by
      ext x
      have := LinearMap.congr_fun hsum x
      rw [LinearMap.sum_apply] at this
      conv_lhs => rw [← this.trans (Module.End.one_apply x)]
      rw [LinearMap.sum_apply, map_sum]; rfl
    rw [hφ]
    refine Submodule.sum_mem _ fun m _ => Submodule.mem_iSup_of_mem (-m) ⟨?_, ?_⟩
    · ext x
      have := LinearMap.congr_fun (hph m) x
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
      simp [LinearMap.dualMap_apply, this]
    · ext x
      have := LinearMap.congr_fun (hps m) x
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
      simp [ht', this]

end dual


open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

abbrev G := FreeGroup (Fin 2)
abbrev T := FDRep ℚ G
abbrev ga : G := FreeGroup.of 0
abbrev gb : G := FreeGroup.of 1

noncomputable instance instRigT : RigidCategory T :=
  CategoryTheory.BraidedCategory.rigidCategoryOfRightRigidCategory

def act (X : T) (g : G) : Module.End ℚ X.V := (Action.ρ X g).hom.hom

def lin {X Y : T} (f : X ⟶ Y) : X.V →ₗ[ℚ] Y.V := f.hom.hom.hom

lemma act_comm {X Y : T} (f : X ⟶ Y) (g : G) (x : X.V) :
    lin f (act X g x) = act Y g (lin f x) := by
  have := f.comm g
  exact congrArg (fun k => k.hom.hom x) this

lemma act_mul (X : T) (g g' : G) (x : X.V) : act X (g * g') x = act X g (act X g' x) := by
  unfold act; rw [map_mul]; rfl

lemma act_one (X : T) (x : X.V) : act X 1 x = x := by
  unfold act; rw [map_one]; rfl

lemma act_inv (X : T) (g : G) (x : X.V) : act X g⁻¹ (act X g x) = x := by
  rw [← act_mul, inv_mul_cancel, act_one]

def PP : ObjectProperty T := fun X => ∃ h e F : Module.End ℚ X.V, GoodWith (act X ga) (act X gb) h e F

lemma full {X Y : T} (f : X ⟶ Y) {hX eX FX : Module.End ℚ X.V} {hY eY FY : Module.End ℚ Y.V}
    (gX : GoodWith (act X ga) (act X gb) hX eX FX) (gY : GoodWith (act Y ga) (act Y gb) hY eY FY) :
    (∀ x, lin f (hX x) = hY (lin f x)) ∧ (∀ x, lin f (eX x) = eY (lin f x)) ∧
      (∀ x, lin f (FX x) = FY (lin f x)) := by
  have ch := L1 gX gY (lin f) (act_comm f ga)
  have ce : ∀ x, lin f (eX x) = eY (lin f x) := by
    refine L2 eX eY gX.2.2.2.1 gY.2.2.2.1 (lin f) ?_
    intro v; rw [← gX.2.2.2.2.1, ← gY.2.2.2.2.1]; exact act_comm f gb v
  refine ⟨ch, ce, ?_⟩
  exact L3 hX eX FX hY eY FY gX.1 gX.2.2.1 gX.2.1 gY.1 gY.2.2.1 gY.2.1 (lin f) ce ch

lemma exists_restr {K V : Type} [AddCommGroup K] [Module ℚ K] [AddCommGroup V] [Module ℚ V]
    (ι : K →ₗ[ℚ] V) (hι : Function.Injective ι) (x : Module.End ℚ V)
    (hx : ∀ k, x (ι k) ∈ LinearMap.range ι) : ∃ y : Module.End ℚ K, ∀ k, ι (y k) = x (ι k) := by
  refine ⟨(LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ
    (x ∘ₗ ι).codRestrict (LinearMap.range ι) hx, fun k => ?_⟩
  have h1 := congrArg Subtype.val ((LinearEquiv.ofInjective ι hι).apply_symm_apply
    ((x ∘ₗ ι).codRestrict (LinearMap.range ι) hx k))
  rw [LinearEquiv.ofInjective_apply] at h1
  simpa using h1

lemma exists_quot {V Q : Type} [AddCommGroup Q] [Module ℚ Q] [AddCommGroup V] [Module ℚ V]
    (π : V →ₗ[ℚ] Q) (hπ : Function.Surjective π) (x : Module.End ℚ V)
    (hx : ∀ v, π v = 0 → π (x v) = 0) : ∃ y : Module.End ℚ Q, ∀ v, π (x v) = y (π v) := by
  have hx' : LinearMap.ker π ≤ (LinearMap.ker π).comap x := fun v hv => hx v hv
  let e := LinearMap.quotKerEquivOfSurjective π hπ
  refine ⟨e.toLinearMap ∘ₗ (LinearMap.ker π).mapQ (LinearMap.ker π) x hx' ∘ₗ e.symm.toLinearMap,
    fun v => ?_⟩
  have h1 : e.symm (π v) = Submodule.Quotient.mk v := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h1,
    Submodule.mapQ_apply]
  rfl

lemma monoTransfer {K X : T} (ι : K.V →ₗ[ℚ] X.V) (hι : Function.Injective ι)
    (it : ∀ g k, ι (act K g k) = act X g (ι k)) {h e F : Module.End ℚ X.V}
    (gX : GoodWith (act X ga) (act X gb) h e F)
    (hh : ∀ k, h (ι k) ∈ LinearMap.range ι) (he : ∀ k, e (ι k) ∈ LinearMap.range ι)
    (hF : ∀ k, F (ι k) ∈ LinearMap.range ι) : PP K := by
  obtain ⟨hK, ihK⟩ := exists_restr ι hι h hh
  obtain ⟨eK, ieK⟩ := exists_restr ι hι e he
  obtain ⟨FK, iFK⟩ := exists_restr ι hι F hF
  exact ⟨hK, eK, FK, goodInj ι hι gX (it ga) (it gb) ihK ieK iFK⟩

lemma epiTransfer {X Q : T} (π : X.V →ₗ[ℚ] Q.V) (hπ : Function.Surjective π)
    (it : ∀ g k, π (act X g k) = act Q g (π k)) {h e F : Module.End ℚ X.V}
    (gX : GoodWith (act X ga) (act X gb) h e F)
    (hh : ∀ v, π v = 0 → π (h v) = 0) (he : ∀ v, π v = 0 → π (e v) = 0)
    (hF : ∀ v, π v = 0 → π (F v) = 0) : PP Q := by
  obtain ⟨hK, ihK⟩ := exists_quot π hπ h hh
  obtain ⟨eK, ieK⟩ := exists_quot π hπ e he
  obtain ⟨FK, iFK⟩ := exists_quot π hπ F hF
  exact ⟨hK, eK, FK, goodSurj π hπ gX (it ga) (it gb) ihK ieK iFK⟩

lemma PP_iso {X Y : T} (i : X ≅ Y) (hX : PP X) : PP Y := by
  obtain ⟨h, e, F, gX⟩ := hX
  have hinv : ∀ y, lin i.hom (lin i.inv y) = y := fun y => by
    exact congrArg (fun k => lin k y) i.inv_hom_id
  have hinv2 : ∀ x, lin i.inv (lin i.hom x) = x := fun x => by
    exact congrArg (fun k => lin k x) i.hom_inv_id
  have hsurj : ∀ v, v ∈ LinearMap.range (lin i.inv) := fun v => ⟨lin i.hom v, hinv2 v⟩
  exact monoTransfer (lin i.inv) (fun a b hab => by rw [← hinv a, hab, hinv b])
    (fun g k => act_comm i.inv g k) gX (fun _ => hsurj _) (fun _ => hsurj _) (fun _ => hsurj _)

noncomputable abbrev Fm : T ⥤ ModuleCat ℚ :=
  Action.forget (FGModuleCat ℚ) G ⋙ forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)

lemma lin_comp {X Y Z : T} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.V) : lin (f ≫ g) x = lin g (lin f x) :=
  rfl

lemma lin_zero {X Y : T} (x : X.V) : lin (0 : X ⟶ Y) x = 0 := rfl

lemma ker_lemma {X Y : T} (f : X ⟶ Y) (k : KernelFork f) (hk : IsLimit k) :
    Function.Injective (lin k.ι) ∧ ∀ x, lin f x = 0 → ∃ y, lin k.ι y = x := by
  let S := ShortComplex.mk k.ι f k.condition
  have hS : S.Exact := S.exact_of_f_is_kernel (hk.ofIsoLimit (Fork.isoForkOfι k))
  have hS' := hS.map Fm
  rw [ShortComplex.moduleCat_exact_iff] at hS'
  have hm : Mono k.ι := Fork.IsLimit.mono hk
  have hm' : Mono (Fm.map k.ι) := inferInstance
  rw [ModuleCat.mono_iff_injective] at hm'
  exact ⟨hm', fun x hx => hS' x hx⟩

lemma coker_lemma {X Y : T} (f : X ⟶ Y) (k : CokernelCofork f) (hk : IsColimit k) :
    Function.Surjective (lin k.π) ∧ ∀ y, lin k.π y = 0 → ∃ x, lin f x = y := by
  let S := ShortComplex.mk f k.π k.condition
  have hS : S.Exact := S.exact_of_g_is_cokernel (hk.ofIsoColimit (Cofork.isoCoforkOfπ k))
  have hS' := hS.map Fm
  rw [ShortComplex.moduleCat_exact_iff] at hS'
  have hm : Epi k.π := Cofork.IsColimit.epi hk
  have hm' : Epi (Fm.map k.π) := inferInstance
  rw [ModuleCat.epi_iff_surjective] at hm'
  exact ⟨hm', fun x hx => hS' x hx⟩

lemma PP_kernel {X Y : T} (f : X ⟶ Y) (k : KernelFork f) (hk : IsLimit k) (hX : PP X)
    (hY : PP Y) : PP k.pt := by
  obtain ⟨hx, ex, Fx, gX⟩ := hX
  obtain ⟨hy, ey, Fy, gY⟩ := hY
  obtain ⟨inj, hex⟩ := ker_lemma f k hk
  obtain ⟨ch, ce, cF⟩ := full f gX gY
  have hz : ∀ y, lin f (lin k.ι y) = 0 := fun y => by
    rw [← lin_comp, k.condition, lin_zero]
  refine monoTransfer (lin k.ι) inj (fun g x => act_comm k.ι g x) gX ?_ ?_ ?_
  · intro y; exact hex _ (by rw [ch, hz, map_zero])
  · intro y; exact hex _ (by rw [ce, hz, map_zero])
  · intro y; exact hex _ (by rw [cF, hz, map_zero])

lemma PP_coker {X Y : T} (f : X ⟶ Y) (k : CokernelCofork f) (hk : IsColimit k) (hX : PP X)
    (hY : PP Y) : PP k.pt := by
  obtain ⟨hx, ex, Fx, gX⟩ := hX
  obtain ⟨hy, ey, Fy, gY⟩ := hY
  obtain ⟨surj, hex⟩ := coker_lemma f k hk
  obtain ⟨ch, ce, cF⟩ := full f gX gY
  have hz : ∀ x, lin k.π (lin f x) = 0 := fun x => by
    rw [← lin_comp, k.condition, lin_zero]
  refine epiTransfer (lin k.π) surj (fun g x => act_comm k.π g x) gY ?_ ?_ ?_
  · intro v hv; obtain ⟨x, rfl⟩ := hex v hv; rw [← ch, hz]
  · intro v hv; obtain ⟨x, rfl⟩ := hex v hv; rw [← ce, hz]
  · intro v hv; obtain ⟨x, rfl⟩ := hex v hv; rw [← cF, hz]

lemma PP_zero {Z : T} (hZ : IsZero Z) : PP Z := by
  have hsub : Subsingleton Z.V := by
    constructor; intro x y
    have h1 : ∀ z : Z.V, z = 0 := fun z => by
      have := congrArg (fun k => lin k z) (hZ.eq_of_src (𝟙 _) 0)
      exact this
    rw [h1 x, h1 y]
  exact ⟨0, 0, 0, goodSub _ _⟩

lemma PP_unit : PP (𝟙_ T) := ⟨0, 0, 0, goodUnit⟩

lemma PP_tensor {X Y : T} (hX : PP X) (hY : PP Y) : PP (X ⊗ Y) := by
  obtain ⟨hx, ex, Fx, gX⟩ := hX
  obtain ⟨hy, ey, Fy, gY⟩ := hY
  exact ⟨_, _, _, goodTensor gX gY⟩

lemma mate_apply (X Y : FGModuleCat ℚ) (f : X ⟶ Y) (φ : Module.Dual ℚ Y) (x : X) :
    (show Module.Dual ℚ X from (fᘁ).hom.hom φ) x = φ (f.hom.hom x) := by
  have := rightAdjointMate_comp_evaluation f
  have h2 := congrArg (fun k => k.hom.hom (φ ⊗ₜ x)) this
  change (FGModuleCat.FGModuleCatEvaluation ℚ X).hom.hom ((fᘁ).hom.hom φ ⊗ₜ x) =
    (FGModuleCat.FGModuleCatEvaluation ℚ Y).hom.hom (φ ⊗ₜ f.hom.hom x) at h2
  rw [FGModuleCat.FGModuleCatEvaluation_apply] at h2
  exact h2.trans (FGModuleCat.FGModuleCatEvaluation_apply ℚ Y φ _)

lemma dual_act (X : T) (g : G) (φ : Module.Dual ℚ X.V) (x : X.V) :
    (show Module.Dual ℚ X.V from act (Xᘁ) g φ) x = φ (act X g⁻¹ x) := by
  unfold act
  rw [Action.rightDual_ρ]
  exact mate_apply _ _ _ φ x

lemma PP_dual {X : T} (hX : PP X) : PP (Xᘁ) := by
  obtain ⟨h, e, F, gX⟩ := hX
  exact ⟨_, _, _, goodDual gX (act X ga⁻¹) (act X gb⁻¹) (act_inv X ga) (act_inv X gb)
    (act Xᘁ ga) (act Xᘁ gb) (dual_act X ga) (dual_act X gb)⟩

lemma PP_lim {J : Type} [Finite J] {X : T} (D : Discrete J ⥤ T)
    (π : (Functor.const _).obj X ⟶ D) (hl : IsLimit (Cone.mk _ π)) (hD : ∀ j, PP (D.obj j)) :
    PP X := by
  have := Fintype.ofFinite J
  classical
  choose h e F g using hD
  let ι : X.V →ₗ[ℚ] (∀ j : J, (D.obj ⟨j⟩).V) := LinearMap.pi fun j => lin (π.app ⟨j⟩)
  have hlim := isLimitOfPreserves (Fm ⋙ forget (ModuleCat ℚ)) hl
  let E := Types.isLimitEquivSections hlim
  have inj : Function.Injective ι := by
    intro x y hxy
    apply E.injective
    apply Subtype.ext; funext j
    exact congrFun hxy j.as
  have surj : Function.Surjective ι := by
    intro y
    let sec : (D ⋙ Fm ⋙ forget (ModuleCat ℚ)).sections := ⟨fun j => y j.as, by
      intro j j' f
      have hjj : j = j' := Discrete.ext (Discrete.eq_of_hom f)
      subst hjj
      have : f = 𝟙 _ := Subsingleton.elim _ _
      subst this
      rw [CategoryTheory.Functor.map_id]
      first | rfl | simp | exact ConcreteCategory.id_apply _⟩
    refine ⟨E.symm sec, ?_⟩
    funext j
    have := congrArg (fun s => s.val ⟨j⟩) (E.apply_symm_apply sec)
    exact this
  have gPi := goodPi (fun j : J => act (D.obj ⟨j⟩) ga) (fun j : J => act (D.obj ⟨j⟩) gb)
    (fun j : J => h ⟨j⟩) (fun j : J => e ⟨j⟩) (fun j : J => F ⟨j⟩) (fun j => g ⟨j⟩)
  have it : ∀ (g' : G) x, ι (act X g' x) = LinearMap.piMap (fun j : J => act (D.obj ⟨j⟩) g') (ι x) :=
    fun g' x => funext fun j => act_comm (π.app ⟨j⟩) g' x
  have hr : ∀ v, v ∈ LinearMap.range ι := fun v => surj v
  obtain ⟨hK, ihK⟩ := exists_restr ι inj _ (fun _ => hr _)
  obtain ⟨eK, ieK⟩ := exists_restr ι inj _ (fun _ => hr _)
  obtain ⟨FK, iFK⟩ := exists_restr ι inj _ (fun _ => hr _)
  exact ⟨hK, eK, FK, goodInj ι inj gPi (it ga) (it gb) ihK ieK iFK⟩

lemma tann : OMA.S_mo_498029.IsTannakianSubcategory T PP := by
  refine ⟨⟨fun i hX => PP_iso i hX⟩, ?_, ?_, ?_, ?_, ?_, fun X hX => PP_dual hX,
    fun X hX => PP_dual hX⟩
  · obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := T)
    exact ⟨⟨Z, hZ, PP_zero hZ⟩⟩
  · exact ⟨fun J _ => ⟨fun X ⟨p⟩ => PP_lim p.diag p.π p.isLimit p.prop_diag_obj⟩⟩
  · exact ⟨by rintro _ ⟨f, k, hk, hf⟩; exact PP_kernel f k hk hf.1 hf.2⟩
  · exact ⟨by rintro _ ⟨f, k, hk, hf⟩; exact PP_coker f k hk hf.1 hf.2⟩
  · exact { prop_unit := PP_unit, prop_tensor := fun X Y hX hY => PP_tensor hX hY }

lemma lin_smul_id (c : ℚ) (x : (𝟙_ T).V) : lin (c • 𝟙 (𝟙_ T)) x = c • x := rfl

lemma neutral : OMA.S_mo_498029.IsNeutralTannakian ℚ T := by
  refine ⟨⟨?_, ?_⟩, Action.forget (FGModuleCat ℚ) G, inferInstance, ⟨inferInstance⟩,
    inferInstance, inferInstance, inferInstance, inferInstance⟩
  · intro c c' hcc
    have := congrArg (fun k => lin k (show (𝟙_ T).V from (1 : ℚ))) hcc
    simp only [lin_smul_id] at this
    simpa using this
  · intro φ
    refine ⟨lin φ (show (𝟙_ T).V from (1 : ℚ)), ?_⟩
    apply Action.Hom.ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change lin φ (show (𝟙_ T).V from (1 : ℚ)) • (1 : ℚ) = lin φ (show (𝟙_ T).V from (1 : ℚ))
    simp

def Mt : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 1/2]
def Mti : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 0; 0, 2]
def Mu : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
def Mui : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1; 0, 1]
def MH : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]
def ME : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
def MF : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
def gt : GL (Fin 2) ℚ := ⟨Mt, Mti, by simp [Mt, Mti, Matrix.one_fin_two],
  by simp [Mt, Mti, Matrix.one_fin_two]⟩
def gu : GL (Fin 2) ℚ := ⟨Mu, Mui, by simp [Mu, Mui, Matrix.one_fin_two],
  by simp [Mu, Mui, Matrix.one_fin_two]⟩
noncomputable def ρstd : Representation ℚ G (Fin 2 → ℚ) :=
  (Units.coeHom _).comp ((Units.map (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 2)).toMonoidHom).comp
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then gt else gu)))
noncomputable def twoU : (Module.End ℚ ℚ)ˣ :=
  ⟨(2:ℚ) • 1, (1/2:ℚ) • 1, by ext; norm_num, by ext; norm_num⟩
noncomputable def ρL : Representation ℚ G ℚ :=
  (Units.coeHom _).comp (FreeGroup.lift (fun i : Fin 2 => if i = 0 then twoU else 1))
noncomputable def std : T := FDRep.of ρstd
noncomputable def Lo : T := FDRep.of ρL

lemma act_std_a : act std ga = Matrix.toLinAlgEquiv' Mt := by
  change ρstd (FreeGroup.of 0) = _; simp [ρstd, gt]
lemma act_std_b : act std gb = Matrix.toLinAlgEquiv' Mu := by
  change ρstd (FreeGroup.of 1) = _; simp [ρstd, gu]
lemma act_L_a : act Lo ga = (2:ℚ) • 1 := by
  change ρL (FreeGroup.of 0) = _; simp [ρL, twoU]; try rfl
lemma act_L_b : act Lo gb = 1 := by
  change ρL (FreeGroup.of 1) = _; simp [ρL]; try rfl

lemma m1 : MH = ME * MF - MF * ME := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MH, ME, MF, Matrix.mul_apply, Fin.sum_univ_two]
lemma m2 : MH * ME - ME * MH = (2:ℚ) • ME := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MH, ME, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num
lemma m3 : MH * MF - MF * MH = -((2:ℚ) • MF) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [MH, MF, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num
lemma m4 : ME ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ME, sq, Matrix.mul_apply, Fin.sum_univ_two]
lemma m5 : Mu = 1 + ME := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mu, ME, Matrix.one_apply]

abbrev φM : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] Module.End ℚ (Fin 2 → ℚ) := Matrix.toLinAlgEquiv'

lemma goodStd : GoodWith (φM Mt) (φM Mu) (φM MH) (φM ME) (φM MF) := by
  have hE2 : (φM ME) ^ 2 = 0 := by rw [← map_pow, m4, map_zero]
  refine ⟨?_, ?_, ?_, ⟨2, hE2⟩, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_sub, ← m1]
  · rw [two_mul_smul, ← map_mul, ← map_mul, ← map_sub, m2, map_smul]
  · rw [two_mul_smul, ← map_mul, ← map_mul, ← map_sub, m3, map_neg, map_smul]
  · rw [IsNilpotent.exp_eq_sum hE2, m5, map_add, map_one]
    simp [Finset.sum_range_succ]
  · apply AB_of_Wint
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hx]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (1 : ℤ) ⟨?_, ?_⟩))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (-1 : ℤ) ⟨?_, ?_⟩))
    · ext i; fin_cases i <;> simp [MH, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [Mt, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [MH, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> simp [Mt, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

lemma PP_std : PP std := by
  refine ⟨φM MH, φM ME, φM MF, ?_⟩
  rw [act_std_a, act_std_b]
  exact goodStd

lemma not_good_Q (u h e F : Module.End ℚ ℚ) : ¬ GoodWith ((2:ℚ) • 1) u h e F := by
  intro g
  obtain ⟨g1, -, -, -, -, -, g7⟩ := g
  have hcomm : e * F = F * e := by
    apply LinearMap.ext_ring
    rw [Module.End.mul_apply, Module.End.mul_apply]
    have h1 : F (1 : ℚ) = F 1 • (1 : ℚ) := by rw [smul_eq_mul, mul_one]
    have h2 : e (1 : ℚ) = e 1 • (1 : ℚ) := by rw [smul_eq_mul, mul_one]
    rw [h1, map_smul, h2, map_smul]
    simp only [smul_eq_mul, mul_one]
    ring
  have h0 : h = 0 := by rw [g1, hcomm, sub_self]
  obtain ⟨n, hn, ht⟩ := g7 0 (1 : ℚ) (by rw [h0, LinearMap.zero_apply, zero_smul]) one_ne_zero
  have hn0 : n = 0 := by exact_mod_cast hn.symm
  subst hn0
  norm_num at ht

lemma not_PP_L : ¬ PP Lo := by
  rintro ⟨h, e, F, g⟩
  rw [act_L_a] at g
  exact not_good_Q _ h e F g

noncomputable def ι0 : ℚ →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) (Pi.single 0 1)

lemma ι0_apply (x : ℚ) : ι0 x = ![x, 0] := by
  ext j; fin_cases j <;> simp [ι0, LinearMap.toSpanSingleton_apply]

lemma ρL_inv (g : G) (x : ℚ) : ρL g (ρL g⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

lemma ρstd_inv (g : G) (x : Fin 2 → ℚ) : ρstd g⁻¹ (ρstd g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma ι0_key' : ∀ (g : G) (x : ℚ), ι0 (ρL g x) = ρstd g (ι0 x) := by
  intro g
  induction g using FreeGroup.induction_on with
  | C1 => intro x; rw [map_one, map_one]; rfl
  | of i =>
    intro x
    fin_cases i
    · have h1 : ρL (FreeGroup.of 0) = (2:ℚ) • 1 := by simp [ρL, twoU]; try rfl
      have h2 : ρstd (FreeGroup.of 0) = φM Mt := by simp [ρstd, gt]
      simp only [Fin.zero_eta, Fin.isValue]
      rw [h1, h2, ι0_apply, ι0_apply]
      ext j; fin_cases j <;> simp [Mt, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have h1 : ρL (FreeGroup.of 1) = 1 := by simp [ρL]; try rfl
      have h2 : ρstd (FreeGroup.of 1) = φM Mu := by simp [ρstd, gu]
      simp only [Fin.mk_one, Fin.isValue]
      rw [h1, h2, ι0_apply, ι0_apply]
      ext j; fin_cases j <;> simp [Mu, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | inv_of i ih =>
    intro x
    conv_rhs => rw [← ρL_inv (FreeGroup.of i) x, ih, ρstd_inv]
  | mul a b iha ihb =>
    intro x; rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, iha, ihb]

noncomputable def iL : Lo ⟶ std where
  hom := InducedCategory.homMk (ModuleCat.ofHom ι0)
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ι0_key' g x

lemma iL_mono : Mono iL := by
  apply Functor.mono_of_mono_map Fm
  rw [ModuleCat.mono_iff_injective]
  intro (x : ℚ) (y : ℚ) hxy
  change ι0 x = ι0 y at hxy
  have := congrFun hxy 0
  rw [ι0_apply, ι0_apply] at this
  have h2 : x = y := by simpa using this
  exact h2

end OMA.Aux498029

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498029.main) := by
  intro H
  exact OMA.Aux498029.not_PP_L (H ℚ OMA.Aux498029.T OMA.Aux498029.neutral OMA.Aux498029.PP
    OMA.Aux498029.tann OMA.Aux498029.iL (𝟙 _) OMA.Aux498029.iL_mono inferInstance
    OMA.Aux498029.PP_std)
