import OMAReductions.R_mo_241672_R1
open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup OMA.S_mo_241672 Filter
open scoped Manifold MatrixGroups ModularForm Topology
namespace OMA.H2Lemmas

theorem expansion_unique {N : ℕ} (hN : 0 < N) {f : ℍ → ℂ} {a b : ℤ → ℂ}
    (ha : HasExpansion N f a) (hb : HasExpansion N f b) : a = b := by
  funext j
  have hb' : HasExpansion N (f ∣[(0:ℤ)] (ModularGroup.T ^ (0:ℤ))) b := by
    simpa [SlashAction.slash_one] using hb
  have := OMA.R_mo_241672_R1.translation_case N 0 0 hN f a b ha hb' j
  simpa using this.symm

theorem diagonal_product {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.property
  have hz := congrArg (fun x : ℤ => (x : ZMod N)) hd
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, Gamma0_mem.mp hγ,
    mul_zero, sub_zero] using hz

end OMA.H2Lemmas

noncomputable section
namespace Diamond

open Finset in
theorem integral_diagonal {ι V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Infinite ι] [DecidableEq ι] (v : ι → V) (L : ι → V →ₗ[ℂ] ℂ) (d : ι → ℕ) (x : ℂ)
    (h : ∀ i j, IsIntegral ℤ (L i (v j) - if i = j then (d i : ℂ) * x else 0))
    (hd : ∀ i, 0 < d i) (m : ℕ) (hm : ∀ i, (d i).Coprime m) :
    ∃ D : ℕ, 0 < D ∧ D.Coprime m ∧ IsIntegral ℤ ((D : ℂ) * x) := by
  classical
  obtain ⟨s,c,hc,i,hi,hci⟩ := not_linearIndependent_iff.mp
    (show ¬LinearIndependent ℂ v from fun hl => not_finite_iff_infinite.mpr inferInstance hl.finite)
  let D := ∏ j ∈ s, d j
  refine ⟨D, prod_pos fun j _ => hd j, Nat.coprime_prod_left_iff.mpr fun j _ => hm j, ?_⟩
  let R := integralClosure ℤ ℂ
  let M := Submodule.span R (c '' ↑s)
  have mem (j) (hj : j ∈ s) : c j ∈ M := Submodule.subset_span ⟨j,hj,rfl⟩
  apply isIntegral_trans (A := R)
  refine isIntegral_of_smul_mem_submodule M (fun he => hci (by
    simpa [he] using mem i hi)) (Submodule.fg_span (s.finite_toSet.image c)) _ ?_
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact M.add_mem ha hb
  | smul a b _ hb => rw [smul_comm]; exact M.smul_mem a hb
  | mem z hz =>
    obtain ⟨j,hj,rfl⟩ := hz
    change j ∈ s at hj
    have ht : (∑ l ∈ s, (L j (v l) - if j = l then (d j : ℂ) * x else 0) * c l) ∈ M :=
      M.sum_mem fun l hl => M.smul_mem (⟨_,h j l⟩ : R) (mem l hl)
    have he := congrArg (L j) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
    simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, if_pos hj] at ht
    simp_rw [mul_comm (L j _)] at ht
    rw [he, zero_sub, M.neg_mem_iff] at ht
    obtain ⟨t,ht'⟩ := show d j ∣ D from dvd_prod_of_mem d hj
    rw [smul_eq_mul, ht', Nat.cast_mul, mul_comm (d j : ℂ), mul_assoc, mul_assoc (t : ℂ)]
    rw [mul_assoc] at ht
    exact M.smul_mem (⟨_,isIntegral_natCast t⟩ : R) ht


theorem prime_diagonal {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N u n w : ℕ} (hN : N ≠ 0) (hu : u.Coprime N)
    (x : ℂ) (L : ℕ → V →ₗ[ℂ] ℂ)
    (hv : ∀ p : ℕ, p.Prime → p ≡ u [MOD N] → n < p → ∃ v : V,
      ∀ r : ℕ, r.Prime → n < r →
        IsIntegral ℤ (L r v - if r = p then (p : ℂ)^w * x else 0)) :
    IsIntegral ℤ x := by
  classical
  have aux (m : ℕ) (hm : 0 < m) :
      ∃ D : ℕ, 0 < D ∧ D.Coprime m ∧ IsIntegral ℤ ((D : ℂ) * x) := by
    let S := {p : ℕ | (p.Prime ∧ p ≡ u [MOD N]) ∧ max m n < p}
    have hS : S.Infinite := Nat.frequently_atTop_iff_infinite.mp
      ((Nat.frequently_atTop_prime_and_modEq hN hu).and_eventually (eventually_gt_atTop _))
    letI := hS.to_subtype
    have hlt (p : S) := lt_of_le_of_lt (le_max_right m n) p.property.2
    choose v hv' using fun p : S => hv p p.property.1.1 p.property.1.2 (hlt p)
    refine integral_diagonal v (fun p => L p) (fun p => p.val ^ w) x ?_
      (fun p => pow_pos p.property.1.1.pos w) m ?_
    · intro i j
      have := hv' j i i.property.1.1 (hlt i)
      by_cases he : i = j
      · subst i; simpa using this
      · simpa [he, show i.val ≠ j.val from fun h => he (Subtype.ext h)] using this
    · intro i
      exact Nat.Coprime.pow_left _ (i.property.1.1.coprime_iff_not_dvd.mpr
        (fun h => (not_le.mpr (lt_of_le_of_lt (le_max_left m n) i.property.2)) (Nat.le_of_dvd hm h)))
  obtain ⟨d,hd,_,hdx⟩ := aux 1 one_pos
  obtain ⟨e,_,he,hex⟩ := aux d hd
  obtain ⟨a,b,hab⟩ := he.isCoprime
  have h' : (a : ℂ) * e + b * d = 1 := by exact_mod_cast hab
  convert! ((isIntegral_intCast a).mul hex).add ((isIntegral_intCast b).mul hdx) using 1
  rw [← mul_assoc, ← mul_assoc, ← add_mul, h', one_mul]


def ev {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} (z : ℍ) : ModularForm Γ k →ₗ[ℂ] ℂ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem determine (k : ℤ) : ∃ s : Finset ℍ, ∀ f : ModularForm 𝒮ℒ k,
    (∀ z ∈ s, f z = 0) → f = 0 := by
  classical
  let K (s : Finset ℍ) : Submodule ℂ (ModularForm 𝒮ℒ k) :=
    ⨅ z ∈ s, LinearMap.ker (ev z)
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := wellFounded_lt.has_min (Set.range K) (Set.range_nonempty _)
  refine ⟨s,fun f hf => ?_⟩
  have hf' : f ∈ K s := by simpa [K,Submodule.mem_iInf,ev] using hf
  ext z
  have hle : K (insert z s) ≤ K s := by
    exact le_iInf₂ fun i hi => iInf₂_le i (Finset.mem_insert_of_mem hi)
  have he := le_of_eq (eq_of_le_of_not_lt hle (hs _ ⟨_,rfl⟩)).symm
  have h := he hf'
  simp [K,Submodule.mem_iInf,ev] at h
  exact h.1

theorem finite_forms (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne] (k : ℤ) :
    FiniteDimensional ℂ (ModularForm Γ k) := by
  classical
  obtain ⟨s,hs⟩ := determine (k * Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  apply Module.Finite.of_injective (LinearMap.pi fun i : s => ev (Γ := Γ) (k := k) i.val)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply DFunLike.coe_injective
  rw [FunLike.coe_zero, ← ModularForm.norm_eq_zero_iff 𝒮ℒ]
  apply hs
  intro z hz
  letI := Fintype.ofFinite (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)
  rw [ModularForm.coe_norm, Finset.prod_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (⟦(1 : 𝒮ℒ)⟧ : 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ))
  have hh : f z = 0 := congrFun hf ⟨z,hz⟩
  simpa [SlashAction.slash_one] using hh


open Function.Periodic (qParam)
variable {N p : ℕ}
def Exp (N : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ) :=
  ∀ᶠ (z : ℍ) in atImInfty, HasSum (fun n : ℕ => a n * qParam N z ^ n) (f z)

def sparse (p : ℕ) (a : ℕ → ℂ) (m : ℕ) := if p ∣ m then a (m / p) else 0

lemma sparse_sum {a : ℕ → ℂ} {v q : ℂ} (hp : 0 < p)
    (h : HasSum (fun n => a n * (q ^ p) ^ n) v) :
    HasSum (fun n => sparse p a n * q ^ n) v := by
  apply (Function.Injective.hasSum_iff (g := fun n => p * n)
    (fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he) ?_).mp
  · simpa [Function.comp_def,sparse,Nat.mul_div_cancel_left _ hp,pow_mul] using h
  · intro m hm
    simp [sparse,show ¬p ∣ m from fun ⟨t,ht⟩ => hm ⟨t,ht.symm⟩]

lemma qscale (hp : 0 < p) (z : ℍ) : qParam N z = qParam (↑(p*N : ℕ)) z ^ p := by
  rw [Function.Periodic.qParam,Function.Periodic.qParam,← Complex.exp_nat_mul]
  push_cast
  congr 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp


lemma Exp.toExpansion {f : ℍ → ℂ} {a : ℕ → ℂ} (h : Exp N f a) :
    HasExpansion N f (fun j => if j < 0 then 0 else a j.toNat) := by
  obtain ⟨Y,hY⟩ := (atImInfty_mem _).mp h
  refine ⟨0,Y,fun j hj => by simp_all,fun z hz => ?_⟩
  apply (show HasSum (fun n : ℕ => a n * qParam N z ^ n) (f z) from hY z hz.le).congr_fun
  intro n
  simp [Function.Periodic.qParam,← Complex.exp_nat_mul,not_lt.mpr (Int.natCast_nonneg n)]
  <;> ring_nf <;> simp

lemma Exp.unique {f : ℍ → ℂ} {a b : ℕ → ℂ} (ha : Exp N f a) (hb : Exp N f b)
    (hN : 0 < N) (n : ℕ) : a n = b n := by
  have he := OMA.H2Lemmas.expansion_unique hN ha.toExpansion hb.toExpansion
  simpa [not_lt.mpr (Int.natCast_nonneg n)] using congrFun he (n : ℤ)

lemma npos (N : ℕ) [NeZero N] : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)

lemma period (N : ℕ) : (N : ℝ) ∈ (level N).strictPeriods := by
  change (N : ℝ) ∈ ((Gamma N).map (mapGL ℝ)).strictPeriods
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

lemma Exp.widen {f : ℍ → ℂ} {a : ℕ → ℂ} (h : Exp N f a) (hp : 0 < p) :
    Exp (p*N) f (sparse p a) := by
  filter_upwards [h] with z hz
  rw [qscale hp z] at hz
  exact sparse_sum hp hz

lemma phase (hp : 0 < p) (m n : ℕ) : qParam p (m : ℂ) ^ (p*n) = 1 := by
  rw [Function.Periodic.qParam,← Complex.exp_nat_mul]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  convert! Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) * n) using 2
  push_cast
  field_simp
  <;> ring


abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def tri (N p : ℕ) : Option (ZMod p) → Mat
  | none => !![p,0;0,1]
  | some i => !![1,(N : ℤ) * i.val;0,p]

variable {p N : ℕ}
lemma tri_det (i : Option (ZMod p)) : (tri N p i).det = p := by
  cases i <;> simp [tri,Matrix.det_fin_two]

lemma factor [Fact p.Prime] (hn : (N : ZMod p) ≠ 0) (A : Mat) (ha : A.det = p) :
    ∃ i : Option (ZMod p), ∃ B : SL(2, ℤ), A = B.val * tri N p i := by
  have finish (i : Option (ZMod p)) (B : Mat) (he : A = B * tri N p i) :
      ∃ i : Option (ZMod p), ∃ B : SL(2, ℤ), A = B.val * tri N p i := by
    rw [he,Matrix.det_mul,tri_det] at ha
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    exact ⟨i,⟨B,mul_right_cancel₀ hp (ha.trans (one_mul _).symm)⟩,he⟩
  by_cases hz : ∀ r, (A r 0 : ZMod p) = 0
  · choose c hc using fun r => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (hz r)
    apply finish none (Matrix.of fun r j => if j = 0 then c r else A r 1)
    ext r j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,tri,hc,mul_comm]
  push Not at hz
  obtain ⟨r,hr⟩ := hz
  let i := (A r 1 : ZMod p) / (A r 0 * (N : ZMod p))
  have hdet : (A 0 0 : ZMod p) * A 1 1 - A 0 1 * A 1 0 = 0 := by
    rw [Matrix.det_fin_two] at ha
    simpa using congrArg (fun a : ℤ => (a : ZMod p)) ha
  have hd (s) : (p : ℤ) ∣ A s 1 - A s 0 * (N * (i.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [i]
    field_simp
    fin_cases r <;> fin_cases s <;> simp <;> first | linear_combination hdet | linear_combination -hdet | ring
  choose c hc using hd
  apply finish (some i) (Matrix.of fun s j => if j = 0 then A s 0 else c s)
  ext s j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,tri]
  simpa [sub_eq_iff_eq_add',mul_comm,add_comm] using hc s


lemma tri_unique [Fact p.Prime] (hn : (N : ZMod p) ≠ 0)
    {i j : Option (ZMod p)} {g : SL(2, ℤ)} (he : tri N p i = g.val * tri N p j) :
    i = j := by
  have h (r s : Fin 2) := congrArg (fun A : Mat => (A r s : ZMod p)) he
  cases i <;> cases j
  · rfl
  · have a := h 0 0
    have b := h 1 0
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at a b
    have hd := congrArg (fun t : ℤ => (t : ZMod p)) g.property
    rw [Matrix.det_fin_two] at hd
    simp [← a, ← b] at hd
  · have a := h 0 0
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at a
  · have a := h 0 0
    have b := h 0 1
    simp [tri, Matrix.mul_apply, Fin.sum_univ_two] at a b
    rw [← a, one_mul] at b
    exact congrArg some (mul_left_cancel₀ hn b)


def twist (γ : SL(2, ℤ)) : Option (ZMod p) → SL(2, ℤ)
  | none => γ
  | some _ => 1

def rep (N : ℕ) (γ : SL(2, ℤ)) (i : Option (ZMod p)) :=
  (twist γ i).val * tri N p i

lemma rep_factor [Fact p.Prime] (hn : (N : ZMod p) ≠ 0)
    (γ g : SL(2, ℤ)) (i : Option (ZMod p)) :
    ∃ j : Option (ZMod p), ∃ b : SL(2, ℤ), rep N γ i * g.val = b.val * rep N γ j := by
  obtain ⟨j,c,hc⟩ := factor hn (rep N γ i * g.val) (by simp [rep,Matrix.det_mul,tri_det])
  refine ⟨j,c * (twist γ j)⁻¹, ?_⟩
  rw [hc,rep,← mul_assoc,← coe_mul, inv_mul_cancel_right]

lemma rep_perm [Fact p.Prime] (hn : (N : ZMod p) ≠ 0)
    (γ g : SL(2, ℤ)) :
    ∃ e : Equiv.Perm (Option (ZMod p)), ∃ b : Option (ZMod p) → SL(2, ℤ),
      ∀ i, rep N γ i * g.val = (b i).val * rep N γ (e i) := by
  choose j b hb using rep_factor hn γ g
  have hj : Function.Injective j := by
    intro i l hil
    have h : rep N γ i = (b i * (b l)⁻¹).val * rep N γ l := by
      have h₁ := hb i
      rw [hil] at h₁
      calc
        _ = rep N γ i * g.val * (g⁻¹).val := by rw [mul_assoc,← coe_mul,mul_inv_cancel,coe_one,mul_one]
        _ = _ := by
          rw [h₁]
          have he : (b i).val * rep N γ (j l) = (b i * (b l)⁻¹).val * (rep N γ l * g.val) := by
            rw [hb,← mul_assoc,← coe_mul, inv_mul_cancel_right]
          rw [he,mul_assoc,mul_assoc,← coe_mul,mul_inv_cancel,coe_one,mul_one]
    apply tri_unique hn (g := (twist γ i)⁻¹ * (b i * (b l)⁻¹) * twist γ l)
    unfold rep at h
    rw [coe_mul,coe_mul, mul_assoc, mul_assoc, ← h,
      ← mul_assoc,← coe_mul,inv_mul_cancel,coe_one,one_mul]
  exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj),b,hb⟩


def red (N : ℕ) : Mat →+* Matrix (Fin 2) (Fin 2) (ZMod N) := (Int.castRingHom _).mapMatrix

lemma red_level {g : SL(2, ℤ)} : g ∈ Gamma N ↔ red N g.val = 1 := by
  rw [Gamma_mem,← Matrix.ext_iff]
  simp [red, Fin.forall_fin_two,and_assoc,Matrix.one_apply]

structure Good (N p : ℕ) (γ : SL(2, ℤ)) : Prop where
  hn : (N : ZMod p) ≠ 0
  h00 : (γ 0 0 : ZMod N) * p = 1
  h01 : (γ 0 1 : ZMod N) = 0
  h10 : (γ 1 0 : ZMod N) = 0
  h11 : (γ 1 1 : ZMod N) = p

variable {γ : SL(2, ℤ)}
lemma Good.red_rep (h : Good N p γ) (i : Option (ZMod p)) :
    red N (rep N γ i) = !![1,0;0,(p : ZMod N)] := by
  ext r s
  cases i <;> fin_cases r <;> fin_cases s <;>
    simp [red,rep,twist,tri,Matrix.mul_apply,Fin.sum_univ_two,h.h01,h.h10,h.h11,h.h00]

lemma Good.level (h : Good N p γ)
    {g b : SL(2, ℤ)} (hg : g ∈ Gamma N) {i j : Option (ZMod p)}
    (he : rep N γ i * g.val = b.val * rep N γ j) : b ∈ Gamma N := by
  have hu : IsUnit !![(1 : ZMod N),0;0,(p : ZMod N)] := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two]
    simpa using (show IsUnit (p : ZMod N) from ⟨⟨_,_,(mul_comm _ _).trans h.h00,h.h00⟩,rfl⟩)
  have hr := congrArg (red N) he
  rw [map_mul,map_mul,h.red_rep,h.red_rep,red_level.mp hg,mul_one] at hr
  apply red_level.mpr
  exact hu.mul_left_inj.mp (hr.symm.trans (one_mul _).symm)


variable [Fact p.Prime]

def U (N : ℕ) (i : Option (ZMod p)) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix (tri N p i))
    (by rw [← RingHom.map_det,tri_det]; simpa using (Fact.out : p.Prime).ne_zero)

lemma Udet (i : Option (ZMod p)) : (U N i).det.val = p := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change ((Int.castRingHom ℝ).mapMatrix (tri N p i)).det = _
  rw [← RingHom.map_det,tri_det]
  simp

def R (N : ℕ) (γ : SL(2, ℤ)) (i : Option (ZMod p)) :=
  mapGL ℝ (twist γ i) * U N i

lemma Rval (i : Option (ZMod p)) :
    (R N γ i).val = (Int.castRingHom ℝ).mapMatrix (rep N γ i) := by
  rw [rep,map_mul]
  rfl

lemma Rmul {i j : Option (ZMod p)} {g b : SL(2, ℤ)}
    (he : rep N γ i * g.val = b.val * rep N γ j) :
    R N γ i * mapGL ℝ g = mapGL ℝ b * R N γ j := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,Rval,Rval]
  simpa only [map_mul] using! congrArg (Int.castRingHom ℝ).mapMatrix he

instance arithLevel [NeZero N] : (level N).IsArithmetic := by unfold level; infer_instance
instance detLevel : (level N).HasDetOne := by unfold level; infer_instance

variable {k : ℤ}


def hecke [NeZero N] (h : Good N p γ) (f : ModularForm (level N) k) :
    ModularForm (level N) k where
  toFun := ∑ i : Option (ZMod p), (f : ℍ → ℂ) ∣[k] R N γ i
  slash_action_eq' := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨e,b,hb⟩ := rep_perm h.hn γ g
    rw [SlashAction.sum_slash]
    refine Eq.trans ?_ (Equiv.sum_comp e _)
    apply Finset.sum_congr rfl
    intro i _
    have hbi : mapGL ℝ (b i) ∈ level N := ⟨_,h.level hg (hb i),rfl⟩
    rw [← SlashAction.slash_mul,Rmul (hb i),SlashAction.slash_mul,
      SlashInvariantForm.slash_action_eqn f _ hbi]
  holo' := .sum fun i _ => f.holo'.slash _ _
  bdd_at_cusps' := by
    intro c hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)).mpr
    intro g _
    rw [IsBoundedAtImInfty, BoundedAtFilter, SlashAction.sum_slash, Finset.sum_fn]
    apply Asymptotics.IsBigO.fun_sum
    intro i _
    obtain ⟨j,b,hb⟩ := rep_factor h.hn γ g i
    change IsBoundedAtImInfty (((f : ℍ → ℂ) ∣[k] R N γ i) ∣[k] mapGL ℝ g)
    rw [← SlashAction.slash_mul,Rmul hb,R,← mul_assoc,← map_mul, SlashAction.slash_mul]
    apply IsBoundedAtImInfty.slash k _ (ModularFormClass.bdd_at_infty_slash f (b * twist γ j))
    cases j <;> simp [U,tri]


lemma hecke_eval [NeZero N] (h : Good N p γ) (w : ℕ) (f : ModularForm (level N) (w : ℤ))
    (z : ℍ) :
    ((p : ℂ) • hecke h f) z =
      (p : ℂ)^w * ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) (U N (none : Option (ZMod p)) • z) +
      ∑ i : ZMod p, f (U N (some i) • z) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  change (p : ℂ) * ((∑ i : Option (ZMod p), (f : ℍ → ℂ) ∣[(w : ℤ)] R N γ i) z) = _
  rw [Finset.sum_apply,Fintype.sum_option,mul_add,Finset.mul_sum]
  congr 1
  · rw [R, SlashAction.slash_mul, ModularForm.slash_apply]
    have hd : denom (U N (none : Option (ZMod p))) z = 1 := by simp [denom,U,tri]
    simp [σ,-Matrix.GeneralLinearGroup.val_det_apply,Udet,hp,abs_of_pos,hd,twist,zpow_sub₀ hp']
    change (p : ℂ) * (((f : ℍ → ℂ) ∣[(w : ℤ)] γ) _ * _) = _
    field_simp
  · apply Finset.sum_congr rfl
    intro i _
    have hd : denom (U N (some i)) z = p := by simp [denom,U,tri]
    rw [R, SlashAction.slash_mul, ModularForm.slash_apply]
    simp [σ,-Matrix.GeneralLinearGroup.val_det_apply,Udet,hp,abs_of_pos,hd,twist,zpow_sub₀ hp',SlashAction.slash_one]
    field_simp



lemma up (z : ℍ) :
    qParam N ↑(U N (none : Option (ZMod p)) • z) = qParam (↑(p*N : ℕ)) z ^ (p*p : ℕ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [coe_smul_of_det_pos (by rw [Udet]; exact hp),Function.Periodic.qParam,
    Function.Periodic.qParam,← Complex.exp_nat_mul]
  simp [num,denom,U,tri,-ZMod.natCast_val]
  congr 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  <;> ring
lemma down [NeZero N] (z : ℍ) (i : ZMod p) :
    qParam N ↑(U N (some i) • z) = qParam p i.val * qParam (↑(p*N : ℕ)) z := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [coe_smul_of_det_pos (by rw [Udet]; exact hp),Function.Periodic.qParam,
    Function.Periodic.qParam,Function.Periodic.qParam,← Complex.exp_add]
  simp [num,denom,U,tri,-ZMod.natCast_val]
  congr 1
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  <;> ring


lemma hecke_sum [NeZero N] (h : Good N p γ) (w : ℕ) (f : ModularForm (level N) (w : ℤ))
    {a b : ℕ → ℂ} (ha : Exp N f a) (hb : Exp N ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) b) :
    Exp (p*N) ((p : ℂ) • hecke h f : ModularForm (level N) _) (fun m =>
      (p : ℂ)^w * sparse (p*p) b m + ∑ i : ZMod p, a m * qParam p (i.val : ℂ) ^ m) := by
  have ht (i : Option (ZMod p)) : Tendsto (fun z : ℍ => U N i • z) atImInfty atImInfty :=
    tendsto_smul_atImInfty (by cases i <;> simp [U,tri])
  have hA := eventually_all.mpr fun i : ZMod p => (ht (some i)).eventually ha
  filter_upwards [(ht none).eventually hb,hA] with z hz hA
  rw [hecke_eval]
  simp only [up] at hz
  have hp := (Fact.out : p.Prime).pos
  have hf (i : ZMod p) (_ : i ∈ Finset.univ) :
      HasSum (fun m => a m * qParam p (i.val : ℂ) ^ m * qParam (↑(p*N : ℕ)) z ^ m)
        (f (U N (some i) • z)) := by
    simpa only [down,mul_pow,mul_assoc] using hA i
  simpa only [add_mul,mul_assoc,Finset.sum_mul] using
    ((sparse_sum (Nat.mul_pos hp hp) hz).mul_left ((p : ℂ)^w)).add (hasSum_sum hf)


def coeffL [NeZero N] (k : ℤ) (m : ℕ) : ModularForm (level N) k →ₗ[ℂ] ℂ where
  toFun f := (qExpansion N f).coeff m
  map_add' f g := by
    simp only [FunLike.coe_add,ModularForm.qExpansion_add (npos N) (period N),map_add]
  map_smul' c f := by
    simp [ModularForm.qExpansion_smul (npos N) (period N)]

lemma sparse_diag {r n : ℕ} (hp : p.Prime) (hr : r.Prime) (hn : 0 < n) (hl : n < p)
    (b : ℕ → ℂ) :
    sparse (p*p) b (p*(r*n)) = if r = p then b n else 0 := by
  by_cases he : r = p
  · subst r
    simp [sparse,← mul_assoc,Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hp.pos)]
  · have hnd : ¬p ∣ r*n := fun h => (hp.dvd_mul.mp h).elim
      (fun h => he ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)
      (fun h => (not_le.mpr hl) (Nat.le_of_dvd hn h))
    simp [sparse,Nat.mul_dvd_mul_iff_left hp.pos,hnd,he]


lemma hecke_coeff [NeZero N] (h : Good N p γ) (w : ℕ) (f : ModularForm (level N) (w : ℤ))
    {a b : ℕ → ℂ} (ha : Exp N f a) (hb : Exp N ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) b)
    (hai : ∀ n, IsIntegral ℤ (a n)) {r n : ℕ} (hr : r.Prime) (hn : 0 < n) (hl : n < p) :
    IsIntegral ℤ (coeffL (w : ℤ) (r*n) ((p : ℂ) • hecke h f) -
      if r = p then (p : ℂ)^w * b n else 0) := by
  have hp : p.Prime := Fact.out
  let F := (p : ℂ) • hecke h f
  have he : Exp N F (fun i => (qExpansion N F).coeff i) :=
    Eventually.of_forall (ModularForm.hasSum_qExpansion F (npos N) (period N))
  have ht := (he.widen hp.pos).unique (hecke_sum h w f ha hb) (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero (NeZero.ne N))) (p*(r*n))
  rw [sparse_diag hp hr hn hl] at ht
  simp only [sparse, dvd_mul_right, if_true,Nat.mul_div_cancel_left _ hp.pos,
    phase hp.pos,mul_one,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
    mul_ite,mul_zero] at ht
  change IsIntegral ℤ ((qExpansion N F).coeff (r*n) - _)
  rw [ht,add_sub_cancel_left]
  exact (isIntegral_natCast p).mul (hai _)


theorem holomorphic [NeZero N] (hγ : γ ∈ Gamma0 N) (h01 : (γ 0 1 : ZMod N) = 0)
    (w : ℕ) (f : ModularForm (level N) (w : ℤ)) {a b : ℕ → ℂ} (ha : Exp N f a)
    (hb : Exp N ((f : ℍ → ℂ) ∣[(w : ℤ)] γ) b) (hai : ∀ n, IsIntegral ℤ (a n))
    (n : ℕ) (hn : 0 < n) : IsIntegral ℤ (b n) := by
  let u := (γ 1 1 : ZMod N).val
  have hu : (u : ZMod N) = γ 1 1 := ZMod.natCast_zmod_val _
  have hd := OMA.H2Lemmas.diagonal_product hγ
  have hunit : IsUnit (γ 1 1 : ZMod N) := ⟨⟨_,_,(mul_comm _ _).trans hd,hd⟩,rfl⟩
  have hcop := (ZMod.isUnit_iff_coprime u N).mp (hu.symm ▸ hunit)
  letI := finite_forms (level N) (w : ℤ)
  apply prime_diagonal (n := n) (w := w) (NeZero.ne N) hcop (b n)
    (fun r => coeffL (N := N) w (r*n))
  intro p hp hpu hl
  letI : Fact p.Prime := ⟨hp⟩
  have he := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hpu).trans hu
  have hpn := (ZMod.isUnit_iff_coprime p N).mp (he.symm ▸ hunit)
  have hnp : (N : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime N p).mpr hpn.symm).ne_zero
  have h : Good N p γ := ⟨hnp,by rwa [he],h01,Gamma0_mem.mp hγ,he.symm⟩
  exact ⟨(p : ℂ) • hecke h f,fun _ hr _ => hecke_coeff h w f ha hb hai hr hn hl⟩

end Diamond

namespace Diamond
open Function.Periodic (qParam)
variable {N : ℕ}

def conv (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), a i * b (n-i)

variable {a b : ℕ → ℂ} {f g : ℍ → ℂ}

lemma Exp.mul (ha : Exp N f a) (hb : Exp N g b) : Exp N (f*g) (conv a b) := by
  filter_upwards [ha,hb] with z h₁ h₂
  have hs := hasSum_sum_range_mul_of_summable_norm h₁.summable.norm h₂.summable.norm
  rw [h₁.tsum_eq,h₂.tsum_eq] at hs
  apply hs.congr_fun
  intro n
  rw [conv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  calc
    _ = a i * b (n-i) * (qParam N z ^ i * qParam N z ^ (n-i)) := by
      rw [← pow_add, Nat.add_sub_of_le hi']
    _ = _ := by ring

lemma Exp.add (ha : Exp N f a) (hb : Exp N g b) :
    Exp N (f+g) (fun n => a n + b n) := by
  filter_upwards [ha,hb] with z h₁ h₂
  simpa only [add_mul, Pi.add_apply] using h₁.add h₂

lemma Exp.scale (c : ℂ) (ha : Exp N f a) :
    Exp N (fun z => c * f z) (fun n => c * a n) := by
  filter_upwards [ha] with z h
  simpa only [mul_assoc] using h.mul_left c

lemma conv_int (ha : ∀ n, IsIntegral ℤ (a n)) (hb : ∀ n, IsIntegral ℤ (b n))
    (n : ℕ) : IsIntegral ℤ (conv a b n) :=
  IsIntegral.sum _ fun i _ => (ha i).mul (hb _)

lemma exp_one : Exp N 1 (fun n => if n = 0 then 1 else 0) := by
  filter_upwards with z
  simpa +contextual [ite_mul] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ))

lemma Exp.limit [NeZero N] (ha : Exp N f a) : Tendsto f atImInfty (𝓝 (a 0)) := by
  obtain ⟨z,hz⟩ := ha.exists
  let P := FormalMultilinearSeries.ofScalars ℂ a
  have hp : 0 < P.radius := by
    refine lt_of_lt_of_le (show 0 < (↑‖qParam N z‖₊ : ENNReal) by
      simp [Function.Periodic.qParam,Complex.exp_ne_zero]) (P.le_radius_of_summable ?_)
    simpa [P,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow] using hz.summable.norm
  have hc := (P.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.continuousAt.tendsto.comp
    (qParam_tendsto_atImInfty (npos N))
  have h0 : P.sum 0 = a 0 := by
    simp [P,FormalMultilinearSeries.sum,zero_pow_eq, ite_mul,tsum_ite_eq]
  rw [h0] at hc
  apply hc.congr'
  filter_upwards [ha] with z hz
  change FormalMultilinearSeries.ofScalarsSum a (qParam N z) = _
  simpa [FormalMultilinearSeries.ofScalars_sum_eq,smul_eq_mul] using hz.tsum_eq

open ModularForm EisensteinSeries

def sig (k n : ℕ) : ℂ := ArithmeticFunction.sigma k n

lemma sig_int (k n : ℕ) : IsIntegral ℤ (sig k n) := isIntegral_natCast _

lemma linear_int (n : ℕ) : IsIntegral ℤ ((5 * sig 3 n + 7 * sig 5 n) / 12) := by
  have hd : ∀ d : ZMod 12, 5*d^3+7*d^5=0 := by decide
  have h : 12 ∣ 5 * ArithmeticFunction.sigma 3 n + 7 * ArithmeticFunction.sigma 5 n := by
    rw [← ZMod.natCast_eq_zero_iff, ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
    push_cast
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => hd _
  obtain ⟨m,hm⟩ := h
  have he := congrArg (fun x : ℕ => (x : ℂ)) hm
  push_cast at he
  rw [sig,sig, he, mul_div_cancel_left₀ _ (by norm_num : (12 : ℂ) ≠ 0)]
  exact isIntegral_natCast _

def A (z : ℍ) := (E₄ z - 1)/240
def B (z : ℍ) := (1 - E₆ z)/504

lemma expA : Exp 1 A (sig 3) := by
  have h : Exp 1 E₄ (fun n => (qExpansion 1 E₄).coeff n) :=
    Eventually.of_forall (by simpa using ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL)
  have he := (h.add (exp_one.scale (-1))).scale (1/240)
  convert! he using 1
  · funext z
    simp [A]
    ring
  · funext n
    rw [E₄,E_qExpansion_coeff _ ⟨2,rfl⟩]
    by_cases hn : n = 0 <;> norm_num [sig,hn, show bernoulli 4 = -1 / 30 by decide +kernel]
    <;> ring

lemma expB : Exp 1 B (sig 5) := by
  have h : Exp 1 E₆ (fun n => (qExpansion 1 E₆).coeff n) :=
    Eventually.of_forall (by simpa using ModularForm.hasSum_qExpansion E₆ one_pos one_mem_strictPeriods_SL)
  have he := ((exp_one.add (h.scale (-1)))).scale (1/504)
  convert! he using 1
  · funext z
    simp [B]
    ring
  · funext n
    rw [E₆,E_qExpansion_coeff _ ⟨3,rfl⟩]
    by_cases hn : n = 0 <;> norm_num [sig,hn, show bernoulli 6 = 1 / 42 by decide +kernel]
    <;> ring

lemma delta_integral (n : ℕ) : IsIntegral ℤ ((qExpansion 1 discriminant).coeff n) := by
  have h := ((((expA.scale 5).add (expB.scale 7)).scale (1/12)).add
    ((expA.mul expA).scale 100)).add (((expA.mul expA).mul expA).scale 8000)
  have hh := h.add ((expB.mul expB).scale (-147))
  have hd : Exp 1 discriminant (fun i => (qExpansion 1 discriminant).coeff i) :=
    Eventually.of_forall (by simpa using
      ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL)
  have eq : (fun z => 1 / 12 * (5 * A z + 7 * B z)) + (fun z => 100 * (A * A) z) +
      (fun z => 8000 * (A * A * A) z) + (fun z => -147 * (B * B) z) = discriminant := by
    funext z
    simp only [Pi.add_apply, Pi.mul_apply, A, B, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  nth_rw 1 [← eq] at hd
  rw [hd.unique hh one_pos n]
  have hi : IsIntegral ℤ ((1:ℂ) / 12 * (5 * sig 3 n + 7 * sig 5 n)) := by
    rw [one_div,inv_mul_eq_div]
    exact linear_int n
  have h3 := sig_int 3
  have h5 := sig_int 5
  exact ((hi.add ((show IsIntegral ℤ (100 : ℂ) by exact_mod_cast isIntegral_natCast (R := ℤ) (B := ℂ) 100).mul
      (conv_int h3 h3 n))).add ((show IsIntegral ℤ (8000 : ℂ) by exact_mod_cast isIntegral_natCast (R := ℤ) (B := ℂ) 8000).mul
      (conv_int (conv_int h3 h3) h3 n))).add
      ((show IsIntegral ℤ (-147 : ℂ) by exact_mod_cast (isIntegral_natCast (R := ℤ) (B := ℂ) 147).neg).mul
        (conv_int h5 h5 n))

def unitD (z : ℍ) := discriminant z / qParam 1 z

lemma unitD_exp : Exp 1 unitD (fun i => (qExpansion 1 discriminant).coeff (i+1)) := by
  have h0 : (qExpansion 1 discriminant).coeff 0 = 0 := by
    exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  filter_upwards with z
  have h : HasSum (fun i => (qExpansion 1 discriminant).coeff i * qParam 1 z ^ i)
      (discriminant z) := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos one_mem_strictPeriods_SL z
  have ht := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one,Finset.sum_singleton,h0,zero_mul,sub_zero] at ht
  have hq : qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  simp only [Nat.cast_one,unitD]
  apply (ht.div_const (qParam 1 z)).congr_fun
  intro n
  rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hq]

def shift (N D : ℕ) (f : ℍ → ℂ) (z : ℍ) := qParam N z ^ D * f z

lemma shifted {a : ℤ → ℂ} (ha : HasExpansion N f a) :
    ∃ d : ℕ, (∀ j : ℤ, j < -(d : ℤ) → a j = 0) ∧ ∀ D : ℕ, d ≤ D →
      Exp N (shift N D f) (fun n => a ((n : ℤ) - D)) := by
  obtain ⟨d,Y,hzero,hs⟩ := ha
  refine ⟨d,hzero,fun D hD => ?_⟩
  have hY : ∀ᶠ z : ℍ in atImInfty, Y < z.im :=
    (atImInfty_mem _).mpr ⟨Y+1,fun z hz => by change Y < z.im; linarith⟩
  filter_upwards [hY] with z hz
  let q := qParam N z
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  apply (hasSum_nat_add_iff' (D-d)).mp
  have h0 : (∑ i ∈ Finset.range (D-d), a ((i : ℤ) - D) * q ^ i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [hzero _ (by omega),zero_mul]
  rw [h0,sub_zero]
  apply ((hs z hz).mul_left (q ^ D)).congr_fun
  intro i
  have he (j : ℤ) : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) *
      (z : ℂ) / (N : ℂ)) = q ^ j := by
    rw [show q = qParam N z from rfl, qParam,← Complex.exp_int_mul]
    push_cast
    congr 1
    ring
  dsimp only
  rw [he, show ((i+(D-d) : ℕ) : ℤ) - D = (i:ℤ)-d by omega, mul_left_comm,
    ← zpow_natCast q D,← zpow_add₀ hq, ← zpow_natCast q (i+(D-d))]
  congr 2
  omega

variable {k : ℤ}
lemma all_cusps [NeZero N] {F : SlashInvariantForm (level N) k}
    (hF : WeaklyHolomorphic N F) :
    ∃ d : ℕ, ∀ D : ℕ, d ≤ D → ∀ g : SL(2, ℤ), ∃ c : ℕ → ℂ,
      Exp N (shift N D ((F : ℍ → ℂ) ∣[k] g)) c := by
  letI := Gamma_normal N
  let S := SL(2, ℤ) ⧸ Gamma N
  choose a ha using fun i : S => hF.2 i.out
  choose d _ hd using fun i => shifted (ha i)
  obtain ⟨m,hm⟩ := (Set.finite_range d).bddAbove
  refine ⟨m, fun D hD g => ?_⟩
  let i : S := ⟦g⟧
  have hg : g / i.out ∈ Gamma N :=
    QuotientGroup.eq_iff_div_mem.mp (QuotientGroup.out_eq' i).symm
  have he : (F : ℍ → ℂ) ∣[k] g = (F : ℍ → ℂ) ∣[k] i.out := by
    have h : (F : ℍ → ℂ) ∣[k] (g / i.out) = F :=
      SlashInvariantForm.slash_action_eqn F _ ⟨_,hg,rfl⟩
    conv_rhs => rw [← h, ← SlashAction.slash_mul, div_mul_cancel]
  rw [he]
  exact ⟨_, hd i D ((hm (Set.mem_range_self i)).trans hD)⟩

lemma unit_pow [NeZero N] (t : ℕ) :
    ∃ u : ℕ → ℂ, Exp N (unitD ^ t) u ∧ u 0 = 1 ∧ ∀ n, IsIntegral ℤ (u n) := by
  induction t with
  | zero =>
    rw [pow_zero]
    exact ⟨_, exp_one, rfl, fun n => by split; exact isIntegral_one; exact isIntegral_zero⟩
  | succ t ih =>
    obtain ⟨u,hu,h0,hi⟩ := ih
    have hp := Nat.pos_of_ne_zero (NeZero.ne N)
    have hd := unitD_exp.widen hp
    rw [Nat.mul_one] at hd
    rw [pow_succ]
    refine ⟨_, hu.mul hd, ?_, conv_int hi ?_⟩
    · simp [conv,h0,sparse,discriminant_qExpansion_coeff_one]
    · intro n
      unfold sparse
      split
      · exact delta_integral _
      · exact isIntegral_zero

lemma clear_eq [NeZero N] (t : ℕ) (f : ℍ → ℂ) :
    discriminant ^ t * f = unitD ^ t * shift N (N*t) f := by
  funext z
  have he := qscale (N := 1) (Nat.pos_of_ne_zero (NeZero.ne N)) z
  rw [Nat.mul_one,Nat.cast_one] at he
  have hq : qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  simp only [Pi.mul_apply, Pi.pow_apply, unitD, shift, pow_mul,← he,div_pow,
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hq)]

lemma clear_slash (t : ℕ) (f : ℍ → ℂ) (g : SL(2, ℤ)) :
    (discriminant ^ t * f) ∣[12 * (t:ℤ) + k] g =
      discriminant ^ t * (f ∣[k] g) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc,mul_assoc, Nat.cast_succ,
      show 12 * ((t:ℤ)+1) + k = 12 + (12 * (t:ℤ) + k) by ring,
      ModularForm.mul_slash_SL2,ih]
    have he : discriminant ∣[(12:ℤ)] g = discriminant :=
      SlashInvariantForm.slash_action_eqn CuspForm.discriminant _ ⟨g,rfl⟩
    rw [he]

lemma make_form [NeZero N] (F : SlashInvariantForm (level N) k)
    (hF : WeaklyHolomorphic N F) (t w : ℕ) (hw : (w:ℤ) = 12 * (t:ℤ) + k)
    (hc : ∀ g : SL(2, ℤ), ∃ c : ℕ → ℂ, Exp N (shift N (N*t) ((F : ℍ → ℂ) ∣[k] g)) c) :
    ∃ G : ModularForm (level N) (w : ℤ), (G : ℍ → ℂ) = discriminant ^ t * (F : ℍ → ℂ) := by
  rw [hw]
  refine ⟨{ toFun := discriminant ^ t * (F : ℍ → ℂ)
            slash_action_eq' := ?_
            holo' := (CuspForm.discriminant.holo'.pow t).mul hF.1
            bdd_at_cusps' := ?_ },rfl⟩
  · rintro _ ⟨g,hg,rfl⟩
    have he : (F : ℍ → ℂ) ∣[k] g = F :=
      SlashInvariantForm.slash_action_eqn F _ ⟨_,hg,rfl⟩
    exact (clear_slash t _ g).trans (by rw [he])
  · intro c hc'
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc')).mpr
    intro g _
    obtain ⟨a,ha⟩ := hc g
    obtain ⟨u,hu,_⟩ := unit_pow (N := N) t
    rw [clear_slash,clear_eq (N := N)]
    exact (hu.mul ha).limit.isBigO_one ℝ

lemma cancel_unit {u c : ℕ → ℂ} (hu : u 0 = 1) (hi : ∀ n, IsIntegral ℤ (u n))
    (hc : c 0 = 0) (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ (conv u c n)) :
    ∀ n, IsIntegral ℤ (c n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn,hc]
      exact isIntegral_zero
    have ht := h n (Nat.pos_of_ne_zero hn)
    rw [conv, Finset.sum_range_succ',hu,one_mul,Nat.sub_zero] at ht
    have hs : IsIntegral ℤ (∑ i ∈ Finset.range n, u (i+1) * c (n-(i+1))) := by
      apply IsIntegral.sum
      intro i _
      exact (hi _).mul (ih _ (by omega))
    simpa using ht.sub hs

end Diamond

open Diamond ModularForm

-- Step mo-241672.R1.H2: hypothesis H2 of reduction mo-241672.R1
-- Credit: @apullin

theorem OMA.solution : OMA.R_mo_241672_R1.H2 := by
  intro N k hN F γ hF hγ h01 _ a b ha hb hi
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨d,hd⟩ := all_cusps hF
  obtain ⟨e,_,he⟩ := shifted ha
  obtain ⟨l,hl0,hl⟩ := shifted hb
  let t := d + e + l + k.natAbs + 1
  let w := (12 * (t:ℤ) + k).toNat
  have hw : (w:ℤ) = 12 * (t:ℤ) + k := by unfold w t; omega
  have ht : t ≤ N*t := Nat.le_mul_of_pos_left _ hN
  have hd' : d ≤ N*t := by unfold t at *; omega
  have he' : e ≤ N*t := by unfold t at *; omega
  have hl' : l < N*t := by unfold t at *; omega
  obtain ⟨G,hG⟩ := make_form F hF t w hw (hd _ hd')
  obtain ⟨u,hu,hu0,hui⟩ := unit_pow (N := N) t
  let a' (n : ℕ) := a ((n:ℤ) - ↑(N*t))
  let b' (n : ℕ) := b ((n:ℤ) - ↑(N*t))
  have hA : Exp N G (conv u a') := by
    rw [hG,clear_eq (N := N)]
    exact hu.mul (he _ he')
  have hB : Exp N ((G : ℍ → ℂ) ∣[(w:ℤ)] γ) (conv u b') := by
    rw [hG,hw,clear_slash,clear_eq (N := N)]
    exact hu.mul (hl _ hl'.le)
  have hbi := cancel_unit (c := b') hu0 hui (hl0 _ (by omega))
    (holomorphic hγ h01 w G hA hB (conv_int hui (fun i => hi _)))
  intro j
  by_cases hj : j < -(l:ℤ)
  · rw [hl0 _ hj]
    exact isIntegral_zero
  have heq : ((j + ↑(N*t) : ℤ).toNat : ℤ) - ↑(N*t) = j := by omega
  simpa only [b',heq] using hbi (j + ↑(N*t)).toNat

