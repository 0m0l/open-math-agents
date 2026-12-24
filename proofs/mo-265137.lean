import OMAStatements.S_mo_265137
import Mathlib
namespace OMA_H_O
open OMA.S_mo_265137 CategoryTheory Filter Topology

section mat
abbrev MZ := Matrix (Fin 2) (Fin 2) ℤ

def br (A B : MZ) : MZ := A * B - B * A

theorem i1 (A B : MZ) : br A B * A = A.adjugate * br A B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring
theorem i2 (A B : MZ) : br A B * B = B.adjugate * br A B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring
theorem i3 (A B : MZ) : br A B * A.adjugate = A * br A B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring
theorem i4 (A B : MZ) : br A B * B.adjugate = B * br A B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring
theorem i5 (A B : MZ) : br A.adjugate B = - br A B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [br, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct] <;> ring
theorem br_mul (P Q X : MZ) : br (P * Q) X = P * br Q X + br P X * Q := by
  unfold br; noncomm_ring
theorem br_neg (A B : MZ) : br A B = - br B A := by unfold br; noncomm_ring

abbrev SZ := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev gx : F2 := FreeGroup.of 0
abbrev gy : F2 := FreeGroup.of 1

def Cm (ρ : F2 →* SZ) : MZ := br (ρ gx).1 (ρ gy).1

theorem coeinv (ρ : F2 →* SZ) (g : F2) : (ρ g⁻¹).1 = (ρ g).1.adjugate := by
  rw [map_inv]; exact Matrix.SpecialLinearGroup.coe_inv _
theorem coemul (ρ : F2 →* SZ) (g h : F2) : (ρ (g * h)).1 = (ρ g).1 * (ρ h).1 := by
  rw [map_mul]; exact Matrix.SpecialLinearGroup.coe_mul _ _
theorem coeone (ρ : F2 →* SZ) : (ρ 1).1 = 1 := by
  rw [map_one]; exact Matrix.SpecialLinearGroup.coe_one

theorem S1 (ρ : F2 →* SZ) (g : F2) : ∃ P : MZ, Cm ρ * (ρ g).1 = P * Cm ρ := by
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨1, by rw [coeone]; simp⟩
  | of i =>
    fin_cases i
    · exact ⟨_, i1 _ _⟩
    · exact ⟨_, i2 _ _⟩
  | inv_of i _ =>
    fin_cases i
    · exact ⟨(ρ gx).1, by rw [coeinv]; exact i3 _ _⟩
    · exact ⟨(ρ gy).1, by rw [coeinv]; exact i4 _ _⟩
  | mul g h hg hh =>
    obtain ⟨P, hP⟩ := hg
    obtain ⟨Q, hQ⟩ := hh
    exact ⟨P * Q, by rw [coemul, ← mul_assoc, hP, mul_assoc, hQ, mul_assoc]⟩

theorem Sgen (ρ : F2 →* SZ) (X : MZ) (h0 : ∃ D, br (ρ gx).1 X = D * Cm ρ)
    (h1 : ∃ D, br (ρ gy).1 X = D * Cm ρ) (g : F2) : ∃ D : MZ, br (ρ g).1 X = D * Cm ρ := by
  induction g using FreeGroup.induction_on with
  | C1 => exact ⟨0, by rw [coeone]; simp [br]⟩
  | of i =>
    fin_cases i
    · exact h0
    · exact h1
  | inv_of i h =>
    obtain ⟨D, hD⟩ := h
    exact ⟨-D, by rw [coeinv, i5, hD, neg_mul]⟩
  | mul g h hg hh =>
    obtain ⟨P, hP⟩ := hg
    obtain ⟨Q, hQ⟩ := hh
    obtain ⟨R, hR⟩ := S1 ρ h
    exact ⟨(ρ g).1 * Q + P * R, by
      rw [coemul, br_mul, hP, hQ, add_mul, mul_assoc P, hR, mul_assoc, mul_assoc]⟩

theorem S3 (ρ : F2 →* SZ) (g h : F2) : ∃ D : MZ, br (ρ g).1 (ρ h).1 = D * Cm ρ := by
  have sw : ∀ A B : MZ, (∃ D, br A B = D * Cm ρ) → ∃ D, br B A = D * Cm ρ := by
    rintro A B ⟨D, hD⟩
    exact ⟨-D, by rw [br_neg, hD, neg_mul]⟩
  have hs : ∀ A : MZ, ∃ D, br A A = D * Cm ρ := fun A => ⟨0, by simp [br]⟩
  have hc : ∃ D, br (ρ gx).1 (ρ gy).1 = D * Cm ρ := ⟨1, by rw [one_mul]; rfl⟩
  apply Sgen ρ
  · exact sw _ _ (Sgen ρ _ (hs _) (sw _ _ hc) h)
  · exact sw _ _ (Sgen ρ _ hc (hs _) h)

theorem detkey (ρ : F2 →* SZ) (α : MulAut F2) :
    (br (ρ (α gx)).1 (ρ (α gy)).1).det = (Cm ρ).det ∨
    (br (ρ (α gx)).1 (ρ (α gy)).1).det = -(Cm ρ).det := by
  rw [← Int.natAbs_eq_natAbs_iff]
  apply Nat.dvd_antisymm
  · rw [Int.natAbs_dvd_natAbs]
    obtain ⟨D, hD⟩ := S3 (ρ.comp α.toMonoidHom) (α.symm gx) (α.symm gy)
    have e : ∀ g, (ρ.comp α.toMonoidHom) (α.symm g) = ρ g := fun g => by simp
    rw [e, e] at hD
    change Cm ρ = D * br (ρ (α gx)).1 (ρ (α gy)).1 at hD
    rw [hD, Matrix.det_mul]
    exact dvd_mul_left _ _
  · rw [Int.natAbs_dvd_natAbs]
    obtain ⟨D, hD⟩ := S3 ρ (α gx) (α gy)
    rw [hD, Matrix.det_mul]
    exact dvd_mul_left _ _
end mat

section pow
theorem ex_e (n : ℕ) : ∃ e : ℕ, e ≡ 1 [MOD 2 ^ n] ∧ ∀ j ≤ n, Odd j → j ∣ e := by
  have hc : Nat.Coprime (2 ^ n) (∏ j ∈ Finset.range (n+1), (2 * j + 1)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro j _
    simp
  obtain ⟨e, h1, h2⟩ := Nat.chineseRemainder hc 1 0
  refine ⟨e, h1, ?_⟩
  rintro j hj ⟨m, rfl⟩
  exact (Finset.dvd_prod_of_mem (fun j => 2 * j + 1) (Finset.mem_range.2 (by omega : m < n+1))).trans
    ((Nat.modEq_zero_iff_dvd).1 h2)

noncomputable def en (n : ℕ) : ℕ := (ex_e n).choose
theorem en1 (n : ℕ) : en n ≡ 1 [MOD 2 ^ n] := (ex_e n).choose_spec.1
theorem en2 (n j : ℕ) (h : j ≤ n) (ho : Odd j) : j ∣ en n := (ex_e n).choose_spec.2 j h ho

theorem en_mod (a m j : ℕ) (hm : Odd m) (h1 : j ≡ 1 [MOD 2 ^ a]) (h2 : m ∣ j) (n : ℕ) (hn : a + m ≤ n) :
    en n ≡ j [MOD 2 ^ a * m] := by
  have hc : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · exact ((en1 n).of_dvd (pow_dvd_pow 2 (by omega))).trans h1.symm
  · exact ((Nat.modEq_zero_iff_dvd).2 (en2 n m (by omega) hm)).trans ((Nat.modEq_zero_iff_dvd).2 h2).symm

variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] [T2Space R]

noncomputable def pw (g : Q) : Q := ((hyperfilter ℕ).map (fun n => g ^ en n)).lim

theorem pw_t (g : Q) : Tendsto (fun n => g ^ en n) (hyperfilter ℕ : Filter ℕ) (𝓝 (pw g)) :=
  ((hyperfilter ℕ).map (fun n => g ^ en n)).le_nhds_lim

theorem pw_map (f : Q →ₜ* R) (g : Q) : f (pw g) = pw (f g) := by
  refine tendsto_nhds_unique (((map_continuous f).tendsto _).comp (pw_t g)) ?_
  simpa [Function.comp_def] using pw_t (f g)

theorem pw_mul {g h : Q} (hc : Commute g h) : pw (g * h) = pw g * pw h := by
  refine tendsto_nhds_unique (pw_t _) ?_
  simp only [hc.mul_pow]
  exact (pw_t g).mul (pw_t h)

theorem pw_inv (g : Q) : pw g⁻¹ = (pw g)⁻¹ := by
  refine tendsto_nhds_unique (pw_t _) ?_
  simp only [inv_pow]
  exact (pw_t g).inv

theorem pw_comm (g : Q) : Commute g (pw g) := by
  refine tendsto_nhds_unique ((pw_t g).const_mul g) ?_
  refine ((pw_t g).mul_const g).congr fun n => ?_
  exact ((Commute.refl g).pow_left _).eq

theorem pw_fin [DiscreteTopology Q] (a m j : ℕ) (hm : Odd m) (h1 : j ≡ 1 [MOD 2 ^ a]) (h2 : m ∣ j) (g : Q)
    (hg : g ^ (2 ^ a * m) = 1) : pw g = g ^ j := by
  refine tendsto_nhds_unique (pw_t _) ?_
  refine tendsto_const_nhds.congr' ?_
  have : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a + m ≤ n := Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  filter_upwards [this] with n hn
  exact (pow_eq_pow_of_modEq (en_mod a m j hm h1 h2 n hn) hg).symm

theorem pw_idf [DiscreteTopology Q] (g : Q) : pw (pw g) = pw g := by
  haveI : Finite Q := finite_of_compact_of_discrete
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd (n := Nat.card Q) Nat.card_pos.ne'
  have hg : ∀ g : Q, g ^ (2 ^ a * m) = 1 := fun g => by rw [← e]; exact pow_card_eq_one'
  have hj := en_mod a m _ hm ((en1 (a+m)).of_dvd (pow_dvd_pow 2 (by omega))) (en2 (a+m) m (by omega) hm)
    (a+m) le_rfl
  have h1 := (en1 (a+m)).of_dvd (pow_dvd_pow 2 (by omega : a ≤ a+m))
  have h2 := en2 (a+m) m (by omega) hm
  rw [pw_fin a m _ hm h1 h2 g (hg g), pw_fin a m _ hm h1 h2 _ (hg _), ← pow_mul]
  refine pow_eq_pow_of_modEq ?_ (hg g)
  have hc : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hm)
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · simpa using h1.mul_left (en (a+m))
  · exact ((Nat.modEq_zero_iff_dvd).2 (h2.mul_left _)).trans ((Nat.modEq_zero_iff_dvd).2 h2).symm

def qm (U : OpenNormalSubgroup Q) : Q →ₜ* Q ⧸ U.toSubgroup :=
  ⟨QuotientGroup.mk' U.toSubgroup, QuotientGroup.continuous_mk⟩

instance dq (U : OpenNormalSubgroup Q) : DiscreteTopology (Q ⧸ U.toSubgroup) :=
  QuotientGroup.discreteTopology U.isOpen'

theorem qm_eq (U : OpenNormalSubgroup Q) (a b : Q) : qm U a = qm U b ↔ a * b⁻¹ ∈ U := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact QuotientGroup.eq_one_iff _

theorem sep [TotallyDisconnectedSpace Q] {a b : Q} (h : ∀ U : OpenNormalSubgroup Q, qm U a = qm U b) : a = b := by
  by_contra hne
  have h1 : a * b⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.1 h)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := a * b⁻¹)) (by simpa using h1.symm)
  exact hU ((qm_eq U a b).1 (h U)) rfl

theorem pw_id [TotallyDisconnectedSpace Q] (g : Q) : pw (pw g) = pw g := by
  apply sep
  intro U
  rw [pw_map, pw_map, pw_idf]
end pow

abbrev P : Type := F2Hat
noncomputable def io : F2 →* P := (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of F2)).hom

theorem io_dense : DenseRange io := ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of F2)

noncomputable def lf (R : ProfiniteGrp.{0}) (f : F2 →* R) : P →ₜ* R :=
  (ProfiniteGrp.ProfiniteCompletion.lift (G := GrpCat.of F2) (P := R) (GrpCat.ofHom f)).hom

theorem lf_io (R : ProfiniteGrp.{0}) (f : F2 →* R) (g : F2) : lf R f (io g) = f g := by
  have := ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of F2) (P := R) (GrpCat.ofHom f)
  exact ConcreteCategory.congr_hom this g

theorem hext {R : Type} [Group R] [TopologicalSpace R] [T2Space R] (f g : P →ₜ* R)
    (h0 : f (io gx) = g (io gx)) (h1 : f (io gy) = g (io gy)) (z : P) : f z = g z := by
  have h : (f.toMonoidHom.comp io) = (g.toMonoidHom.comp io) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have := io_dense.equalizer (map_continuous f) (map_continuous g) (by
    funext y; exact DFunLike.congr_fun h y)
  exact congrFun this z

noncomputable def mk (X Y : P) : P →ₜ* P := lf F2Hat (FreeGroup.lift ![X, Y])
theorem mk0 (X Y : P) : mk X Y (io gx) = X := by unfold mk; rw [lf_io]; simp
theorem mk1 (X Y : P) : mk X Y (io gy) = Y := by unfold mk; rw [lf_io]; simp

noncomputable abbrev x : P := io gx
noncomputable abbrev y : P := io gy

noncomputable def mkA (f g : P →ₜ* P) (h1 : ∀ z, g (f z) = z) (h2 : ∀ z, f (g z) = z) : AutF2Hat :=
  ⟨{ toFun := f, invFun := g, left_inv := h1, right_inv := h2, map_mul' := map_mul f },
    ⟨map_continuous f, map_continuous g⟩⟩

theorem cid (f g : P →ₜ* P) (h0 : f (g x) = x) (h1 : f (g y) = y) (z : P) : f (g z) = z :=
  hext (f.comp g) (ContinuousMonoidHom.id P) h0 h1 z

noncomputable def od (g : P) : P := g * (pw g)⁻¹
noncomputable def fT := mk x (y * pw x)
noncomputable def fT' := mk x (y * (pw x)⁻¹)
noncomputable def fL := mk (x * od y) y
noncomputable def fL' := mk (x * (od y)⁻¹) y
noncomputable def fS := mk (x * (pw x)⁻¹ * (pw x)⁻¹) y

theorem od_map (f : P →ₜ* P) (g : P) : f (od g) = od (f g) := by
  unfold od; rw [map_mul, map_inv, pw_map]

theorem fT0 : fT x = x := mk0 _ _
theorem fT1 : fT y = y * pw x := mk1 _ _
theorem fT'0 : fT' x = x := mk0 _ _
theorem fT'1 : fT' y = y * (pw x)⁻¹ := mk1 _ _
theorem fL0 : fL x = x * od y := mk0 _ _
theorem fL1 : fL y = y := mk1 _ _
theorem fL'0 : fL' x = x * (od y)⁻¹ := mk0 _ _
theorem fL'1 : fL' y = y := mk1 _ _
theorem fS0 : fS x = x * (pw x)⁻¹ * (pw x)⁻¹ := mk0 _ _
theorem fS1 : fS y = y := mk1 _ _

noncomputable def aT : AutF2Hat := mkA fT fT'
  (cid _ _ (by rw [fT0, fT'0]) (by rw [fT1, map_mul, fT'1, pw_map, fT'0]; simp))
  (cid _ _ (by rw [fT'0, fT0]) (by rw [fT'1, map_mul, map_inv, fT1, pw_map, fT0]; simp))
noncomputable def aL : AutF2Hat := mkA fL fL'
  (cid _ _ (by rw [fL0, map_mul, fL'0, od_map, fL'1]; simp) (by rw [fL1, fL'1]))
  (cid _ _ (by rw [fL'0, map_mul, map_inv, fL0, od_map, fL1]; simp) (by rw [fL'1, fL1]))

theorem pwS : pw (x * (pw x)⁻¹ * (pw x)⁻¹) = (pw x)⁻¹ := by
  have h1 : Commute x (pw x)⁻¹ := (pw_comm x).inv_right
  rw [pw_mul (h1.mul_left (Commute.refl _)), pw_mul h1, pw_inv, pw_id]
  simp

theorem fSS : ∀ z, fS (fS z) = z :=
  cid _ _ (by rw [fS0, map_mul, map_mul, map_inv, pw_map, fS0, pwS]; simp) (by rw [fS1, fS1])
noncomputable def aS : AutF2Hat := mkA fS fS fSS fSS

theorem ext_io (α : MulAut F2) (g : F2) : (extend α).1 (io g) = io (α g) := by
  have := ProfiniteGrp.ProfiniteCompletion.lift_eta (G := GrpCat.of F2)
    (GrpCat.ofHom α.toMonoidHom ≫ ProfiniteGrp.ProfiniteCompletion.eta _)
  exact ConcreteCategory.congr_hom this g

noncomputable def toC (ψ : AutF2Hat) : P →ₜ* P := ⟨ψ.1.toMonoidHom, ψ.2.1⟩

theorem niel (ψ : AutF2Hat) (h : ∀ U : OpenNormalSubgroup P, ∃ α : MulAut F2,
    qm U (ψ.1 x) = qm U (io (α gx)) ∧ qm U (ψ.1 y) = qm U (io (α gy))) : ψ ∈ nielsenSubgroup := by
  intro U
  obtain ⟨α, h0, h1⟩ := h U
  refine ⟨α, fun z => ?_⟩
  refine (qm_eq U _ _).1 ?_
  refine hext ((qm U).comp (toC ψ)) ((qm U).comp (toC (extend α))) ?_ ?_ z
  · refine h0.trans ?_
    rw [← ext_io]; rfl
  · refine h1.trans ?_
    rw [← ext_io]; rfl

theorem near (U : OpenNormalSubgroup P) (g : P) : ∃ k : ℕ, qm U (pw g) = qm U (g ^ k) := by
  have h := ((map_continuous (qm U)).tendsto _).comp (pw_t g)
  have h2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), qm U (g ^ en n) = qm U (pw g) :=
    h.eventually (IsOpen.mem_nhds (isOpen_discrete {qm U (pw g)}) rfl)
  obtain ⟨n, hn⟩ := h2.exists
  exact ⟨en n, hn.symm⟩

def fm (a b : F2) : F2 →* F2 := FreeGroup.lift ![a, b]
theorem fm0 (a b : F2) : fm a b gx = a := by simp [fm]
theorem fm1 (a b : F2) : fm a b gy = b := by simp [fm]

theorem fid (f g : F2 →* F2) (h0 : f (g gx) = gx) (h1 : f (g gy) = gy) : f.comp g = MonoidHom.id F2 := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem nT : aT ∈ nielsenSubgroup := by
  apply niel
  intro U
  obtain ⟨k, hk⟩ := near U x
  refine ⟨MonoidHom.toMulEquiv (fm gx (gy * gx ^ k)) (fm gx (gy * (gx ^ k)⁻¹))
    (fid _ _ (by simp only [fm0]) (by simp only [fm0, fm1, map_mul, map_pow, map_inv]; simp))
    (fid _ _ (by simp only [fm0]) (by simp only [fm0, fm1, map_mul, map_pow, map_inv]; simp)), ?_, ?_⟩
  · change qm U (fT x) = qm U (io (fm gx (gy * gx ^ k) gx))
    rw [fT0, fm0]
  · change qm U (fT y) = qm U (io (fm gx (gy * gx ^ k) gy))
    rw [fT1, fm1, map_mul, hk, map_mul io, map_mul, map_pow io]

theorem nL : aL ∈ nielsenSubgroup := by
  apply niel
  intro U
  obtain ⟨k, hk⟩ := near U y
  refine ⟨MonoidHom.toMulEquiv (fm (gx * (gy * (gy ^ k)⁻¹)) gy) (fm (gx * (gy * (gy ^ k)⁻¹)⁻¹) gy)
    (fid _ _ (by simp only [fm0, fm1, map_mul, map_pow, map_inv]; group) (by simp only [fm1]))
    (fid _ _ (by simp only [fm0, fm1, map_mul, map_pow, map_inv]; group) (by simp only [fm1])), ?_, ?_⟩
  · change qm U (fL x) = qm U (io (fm (gx * (gy * (gy ^ k)⁻¹)) gy gx))
    rw [fL0, fm0]
    unfold od
    simp only [map_mul, map_inv, hk, map_pow]
  · change qm U (fL y) = qm U (io (fm (gx * (gy * (gy ^ k)⁻¹)) gy gy))
    rw [fL1, fm1]

noncomputable def aC : AutF2Hat := aT * aL * aT⁻¹ * aL⁻¹

theorem nC : aC ∈ nielsenSubgroup :=
  mul_mem (mul_mem (mul_mem nT nL) (inv_mem nT)) (inv_mem nL)

theorem iC : aC ∈ IAut := by
  let K : Subgroup P := (commutator P).topologicalClosure
  haveI : K.Normal := Subgroup.is_normal_topologicalClosure _
  haveI hKc : IsClosed (K : Set P) := Subgroup.isClosed_topologicalClosure _
  let q : P →ₜ* P ⧸ K := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
  have hq1 : ∀ a, q a = 1 ↔ a ∈ K := fun a => QuotientGroup.eq_one_iff a
  have hcomm : ∀ a b : P, Commute (q a) (q b) := by
    intro a b
    have h : q (a * b * a⁻¹ * b⁻¹) = 1 := by
      rw [hq1]
      exact Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
    simp only [map_mul, map_inv] at h
    have h2 := mul_inv_eq_one.1 h
    exact mul_inv_eq_iff_eq_mul.1 h2
  have key : ∀ z, q (fT (fL z)) = q (fL (fT z)) := by
    refine hext (q.comp (fT.comp fL)) (q.comp (fL.comp fT)) ?_ ?_
    · change q (fT (fL x)) = q (fL (fT x))
      rw [fL0, fT0, fL0, map_mul, od_map, fT0, fT1]
      unfold od
      have e : pw (q (y * pw x)) = pw (q y) * q (pw x) := by
        rw [map_mul, pw_mul (hcomm _ _), ← pw_map q (pw x), pw_id]
      rw [map_mul q x (y * pw x * _), map_mul q (y * pw x), map_inv, pw_map q (y * pw x), e,
        map_mul q y (pw x), map_mul q x (y * _), map_mul q y (pw y)⁻¹, map_inv, pw_map q y]
      group
    · change q (fT (fL y)) = q (fL (fT y))
      rw [fL1, fT1, map_mul fL, fL1, pw_map fL, fL0]
      have h1 : pw (od y) = 1 := by
        unfold od
        rw [pw_mul (pw_comm y).inv_right, pw_inv, pw_id, mul_inv_cancel]
      rw [map_mul, map_mul, pw_map q (x * od y), map_mul q x, pw_mul (hcomm _ _), ← pw_map q (od y), h1,
        map_one, mul_one, pw_map]
  intro z
  have e : aC.1 z = fT (fL ((aL * aT)⁻¹.1 z)) := by
    have : aC = aT * aL * (aL * aT)⁻¹ := by unfold aC; group
    rw [this]; rfl
  have e2 : z = fL (fT ((aL * aT)⁻¹.1 z)) := by
    have : ((aL * aT) * (aL * aT)⁻¹).1 z = z := by rw [mul_inv_cancel]; rfl
    exact this.symm
  refine (hq1 _).1 ?_
  rw [map_mul, map_inv, mul_inv_eq_one, e, key, ← e2]

abbrev G : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 23)
noncomputable abbrev Gp : ProfiniteGrp.{0} := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of G)
instance : DiscreteTopology Gp := ⟨rfl⟩

def rA : SZ := ⟨!![0, -1; 1, 2], by simp [Matrix.det_fin_two]⟩
def rB : SZ := ⟨!![1, 3; 0, 1], by simp [Matrix.det_fin_two]⟩
def rho : F2 →* SZ := FreeGroup.lift ![rA, rB]
def red : SZ →* G := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 23))

def A1 : G := ⟨!![0, 22; 1, 2], by decide +kernel⟩
def B1 : G := ⟨!![1, 3; 0, 1], by decide +kernel⟩
def A3 : G := ⟨!![0, 22; 1, 5], by decide +kernel⟩
def B4 : G := ⟨!![2, 1; 22, 0], by decide +kernel⟩
def A5 : G := ⟨!![22, 21; 5, 9], by decide +kernel⟩
def A6 : G := ⟨!![12, 10; 21, 8], by decide +kernel⟩

noncomputable def ps : P →ₜ* Gp := lf Gp (red.comp rho)

theorem redA : red rA = A1 := Subtype.ext (by decide +kernel)
theorem redB : red rB = B1 := Subtype.ext (by decide +kernel)

noncomputable def pG (g : G) : G := pw (Q := Gp) g
theorem pG_odd (g : G) (h : g ^ 23 = 1) : pG g = 1 := by
  have := pw_fin (Q := Gp) 0 23 0 (by decide) (Nat.modEq_one) (dvd_zero _) g (by rw [pow_zero, one_mul]; exact h)
  exact this.trans (pow_zero (M := G) g)
theorem pA1 : pG A1 = 1 := pG_odd _ (Subtype.ext (by decide +kernel))
theorem pB1 : pG B1 = 1 := pG_odd _ (Subtype.ext (by decide +kernel))
theorem pB4 : pG B4 = 1 := pG_odd _ (Subtype.ext (by decide +kernel))
theorem pA3 : pG A3 = A3 := by
  have h : A3 ^ (2 ^ 3 * 1) = 1 := Subtype.ext (by decide +kernel)
  have := pw_fin (Q := Gp) 3 1 1 (by decide) rfl (dvd_refl _) A3 h
  exact this.trans (pow_one (M := G) A3)
theorem pA5 : pG A5 = A5 ^ 9 := by
  have h : A5 ^ (2 ^ 3 * 3) = 1 := Subtype.ext (by decide +kernel)
  exact pw_fin (Q := Gp) 3 3 9 (by decide) rfl (by decide) A5 h

theorem fin (hn : (IAut ⊓ nielsenSubgroup).Normal) : False := by
  have hm := (hn.conj_mem aC ⟨iC, nC⟩ aS).2
  let U : OpenNormalSubgroup P :=
    { toSubgroup := ps.toMonoidHom.ker
      isOpen' := (isOpen_discrete ({1} : Set Gp)).preimage (map_continuous ps)
      isNormal' := inferInstance }
  obtain ⟨α, hα⟩ := hm U
  have hv : ∀ g : F2, ps ((aS * aC * aS⁻¹).1 (io g)) = red (rho (α g)) := by
    intro g
    have h : ps ((aS * aC * aS⁻¹).1 (io g) * ((extend α).1 (io g))⁻¹) = 1 := hα (io g)
    rw [map_mul, map_inv, mul_inv_eq_one, ext_io] at h
    rw [h]
    exact lf_io Gp (red.comp rho) (α g)
  have hform : ∀ z, (aS * aC * aS⁻¹).1 z = fS (fT (fL (fT' (fL' (fS z))))) := fun z => rfl
  have c0 : ps x = A1 := (lf_io Gp _ _).trans (by
    change red (rho gx) = A1
    rw [show rho gx = rA by simp [rho], redA])
  have d0 : ps y = B1 := (lf_io Gp _ _).trans (by
    change red (rho gy) = B1
    rw [show rho gy = rB by simp [rho], redB])
  have pm : ∀ (f : P →ₜ* Gp) (z : P) (g : G), f z = g → f (pw z) = pG g := by
    intro f z g h; rw [pw_map, h]; rfl
  have mm : ∀ (f : P →ₜ* Gp) (z w : P) (g h : G), f z = g → f w = h → f (z * w) = (g * h : G) := by
    intro f z w g h h1 h2; rw [map_mul, h1, h2]; rfl
  have im : ∀ (f : P →ₜ* Gp) (z : P) (g : G), f z = g → f z⁻¹ = (g⁻¹ : G) := by
    intro f z g h; rw [map_inv, h]; rfl
  let f1 := ps.comp fS
  let f2 := f1.comp fT
  let f3 := f2.comp fL
  let f4 := f3.comp fT'
  let f5 := f4.comp fL'
  have c1 : f1 x = A1 := by
    change ps (fS x) = A1
    rw [fS0]
    refine (mm _ _ _ _ _ (mm _ _ _ _ _ c0 (im _ _ _ (pm _ _ _ c0))) (im _ _ _ (pm _ _ _ c0))).trans ?_
    rw [pA1]; simp; rfl
  have d1 : f1 y = B1 := by
    change ps (fS y) = B1
    rw [fS1, d0]
  have c2 : f2 x = A1 := by
    change f1 (fT x) = A1
    rw [fT0, c1]
  have d2 : f2 y = B1 := by
    change f1 (fT y) = B1
    rw [fT1]
    refine (mm _ _ _ _ _ d1 (pm _ _ _ c1)).trans ?_
    rw [pA1]; simp; rfl
  have c3 : f3 x = A3 := by
    change f2 (fL x) = A3
    rw [fL0]
    refine (mm _ _ _ _ _ c2 (mm _ _ _ _ _ d2 (im _ _ _ (pm _ _ _ d2)))).trans ?_
    rw [pB1, inv_one, mul_one]
    exact Subtype.ext (by decide +kernel)
  have d3 : f3 y = B1 := by
    change f2 (fL y) = B1
    rw [fL1, d2]
  have c4 : f4 x = A3 := by
    change f3 (fT' x) = A3
    rw [fT'0, c3]
  have d4 : f4 y = B4 := by
    change f3 (fT' y) = B4
    rw [fT'1]
    refine (mm _ _ _ _ _ d3 (im _ _ _ (pm _ _ _ c3))).trans ?_
    rw [pA3]
    refine mul_inv_eq_iff_eq_mul.2 ?_
    exact Subtype.ext (by decide +kernel)
  have c5 : f5 x = A5 := by
    change f4 (fL' x) = A5
    rw [fL'0]
    refine (mm _ _ _ _ _ c4 (im _ _ _ (mm _ _ _ _ _ d4 (im _ _ _ (pm _ _ _ d4))))).trans ?_
    rw [pB4, inv_one, mul_one]
    refine mul_inv_eq_iff_eq_mul.2 ?_
    exact Subtype.ext (by decide +kernel)
  have d5 : f5 y = B4 := by
    change f4 (fL' y) = B4
    rw [fL'1, d4]
  have c6 : f5 (fS x) = A6 := by
    rw [fS0]
    refine (mm _ _ _ _ _ (mm _ _ _ _ _ c5 (im _ _ _ (pm _ _ _ c5))) (im _ _ _ (pm _ _ _ c5))).trans ?_
    rw [pA5]
    refine mul_inv_eq_iff_eq_mul.2 (mul_inv_eq_iff_eq_mul.2 ?_)
    exact Subtype.ext (by decide +kernel)
  have d6 : f5 (fS y) = B4 := by rw [fS1, d5]
  have r0 : red (rho (α gx)) = A6 := by
    rw [← hv, hform]; exact c6
  have r1 : red (rho (α gy)) = B4 := by
    rw [← hv, hform]; exact d6
  have hC : (Cm rho).det = 9 ∨ (Cm rho).det = -9 := by
    have e0 : rho gx = rA := by simp [rho]
    have e1 : rho gy = rB := by simp [rho]
    unfold Cm
    rw [e0, e1]
    decide +kernel
  have hd : (((br (rho (α gx)).1 (rho (α gy)).1).det : ℤ) : ZMod 23) =
      (A6.1 * B4.1 - B4.1 * A6.1).det := by
    rw [← r0, ← r1]
    simp only [br, red, Matrix.det_fin_two, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
    push_cast
    simp
  have hf : (A6.1 * B4.1 - B4.1 * A6.1).det ≠ 9 ∧ (A6.1 * B4.1 - B4.1 * A6.1).det ≠ -9 := by
    decide +kernel
  rw [← hd] at hf
  rcases detkey rho α with h | h <;> rcases hC with h' | h' <;> rw [h, h'] at hf <;> simp at hf
end OMA_H_O

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265137.main) := OMA_H_O.fin
