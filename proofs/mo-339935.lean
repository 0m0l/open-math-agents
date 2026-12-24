import OMAStatements.S_mo_339935
import Mathlib
-- Credit: @pankajarm
namespace OMA.X261A

open OMA.S_mo_339935
open scoped RealInnerProductSpace

section gen
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Cross E)

theorem anti (u v : E) : c.m u v = - c.m v u := by
  have h := c.alt (u + v)
  simp only [map_add, LinearMap.add_apply, c.alt, zero_add, add_zero] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact h

theorem inner_self_left (u v : E) : ⟪u, c.m u v⟫ = 0 := by
  rw [← c.cyc, c.alt, inner_zero_left]

theorem inner_self_right (u v : E) : ⟪c.m u v, v⟫ = 0 := by
  rw [c.cyc, c.alt, inner_zero_right]

theorem inner_self_left' (u v : E) : ⟪c.m u v, u⟫ = 0 := by
  rw [anti, inner_neg_left, inner_self_right, neg_zero]

theorem pgram (u v w : E) : ⟪c.m u v, c.m u w⟫ = ⟪u,u⟫*⟪v,w⟫ - ⟪u,v⟫*⟪u,w⟫ := by
  have h := c.gram u (v + w)
  simp only [map_add, inner_add_left, inner_add_right] at h
  rw [c.gram u v, c.gram u w] at h
  have hc : ⟪c.m u w, c.m u v⟫ = ⟪c.m u v, c.m u w⟫ := real_inner_comm _ _
  have hc2 : ⟪w,v⟫ = ⟪v,w⟫ := real_inner_comm _ _
  linear_combination h / 2 - hc / 2 + ⟪u,u⟫ / 2 * hc2

theorem dcross (u v : E) : c.m u (c.m u v) = -(⟪u,u⟫ • v) + ⟪u,v⟫ • u := by
  apply ext_inner_right ℝ
  intro w
  rw [anti, inner_neg_left, c.cyc, pgram]
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
  ring

theorem dcross_unit {u v : E} (hu : ⟪u,u⟫ = 1) (huv : ⟪u,v⟫ = 0) : c.m u (c.m u v) = -v := by
  rw [dcross, hu, huv]; simp

theorem dcross_pol (u w v : E) : c.m u (c.m w v) + c.m w (c.m u v) =
    -((2*⟪u,w⟫) • v) + ⟪u,v⟫ • w + ⟪w,v⟫ • u := by
  have h := dcross c (u + w) v
  have h1 := dcross c u v
  have h2 := dcross c w v
  simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at h
  rw [real_inner_comm u w] at h
  linear_combination (norm := module) h - h1 - h2

theorem cyc3 {u v w : E} (huv : ⟪u,v⟫ = 0) (huw : ⟪u,w⟫ = 0) (hvw : ⟪v,w⟫ = 0) :
    c.m u (c.m v w) = c.m w (c.m u v) := by
  have P : ∀ p q r : E, ⟪p,q⟫ = 0 → ⟪p,r⟫ = 0 → ⟪q,r⟫ = 0 → c.m p (c.m q r) = c.m q (c.m r p) := by
    intro p q r hpq hpr hqr
    have h := dcross_pol c p q r
    rw [hpq, hpr, hqr] at h
    simp only [mul_zero, zero_smul, neg_zero, add_zero] at h
    rw [anti c r p, map_neg, eq_neg_of_add_eq_zero_left h]
  rw [P u v w huv huw hvw, P v w u hvw (by rw [real_inner_comm]; exact huv)
    (by rw [real_inner_comm]; exact huw)]

end gen

section tab
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Cross E)

def vec (a b d : E) : Fin 7 → E :=
  ![a, b, c.m a b, d, c.m a d, c.m b d, c.m (c.m a b) d]

def sg : Fin 7 → Fin 7 → ℝ :=
  ![![0, 1, -1, 1, -1, -1, 1], ![-1, 0, 1, 1, 1, -1, -1], ![1, -1, 0, 1, -1, 1, -1], ![-1, -1, -1, 0, 1, 1, 1], ![1, -1, 1, -1, 0, -1, 1], ![1, 1, -1, -1, 1, 0, -1], ![-1, 1, 1, -1, -1, 1, 0]]

def ix : Fin 7 → Fin 7 → Fin 7 :=
  ![![0, 2, 1, 4, 3, 6, 5], ![2, 0, 0, 5, 6, 3, 4], ![1, 0, 0, 6, 5, 4, 3], ![4, 5, 6, 0, 0, 1, 2], ![3, 6, 5, 0, 0, 2, 1], ![6, 3, 4, 1, 2, 0, 0], ![5, 4, 3, 2, 1, 0, 0]]

theorem table {a b d : E} (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) (hd : ⟪d,d⟫ = 1)
    (hab : ⟪a,b⟫ = 0) (had : ⟪a,d⟫ = 0) (hbd : ⟪b,d⟫ = 0) (habd : ⟪c.m a b, d⟫ = 0) :
    ∀ i j, c.m (vec c a b d i) (vec c a b d j) = sg i j • vec c a b d (ix i j) := by
  have hba : ⟪b,a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hda : ⟪d,a⟫ = 0 := by rw [real_inner_comm]; exact had
  have hdb : ⟪d,b⟫ = 0 := by rw [real_inner_comm]; exact hbd
  have hdab : ⟪d,c.m a b⟫ = 0 := by rw [real_inner_comm]; exact habd
  have hn3 : ⟪c.m a b, c.m a b⟫ = 1 := by rw [c.gram, ha, hb, hab]; norm_num
  have o_a_ab : ⟪a, c.m a b⟫ = 0 := inner_self_left c a b
  have o_b_ab : ⟪b, c.m a b⟫ = 0 := by rw [real_inner_comm]; exact inner_self_right c a b
  have o_ab_a : ⟪c.m a b, a⟫ = 0 := inner_self_left' c a b
  have o_ab_b : ⟪c.m a b, b⟫ = 0 := inner_self_right c a b
  have o_ad_b : ⟪c.m a d, b⟫ = 0 := by
    rw [c.cyc, anti c d b, inner_neg_right, ← c.cyc, habd, neg_zero]
  have o_ad_d : ⟪c.m a d, d⟫ = 0 := inner_self_right c a d
  have o_ad_ab : ⟪c.m a d, c.m a b⟫ = 0 := by rw [pgram, ha, hdb, had, hab]; ring
  have o_bd_ab : ⟪c.m b d, c.m a b⟫ = 0 := by
    rw [anti c a b, inner_neg_right, pgram, hda, hbd]; ring
  have o_bd_d : ⟪c.m b d, d⟫ = 0 := inner_self_right c b d
  have f02 : c.m a (c.m a b) = -b := dcross_unit c ha hab
  have f04 : c.m a (c.m a d) = -d := dcross_unit c ha had
  have f05 : c.m a (c.m b d) = -(c.m (c.m a b) d) := by rw [cyc3 c hab had hbd, anti c d]
  have f06 : c.m a (c.m (c.m a b) d) = c.m b d := by
    rw [cyc3 c o_a_ab had habd, f02, map_neg, anti c d b, neg_neg]
  have f12 : c.m b (c.m a b) = a := by rw [anti c a b, map_neg, dcross_unit c hb hba, neg_neg]
  have f14 : c.m b (c.m a d) = c.m (c.m a b) d := by
    rw [cyc3 c hba hbd had, anti c b a, map_neg, anti c d (c.m a b), neg_neg]
  have f15 : c.m b (c.m b d) = -d := dcross_unit c hb hbd
  have f16 : c.m b (c.m (c.m a b) d) = -(c.m a d) := by
    rw [cyc3 c o_b_ab hbd habd, f12, anti c d a]
  have f24 : c.m (c.m a b) (c.m a d) = -(c.m b d) := by
    rw [cyc3 c o_ab_a habd had, anti c (c.m a b) a, f02, neg_neg, anti c d b]
  have f25 : c.m (c.m a b) (c.m b d) = c.m a d := by
    rw [cyc3 c o_ab_b habd hbd, anti c (c.m a b) b, f12, map_neg, anti c d a, neg_neg]
  have f26 : c.m (c.m a b) (c.m (c.m a b) d) = -d := dcross_unit c hn3 habd
  have f34 : c.m d (c.m a d) = a := by rw [anti c a d, map_neg, dcross_unit c hd hda, neg_neg]
  have f35 : c.m d (c.m b d) = b := by rw [anti c b d, map_neg, dcross_unit c hd hdb, neg_neg]
  have f36 : c.m d (c.m (c.m a b) d) = c.m a b := by
    rw [anti c (c.m a b) d, map_neg, dcross_unit c hd hdab, neg_neg]
  have f45 : c.m (c.m a d) (c.m b d) = -(c.m a b) := by
    rw [cyc3 c o_ad_b o_ad_d hbd, anti c (c.m a d) b, f14, map_neg, f36]
  have f46 : c.m (c.m a d) (c.m (c.m a b) d) = b := by
    rw [cyc3 c o_ad_ab o_ad_d habd, anti c (c.m a d) (c.m a b), f24, neg_neg, f35]
  have f56 : c.m (c.m b d) (c.m (c.m a b) d) = -a := by
    rw [cyc3 c o_bd_ab o_bd_d habd, anti c (c.m b d) (c.m a b), f25, map_neg, f34]
  have g10 : c.m b a = -(c.m a b) := anti c b a
  have g20 : c.m (c.m a b) a = b := by rw [anti c (c.m a b) a, f02, neg_neg]
  have g30 : c.m d a = -(c.m a d) := anti c d a
  have g40 : c.m (c.m a d) a = d := by rw [anti c (c.m a d) a, f04, neg_neg]
  have g50 : c.m (c.m b d) a = (c.m (c.m a b) d) := by rw [anti c (c.m b d) a, f05, neg_neg]
  have g60 : c.m (c.m (c.m a b) d) a = -(c.m b d) := by rw [anti c (c.m (c.m a b) d) a, f06]
  have g21 : c.m (c.m a b) b = -a := by rw [anti c (c.m a b) b, f12]
  have g31 : c.m d b = -(c.m b d) := anti c d b
  have g41 : c.m (c.m a d) b = -(c.m (c.m a b) d) := by rw [anti c (c.m a d) b, f14]
  have g51 : c.m (c.m b d) b = d := by rw [anti c (c.m b d) b, f15, neg_neg]
  have g61 : c.m (c.m (c.m a b) d) b = (c.m a d) := by rw [anti c (c.m (c.m a b) d) b, f16, neg_neg]
  have g32 : c.m d (c.m a b) = -(c.m (c.m a b) d) := anti c d (c.m a b)
  have g42 : c.m (c.m a d) (c.m a b) = (c.m b d) := by rw [anti c (c.m a d) (c.m a b), f24, neg_neg]
  have g52 : c.m (c.m b d) (c.m a b) = -(c.m a d) := by rw [anti c (c.m b d) (c.m a b), f25]
  have g62 : c.m (c.m (c.m a b) d) (c.m a b) = d := by rw [anti c (c.m (c.m a b) d) (c.m a b), f26, neg_neg]
  have g43 : c.m (c.m a d) d = -a := by rw [anti c (c.m a d) d, f34]
  have g53 : c.m (c.m b d) d = -b := by rw [anti c (c.m b d) d, f35]
  have g63 : c.m (c.m (c.m a b) d) d = -(c.m a b) := by rw [anti c (c.m (c.m a b) d) d, f36]
  have g54 : c.m (c.m b d) (c.m a d) = (c.m a b) := by rw [anti c (c.m b d) (c.m a d), f45, neg_neg]
  have g64 : c.m (c.m (c.m a b) d) (c.m a d) = -b := by rw [anti c (c.m (c.m a b) d) (c.m a d), f46]
  have g65 : c.m (c.m (c.m a b) d) (c.m b d) = a := by rw [anti c (c.m (c.m a b) d) (c.m b d), f56, neg_neg]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [vec, sg, ix, c.alt, g10, f02, g20, g30, f04, g40, f05, g50, f06, g60, f12, g21, g31, f14, g41, f15, g51, f16, g61, g32, f24, g42, f25, g52, f26, g62, f34, g43, f35, g53, f36, g63, f45, g54, f46, g64, f56, g65]

end tab

section fin
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Cross E)

theorem ix_inv : ∀ i j : Fin 7, i ≠ j → ix i (ix i j) = j ∧ sg i (ix i j) ≠ 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [ix, sg]

theorem vec_orthonormal {a b d : E} (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) (hd : ⟪d,d⟫ = 1)
    (hab : ⟪a,b⟫ = 0) (had : ⟪a,d⟫ = 0) (hbd : ⟪b,d⟫ = 0) (habd : ⟪c.m a b, d⟫ = 0) :
    Orthonormal ℝ (vec c a b d) := by
  rw [orthonormal_iff_ite]
  intro i j
  split_ifs with hij
  · subst hij
    have hn3 : ⟪c.m a b, c.m a b⟫ = 1 := by rw [c.gram, ha, hb, hab]; norm_num
    have hn5 : ⟪c.m a d, c.m a d⟫ = 1 := by rw [c.gram, ha, hd, had]; norm_num
    have hn6 : ⟪c.m b d, c.m b d⟫ = 1 := by rw [c.gram, hb, hd, hbd]; norm_num
    have hn7 : ⟪c.m (c.m a b) d, c.m (c.m a b) d⟫ = 1 := by rw [c.gram, hn3, hd, habd]; norm_num
    fin_cases i
    · exact ha
    · exact hb
    · exact hn3
    · exact hd
    · exact hn5
    · exact hn6
    · exact hn7
  · obtain ⟨h1, h2⟩ := ix_inv i j hij
    have h0 := inner_self_left c (vec c a b d i) (vec c a b d (ix i j))
    rw [table c ha hb hd hab had hbd habd, h1, real_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left h2

theorem exists_orth [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) (u1 u2 u3 : E) :
    ∃ v : E, ⟪v,v⟫ = 1 ∧ ⟪u1,v⟫ = 0 ∧ ⟪u2,v⟫ = 0 ∧ ⟪u3,v⟫ = 0 := by
  set K := Submodule.span ℝ (Set.range ![u1, u2, u3]) with hK
  have h1 : Module.finrank ℝ K ≤ 3 := by
    have := finrank_range_le_card (R := ℝ) ![u1, u2, u3]
    simpa [Set.finrank] using this
  have h2 := K.finrank_add_finrank_orthogonal
  have hne : Kᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, hE] at h2
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmem : ∀ u ∈ K, ⟪u, v⟫ = 0 := fun u hu => (Submodule.mem_orthogonal K v).1 hv u hu
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  · rw [real_inner_smul_right, hmem u1 (Submodule.subset_span ⟨0, rfl⟩), mul_zero]
  · rw [real_inner_smul_right, hmem u2 (Submodule.subset_span ⟨1, rfl⟩), mul_zero]
  · rw [real_inner_smul_right, hmem u3 (Submodule.subset_span ⟨2, rfl⟩), mul_zero]

theorem exists_special [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) (x : E) :
    ∃ b d : E, ⟪b,b⟫ = 1 ∧ ⟪d,d⟫ = 1 ∧ ⟪x,b⟫ = 0 ∧ ⟪x,d⟫ = 0 ∧ ⟪b,d⟫ = 0 ∧
      ⟪c.m x b, d⟫ = 0 := by
  obtain ⟨b, hb, hxb, -, -⟩ := exists_orth hE x x x
  obtain ⟨d, hd, hxd, hbd, hxbd⟩ := exists_orth hE x b (c.m x b)
  exact ⟨b, d, hb, hd, hxb, hxd, hbd, hxbd⟩

theorem map_vec [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 7) {a b d a' b' d' : E}
    (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) (hd : ⟪d,d⟫ = 1)
    (hab : ⟪a,b⟫ = 0) (had : ⟪a,d⟫ = 0) (hbd : ⟪b,d⟫ = 0) (habd : ⟪c.m a b, d⟫ = 0)
    (ha' : ⟪a',a'⟫ = 1) (hb' : ⟪b',b'⟫ = 1) (hd' : ⟪d',d'⟫ = 1)
    (hab' : ⟪a',b'⟫ = 0) (had' : ⟪a',d'⟫ = 0) (hbd' : ⟪b',d'⟫ = 0) (habd' : ⟪c.m a' b', d'⟫ = 0) :
    ∃ F : E ≃ₗᵢ[ℝ] E, Gtwo c F ∧ F a = a' := by
  have o1 := vec_orthonormal c ha hb hd hab had hbd habd
  have o2 := vec_orthonormal c ha' hb' hd' hab' had' hbd' habd'
  have hc : Fintype.card (Fin 7) = Module.finrank ℝ E := by simp [hE]
  let C1 := basisOfOrthonormalOfCardEqFinrank o1 hc
  let C2 := basisOfOrthonormalOfCardEqFinrank o2 hc
  have hC1 : ⇑C1 = vec c a b d := coe_basisOfOrthonormalOfCardEqFinrank o1 hc
  have hC2 : ⇑C2 = vec c a' b' d' := coe_basisOfOrthonormalOfCardEqFinrank o2 hc
  let B1 := C1.toOrthonormalBasis (by rw [hC1]; exact o1)
  let B2 := C2.toOrthonormalBasis (by rw [hC2]; exact o2)
  have hB1 : ⇑B1 = vec c a b d := by rw [Module.Basis.coe_toOrthonormalBasis, hC1]
  have hB2 : ⇑B2 = vec c a' b' d' := by rw [Module.Basis.coe_toOrthonormalBasis, hC2]
  set F := B1.equiv B2 (Equiv.refl _) with hFdef
  have hF : ∀ i, F (vec c a b d i) = vec c a' b' d' i := by
    intro i
    have := B1.equiv_apply_basis B2 (Equiv.refl _) i
    rw [hB1, hB2] at this
    exact this
  refine ⟨F, ?_, hF 0⟩
  have hbil : c.m.compr₂ F.toLinearMap =
      c.m.compl₁₂ F.toLinearMap F.toLinearMap := by
    apply LinearMap.ext_basis C1 C1
    intro i j
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, hC1]
    show F (c.m (vec c a b d i) (vec c a b d j)) = c.m (F (vec c a b d i)) (F (vec c a b d j))
    rw [hF i, hF j, table c ha hb hd hab had hbd habd, map_smul, hF,
      table c ha' hb' hd' hab' had' hbd' habd']
  intro u v
  have := LinearMap.congr_fun₂ hbil u v
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply] at this
  exact this

end fin

section fin2
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : Cross E)

theorem decomp {x : E} (hx : ⟪x,x⟫ = 1) (w : E) : ∃ β : ℝ, ∃ w' : E, ⟪x,w'⟫ = 0 ∧ w = β • x + w' :=
  ⟨⟪x,w⟫, w - ⟪x,w⟫ • x, by rw [inner_sub_right, real_inner_smul_right, hx]; ring, by abel⟩

theorem gtwo_plane {x : E} {F : E ≃ₗᵢ[ℝ] E} (hFx : F x = x) (hG : Gtwo c F) :
    PlaneStructure c x F :=
  ⟨fun v _ => by rw [hG, hFx], fun u v w _ _ _ => by
    rw [← hG, LinearIsometryEquiv.inner_map_map]⟩

theorem plane_gtwo {x : E} (hx : ⟪x,x⟫ = 1) {F : E ≃ₗᵢ[ℝ] E} (hFx : F x = x)
    (hP : PlaneStructure c x F) : Gtwo c F := by
  obtain ⟨h1, h2⟩ := hP
  have hpp : ∀ u v, ⟪x,u⟫ = 0 → ⟪x,v⟫ = 0 → F (c.m u v) = c.m (F u) (F v) := by
    intro u v hu hv
    apply ext_inner_right ℝ
    intro z
    obtain ⟨w, rfl⟩ := F.surjective z
    obtain ⟨β, w', hw', rfl⟩ := decomp hx w
    have key : ⟪c.m (F u) (F v), x⟫ = ⟪c.m u v, x⟫ := by
      rw [c.cyc, c.cyc, anti c (F v) x, anti c v x, inner_neg_right, inner_neg_right, ← h1 v hv,
        LinearIsometryEquiv.inner_map_map]
    rw [LinearIsometryEquiv.inner_map_map, map_add, map_smul, hFx, inner_add_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, h2 u v w' hu hv hw', key]
  intro u v
  obtain ⟨α, u', hu', rfl⟩ := decomp hx u
  obtain ⟨β, v', hv', rfl⟩ := decomp hx v
  have e1 : F (c.m x v') = c.m x (F v') := h1 v' hv'
  have e2 : F (c.m u' x) = c.m (F u') x := by
    rw [anti c u' x, map_neg, h1 u' hu', anti c x (F u'), neg_neg]
  have e3 : F (c.m u' v') = c.m (F u') (F v') := hpp u' v' hu' hv'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hFx, e1, e2, e3, c.alt,
    smul_zero, map_zero]

theorem gtwo_symm {G : E ≃ₗᵢ[ℝ] E} (hG : Gtwo c G) : Gtwo c G.symm := by
  intro u v
  apply G.injective
  rw [LinearIsometryEquiv.apply_symm_apply, hG, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem gtwo_trans {F G : E ≃ₗᵢ[ℝ] E} (hF : Gtwo c F) (hG : Gtwo c G) : Gtwo c (F.trans G) := by
  intro u v
  simp only [LinearIsometryEquiv.trans_apply]
  rw [hF, hG]

theorem all_parts (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 7) (c : Cross E) (x : E) (hx : ‖x‖ = 1) :
    (∀ y : E, ‖y‖ = 1 → ∃ F : E ≃ₗᵢ[ℝ] E, Gtwo c F ∧ F x = y) ∧
    (∀ y : E, ⟪x,y⟫ = 0 → ⟪x,c.m x y⟫ = 0 ∧ c.m x (c.m x y) = -y) ∧
    (∀ F : E ≃ₗᵢ[ℝ] E, F x = x → (Gtwo c F ↔ PlaneStructure c x F)) ∧
    (∀ F G : E ≃ₗᵢ[ℝ] E, Gtwo c F → Gtwo c G →
      (F x = G x ↔ ∃ H : E ≃ₗᵢ[ℝ] E, H x = x ∧ PlaneStructure c x H ∧ H.trans G = F)) := by
  have hx' : ⟪x,x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : ⟪y,y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
    obtain ⟨b, d, hb, hd, hxb, hxd, hbd, hxbd⟩ := exists_special c hE x
    obtain ⟨b', d', hb', hd', hxb', hxd', hbd', hxbd'⟩ := exists_special c hE y
    exact map_vec c hE hx' hb hd hxb hxd hbd hxbd hy' hb' hd' hxb' hxd' hbd' hxbd'
  · intro y hy
    exact ⟨inner_self_left c x y, dcross_unit c hx' hy⟩
  · intro F hFx
    exact ⟨gtwo_plane c hFx, plane_gtwo c hx' hFx⟩
  · intro F G hF hG
    constructor
    · intro hFG
      have hHx : (F.trans G.symm) x = x := by
        rw [LinearIsometryEquiv.trans_apply, hFG, LinearIsometryEquiv.symm_apply_apply]
      refine ⟨F.trans G.symm, hHx, gtwo_plane c hHx (gtwo_trans c hF (gtwo_symm c hG)), ?_⟩
      ext v
      simp
    · rintro ⟨H, hH, -, rfl⟩
      rw [LinearIsometryEquiv.trans_apply, hH]

end fin2
end OMA.X261A

theorem OMA.solution : type_of% @OMA.S_mo_339935.main :=
  fun E _ _ _ hE c x hx => OMA.X261A.all_parts E hE c x hx
