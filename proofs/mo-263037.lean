import OMAStatements.S_mo_263037
import Mathlib

-- Problem: mo-263037
-- Upstream: https://mathoverflow.net/questions/263037
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_263037
open OMA.S_mo_263037 Matrix
variable {k : Type} [Field k] {c : k}

lemma sym (x y : Fin 5 → k) : bilin c x y = bilin c y x := by
  simp [bilin, formJ, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

lemma ba (x y z : Fin 5 → k) :
    bilin c x (y + z) = bilin c x y + bilin c x z := by
  simp [bilin, mulVec_add, dotProduct_add]

lemma bs (x y : Fin 5 → k) (s : k) :
    bilin c x (s • y) = s * bilin c x y := by
  simp [bilin, mulVec_smul, dotProduct_smul]

lemma bz (x : Fin 5 → k) : bilin c x 0 = 0 := by simp [bilin]

lemma aa : bilin c (anisoVec k) (anisoVec k) = c := by
  simp [bilin, formJ, anisoVec, dotProduct, mulVec]

lemma dual (hc : c ≠ 0) (u y : Fin 5 → k)
    (yy : bilin c y y = 0) (hy : bilin c u y = 0)
    (ha : bilin c u (anisoVec k) = 0)
    (hi : ∀ a : k, a • y ≠ u) :
    ∃ z, bilin c z u = 1 ∧ bilin c z y = 0 ∧ bilin c z (anisoVec k) = 0 := by
  let P := Submodule.span k {y, anisoVec k}
  have hn : P.mkQ u ≠ 0 := by
    intro h
    obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp ((Submodule.Quotient.mk_eq_zero P).mp h)
    have h1 := congrArg (bilin c y) e
    have h2 := congrArg (bilin c (anisoVec k)) e
    rw [ba, bs, bs, yy, mul_zero, sym y u, hy, zero_add] at h1
    rw [ba, bs, bs, aa, sym (anisoVec k) u, ha, sym (anisoVec k) y] at h2
    have hb : b = 0 := by
      by_contra hb
      rw [(mul_eq_zero.mp h1).resolve_left hb, mul_zero, zero_add] at h2
      exact mul_ne_zero hb hc h2
    exact hi a (by simpa [hb] using e)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hn
  let l := f.comp P.mkQ
  let d := fun i : Fin 5 => l (Pi.single i 1)
  have ld : ∀ x : Fin 5 → k, d ⬝ᵥ x = l x := by
    intro x
    have e : ∑ i, x i • (Pi.single i 1 : Fin 5 → k) = x := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← e] -- expand both
    rw [dotProduct_sum, map_sum]
    simp [dotProduct_smul, dotProduct_single, d]
  have la : l (anisoVec k) = 0 := by
    change f (P.mkQ _) = 0
    rw [show P.mkQ (anisoVec k) = 0 from (Submodule.Quotient.mk_eq_zero P).mpr
      (Submodule.subset_span (by simp)), map_zero]
  let z := ![d 4, d 3, 0, d 1, d 0]
  have dz : d 2 = 0 := by
    rw [← ld] at la
    simpa [anisoVec, dotProduct, Fin.sum_univ_succ] using la
  have ez (x) : bilin c z x = l x := by
    rw [← ld]
    simp [z, bilin, formJ, dotProduct, mulVec, Fin.sum_univ_succ, dz]
    ring
  refine ⟨z, (ez u).trans hf, (ez y).trans ?_, (ez _).trans la⟩
  change f (P.mkQ _) = 0
  rw [show P.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero P).mpr
    (Submodule.subset_span (by simp)), map_zero]

noncomputable def scale (c t : k) (u w : Fin 5 → k) :=
  1 + vecMulVec (t • u) (w ᵥ* formJ k c)

lemma action (t : k) (u w x : Fin 5 → k) :
    scale c t u w *ᵥ x = x + (t * bilin c w x) • u := by
  rw [scale, add_mulVec, one_mulVec, vecMulVec_mulVec, bilin, dotProduct_mulVec]
  congr 1
  ext i
  simp [mul_comm, mul_left_comm, mul_assoc]

lemma determinant (t : k) (u w : Fin 5 → k) (h : bilin c w u = 1) :
    (scale c t u w).det = 1 + t := by
  have e (x y : Fin 5 → k) :
      vecMulVec x y = replicateCol Unit x * replicateRow Unit y := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec]
  rw [scale, e, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    ← dotProduct_mulVec]
  change 1 + t * bilin c w u = _
  rw [h, mul_one]

lemma leftAdd (x y z : Fin 5 → k) :
    bilin c (x + y) z = bilin c x z + bilin c y z := by
  rw [sym, ba, sym z x, sym z y]

lemma leftSmul (x y : Fin 5 → k) (t : k) :
    bilin c (t • x) y = t * bilin c x y := by
  rw [sym, bs, sym]

lemma torus (h2 : (2 : k) ≠ 0) (hc : c ≠ 0) (u y : Fin 5 → k)
    (hu : bilin c u u = 0) (yy : bilin c y y = 0) (hy : bilin c u y = 0)
    (ha : bilin c u (anisoVec k) = 0)
    (hi : ∀ a : k, a • y ≠ u) (a : kˣ) :
    ∃ g : SO5 k c, inSO4 g ∧ g.mat *ᵥ u = (a : k) • u ∧ g.mat *ᵥ y = y := by
  obtain ⟨z,zu,zy,za⟩ := dual hc u y yy hy ha hi
  let w := z + (-(bilin c z z) / 2) • u
  have wu : bilin c w u = 1 := by simp [w, leftAdd, leftSmul, zu, hu]
  have uw := (sym u w).trans wu
  have wy : bilin c w y = 0 := by simp [w, leftAdd, leftSmul, zy, hy]
  have wa : bilin c w (anisoVec k) = 0 := by simp [w, leftAdd, leftSmul, za, ha]
  have ww : bilin c w w = 0 := by
    simp only [w, leftAdd, leftSmul, ba, bs, sym u z, zu, hu]
    field_simp
    ring
  let A : k := a
  let D : k := ↑(a⁻¹)
  have ad : A * D = 1 := Units.mul_inv a
  let M := scale c (A - 1) u w * scale c (D - 1) w u
  have mx (x) : M *ᵥ x =
      x + ((D - 1) * bilin c u x) • w + ((A - 1) * bilin c w x) • u := by
    simp [M, ← mulVec_mulVec, action, ba, bs, ww]
  have pres (x y' : Fin 5 → k) : bilin c (M *ᵥ x) (M *ᵥ y') = bilin c x y' := by
    rw [mx, mx]
    simp only [leftAdd, leftSmul, ba, bs, hu, ww, uw, wu, sym x w, sym x u]
    linear_combination (bilin c u x * bilin c w y' + bilin c w x * bilin c u y') * ad
  have orth : Mᵀ * formJ k c * M = formJ k c := by
    ext i j
    have e := pres (Pi.single i 1) (Pi.single j 1)
    unfold bilin at e
    rw [← vecMul_transpose M (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc] at e
    simpa [single_dotProduct, mulVec_single, Matrix.mul_assoc, M] using e
  have det : M.det = 1 := by
    dsimp only [M]
    rw [det_mul, determinant _ _ _ wu, determinant _ _ _ uw]
    convert ad using 1
    ring
  refine ⟨⟨M, orth, det⟩, ?_, ?_, ?_⟩
  · change M *ᵥ anisoVec k = _
    simp [mx, ha, wa]
  · change M *ᵥ u = A • u
    simp [mx, hu, wu, sub_smul]
  · change M *ᵥ y = _
    simp [mx, hy, wy]

lemma dichotomy (h2 : (2 : k) ≠ 0) (hc : c ≠ 0) (F : IsotropicFlag k c) :
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g a 1) ∨
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g 1 a) := by
  by_cases h : bilin c F.e1 (anisoVec k) = 0
  · left
    intro a
    have hi (b : k) : b • F.e2 ≠ F.e1 := by
      intro e
      exact one_ne_zero (F.indep 1 (-b) (by simp [e])).1
    obtain ⟨g,hg,h1,h2'⟩ := torus h2 hc _ _ F.iso1 F.iso2 F.ortho12 h hi a
    exact ⟨g,hg,h1,0,by simpa using h2'⟩
  right
  intro a
  let t := -bilin c F.e2 (anisoVec k) / bilin c F.e1 (anisoVec k)
  let u := F.e2 + t • F.e1
  have he := (sym F.e2 F.e1).trans F.ortho12
  have hu : bilin c u u = 0 := by
    simp [u, leftAdd, leftSmul, ba, bs, F.iso1, F.iso2, F.ortho12, he]
  have hy : bilin c u F.e1 = 0 := by simp [u, leftAdd, leftSmul, he, F.iso1]
  have ha : bilin c u (anisoVec k) = 0 := by
    simp [u, t, leftAdd, leftSmul, div_mul_cancel₀ _ h]
  have hi (b : k) : b • F.e1 ≠ u := by
    intro e
    apply one_ne_zero (F.indep (t - b) 1 ?_).2
    rw [sub_smul, e, one_smul]
    unfold u
    abel
  obtain ⟨g,hg,h1,h2'⟩ := torus h2 hc _ _ hu F.iso1 hy ha hi a
  refine ⟨g,hg,by simpa using h2', (a : k) * t - t, ?_⟩
  unfold u at h1
  rw [mulVec_add, mulVec_smul, h2', smul_add, smul_smul] at h1
  rw [eq_sub_iff_add_eq.mpr h1, sub_smul]
  abel

lemma obstruction {E : Type} [Field E] (h2 : (2 : k) ≠ 0) (hc : c ≠ 0)
    (F : IsotropicFlag k c) (p q d e : kˣ →* Eˣ)
    (h : OrbitDistinguished F p q d e) : p = d ∨ q = e := by
  rcases dichotomy h2 hc F with H | H
  · left
    ext a : 1
    obtain ⟨g,i,s⟩ := H a
    simpa using h g a 1 i s
  · right
    ext a : 1
    obtain ⟨g,i,s⟩ := H a
    simpa using h g 1 a i s

lemma avoid {E : Type} [Field E] [CharZero E] (s : Finset Eˣ) :
    ∃ a : Eˣ, a ∉ s := by
  classical
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (insert 0 (s.image (fun a : Eˣ => (a : E))))
  simp only [Finset.mem_insert, not_or] at hx
  refine ⟨Units.mk0 x hx.1, fun h => hx.2 ?_⟩
  exact Finset.mem_image_of_mem (fun a : Eˣ => (a : E)) h

end OMA.Aux_mo_263037

open OMA.S_mo_263037 OMA.Aux_mo_263037

theorem OMA.solution : type_of% @OMA.S_mo_263037.main := by
  classical
  refine ⟨fun _ _ h _ hc F => dichotomy h hc F,
    fun _ _ _ _ h _ hc => obstruction h hc, ?_, ?_⟩
  · intro H E V _ _ _ act m fil step f inv
    have vanish (i : Fin (m + 1)) : ∀ x ∈ fil.step i, f x = 0 := by
      induction i using Fin.induction with
      | zero => simp [fil.bot_eq]
      | succ r ih => exact step r f inv ih
    ext x
    exact vanish (Fin.last m) x (by simp [fil.top_eq])
  intro k E _ _ _ h2 c hc v m orbits d e bad
  obtain ⟨x,hx⟩ := v.surj 1
  obtain ⟨a,ha⟩ := avoid (bad ∪ Finset.univ.image (fun r => d r x))
  obtain ⟨b,hb⟩ := avoid (bad ∪ Finset.univ.image (fun r => e r x) ∪
    bad.image (fun z => a⁻¹ * z) ∪ bad.image (fun z => z⁻¹ * a))
  simp only [Finset.mem_union, not_or] at ha hb
  refine ⟨a,b,ha.1,hb.1.1.1,?_,?_,?_⟩
  · intro h
    exact hb.1.2 (Finset.mem_image.mpr ⟨_,h,by group⟩)
  · intro h
    exact hb.2 (Finset.mem_image.mpr ⟨_,h,by group⟩)
  intro r hr
  rcases obstruction h2 hc _ _ _ _ _ hr with h | h
  · apply ha.2
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by rw [← h]; simp [unramChar, hx]⟩
  · apply hb.1.1.2
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by rw [← h]; simp [unramChar, hx]⟩
