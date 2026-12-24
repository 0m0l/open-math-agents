import OMAStatements.S_mo_234401

open OMA.S_mo_234401
open Matrix Function Submodule Module

namespace OMA.P_mo_234401

abbrev V := Fin 3 → ℝ
abbrev U := Fin 6 → ℝ

def J (p : V) : V →ₗ[ℝ] U := Matrix.mulVecLin (jacobian p)

lemma J_apply (p q : V) : J p q =
    ![2*p 0*q 0, 2*p 1*q 1, 2*p 2*q 2, p 1*q 0+p 0*q 1,
      p 2*q 1+p 1*q 2, p 2*q 0+p 0*q 2] := by
  ext i; fin_cases i <;> simp [J, jacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma J_symm (p q : V) : J p q = J q p := by
  rw [J_apply, J_apply]
  ext i; fin_cases i <;> simp <;> ring

lemma J_inj (p : V) (hp : p ≠ 0) : Injective (J p) := by
  apply (LinearMap.ker_eq_bot (f := J p)).mp
  rw [Submodule.eq_bot_iff]
  intro q hq
  rw [LinearMap.mem_ker, J_apply] at hq
  have h (i : Fin 6) := congrFun hq i
  have hp' : ∃ i, p i ≠ 0 := by
    by_contra! hh; exact hp (funext hh)
  obtain ⟨i, hi⟩ := hp'
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp at h0 h1 h2 h3 h4 h5
  fin_cases i
  · change p 0 ≠ 0 at hi
    simp [hi] at h0
    simp [h0,hi] at h3 h5
    ext k; fin_cases k <;> simp [h0,h3,h5]
  · change p 1 ≠ 0 at hi
    simp [hi] at h1
    simp [h1,hi] at h3 h4
    ext k; fin_cases k <;> simp [h1,h3,h4]
  · change p 2 ≠ 0 at hi
    simp [hi] at h2
    simp [h2,hi] at h4 h5
    ext k; fin_cases k <;> simp [h2,h4,h5]

def bil (W : Submodule ℝ U) : V →ₗ[ℝ] V →ₗ[ℝ] (U ⧸ W) where
  toFun p := W.mkQ.comp (J p)
  map_add' p q := by
    apply LinearMap.ext
    intro y
    change W.mkQ (J (p+q) y) = W.mkQ (J p y) + W.mkQ (J q y)
    rw [J_symm (p+q), map_add, map_add, J_symm y p, J_symm y q]
  map_smul' a p := by
    apply LinearMap.ext
    intro y
    change W.mkQ (J (a • p) y) = a • W.mkQ (J p y)
    rw [J_symm (a • p), map_smul, map_smul, J_symm y p]

lemma bil_symm (W : Submodule ℝ U) (p q : V) : bil W p q = bil W q p :=
  congrArg W.mkQ (J_symm p q)

lemma bil_span (W : Submodule ℝ U) (S : Submodule ℝ (U ⧸ W))
    (h : ∀ p q, bil W p q ∈ S) : S = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := W.mkQ_surjective y
  have hx : x = (x 0 / 2) • J ![1,0,0] ![1,0,0] +
      (x 1 / 2) • J ![0,1,0] ![0,1,0] + (x 2 / 2) • J ![0,0,1] ![0,0,1] +
      x 3 • J ![1,0,0] ![0,1,0] + x 4 • J ![0,1,0] ![0,0,1] +
      x 5 • J ![0,0,1] ![1,0,0] := by
    simp only [J_apply]
    ext i; fin_cases i <;> simp <;> ring
  rw [hx, map_add, map_add, map_add, map_add, map_add]
  simp only [map_smul]
  exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
    (S.smul_mem _ (h _ _)) (S.smul_mem _ (h _ _))) (S.smul_mem _ (h _ _)))
    (S.smul_mem _ (h _ _))) (S.smul_mem _ (h _ _))) (S.smul_mem _ (h _ _))

variable {Q : Type*} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]

lemma find_pair (B : V →ₗ[ℝ] V →ₗ[ℝ] Q) (sym : ∀ x y, B x y = B y x)
    (span : ∀ S : Submodule ℝ Q, (∀ x y, B x y ∈ S) → S = ⊤)
    (dim : Module.finrank ℝ Q = 3) :
    ∃ p u, LinearIndependent ℝ ![B p p, B p u] := by
  have polar (x y : V) : B x y = (2⁻¹ : ℝ) • (B (x+y) (x+y) - B x x - B y y) := by
    simp only [map_add, LinearMap.add_apply, sym y x]; module
  have diag (S : Submodule ℝ Q) (hs : ∀ x, B x x ∈ S) : S = ⊤ :=
    span S fun x y => by rw [polar]; exact S.smul_mem _ (S.sub_mem (S.sub_mem (hs _) (hs _)) (hs _))
  obtain ⟨p, hp⟩ : ∃ p, B p p ≠ 0 := by
    by_contra! h
    have he := diag ⊥ (by simpa using h)
    have := congrArg (fun S : Submodule ℝ Q => Module.finrank ℝ S) he
    simp [dim] at this
  by_contra! h
  have line (x y : V) (hx : B x x ≠ 0) : B x y ∈ ℝ ∙ B x x := by
    rw [mem_span_singleton]
    have hh := h x y
    rw [LinearIndependent.pair_iff' hx] at hh
    simpa using hh
  have all (q : V) : B q q ∈ ℝ ∙ B p p := by
    by_contra hq
    have hqq : B q q ≠ 0 := fun e => hq (e ▸ (Submodule.zero_mem _))
    obtain ⟨a, ha⟩ := mem_span_singleton.mp (line p q hp)
    obtain ⟨b, hb⟩ := mem_span_singleton.mp (line q p hqq)
    rw [← sym p q] at hb
    have hb0 : b = 0 := by
      by_contra hn
      apply hq
      have he : B q q = (b⁻¹*a) • B p p := by
        calc
          B q q = b⁻¹ • (b • B q q) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
          _ = _ := by rw [hb, ← ha, smul_smul]
      rw [he]; exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
    have hz : B p q = 0 := by simpa [hb0] using hb.symm
    have he : B (p+q) (p+q) = B p p + B q q := by
      simp [map_add, sym q p, hz]
    have hn : B (p+q) (p+q) ≠ 0 := by
      intro hh
      apply hq
      have : B q q = - B p p := by rw [he] at hh; exact eq_neg_of_add_eq_zero_right hh
      rw [this]; exact Submodule.neg_mem _ (mem_span_singleton_self _)
    have hh := line (p+q) p hn
    rw [he, map_add, LinearMap.add_apply, sym q p, hz, add_zero] at hh
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hh
    have hc0 : c ≠ 0 := by intro e; simp [e] at hc; exact hp hc.symm
    apply hq
    have hEq : B q q = (c⁻¹ - 1) • B p p := by
      have h' := congrArg (fun z : Q => c⁻¹ • z) hc
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h'
      calc
        B q q = (B p p + B q q) - B p p := by abel
        _ = _ := by rw [h']; module
    rw [hEq]; exact Submodule.smul_mem _ _ (mem_span_singleton_self _)
  have he := diag (ℝ ∙ B p p) all
  have hh := congrArg (fun S : Submodule ℝ Q => Module.finrank ℝ S) he
  simp [finrank_span_singleton hp, dim] at hh

lemma common_kernel (B : V →ₗ[ℝ] V →ₗ[ℝ] Q) (sym : ∀ x y, B x y = B y x)
    (span : ∀ S : Submodule ℝ Q, (∀ x y, B x y ∈ S) → S = ⊤)
    (dim : Module.finrank ℝ Q = 3)
    (sing : ∀ x, ∃ v, v ≠ 0 ∧ B x v = 0) :
    ∃ v, v ≠ 0 ∧ ∀ x, B v x = 0 := by
  obtain ⟨p,u,hpu⟩ := find_pair B sym span dim
  obtain ⟨v,hv,hpv⟩ := sing p
  have hD : LinearIndependent ℝ ![p,u,v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp [Fin.sum_univ_succ] at hg
    have hh := congrArg (B p) hg
    simp [map_add, map_smul, hpv] at hh
    have hi := Fintype.linearIndependent_iff.mp hpu ![g 0,g 1] (by simpa [Fin.sum_univ_succ] using hh)
    have h0 := hi 0
    have h1 := hi 1
    simp at h0 h1
    simp [h0,h1,hv,smul_eq_zero] at hg
    intro i; fin_cases i <;> simp [h0,h1,hg]
  let D := basisOfLinearIndependentOfCardEqFinrank hD (by simp [V])
  have hD' (i : Fin 3) : D i = ![p,u,v] i := by simp [D]
  have hn : Submodule.span ℝ (Set.range ![B p p,B p u]) ≠ ⊤ := by
    intro e
    have hh := congrArg (fun S : Submodule ℝ Q => Module.finrank ℝ S) e
    rw [finrank_span_eq_card hpu, finrank_top, dim] at hh
    simp at hh
  obtain ⟨w,hw⟩ : ∃ w, w ∉ Submodule.span ℝ (Set.range ![B p p,B p u]) := by
    by_contra! h; exact hn (top_unique fun x _ => h x)
  have hC : LinearIndependent ℝ ![w,B p p,B p u] := hpu.finCons hw
  let C := basisOfLinearIndependentOfCardEqFinrank hC (by simp [dim])
  let F := C.equivFun
  have hC' (i : Fin 3) : C i = ![w,B p p,B p u] i := by simp [C]
  have ha : F (B p p) = ![0,1,0] := by
    rw [← show C 1 = B p p by simp [hC']]
    ext i; fin_cases i <;> simp [F, Basis.equivFun_self]
  have hb : F (B p u) = ![0,0,1] := by
    rw [← show C 2 = B p u by simp [hC']]
    ext i; fin_cases i <;> simp [F, Basis.equivFun_self]
  let c := F (B u u)
  let d := F (B u v)
  let e := F (B v v)
  have det0 (x : V) : (Matrix.of fun i j => F (B x (D j)) i).det = 0 := by
    apply Matrix.det_eq_zero_of_not_linearIndependent_cols
    intro hi
    obtain ⟨z,hz,hxz⟩ := sing x
    have hh : ∑ i, D.repr z i • D i = z := D.sum_repr z
    have he := congrArg (fun t => F (B x t)) hh
    simp only [map_sum, map_smul, hxz, map_zero] at he
    have hzero := Fintype.linearIndependent_iff.mp hi (fun i => D.repr z i) he
    apply hz
    rw [← hh]
    simp [hzero]
  have pol (s t r : ℝ) :
      (t*c 0+r*d 0) * (t*(t*d 1+r*e 1)-s*(t*d 2+r*e 2)) +
      (t*d 0+r*e 0) * (s*(s+t*c 2+r*d 2)-t*(t*c 1+r*d 1)) = 0 := by
    have expand (z : V) : F (B (s • p + t • u + r • v) z) =
        s • F (B p z) + t • F (B u z) + r • F (B v z) := by
      simp
    have D0 : D 0 = p := hD' 0
    have D1 : D 1 = u := hD' 1
    have D2 : D 2 = v := hD' 2
    have a0 : F (B p p) 0 = 0 := congrFun ha 0
    have a1 : F (B p p) 1 = 1 := congrFun ha 1
    have a2 : F (B p p) 2 = 0 := congrFun ha 2
    have b0 : F (B p u) 0 = 0 := congrFun hb 0
    have b1 : F (B p u) 1 = 0 := congrFun hb 1
    have b2 : F (B p u) 2 = 1 := congrFun hb 2
    have hh := det0 (s • p + t • u + r • v)
    have hpv' : B v p = 0 := (sym v p).trans hpv
    have hvu' : B v u = B u v := sym v u
    simp only [Matrix.det_fin_three, Matrix.of_apply, expand, D0,D1,D2,
      hpv, hpv', hvu', sym u p, map_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      a0,a1,a2,b0,b1,b2,mul_zero,mul_one,add_zero,zero_add] at hh
    dsimp [c,d,e]
    linear_combination hh
  have hd : d 0 = 0 := by
    have h₁ := pol 1 1 0; have h₂ := pol (-1) 1 0; have h₃ := pol 0 1 0
    linear_combination (h₁+h₂-2*h₃)/2
  have he : e 0 = 0 := by
    have h₁ := pol 1 0 1; have h₂ := pol (-1) 0 1
    rw [hd] at h₁ h₂
    linear_combination (h₁+h₂)/2
  have hc : c 0 ≠ 0 := by
    intro hc
    let L : Q →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp F.toLinearMap
    have hL (i j : Fin 3) : L (B (D i) (D j)) = 0 := by
      change F (B (D i) (D j)) 0 = 0
      fin_cases i <;> fin_cases j <;> simp only [hD']
      · exact congrFun ha 0
      · exact congrFun hb 0
      · change F (B p v) 0 = 0; simp [hpv]
      · change F (B u p) 0 = 0; rw [sym u p]; exact congrFun hb 0
      · exact hc
      · exact hd
      · change F (B v p) 0 = 0; simp [sym v p,hpv]
      · change F (B v u) 0 = 0; rw [sym v u]; exact hd
      · exact he
    have hker : L.ker = ⊤ := span _ fun x y => by
      rw [LinearMap.mem_ker]
      rw [← D.sum_repr x, ← D.sum_repr y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      simp [hL]
    have hh : L w = 0 := by rw [← LinearMap.mem_ker, hker]; trivial
    rw [← show C 0 = w by simp [hC']] at hh
    change F (C 0) 0 = 0 at hh
    simp [F, Basis.equivFun_self] at hh
  have h10 := pol 0 1 0
  have h11 := pol 1 1 0
  have h12 := pol 0 1 1
  have h13 := pol 1 1 1
  have hd1 : d 1 = 0 := by simp [hd,he] at h10; exact h10.resolve_left hc
  have hd2 : d 2 = 0 := by simp [hd,he,hd1] at h11; exact h11.resolve_left hc
  have he1 : e 1 = 0 := by simp [hd,he,hd1] at h12; exact h12.resolve_left hc
  have he2 : e 2 = 0 := by simp [hd,he,hd1,hd2,he1] at h13; exact h13.resolve_left hc
  have hd' : B u v = 0 := F.injective (by change d = F 0; rw [map_zero]; ext i; fin_cases i <;> assumption)
  have he' : B v v = 0 := F.injective (by change e = F 0; rw [map_zero]; ext i; fin_cases i <;> assumption)
  refine ⟨v,hv,fun x => ?_⟩
  have h0 (i : Fin 3) : B v (D i) = 0 := by
    fin_cases i
    · rw [hD']; exact (sym v p).trans hpv
    · rw [hD']; exact (sym v u).trans hd'
    · rw [hD']; exact he'
  rw [← D.sum_repr x, map_sum]
  simp [h0]

end OMA.P_mo_234401

open OMA.P_mo_234401

theorem OMA.solution : type_of% @OMA.S_mo_234401.main := by
  intro W hW
  constructor
  · intro h
    have dim : Module.finrank ℝ (U ⧸ W) = 3 := by
      have hh := W.finrank_quotient_add_finrank
      simp [hW] at hh
      omega
    have sing (x : V) : ∃ v, v ≠ 0 ∧ bil W x v = 0 := by
      by_cases hx : x = 0
      · exact ⟨![1,0,0], by simp, by simp [hx]⟩
      obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h x hx)
      obtain ⟨v,rfl⟩ := hy.2
      refine ⟨v,fun hv => hy0 (by simp [hv]),?_⟩
      change W.mkQ (J x v) = 0
      rw [← LinearMap.mem_ker, W.ker_mkQ]
      exact hy.1
    obtain ⟨v,hv,hall⟩ := common_kernel (bil W) (bil_symm W) (bil_span W) dim sing
    refine ⟨v,hv,?_⟩
    have hle : tangentPlane v ≤ W := by
      rintro y ⟨x,rfl⟩
      have hh := hall x
      change W.mkQ (J v x) = 0 at hh
      rwa [← LinearMap.mem_ker, W.ker_mkQ] at hh
    apply (Submodule.eq_of_le_of_finrank_le hle _).symm
    rw [hW]
    change 3 ≤ Module.finrank ℝ (J v).range
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective (J v) (J_inj v hv))]
    simp [V]
  · rintro ⟨l,hl,rfl⟩ p hp
    intro he
    have hm : J p l ∈ tangentPlane l ⊓ tangentPlane p := ⟨⟨p,J_symm l p⟩,⟨l,rfl⟩⟩
    rw [he, Submodule.mem_bot] at hm
    exact hl (J_inj p hp (by simpa using hm))
