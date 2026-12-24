import OMAStatements.S_mo_159363
import Mathlib
-- Credit: @pankajarm

namespace OMA.X159363

open OMA.S_mo_159363

theorem part1 (A T L : Type) [Ring A] [AddCommGroup T] [Module A T] [AddCommGroup L] [Module A L]
    (hL : IsSimpleMod A L) :
    (Nontrivial (T →ₗ[A] L) ↔ ∃ f : T →ₗ[A] L, Function.Surjective f) := by
  obtain ⟨hnt, hsub⟩ := hL
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_ne (0 : T →ₗ[A] L)
    refine ⟨f, ?_⟩
    rcases hsub (LinearMap.range f) with h0 | h1
    · exact absurd (LinearMap.range_eq_bot.mp h0) hf
    · exact LinearMap.range_eq_top.mp h1
  · rintro ⟨f, hf⟩
    refine ⟨⟨f, 0, fun h => ?_⟩⟩
    obtain ⟨y, hy⟩ := exists_ne (0 : L)
    obtain ⟨x, rfl⟩ := hf y
    exact hy (by rw [h]; rfl)

theorem part2 (A T M₁ M₂ M₃ : Type) [Ring A]
    [AddCommGroup T] [Module A T]
    [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃]
    (ι : M₁ →ₗ[A] M₂) (π : M₂ →ₗ[A] M₃)
    (hι : Function.Injective ι) (hex : LinearMap.range ι = LinearMap.ker π) :
    Function.Injective (fun f : T →ₗ[A] M₁ => ι.comp f) ∧
      ∀ g : T →ₗ[A] M₂, π.comp g = 0 ↔ ∃ f : T →ₗ[A] M₁, ι.comp f = g := by
  refine ⟨fun f g h => ?_, fun g => ⟨fun h => ?_, ?_⟩⟩
  · ext x
    exact hι (LinearMap.congr_fun h x)
  · have hg : ∀ x, g x ∈ LinearMap.range ι := by
      intro x; rw [hex, LinearMap.mem_ker]; exact LinearMap.congr_fun h x
    let e := LinearEquiv.ofInjective ι hι
    refine ⟨(e.symm : LinearMap.range ι →ₗ[A] M₁).comp (g.codRestrict _ hg), ?_⟩
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have := LinearEquiv.ofInjective_apply ι (h := hι) (e.symm ⟨g x, hg x⟩)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm
  · rintro ⟨f, rfl⟩
    ext x
    have : ι (f x) ∈ LinearMap.ker π := hex ▸ LinearMap.mem_range_self ι (f x)
    exact this


section P3

variable {K : Type} [Field K] {n : ℕ}

def Eu (i j : Fin n) (h : i ≤ j) : upperTri K n :=
  ⟨Matrix.single i j 1, fun r c hcr => by
    rw [Matrix.single_apply]
    split_ifs with h'
    · obtain ⟨rfl, rfl⟩ := h'
      exact absurd hcr (not_lt.mpr h)
    · rfl⟩

theorem Eu_val (i j : Fin n) (h : i ≤ j) : (Eu (K := K) i j h).1 = Matrix.single i j 1 := rfl

theorem mem_diag (i : Fin n) (P : upperTri K n) : P ∈ diagIdeal K n i ↔ P.1 i i = 0 := Iff.rfl

theorem mk_diag (i : Fin n) (P : upperTri K n) :
    (Submodule.Quotient.mk P : upperTri K n ⧸ diagIdeal K n i) =
      (P.1 i i) • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_diag]
  simp

theorem mk_zero_iff (i : Fin n) (P : upperTri K n) :
    (Submodule.Quotient.mk P : upperTri K n ⧸ diagIdeal K n i) = 0 ↔ P.1 i i = 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_one_ne (i : Fin n) :
    (Submodule.Quotient.mk 1 : upperTri K n ⧸ diagIdeal K n i) ≠ 0 := by
  rw [Ne, mk_zero_iff]; simp

theorem simple (i : Fin n) : IsSimpleMod (upperTri K n) (upperTri K n ⧸ diagIdeal K n i) := by
  refine ⟨⟨⟨_, _, mk_one_ne i⟩⟩, fun U => ?_⟩
  by_cases hU : U = ⊥
  · left; exact hU
  right
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [eq_top_iff]
  intro y _
  obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hP : P.1 i i ≠ 0 := fun h => hx0 ((mk_zero_iff i P).mpr h)
  have : (Submodule.Quotient.mk Q : upperTri K n ⧸ diagIdeal K n i) =
      (Q.1 i i / P.1 i i) • Submodule.Quotient.mk P := by
    rw [mk_diag i P, mk_diag i Q, smul_smul, div_mul_cancel₀ _ hP]
  rw [this]
  exact U.smul_of_tower_mem _ hxU

theorem noniso (i j : Fin n) (hij : i ≠ j) :
    ¬ Nonempty ((upperTri K n ⧸ diagIdeal K n i) ≃ₗ[upperTri K n]
          (upperTri K n ⧸ diagIdeal K n j)) := by
  rintro ⟨e⟩
  set E : upperTri K n := Eu i i le_rfl
  have h1 : E • (Submodule.Quotient.mk 1 : upperTri K n ⧸ diagIdeal K n i) ≠ 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Ne, mk_zero_iff]
    simp [E, Eu_val]
  apply h1
  apply e.injective
  rw [LinearEquiv.map_smul, LinearEquiv.map_zero]
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk 1))
  rw [← hP, ← Submodule.Quotient.mk_smul, smul_eq_mul, mk_zero_iff]
  show ((Matrix.single i i (1 : K) : Matrix (Fin n) (Fin n) K) * P.1) j j = 0
  exact Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hij) _

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem fr1 (i : Fin n) {X : Type} [AddCommGroup X] [Module (upperTri K n) X] (x0 : X)
    (hdet : ∀ f g : X →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i), f x0 = g x0 → f = g)
    (v : X →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i))
    (hv : v x0 = Submodule.Quotient.mk 1) :
    Module.finrank K (X →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i)) = 1 := by
  have hv0 : v ≠ 0 := fun h => mk_one_ne i (by rw [← hv, h]; rfl)
  rw [finrank_eq_one_iff_of_nonzero' v hv0]
  intro w
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (w x0)
  refine ⟨P.1 i i, hdet _ _ ?_⟩
  rw [LinearMap.smul_apply, hv, ← hP, mk_diag i P]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem fr_self (i : Fin n) :
    Module.finrank K (upperTri K n →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i)) = 1 :=
  fr1 i 1 (fun _ _ h => LinearMap.ext_ring h) (diagIdeal K n i).mkQ rfl

end P3


section P3b

variable {K : Type} [Field K] {n : ℕ}

def lastF (hn0 : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩

theorem col_le (hn0 : 0 < n) (k : Fin n) :
    colIdeal K hn0 k ≤ diagIdeal K n (lastF hn0) := by
  intro P hP
  exact hP (lastF hn0) (by rw [Fin.le_def]; simp only [lastF]; omega)

def topm (hn0 : 0 < n) (k : Fin n) :
    (upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n (lastF hn0)) :=
  Submodule.mapQ _ _ LinearMap.id (fun _ hx => col_le hn0 k hx)

theorem qdet (hn0 : 0 < n) (k : Fin n) {M : Type} [AddCommGroup M] [Module (upperTri K n) M]
    (f g : (upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n] M)
    (h : f (Submodule.Quotient.mk 1) = g (Submodule.Quotient.mk 1)) : f = g :=
  Submodule.linearMap_qext _ (LinearMap.ext_ring h)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem fr_col (hn0 : 0 < n) (k : Fin n) :
    Module.finrank K ((upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n (lastF hn0))) = 1 :=
  fr1 (lastF hn0) (Submodule.Quotient.mk 1) (qdet hn0 k) (topm hn0 k) rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem zero_col (hn0 : 0 < n) (i : Fin n) (hi : i.1 + 1 < n) (k : Fin n)
    (h : (upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n i)) : h = 0 := by
  apply qdet
  rw [LinearMap.zero_apply]
  set E : upperTri K n := Eu i i le_rfl
  have hE : E ∈ colIdeal K hn0 k := by
    intro r _
    show (Matrix.single i i (1 : K) : Matrix (Fin n) (Fin n) K) r _ = 0
    rw [Matrix.single_apply]
    split_ifs with h'
    · exfalso
      have := congrArg Fin.val h'.2
      simp at this
      omega
    · rfl
  have h1 : E • (Submodule.Quotient.mk 1 : upperTri K n ⧸ colIdeal K hn0 k) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hE
  have h2 := congrArg h h1
  rw [LinearMap.map_smul, LinearMap.map_zero] at h2
  obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (h (Submodule.Quotient.mk 1))
  rw [← hP] at h2 ⊢
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mk_zero_iff] at h2
  rw [mk_zero_iff]
  have : (E * P).1 i i = P.1 i i := by
    show ((Matrix.single i i (1 : K) : Matrix (Fin n) (Fin n) K) * P.1) i i = _
    simp
  rwa [this] at h2

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem partd (hn0 : 0 < n) (i : Fin n) (hi : i.1 + 1 < n) :
    Subsingleton ((∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n i)) := by
  have hz : ∀ f : (∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n i), f = 0 := by
    intro f
    apply (LinearMap.lsum (upperTri K n) (fun k : Fin n => upperTri K n ⧸ colIdeal K hn0 k)
      K).symm.injective
    funext k
    rw [map_zero]
    exact zero_col hn0 i hi k _
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem parte (hn0 : 0 < n) :
    Module.finrank K ((∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n (lastF hn0))) = n := by
  rw [← (LinearMap.lsum (upperTri K n) (fun k : Fin n => upperTri K n ⧸ colIdeal K hn0 k)
      K).finrank_eq]
  have : ∀ k : Fin n, Module.Finite K ((upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n (lastF hn0))) :=
    fun k => Module.finite_of_finrank_eq_succ (fr_col hn0 k)
  have : ∀ k : Fin n, Module.Free K ((upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n (lastF hn0))) :=
    fun k => Module.Free.of_divisionRing K _
  rw [Module.finrank_pi_fintype]
  simp [fr_col]

def E0 (hn0 : 0 < n) : upperTri K n :=
  Eu (K := K) ⟨0, hn0⟩ (lastF hn0) (by rw [Fin.le_def]; exact Nat.zero_le _)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
def Wsub (hn0 : 0 < n) : Submodule K ((∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n (lastF hn0))) where
  carrier := {f | ∀ t, E0 (K := K) hn0 • t = 0 → f t = 0}
  add_mem' := by
    intro a b ha hb t ht
    rw [LinearMap.add_apply, ha t ht, hb t ht, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c f hf t ht
    rw [LinearMap.smul_apply, hf t ht, smul_zero]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem mem_W (hn0 : 0 < n) (f : (∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
      (upperTri K n ⧸ diagIdeal K n (lastF hn0))) :
    f ∈ Wsub hn0 ↔ ∀ t, E0 (K := K) hn0 • t = 0 → f t = 0 := Iff.rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem partf (hn0 : 0 < n) (hn : 2 ≤ n) :
    Wsub (K := K) hn0 ≠ ⊥ ∧ Wsub (K := K) hn0 ≠ ⊤ ∧
      ∀ (g : (∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k) →ₗ[upperTri K n]
          (∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k)),
        ∀ f ∈ Wsub (K := K) hn0, f.comp g ∈ Wsub hn0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hW
    set k0 : Fin n := ⟨0, hn0⟩
    let f0 := (topm (K := K) hn0 k0).comp
      (LinearMap.proj (R := upperTri K n) (φ := fun k : Fin n => upperTri K n ⧸ colIdeal K hn0 k) k0)
    have hf0 : f0 ∈ Wsub hn0 := by
      rw [mem_W]
      intro t ht
      have h0 := congrFun ht k0
      rw [Pi.smul_apply, Pi.zero_apply] at h0
      obtain ⟨N, hN⟩ := Submodule.Quotient.mk_surjective _ (t k0)
      rw [← hN, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
      have h1 := h0 k0 le_rfl
      have h2 : N.1 (lastF hn0) (lastF hn0) = 0 := by
        have : ((Matrix.single k0 (lastF hn0) (1 : K) : Matrix (Fin n) (Fin n) K) * N.1) k0
          (lastF hn0) = N.1 (lastF hn0) (lastF hn0) := by simp
        rw [← this]; exact h1
      show topm hn0 k0 (t k0) = 0
      rw [← hN]
      exact (mk_zero_iff _ N).mpr h2
    rw [hW, Submodule.mem_bot] at hf0
    have := LinearMap.congr_fun hf0 (Pi.single k0 (Submodule.Quotient.mk 1))
    simp only [f0, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
      LinearMap.zero_apply] at this
    exact mk_one_ne _ this
  · intro hW
    set k1 : Fin n := ⟨1, by omega⟩
    let f1 := (topm (K := K) hn0 k1).comp
      (LinearMap.proj (R := upperTri K n) (φ := fun k : Fin n => upperTri K n ⧸ colIdeal K hn0 k) k1)
    have hf1 : f1 ∈ Wsub hn0 := by rw [hW]; trivial
    let t : ∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k := Pi.single k1 (Submodule.Quotient.mk 1)
    have ht : E0 (K := K) hn0 • t = 0 := by
      funext k
      rw [Pi.smul_apply, Pi.zero_apply]
      by_cases hk : k = k1
      · subst hk
        simp only [t, Pi.single_eq_same]
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
        intro r hr
        show (Matrix.single (⟨0, hn0⟩ : Fin n) (lastF hn0) (1 : K) : Matrix (Fin n) (Fin n) K) r _ = 0
        rw [Matrix.single_apply]
        split_ifs with h'
        · exfalso
          have := congrArg Fin.val h'.1
          rw [Fin.le_def] at hr
          simp [k1] at this hr
          omega
        · rfl
      · simp only [t, Pi.single_eq_of_ne hk, smul_zero]
    have := (mem_W _ _).mp hf1 t ht
    simp only [f1, t, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same] at this
    exact mk_one_ne _ this
  · intro g f hf
    rw [mem_W] at hf ⊢
    intro t ht
    show f (g t) = 0
    apply hf
    rw [← LinearMap.map_smul, ht, LinearMap.map_zero]

end P3b

end OMA.X159363

theorem OMA.solution : type_of% @OMA.S_mo_159363.main := by
  refine ⟨fun A T L _ _ _ _ _ hL => OMA.X159363.part1 A T L hL,
    fun A T M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ ι π h1 h2 => OMA.X159363.part2 A T M₁ M₂ M₃ ι π h1 h2,
    fun K _ n hn => ?_⟩
  refine ⟨OMA.X159363.simple, OMA.X159363.noniso, OMA.X159363.fr_self, ?_⟩
  intro hn0 T
  exact ⟨fun i hi => OMA.X159363.partd hn0 i hi, OMA.X159363.parte hn0,
    ⟨OMA.X159363.Wsub hn0, OMA.X159363.partf hn0 hn⟩⟩
