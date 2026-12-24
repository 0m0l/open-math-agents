import OMAStatements.S_mo_489575
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic

open OMA.S_mo_489575

namespace OMA.P_mo_489575

section
variable {R A M : Type} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable (L : LeibnizAlgebroid R A M)

theorem square_left (x y : M) : L.bracket (L.bracket x x) y = 0 := by
  have h : L.bracket (L.bracket x x) y + L.bracket x (L.bracket x y) =
      0 + L.bracket x (L.bracket x y) := by
    simpa only [zero_add] using (L.leibniz x x y).symm
  exact add_right_cancel h

theorem square_span_left {u : M}
    (hu : u ∈ Submodule.span R (Set.range fun x : M => L.bracket x x)) :
    L.bracket u = 0 := by
  change u ∈ LinearMap.ker L.bracket
  refine Submodule.span_le.mpr ?_ hu
  rintro _ ⟨x, rfl⟩
  apply LinearMap.mem_ker.mpr
  ext y
  exact square_left L x y

theorem anchor_zero {u : M} (hu : u ∈ leibnizKernel L) : L.anchor u = 0 := by
  apply LinearMap.mem_ker.mp
  apply sInf_le (a := LinearMap.ker L.anchor) ?_ hu
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply LinearMap.mem_ker.mpr
    ext a
    simp [L.anchor_bracket]
  · intro x hx y
    apply LinearMap.mem_ker.mpr
    ext a
    simp [L.anchor_bracket, LinearMap.mem_ker.mp hx]
  · intro x y hy
    apply LinearMap.mem_ker.mpr
    ext a
    simp [L.anchor_bracket, LinearMap.mem_ker.mp hy]

end

abbrev Pair := ℤ × ℤ
abbrev Example := Pair × Pair

def exampleBracket (x y : Example) : Example :=
  (0, ((x.1.1 + x.1.2) * y.2.1 - (x.2.1 + x.2.2) * y.1.1,
       (x.1.1 + x.1.2) * y.2.2 - (x.2.1 + x.2.2) * y.1.2))

def exampleAlgebroid : LeibnizAlgebroid ℤ Pair Example where
  bracket := LinearMap.mk₂ ℤ exampleBracket
    (by intros; ext <;> simp [exampleBracket] <;> ring)
    (by intros; ext <;> simp [exampleBracket, smul_eq_mul] <;> ring)
    (by intros; ext <;> simp [exampleBracket] <;> ring)
    (by intros; ext <;> simp [exampleBracket, smul_eq_mul] <;> ring)
  leibniz := by intros; ext <;> simp [exampleBracket] <;> ring
  anchor := 0
  anchor_deriv := by simp
  anchor_bracket := by simp
  bracket_smul_right := by
    intros
    ext <;> simp [exampleBracket, smul_eq_mul] <;> ring

end OMA.P_mo_489575

open OMA.P_mo_489575

theorem OMA.solution : type_of% @OMA.S_mo_489575.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R A M _ _ _ _ _ _ _ L
    let K := leibnizKernel L
    have sq (x : M) : L.bracket x x ∈ K :=
      Submodule.mem_sInf.mpr fun I hI => hI.1 x
    have left (u : M) (hu : u ∈ K) (y : M) : L.bracket u y ∈ K :=
      Submodule.mem_sInf.mpr fun I hI => hI.2.1 u (Submodule.mem_sInf.mp hu I hI) y
    have right (x u : M) (hu : u ∈ K) : L.bracket x u ∈ K :=
      Submodule.mem_sInf.mpr fun I hI => hI.2.2 x u (Submodule.mem_sInf.mp hu I hI)
    let Q := M ⧸ K
    let q := K.mkQ
    let KR := K.restrictScalars R
    let F := L.bracket.compr₂ₛₗ (q.restrictScalars R)
    have hf : KR ≤ LinearMap.ker F := by
      intro u hu
      apply LinearMap.mem_ker.mpr
      ext y
      exact Submodule.Quotient.mk_eq_zero K |>.mpr (left u hu y)
    let G := KR.liftQ F hf
    have hg : KR ≤ LinearMap.ker G.flip := by
      intro u hu
      apply LinearMap.mem_ker.mpr
      ext v
      exact (Submodule.Quotient.mk_eq_zero K).mpr (right v u hu)
    let B : Q →ₗ[R] Q →ₗ[R] Q := (KR.liftQ G.flip hg).flip
    have bmk (x y : M) : B (q x) (q y) = q (L.bracket x y) := rfl
    let C := K.liftQ L.anchor (fun _ hu => LinearMap.mem_ker.mpr (anchor_zero L hu))
    have cmk (x : M) : C (q x) = L.anchor x := rfl
    let LL : LieAlgebroid R A Q :=
      { bracket := B
        leibniz := by
          rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
          change B (q x) (B (q y) (q z)) = B (B (q x) (q y)) (q z) + B (q y) (B (q x) (q z))
          rw [bmk y z, bmk x (L.bracket y z), bmk x y, bmk (L.bracket x y) z,
            bmk x z, bmk y (L.bracket x z), L.leibniz x y z, map_add]
        anchor := C
        anchor_deriv := by rintro ⟨x⟩ a b; exact L.anchor_deriv x a b
        anchor_bracket := by
          rintro ⟨x⟩ ⟨y⟩ a
          change C (B (q x) (q y)) a = C (q x) (C (q y) a) - C (q y) (C (q x) a)
          rw [bmk, cmk, cmk, cmk, L.anchor_bracket]
        bracket_smul_right := by
          rintro ⟨x⟩ ⟨y⟩ a
          change B (q x) (q (a • y)) = a • B (q x) (q y) + C (q x) a • q y
          rw [bmk x (a • y), bmk x y, cmk, L.bracket_smul_right, map_add, map_smul, map_smul]
        alt := by
          rintro ⟨x⟩
          change B (q x) (q x) = 0
          rw [bmk]
          exact (Submodule.Quotient.mk_eq_zero K).mpr (sq x) }
    refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, LL,
      ⟨q, fun x y => (bmk x y).symm, cmk⟩, K.mkQ_surjective, K.ker_mkQ, ?_⟩
    intro N _ _ _ _ L' φ
    have hk : K ≤ LinearMap.ker φ.toLinearMap := by
      apply sInf_le
      refine ⟨?_, ?_, ?_⟩
      · intro x
        exact LinearMap.mem_ker.mpr (by rw [φ.map_bracket, L'.alt])
      · intro u hu y
        exact LinearMap.mem_ker.mpr (by rw [φ.map_bracket, LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply])
      · intro y u hu
        exact LinearMap.mem_ker.mpr (by rw [φ.map_bracket, LinearMap.mem_ker.mp hu, map_zero])
    let f := K.liftQ φ.toLinearMap hk
    have fmk (x : M) : f (q x) = φ.toLinearMap x := rfl
    let ψ : LeibnizAlgebroidHom LL.toLeibnizAlgebroid L'.toLeibnizAlgebroid :=
      ⟨f, by
          rintro ⟨x⟩ ⟨y⟩
          change f (B (q x) (q y)) = L'.bracket (f (q x)) (f (q y))
          simpa only [bmk, fmk] using φ.map_bracket x y,
        by rintro ⟨x⟩; exact φ.map_anchor x⟩
    refine ⟨ψ, fmk, ?_⟩
    intro g hg'
    have he : g.toLinearMap = ψ.toLinearMap :=
      LinearMap.ext fun v => by obtain ⟨x, rfl⟩ := K.mkQ_surjective v; exact (hg' x).trans (fmk x).symm
    change g.toLinearMap = f at he
    dsimp only [ψ]
    cases g
    congr
  · intro R A M _ _ _ _ _ _ _ L u hu
    exact anchor_zero L hu
  · intro R A M _ _ _ _ _ _ _ L
    have skew (x y : M) : L.bracket x y = -L.bracket y x := by
      apply eq_neg_iff_add_eq_zero.mpr
      have h := L.alt (x + y)
      simp only [map_add, LinearMap.add_apply, L.alt, zero_add, add_zero] at h
      simpa only [add_comm] using h
    refine ⟨le_bot_iff.mp (sInf_le ?_), skew, ?_⟩
    · refine ⟨fun x => by simp [L.alt], ?_, ?_⟩
      · intro u hu y
        simp [(Submodule.mem_bot A).mp hu]
      · intro y u hu
        simp [(Submodule.mem_bot A).mp hu]
    · intro a x y
      rw [skew (a • x) y, L.bracket_smul_right, skew y x, smul_neg]
      abel
  · intro R M _ _ _ L
    let S := Submodule.span R (Set.range fun x : M => L.bracket x x)
    have sq (x : M) : L.bracket x x ∈ S := Submodule.subset_span ⟨x, rfl⟩
    have mix (x y : M) : L.bracket x y + L.bracket y x ∈ S := by
      have h := S.sub_mem (S.sub_mem (sq (x + y)) (sq x)) (sq y)
      convert h using 1 <;> simp only [map_add, LinearMap.add_apply] <;> abel
    have eq : leibnizKernel L = S := by
      apply le_antisymm
      · exact sInf_le
          ⟨sq, fun u hu y => by rw [square_span_left L hu, LinearMap.zero_apply]; exact S.zero_mem,
            fun y u hu => by simpa [square_span_left L hu] using mix y u⟩
      · change Submodule.span R _ ≤ leibnizKernel L
        apply Submodule.span_le.mpr
        rintro _ ⟨x, rfl⟩
        exact Submodule.mem_sInf.mpr fun _ h => h.1 x
    refine ⟨eq, fun u hu y => ?_⟩
    have hu' : u ∈ S := eq ▸ hu
    rw [square_span_left L hu', LinearMap.zero_apply]
  · let x : Example := ((1, 0), (0, 1))
    let y : Example := ((1, 0), (0, 0))
    let a : Pair := (1, 0)
    have h : exampleAlgebroid.bracket (a • exampleAlgebroid.bracket x x) y ≠ 0 := by
      intro he
      have hp := congrArg (fun v : Example => v.2.1) he
      change (1 : ℤ) = 0 at hp
      exact one_ne_zero hp
    refine ⟨Example, inferInstance, inferInstance, exampleAlgebroid, x, y, a, ?_, h⟩
    intro hm
    apply h
    rw [square_span_left exampleAlgebroid hm, LinearMap.zero_apply]
