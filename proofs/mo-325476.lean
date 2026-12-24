import OMAStatements.S_mo_325476
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_325476

namespace OMA.P_mo_325476

open Matrix Module

variable {K : Type*} [Field K] {v w : ℕ}

lemma between (T S : Submodule K (Fin w → K)) (n : ℕ) (hTS : T ≤ S)
    (h : finrank K T + n ≤ finrank K S) :
    ∃ W : Submodule K (Fin w → K), T ≤ W ∧ W ≤ S ∧ finrank K W = finrank K T + n := by
  induction n with
  | zero => exact ⟨T, le_rfl, hTS, by simp⟩
  | succ n ih =>
    obtain ⟨W, hTW, hWS, hd⟩ := ih (by omega)
    have hn : ¬ S ≤ W := fun hw => by have := Submodule.finrank_mono hw; omega
    obtain ⟨x, hx, hxW⟩ := SetLike.not_le_iff_exists.mp hn
    refine ⟨W ⊔ Submodule.span K {x}, hTW.trans le_sup_left, ?_, ?_⟩
    · exact sup_le hWS (Submodule.span_le.mpr (by simpa using hx))
    · rw [Submodule.finrank_sup_span_singleton hxW, hd, Nat.add_assoc]

lemma square {X : Matrix (Fin w) (Fin w) K} :
    X * X = 0 ↔ LinearMap.range X.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul]
  change X * X = 0 ↔ (X * X).toLin' = 0
  exact ⟨fun h => by rw [h, map_zero], fun h => Matrix.toLin'.injective (h.trans (map_zero _).symm)⟩

lemma factor (X : Matrix (Fin w) (Fin w) K) (W : Submodule K (Fin w → K))
    (hR : LinearMap.range X.mulVecLin ≤ W) (hN : W ≤ LinearMap.ker X.mulVecLin)
    (e : W →ₗ[K] (Fin v → K)) (g : (Fin v → K) →ₗ[K] W)
    (hg : g.comp e = LinearMap.id) :
    ∃ (i : Matrix (Fin v) (Fin w) K) (j : Matrix (Fin w) (Fin v) K),
      i * j = 0 ∧ j * i = X ∧ (Function.Injective g → Function.Injective j.mulVec) := by
  let f := X.mulVecLin.codRestrict W (fun x => hR ⟨x, rfl⟩)
  let i := e.comp f
  let j := W.subtype.comp g
  have hz (x : Fin v → K) : X.mulVecLin (g x) = 0 := hN (g x).property
  have he (x : W) : g (e x) = x := DFunLike.congr_fun hg x
  refine ⟨LinearMap.toMatrix' i, LinearMap.toMatrix' j, ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', map_zero]
    apply LinearMap.ext
    intro x
    change e (f (g x)) = 0
    rw [← map_zero e]
    exact congrArg e (Subtype.ext (hz x))
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun x => congrArg Subtype.val (he (f x))
  · intro hi x y hxy
    apply hi
    apply Subtype.ext
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hxy
    exact hxy

lemma springer (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔ ∃ W : Submodule K (Fin w → K),
      finrank K W = v ∧ LinearMap.range X.mulVecLin ≤ W ∧ W ≤ LinearMap.ker X.mulVecLin := by
  constructor
  · rintro ⟨i, j, hz, rfl, hj⟩
    have hk : LinearMap.range j.mulVecLin ≤ LinearMap.ker i.mulVecLin := by
      rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hz, Matrix.mulVecLin_zero]
    refine ⟨LinearMap.range j.mulVecLin, ?_, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hj, Module.finrank_fin_fun]
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_mul, LinearMap.comp_apply,
        LinearMap.mem_ker.mp (hk hx), map_zero]
  · rintro ⟨W, hd, hR, hN⟩
    let e : W ≃ₗ[K] (Fin v → K) := LinearEquiv.ofFinrankEq _ _ (by simpa using hd)
    obtain ⟨i, j, hz, hX, h⟩ := factor X W hR hN e.toLinearMap e.symm.toLinearMap
      (LinearMap.ext fun x => e.symm_apply_apply x)
    exact ⟨i, j, hz, hX, h e.symm.injective⟩

lemma pos (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔ X * X = 0 ∧ X.rank ≤ v ∧ X.rank + v ≤ w := by
  rw [springer, square]
  have hdim := X.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hdim
  change X.rank + finrank K (LinearMap.ker X.mulVecLin) = w at hdim
  constructor
  · rintro ⟨W, rfl, hR, hN⟩
    exact ⟨hR.trans hN, Submodule.finrank_mono hR, (Nat.add_le_add_left (Submodule.finrank_mono hN) _).trans_eq hdim⟩
  · rintro ⟨h, hr, hv⟩
    obtain ⟨W, hR, hN, hd⟩ := between _ _ (v - X.rank) h (by change X.rank + _ ≤ _; omega)
    exact ⟨W, by change finrank K W = X.rank + _ at hd; omega, hR, hN⟩

lemma affine (X : Matrix (Fin w) (Fin w) K) :
    InM0 v w X ↔ X * X = 0 ∧ X.rank ≤ v ∧ 2 * X.rank ≤ w := by
  constructor
  · rintro ⟨i, j, hz, rfl⟩
    have hs : (j * i) * (j * i) = 0 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc i j i, hz, Matrix.zero_mul, Matrix.mul_zero]
    have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
    rw [Fintype.card_fin] at h
    have hi := Matrix.rank_mul_le_right j i
    have hj := Matrix.rank_mul_le_left j i
    exact ⟨hs, hj.trans j.rank_le_width, by omega⟩
  · rintro ⟨hs, hr, _⟩
    obtain ⟨e, he⟩ := (finrank_le_iff_exists_linearMap
      (R := K) (M := LinearMap.range X.mulVecLin) (M' := Fin v → K)).mp (by simpa [Matrix.rank] using hr)
    obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
    obtain ⟨i, j, hz, hX, _⟩ := factor X _ le_rfl (square.mp hs) e g hg
    exact ⟨i, j, hz, hX⟩

lemma transpose_inj (A : Matrix (Fin v) (Fin w) K) :
    Function.Injective Aᵀ.mulVec ↔ Function.Surjective A.mulVec := by
  change Function.Injective Aᵀ.mulVecLin ↔ Function.Surjective A.mulVecLin
  have h := Aᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  change Aᵀ.rank + finrank K (LinearMap.ker Aᵀ.mulVecLin) = v at h
  rw [Matrix.rank_transpose] at h
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero, ← LinearMap.range_eq_top,
    Submodule.eq_top_iff_finrank_eq, Module.finrank_fin_fun]
  change finrank K (LinearMap.ker Aᵀ.mulVecLin) = 0 ↔ A.rank = v
  omega

lemma neg (X : Matrix (Fin w) (Fin w) K) : InM1Neg v w X ↔ InM1Pos v w X := by
  have ht : InM1Neg v w X ↔ InM1Pos v w Xᵀ := by
    constructor
    · rintro ⟨i, j, hz, hX, hi⟩
      exact ⟨jᵀ, iᵀ, by rw [← transpose_mul, hz, transpose_zero],
        by rw [← transpose_mul, hX], (transpose_inj i).mpr hi⟩
    · rintro ⟨i, j, hz, hX, hj⟩
      refine ⟨jᵀ, iᵀ, by rw [← transpose_mul, hz, transpose_zero],
        by rw [← transpose_mul, hX, transpose_transpose], (transpose_inj jᵀ).mp ?_⟩
      simpa using hj
  rw [ht, pos, pos, Matrix.rank_transpose, ← transpose_mul]
  rw [Matrix.transpose_eq_zero]

lemma standard (r : ℕ) (h : 2 * r ≤ w) :
    stdNilp K w r * stdNilp K w r = 0 ∧ (stdNilp K w r).rank = r := by
  let b (a : Fin r) : Fin w := ⟨a.val + r, by have := a.isLt; omega⟩
  let i : (Fin w → K) →ₗ[K] (Fin r → K) := LinearMap.pi fun a => LinearMap.proj (b a)
  let j : (Fin r → K) →ₗ[K] (Fin w → K) :=
    LinearMap.pi fun a => if ha : a.val < r then LinearMap.proj ⟨a.val, ha⟩ else 0
  have hb : Function.Injective b := by
    intro x y he
    have := congrArg Fin.val he
    apply Fin.ext
    change x.val + r = y.val + r at this
    omega
  have hi : Function.Surjective i := hb.surjective_comp_right (γ := K)
  have hj : Function.Injective j := by
    intro x y he
    funext a
    have ha : a.val < w := by have := a.isLt; omega
    simpa [j, a.isLt] using congrFun he ⟨a.val, ha⟩
  have hz : i.comp j = 0 := by
    apply LinearMap.ext
    intro x
    funext a
    simp [i, j, b, show ¬ a.val + r < r by omega]
  have hX : LinearMap.toMatrix' (j.comp i) = stdNilp K w r := by
    ext a c
    by_cases ha : a.val < r
    · have hc : (b ⟨a.val, ha⟩ = c) ↔ c.val = a.val + r := by
        rw [Fin.ext_iff]; exact eq_comm
      simp [stdNilp, j, i, ha, Pi.single_apply, hc]
    · simp [stdNilp, j, ha]
  have hL : (stdNilp K w r).mulVecLin = j.comp i := by
    rw [← Matrix.toLin'_apply', ← hX, Matrix.toLin'_toMatrix']
  refine ⟨square.mpr (LinearMap.range_le_ker_iff.mpr ?_), ?_⟩
  · rw [hL, LinearMap.comp_assoc, ← LinearMap.comp_assoc i j i, hz, LinearMap.zero_comp, LinearMap.comp_zero]
  · rw [Matrix.rank, hL, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hi),
      LinearMap.finrank_range_of_inj hj, Module.finrank_fin_fun]

lemma criterion (K : Type*) [Field K] (v w : ℕ) :
    (∀ X : Matrix (Fin w) (Fin w) K, InM1Pos v w X ↔ InM0 v w X) ↔ 2 * v ≤ w + 1 := by
  constructor
  · intro h
    obtain ⟨hs, hr⟩ := standard (K := K) (w := w) (min v (w / 2)) (by omega)
    have hm := (affine (v := v) _).mpr ⟨hs, by omega, by omega⟩
    have hp := (pos _).mp ((h _).mpr hm)
    omega
  · intro h X
    rw [pos, affine]
    exact and_congr_right (fun _ => by omega)

lemma affineOrbit (X : Matrix (Fin w) (Fin w) K) :
    InM0 v w X ↔ InNilpOrbitClosure w (min v (w / 2)) X := by
  rw [affine, InNilpOrbitClosure]
  exact and_congr_right (fun _ => by omega)

lemma posOrbit (h : v ≤ w) (X : Matrix (Fin w) (Fin w) K) :
    InM1Pos v w X ↔ InNilpOrbitClosure w (min v (w - v)) X := by
  rw [pos, InNilpOrbitClosure]
  exact and_congr_right (fun _ => by omega)

lemma reflected (X : Matrix (Fin w) (Fin w) K) (h : v ≤ w) :
    InM1Pos v w X ↔ InM1Neg (w - v) w X := by
  rw [neg, pos, pos]
  exact and_congr_right (fun _ => by omega)

end OMA.P_mo_325476

open OMA.P_mo_325476

theorem OMA.solution : type_of% @OMA.S_mo_325476.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ v w X
    have he (h : w < v) : ¬ InM1Pos v w X := fun hp => by have := (pos _).mp hp; omega
    refine ⟨affineOrbit X, (fun h => posOrbit h X), he, ?_, ?_, ?_, ?_⟩
    · intro h; rw [neg, posOrbit h]
    · intro h; rw [neg]; exact he h
    · intro _; rw [neg]
    · intro h
      have hm : min (min v (w - v)) (w / 2) = min v (w - v) := by omega
      rw [posOrbit h, affineOrbit, hm]
  · intro K _ v w
    exact ⟨criterion K v w, standard⟩
  · intro K _ v w X hv
    refine ⟨reflected X hv, ?_, springer X⟩
    · intro hw
      simp only [pos, affine]
      exact ⟨and_congr_right (fun _ => by omega), and_congr_right (fun _ => by omega)⟩
  · intro K _
    refine ⟨(fun X => affineOrbit X), (fun X => posOrbit (by decide) X), ?_, ?_⟩
    · obtain ⟨hs, hr⟩ := standard (K := K) (w := 6) 3 (by decide)
      rw [affine, pos, hr]
      simp [hs]
    · intro X
      refine ⟨reflected X (by decide), ?_⟩
      rw [neg, posOrbit (by decide), affineOrbit]
      exact Iff.rfl
