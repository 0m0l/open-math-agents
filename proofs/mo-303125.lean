import OMAStatements.S_mo_303125
import Mathlib

namespace W21mo303125

open OMA.S_mo_303125

def e0 : Fin 2 → Int := fun i => if i.val = 0 then 1 else 0

lemma sig_lin {n : Nat} (T : RealTorus n) (a b : Int) (f g : Fin n → Int) (i : Fin n) :
    T.sigma (fun j => a * f j + b * g j) i = a * T.sigma f i + b * T.sigma g i := by
  have h := T.sigma_add (fun j => a * f j) (fun j => b * g j) i
  rw [h, T.sigma_smul, T.sigma_smul]

lemma map_lin {n m : Nat} {T₁ : RealTorus n} {T₂ : RealTorus m} (φ : RealTorusHom T₁ T₂)
    (a b : Int) (f g : Fin n → Int) (i : Fin m) :
    φ.map (fun j => a * f j + b * g j) i = a * φ.map f i + b * φ.map g i := by
  have h := φ.map_add (fun j => a * f j) (fun j => b * g j) i
  rw [h, φ.map_smul, φ.map_smul]

lemma dhom_apply {n : Nat} {T : RealTorus n} (g : DeligneHom T) (x : Fin 2 → Int) (i : Fin n) :
    g.map x i = x 0 * g.map e0 i + x 1 * T.sigma (g.map e0) i := by
  have hx : x = fun j => x 0 * e0 j + x 1 * deligneTorus.sigma e0 j := by
    funext j; fin_cases j <;> simp [e0, deligneTorus]
  have hσ : T.sigma (g.map e0) i = g.map (deligneTorus.sigma e0) i := (g.map_sigma e0 i).symm
  rw [hσ]
  conv_lhs => rw [hx]
  exact map_lin g _ _ _ _ i

def mkHom {n : Nat} (T : RealTorus n) (μ : Fin n → Int) : DeligneHom T where
  map x i := x 0 * μ i + x 1 * T.sigma μ i
  map_add x y i := by simp only; ring
  map_smul c x i := by simp only; ring
  map_sigma x i := by
    show (deligneTorus.sigma x) 0 * μ i + (deligneTorus.sigma x) 1 * T.sigma μ i =
      T.sigma (fun j => x 0 * μ j + x 1 * T.sigma μ j) i
    rw [sig_lin, T.sigma_invol]
    simp [deligneTorus]
    ring

lemma lift_iff (n m : Nat) (T : RealTorus n) (pi : RealTorusHom T (anisotropicTorus m))
    (hAd : DeligneHom (anisotropicTorus m)) :
    (∃ h : DeligneHom T, LiftsHom pi hAd h) ↔
      (∃ μ : Fin n → Int, ∀ i : Fin m, pi.map μ i = hodgeCochar hAd i) := by
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨hodgeCochar h, fun i => hl _ i⟩
  · rintro ⟨μ, hμ⟩
    refine ⟨mkHom T μ, fun x i => ?_⟩
    show pi.map (fun j => x 0 * μ j + x 1 * T.sigma μ j) i = hAd.map x i
    rw [map_lin, pi.map_sigma, dhom_apply hAd x i, hμ]
    show x 0 * hodgeCochar hAd i + x 1 * (-(pi.map μ i)) =
      x 0 * hAd.map e0 i + x 1 * (-(hAd.map e0 i))
    rw [hμ]; rfl

end W21mo303125

open OMA.S_mo_303125 W21mo303125 in
theorem OMA.solution : type_of% @OMA.S_mo_303125.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n m T pi hAd roots
    refine ⟨lift_iff n m T pi hAd, fun h hl => ⟨fun i => ?_, fun α _ => ?_⟩⟩
    · show pi.map (h.map (fun _ => 1)) i = 0
      rw [hl, dhom_apply hAd]
      simp [anisotropicTorus]
    · congr 1
      funext i
      exact hl _ i
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro α hα
      simp only [a1Roots, List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl
      · right; right; simp [hodgeCochar, pgl2ShimuraHom]
      · left; simp [hodgeCochar, pgl2ShimuraHom]
    · intro X Y i
      fin_cases i <;> simp [sl2CartanInv] <;> ring
    · intro X Y i
      fin_cases i <;> simp [sl2CartanInv, sl2Bracket] <;> ring
    · intro X i
      fin_cases i <;> simp [sl2CartanInv]
    · rintro X ⟨i, hi⟩
      simp [OMA.S_mo_303125.killingForm, sl2Bracket, sl2CartanInv, basis3]
      fin_cases i <;> simp at hi <;>
        nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 2), mul_self_pos.2 hi]
    · intro h
      have := h (basis3 0) ⟨0, by simp [basis3]⟩
      simp [OMA.S_mo_303125.killingForm, sl2Bracket, basis3] at this
    · rintro X ⟨i, hi⟩
      simp [OMA.S_mo_303125.killingForm, so3Bracket, basis3]
      fin_cases i <;> simp at hi <;>
        nlinarith [sq_nonneg (X 0), sq_nonneg (X 1), sq_nonneg (X 2), mul_self_pos.2 hi]
  · refine ⟨?_, ?_⟩
    · rintro ⟨h, hl⟩
      have := hl e0 0
      simp [sl2AdjointProj, pgl2ShimuraHom, e0] at this
      omega
    · intro h hw x i
      have h1 := hw (fun x => x ⟨0, by omega⟩) (by simp [a1Roots])
      have h2 : 2 * h.map e0 0 = -1 ∨ 2 * h.map e0 0 = 0 ∨ 2 * h.map e0 0 = 1 := h1
      have hν : h.map e0 0 = 0 := by omega
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [dhom_apply h x 0]
      simp [sl2Torus, anisotropicTorus, hν]
  · refine ⟨{ map := fun x => x
              map_add := fun _ _ _ => rfl
              map_smul := fun _ _ _ => rfl
              map_sigma := fun x i => by
                fin_cases i <;> simp [deligneTorus, gl2Torus, resWeilTorus] }, ?_, ?_, ?_⟩
    · intro x i
      simp [gl2AdjointProj, resWeilProj, pgl2ShimuraHom]
    · intro i
      simp [gl2AdjointProj, resWeilProj, weightCochar]
    · exact ⟨0, by simp [weightCochar]⟩
  · intro m hAd
    refine (lift_iff (m + m) m (resWeilTorus m) (resWeilProj m) hAd).2
      ⟨fun i => if h : i.val < m then hodgeCochar hAd ⟨i.val, h⟩ else 0, fun i => ?_⟩
    simp [resWeilProj]
