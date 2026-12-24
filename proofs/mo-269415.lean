import OMAStatements.S_mo_269415
import Mathlib

namespace OMA_H_S
open OMA.S_mo_269415 Matrix

lemma scal (g : SL2) (M : GL2) (h : LiftsOnP1 g M) : ∃ a : ℂ, M.1 = a • g.1 := by
  have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hg' : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  set N : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹).1 * M.1 with hN
  have key : ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ c : ℂ, N.mulVec v = c • v := by
    intro v hv
    obtain ⟨c, hc⟩ := h v hv
    refine ⟨c, ?_⟩
    rw [hN, ← mulVec_mulVec, hc, mulVec_smul, mulVec_mulVec, hg, one_mulVec]
  obtain ⟨a, ha⟩ := key ![1,0] (by intro h; have := congrFun h 0; simp at this)
  obtain ⟨b, hb⟩ := key ![0,1] (by intro h; have := congrFun h 1; simp at this)
  obtain ⟨c, hc⟩ := key ![1,1] (by intro h; have := congrFun h 0; simp at this)
  have a0 := congrFun ha 0
  have a1 := congrFun ha 1
  have b0 := congrFun hb 0
  have b1 := congrFun hb 1
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1 c0 c1
  have hNs : N = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have e1 : a = c := by rw [a0, b0] at c0; simpa using c0
    have e2 : b = c := by rw [a1, b1] at c1; simpa using c1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a0, a1, b0, b1, e1, e2]
  refine ⟨a, ?_⟩
  calc M.1 = (g.1 * (g⁻¹).1) * M.1 := by rw [hg', one_mul]
    _ = g.1 * N := by rw [mul_assoc]
    _ = a • g.1 := by rw [hNs, mul_smul_comm, mul_one]

lemma comm : ∃ s t : SL2, s * t * s⁻¹ * t⁻¹ = (-1 : SL2) := by
  let s : SL2 := ⟨!![Complex.I, 0; 0, -Complex.I], by simp [det_fin_two]⟩
  let t : SL2 := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩
  refine ⟨s, t, ?_⟩
  have h : s * t = (-1 : SL2) * (t * s) := by
    rw [neg_one_mul]
    apply Subtype.ext
    change s.1 * t.1 = -(t.1 * s.1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s, t, mul_apply, Fin.sum_univ_two]
  rw [h]; group

lemma part2 (φ : SL2 →* GL2) (hφ : ∀ g : SL2, LiftsOnP1 g (φ g)) :
    (∃ lam : SL2 →* ℂˣ, ∀ g : SL2, (φ g).1 = (lam g : ℂ) • g.1) ∧
      (φ (-1)).1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  choose a ha using fun g => scal g (φ g) (hφ g)
  have ne : ∀ g : SL2, g.1 ≠ 0 := by
    intro g h
    have := g.2
    rw [h] at this
    simp at this
  have a1 : a 1 = 1 := by
    have h := ha 1
    rw [map_one] at h
    have := congrFun (congrFun h 0) 0
    simpa using this.symm
  have amul : ∀ g k, a (g * k) = a g * a k := by
    intro g k
    have h := ha (g * k)
    rw [map_mul, Units.val_mul, ha g, ha k, smul_mul_smul_comm] at h
    exact (smul_left_injective ℂ (ne (g*k)) h).symm
  let f : SL2 →* ℂ := { toFun := a, map_one' := a1, map_mul' := amul }
  let lam : SL2 →* ℂˣ := f.toHomUnits
  have hl : ∀ g : SL2, (φ g).1 = (lam g : ℂ) • g.1 := fun g => ha g
  refine ⟨⟨lam, hl⟩, ?_⟩
  have : lam (-1) = 1 := by
    obtain ⟨s, t, h⟩ := comm
    rw [← h]
    simp only [map_mul, map_inv]
    rw [mul_comm (lam s), mul_inv_cancel_right, mul_inv_cancel]
  rw [hl, this]
  simp

def conj (g : SL2) : sl2Space ≃ₗ[ℂ] sl2Space :=
  have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hg' : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have mem : ∀ (a b : Matrix (Fin 2) (Fin 2) ℂ), b * a = 1 → ∀ M ∈ sl2Space, a * M * b ∈ sl2Space := by
    intro a b h M hM
    simp only [sl2Space, LinearMap.mem_ker, traceLinearMap_apply] at hM ⊢
    rw [trace_mul_cycle, h, one_mul, hM]
  { toFun := fun M => ⟨g.1 * M.1 * (g⁻¹).1, mem _ _ hg _ M.2⟩
    invFun := fun M => ⟨(g⁻¹).1 * M.1 * g.1, mem _ _ hg' _ M.2⟩
    map_add' := fun x y => by
      apply Subtype.ext; simp [mul_add, add_mul]
    map_smul' := fun c x => by
      apply Subtype.ext; simp
    left_inv := fun M => by
      apply Subtype.ext
      change (g⁻¹).1 * (g.1 * M.1 * (g⁻¹).1) * g.1 = M.1
      simp only [mul_assoc, hg, mul_one]
      rw [← mul_assoc, hg, one_mul]
    right_inv := fun M => by
      apply Subtype.ext
      change g.1 * ((g⁻¹).1 * M.1 * g.1) * (g⁻¹).1 = M.1
      simp only [mul_assoc, hg', mul_one]
      rw [← mul_assoc, hg', one_mul] }

def hom : SL2 →* (sl2Space ≃ₗ[ℂ] sl2Space) where
  toFun := conj
  map_one' := by
    apply LinearEquiv.ext; intro M; apply Subtype.ext
    change (1 : SL2).1 * M.1 * ((1 : SL2)⁻¹).1 = M.1
    rw [inv_one]; simp
  map_mul' g k := by
    apply LinearEquiv.ext; intro M; apply Subtype.ext
    change (g*k).1 * M.1 * ((g*k)⁻¹).1 = g.1 * (k.1 * M.1 * (k⁻¹).1) * (g⁻¹).1
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [mul_assoc]

lemma ker_eq : hom.ker = centerSL2 := by
  ext g
  have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hg' : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have key : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 → g.1 * M = M * g.1 := by
      intro M hM
      have := congrArg Subtype.val (LinearEquiv.congr_fun h ⟨M, hM⟩)
      change g.1 * M * (g⁻¹).1 = M at this
      calc g.1 * M = g.1 * M * ((g⁻¹).1 * g.1) := by rw [hg, mul_one]
        _ = g.1 * M * (g⁻¹).1 * g.1 := by simp only [mul_assoc]
        _ = M * g.1 := by rw [this]
    have h1 := key !![1,0;0,-1] (by simp [trace_fin_two])
    have h2 := key !![0,1;0,0] (by simp [trace_fin_two])
    have a := congrFun (congrFun h1 0) 1
    have b := congrFun (congrFun h1 1) 0
    have c := congrFun (congrFun h2 0) 1
    simp [mul_apply, Fin.sum_univ_two] at a b c
    have a' : g.1 0 1 = 0 := by linear_combination (-1/2 : ℂ) * a
    have b' : g.1 1 0 = 0 := by linear_combination (1/2 : ℂ) * b
    have d := g.2
    rw [det_fin_two, a', ← c] at d
    have : g.1 0 0 = 1 ∨ g.1 0 0 = -1 := by
      apply mul_self_eq_one_iff.mp
      simpa using d
    change g.1 = 1 ∨ g.1 = -1
    rcases this with e | e
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [a', b', ← c, e]
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [a', b', ← c, e]
  · intro h
    apply LinearEquiv.ext; intro M; apply Subtype.ext
    change g.1 * M.1 * (g⁻¹).1 = M.1
    change g.1 = 1 ∨ g.1 = -1 at h
    rcases h with h | h
    · rw [h, one_mul] at hg' ⊢
      rw [hg', mul_one]
    · rw [h] at hg' ⊢
      rw [neg_one_mul, neg_eq_iff_eq_neg] at hg'
      rw [hg']; simp

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_269415.main := by
  open OMA.S_mo_269415 OMA_H_S in
  refine ⟨comm, part2, ?_, ?_⟩
  · rintro ⟨ψ, hψ⟩
    have h := (part2 (ψ.comp (QuotientGroup.mk' centerSL2)) hψ).2
    have e : QuotientGroup.mk' centerSL2 (-1) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      exact Or.inr (by simp)
    rw [MonoidHom.comp_apply, e, map_one] at h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  · refine ⟨QuotientGroup.lift centerSL2 hom ker_eq.ge, ?_, fun g M => rfl⟩
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [← ker_eq]
    exact hx
