import OMAStatements.S_mo_501498
import Mathlib

namespace OMA_H_S
open OMA.S_mo_501498 Matrix
variable {n : ℕ}
abbrev V (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
lemma ip_def (u v : V n) : ip u v = u.1 ⬝ᵥ v.1 + u.2 ⬝ᵥ v.2 := rfl
lemma comm (u v : V n) : ip u v = ip v u := by
  simp only [ip_def, dotProduct_comm]
lemma addl (u v w : V n) : ip (u+v) w = ip u w + ip v w := by
  simp only [ip_def, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
lemma addr (u v w : V n) : ip w (u+v) = ip w u + ip w v := by
  rw [comm, addl, comm u, comm v]
lemma sml (c : ℝ) (u w : V n) : ip (c • u) w = c * ip u w := by
  simp only [ip_def, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring
lemma smr (c : ℝ) (u w : V n) : ip w (c • u) = c * ip w u := by
  rw [comm, sml, comm]
lemma negl (u w : V n) : ip (-u) w = -ip u w := by
  rw [← neg_one_smul ℝ u, sml]; ring
lemma subr (u v w : V n) : ip w (u-v) = ip w u - ip w v := by
  rw [sub_eq_add_neg, addr, comm w (-v), negl, comm v]; ring
lemma JJ (u : V n) : cplxJ (cplxJ u) = -u := rfl
lemma JipJ (u v : V n) : ip (cplxJ u) (cplxJ v) = ip u v := by
  simp only [ip_def, cplxJ, neg_dotProduct, dotProduct_neg, neg_neg]; ring
lemma Jskew (u v : V n) : ip (cplxJ u) v = - ip u (cplxJ v) := by
  simp only [ip_def, cplxJ, neg_dotProduct, dotProduct_neg]; ring
lemma Jself (u : V n) : ip (cplxJ u) u = 0 := by
  have h := Jskew u u
  rw [comm u (cplxJ u)] at h
  linarith
lemma line (z u v : V n) : deriv (fun t : ℝ => kOmega (z.1 + t • u.1, z.2 + t • u.2) v) 0 = kOmega u v := by
  have : (fun t : ℝ => kOmega (z.1 + t • u.1, z.2 + t • u.2) v) = fun t => kOmega z v + t * kOmega u v := by
    funext t
    show ip (cplxJ (z + t • u)) v = ip (cplxJ z) v + t * ip (cplxJ u) v
    rw [Jskew, addl, Jskew z, Jskew u, sml]; ring
  rw [this]
  simp
lemma symS (S : Matrix (Fin n) (Fin n) ℝ) (h : S.IsSymm) (a b : Fin n → ℝ) : a ⬝ᵥ S *ᵥ b = S *ᵥ a ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq]
lemma skK (K : Matrix (Fin n) (Fin n) ℝ) (h : K.transpose = -K) (a b : Fin n → ℝ) : a ⬝ᵥ K *ᵥ b = -(K *ᵥ a ⬝ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct]
lemma Asym (S K : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm) (hK : K.transpose = -K) (u v : V n) :
    ip u (hermAct S K v) = ip (hermAct S K u) v := by
  simp only [ip_def, hermAct, dotProduct_sub, dotProduct_add, sub_dotProduct, add_dotProduct, symS S hS, skK K hK]
  ring
lemma AJ (S K : Matrix (Fin n) (Fin n) ℝ) (u : V n) : hermAct S K (cplxJ u) = cplxJ (hermAct S K u) := by
  unfold hermAct cplxJ
  ext1
  · simp only [mulVec_neg]; abel
  · simp only [mulVec_neg]; abel
lemma Aadd (S K : Matrix (Fin n) (Fin n) ℝ) (u v : V n) (t : ℝ) : hermAct S K (u + t • v) = hermAct S K u + t • hermAct S K v := by
  unfold hermAct
  ext1
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mulVec_add, mulVec_smul, smul_sub]; abel
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mulVec_add, mulVec_smul, smul_add]; abel
end OMA_H_S

open OMA.S_mo_501498 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_501498.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n z u v hz
    have hr : rSq z ≠ 0 := hz.ne'
    refine ⟨JJ u, ?_, ?_, ?_, Jself z, JipJ z z, ?_⟩
    · show ip (cplxJ u) v = - ip (cplxJ v) u
      rw [Jskew, comm]
    · show ip (cplxJ z) (cplxJ z) / rSq z = 1
      rw [JipJ]; exact div_self hr
    · show ip (cplxJ z) z / rSq z = 0
      rw [Jself, zero_div]
    · rw [line, line]
      have : kOmega v u = - kOmega u v := by
        show ip (cplxJ v) u = - ip (cplxJ u) v
        rw [Jskew, comm]
      rw [this]; ring
  · intro n z g W φ hz h1 h2
    have hr : rSq z ≠ 0 := hz.ne'
    intro Yp gradH
    have hY : Yp = φ • cplxJ z + (rSq z / 2) • cplxJ g := rfl
    have hg : gradH = (2 * φ) • z + rSq z • g := rfl
    have e : eta z Yp = φ := by
      show ip (cplxJ z) Yp / rSq z = φ
      rw [hY, addr, smr, smr, JipJ, JipJ, h1]
      show (φ * rSq z + rSq z / 2 * 0) / rSq z = φ
      field_simp
      ring
    refine ⟨e, ?_, ?_, ?_⟩
    · show ip ((2:ℝ) • z) Yp = 0
      have a : ip z (cplxJ z) = 0 := by rw [comm, Jself]
      have b : ip z (cplxJ g) = 0 := by
        have := Jskew z g
        linarith
      rw [sml, hY, addr, smr, smr, a, b]; ring
    · show ip (cplxJ Yp) W = -(1/2) * ip gradH W
      have : cplxJ Yp = -(φ • z + (rSq z / 2) • g) := by
        rw [hY]
        unfold cplxJ
        ext1 <;> simp [add_comm]
      rw [this, hg, negl, addl, addl, sml, sml, sml, sml]; ring
    · intro h
      rw [e]
      show (_, _) = (_, _)
      rw [h]
  · intro n S K z u W hS hK hz
    have hr : rSq z ≠ 0 := hz.ne'
    intro φ g Yp
    have hg : g = (2 / rSq z) • (hermAct S K z - φ z • z) := rfl
    have hφ : φ z = ip z (hermAct S K z) / rSq z := rfl
    have h1 : ip z g = 0 := by
      rw [hg, smr, subr, smr]
      show 2 / rSq z * (ip z (hermAct S K z) - φ z * rSq z) = 0
      rw [hφ]; field_simp; ring
    have hJA : ip (cplxJ z) (hermAct S K z) = 0 := by
      have a := Asym S K hS hK (cplxJ z) z
      rw [AJ, Jskew (hermAct S K z), comm (hermAct S K z)] at a
      linarith
    have h2 : ip (cplxJ z) g = 0 := by
      rw [hg, smr, subr, smr, hJA, Jself]; ring
    have hN : HasDerivAt (fun t : ℝ => ip (z.1 + t • u.1, z.2 + t • u.2) (hermAct S K (z.1 + t • u.1, z.2 + t • u.2))) (2 * ip (hermAct S K z) u) 0 := by
      have : (fun t : ℝ => ip (z.1 + t • u.1, z.2 + t • u.2) (hermAct S K (z.1 + t • u.1, z.2 + t • u.2)))
          = fun t => ip z (hermAct S K z) + t * (2 * ip (hermAct S K z) u) + t^2 * ip u (hermAct S K u) := by
        funext t
        show ip (z + t • u) (hermAct S K (z + t • u)) = _
        rw [Aadd, addl, addr, addr, sml, sml, smr, smr, Asym S K hS hK z u, comm u (hermAct S K z)]
        ring
      rw [this]
      have := (((hasDerivAt_id (0:ℝ)).mul_const (2 * ip (hermAct S K z) u)).const_add (ip z (hermAct S K z))).add
        (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (ip u (hermAct S K u)))
      exact this.congr_deriv (by simp)
    have hD : HasDerivAt (fun t : ℝ => rSq (z.1 + t • u.1, z.2 + t • u.2)) (2 * ip z u) 0 := by
      have : (fun t : ℝ => rSq (z.1 + t • u.1, z.2 + t • u.2))
          = fun t => rSq z + t * (2 * ip z u) + t^2 * ip u u := by
        funext t
        show ip (z + t • u) (z + t • u) = ip z z + _ + _
        rw [addl, addr, addr, sml, sml, smr, smr, comm u z]
        ring
      rw [this]
      have := (((hasDerivAt_id (0:ℝ)).mul_const (2 * ip z u)).const_add (rSq z)).add
        (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (ip u u))
      exact this.congr_deriv (by simp)
    have e : eta z Yp = φ z := by
      show ip (cplxJ z) (cplxJ (hermAct S K z)) / rSq z = φ z
      rw [JipJ, hφ]
    refine ⟨h1, h2, hN, ?_, e, ?_, ?_⟩
    · have z0 : (z.1 + (0:ℝ) • u.1, z.2 + (0:ℝ) • u.2) = z := by simp
      have := hN.div hD (by rw [z0]; exact hr)
      refine this.congr_deriv ?_
      simp only [z0]
      rw [hg, sml, comm (hermAct S K z - φ z • z), subr, smr, comm u, comm u z, hφ]
      field_simp
    · rw [e]
      show Yp = φ z • cplxJ z + (rSq z / 2) • cplxJ g
      have : (rSq z / 2) • cplxJ g = cplxJ (hermAct S K z) - φ z • cplxJ z := by
        have c : rSq z / 2 * (2 / rSq z) = 1 := by field_simp
        have : (rSq z / 2) • cplxJ g = cplxJ ((rSq z / 2) • g) := by
          unfold cplxJ; ext1 <;> simp
        rw [this, hg, smul_smul, c, one_smul]
        unfold cplxJ; ext1 <;> simp [sub_eq_add_neg, add_comm]
      rw [this]; show cplxJ (hermAct S K z) = _; abel
    · show ip (cplxJ (cplxJ (hermAct S K z))) W = _
      rw [JJ, negl]; ring
  · intro n z hz
    have h : hermAct (1 : Matrix (Fin n) (Fin n) ℝ) 0 z = z := by
      unfold hermAct; simp
    rw [h]
    refine ⟨rfl, ?_⟩
    show ip (cplxJ z) (cplxJ z) / rSq z = 1
    rw [JipJ]; exact div_self hz.ne'
