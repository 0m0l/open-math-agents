import OMAStatements.S_mo_501498
import Mathlib

open OMA.S_mo_501498

private lemma ip_comm {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ip u v = ip v u := by
  unfold ip
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma ip_cplxJ_left {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    ip (cplxJ u) v = -ip u (cplxJ v) := by
  unfold ip cplxJ
  simp only [Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib]
  ring

private lemma ip_smul_right {n : ℕ} (a b : (Fin n → ℝ) × (Fin n → ℝ)) (c : ℝ) :
    ip a (c • b.1, c • b.2) = c * ip a b := by
  unfold ip
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
  ring

private lemma ip_sub_right {n : ℕ} (a b d : (Fin n → ℝ) × (Fin n → ℝ)) :
    ip a (b.1 - d.1, b.2 - d.2) = ip a b - ip a d := by
  unfold ip
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma cplxJ_sq {n : ℕ} (u : (Fin n → ℝ) × (Fin n → ℝ)) : cplxJ (cplxJ u) = -u := by
  ext i <;> simp [cplxJ]

private lemma ip_cplxJ_cplxJ {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    ip (cplxJ u) (cplxJ v) = ip u v := by
  rw [ip_cplxJ_left, cplxJ_sq]
  unfold ip; simp [Finset.sum_neg_distrib]; exact add_comm _ _

private lemma kOmega_skew {n : ℕ} (u v : (Fin n → ℝ) × (Fin n → ℝ)) : kOmega u v = -kOmega v u := by
  unfold kOmega
  rw [ip_cplxJ_left, ip_comm]

private lemma ip_add_smul {n : ℕ} (a b c : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) :
    ip (a.1 + t • b.1, a.2 + t • b.2) c = ip a c + t * ip b c := by
  unfold ip
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

private lemma hermAct_symm {n : ℕ} (S K : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.IsSymm) (hK : Matrix.transpose K = -K) (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    ip u (hermAct S K v) = ip (hermAct S K u) v := by
  have hS' : ∀ x y : Fin n → ℝ, dotProduct x (S.mulVec y) = dotProduct (S.mulVec x) y := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq]
  have hK' : ∀ x y : Fin n → ℝ, dotProduct x (K.mulVec y) = -dotProduct (K.mulVec x) y := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK, Matrix.neg_mulVec, neg_dotProduct]
  have hip : ∀ a b : (Fin n → ℝ) × (Fin n → ℝ), ip a b = dotProduct a.1 b.1 + dotProduct a.2 b.2 :=
    fun _ _ => rfl
  rw [hip, hip]
  unfold hermAct
  dsimp only
  simp only [dotProduct_sub, dotProduct_add, sub_dotProduct, add_dotProduct]
  rw [hS' u.1 v.1, hK' u.1 v.2, hK' u.2 v.1, hS' u.2 v.2]
  ring

private lemma hermAct_comm_J {n : ℕ} (S K : Matrix (Fin n) (Fin n) ℝ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    hermAct S K (cplxJ u) = cplxJ (hermAct S K u) := by
  ext i <;> simp [hermAct, cplxJ, Matrix.mulVec_neg] <;> ring

private lemma hermAct_add_smul {n : ℕ} (S K : Matrix (Fin n) (Fin n) ℝ)
    (z u : (Fin n → ℝ) × (Fin n → ℝ)) (t : ℝ) :
    hermAct S K (z.1 + t • u.1, z.2 + t • u.2) =
      ((hermAct S K z).1 + t • (hermAct S K u).1,
       (hermAct S K z).2 + t • (hermAct S K u).2) := by
  ext i <;> simp [hermAct, Matrix.mulVec_add, Matrix.mulVec_smul] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_501498.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Contact-cone algebra and d(r^2 η) = 2 ω
    intro n z u v hrz
    have h1 := cplxJ_sq u
    have h2 := kOmega_skew u v
    have h3 : eta z (cplxJ z) = 1 := by
      unfold eta kOmega
      rw [ip_cplxJ_cplxJ]
      exact div_self hrz.ne'
    have h5 : ip (cplxJ z) z = 0 := by
      have := ip_cplxJ_left z z
      rw [ip_comm z (cplxJ z)] at this
      linarith
    have h4 : eta z z = 0 := by
      unfold eta kOmega
      rw [h5, zero_div]
    have h6 : rSq (cplxJ z) = rSq z := by
      unfold rSq; exact ip_cplxJ_cplxJ z z
    have h7 : deriv (fun t : ℝ => kOmega (z.1 + t • u.1, z.2 + t • u.2) v) 0 -
        deriv (fun t : ℝ => kOmega (z.1 + t • v.1, z.2 + t • v.2) u) 0 = 2 * kOmega u v := by
      have hlin : ∀ a b : (Fin n → ℝ) × (Fin n → ℝ),
          HasDerivAt (fun t : ℝ => kOmega (z.1 + t • a.1, z.2 + t • a.2) b) (kOmega a b) 0 := fun a b => by
        have hfun : (fun t : ℝ => kOmega (z.1 + t • a.1, z.2 + t • a.2) b) =
            fun t : ℝ => kOmega z b + t * kOmega a b := funext fun t => by
          unfold kOmega cplxJ ip
          simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_add,
            neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc,
            ← Finset.mul_sum]
          ring
        rw [hfun]
        have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (kOmega a b)).const_add (kOmega z b)
        simpa using h
      rw [(hlin u v).deriv, (hlin v u).deriv, kOmega_skew v u]
      ring
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  · -- (2) Exact He-Sun Hamiltonian holomorphic decomposition
    intro n z gφ W φ hrz hdeg hreeb
    dsimp only
    have hYp_eta : eta z (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
        φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) = φ := by
      unfold eta kOmega
      have hlin : ip (cplxJ z) (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
          φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) =
          φ * ip (cplxJ z) (cplxJ z) + (rSq z / 2) * ip (cplxJ z) (cplxJ gφ) := by
        unfold ip
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm, ← Finset.mul_sum]
        ring
      rw [hlin, ip_cplxJ_cplxJ, ip_cplxJ_cplxJ, hdeg]
      change (φ * rSq z + rSq z / 2 * 0) / rSq z = φ
      field_simp [hrz.ne']
      ring
    have hrad : ip ((2 : ℝ) • z.1, (2 : ℝ) • z.2)
        (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
         φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) = 0 := by
      have hlin : ip ((2 : ℝ) • z.1, (2 : ℝ) • z.2)
          (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
           φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) =
          2 * φ * ip z (cplxJ z) + rSq z * ip z (cplxJ gφ) := by
        unfold ip
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          mul_left_comm, mul_assoc, ← Finset.mul_sum]
        ring
      have hzJ : ip z (cplxJ z) = 0 := by
        have := ip_cplxJ_left z z
        rw [ip_comm (cplxJ z) z] at this
        linarith
      have hzg : ip z (cplxJ gφ) = 0 := by
        rw [← neg_eq_zero, ← ip_cplxJ_left, hreeb]
      rw [hlin, hzJ, hzg]; ring
    have hham : kOmega (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
        φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) W =
        -(1 / 2) * ip ((2 * φ) • z.1 + rSq z • gφ.1, (2 * φ) • z.2 + rSq z • gφ.2) W := by
      unfold kOmega cplxJ ip
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_add,
        neg_mul, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_assoc,
        ← Finset.mul_sum]
      ring
    have hrest : rSq z = 1 →
        (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
         φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) =
        (eta z (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
            φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) • (cplxJ z).1 +
            (1 / 2 : ℝ) • (cplxJ gφ).1,
         eta z (φ • (cplxJ z).1 + (rSq z / 2) • (cplxJ gφ).1,
            φ • (cplxJ z).2 + (rSq z / 2) • (cplxJ gφ).2) • (cplxJ z).2 +
            (1 / 2 : ℝ) • (cplxJ gφ).2) := fun h1 => by
      rw [hYp_eta, h1]
    exact ⟨hYp_eta, hrad, hham, hrest⟩
  · -- (3) Concrete u(n) family of Sasakian Hamiltonian holomorphic vector fields
    intro n S K z u W hS hK hrz
    dsimp only
    have hdeg : ip z ((2 / rSq z) • ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1),
        (2 / rSq z) • ((hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2)) = 0 := by
      have h1 := ip_smul_right z ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1,
        (hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2) (2 / rSq z)
      rw [h1, ip_sub_right z (hermAct S K z) ((ip z (hermAct S K z) / rSq z) • z.1, (ip z (hermAct S K z) / rSq z) • z.2),
        ip_smul_right z z (ip z (hermAct S K z) / rSq z)]
      change (2 / rSq z) * (ip z (hermAct S K z) - ip z (hermAct S K z) / rSq z * rSq z) = 0
      field_simp [hrz.ne']; ring
    have hreeb_A : ip (cplxJ z) (hermAct S K z) = 0 := by
      have h1 : ip (cplxJ z) (hermAct S K z) = ip (hermAct S K (cplxJ z)) z :=
        hermAct_symm S K hS hK (cplxJ z) z
      rw [hermAct_comm_J, ip_cplxJ_left, ip_comm z (cplxJ (hermAct S K z)),
        ip_cplxJ_left, ip_comm (hermAct S K z) (cplxJ z)] at h1
      linarith
    have hreeb_z : ip (cplxJ z) z = 0 := by
      have := ip_cplxJ_left z z
      rw [ip_comm z (cplxJ z)] at this
      linarith
    have hreeb : ip (cplxJ z)
        ((2 / rSq z) • ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1),
         (2 / rSq z) • ((hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2)) = 0 := by
      have h1 := ip_smul_right (cplxJ z) ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1,
        (hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2) (2 / rSq z)
      rw [h1, ip_sub_right (cplxJ z) (hermAct S K z) ((ip z (hermAct S K z) / rSq z) • z.1, (ip z (hermAct S K z) / rSq z) • z.2),
        ip_smul_right (cplxJ z) z (ip z (hermAct S K z) / rSq z), hreeb_A, hreeb_z]
      ring
    have hd_num : HasDerivAt
        (fun t : ℝ => ip (z.1 + t • u.1, z.2 + t • u.2)
          (hermAct S K (z.1 + t • u.1, z.2 + t • u.2)))
        (2 * ip (hermAct S K z) u) 0 := by
      have hfun : (fun t : ℝ => ip (z.1 + t • u.1, z.2 + t • u.2)
          (hermAct S K (z.1 + t • u.1, z.2 + t • u.2))) =
          fun t : ℝ => ip z (hermAct S K z) + t * (2 * ip (hermAct S K z) u) +
            t ^ 2 * ip u (hermAct S K u) := funext fun t => by
        rw [hermAct_add_smul, ip_add_smul, ip_comm z, ip_comm u,
            ip_add_smul, ip_add_smul, ip_comm (hermAct S K z) z,
            ip_comm (hermAct S K u) z, ip_comm (hermAct S K u) u,
            hermAct_symm S K hS hK z u, ip_comm (hermAct S K z) u]
        ring
      rw [hfun]
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * ip (hermAct S K z) u)).const_add
        (ip z (hermAct S K z))
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (ip u (hermAct S K u))
      have h := h1.fun_add h2
      simpa using h
    have hd_den : HasDerivAt
        (fun t : ℝ => rSq (z.1 + t • u.1, z.2 + t • u.2))
        (2 * ip z u) 0 := by
      have hfun : (fun t : ℝ => rSq (z.1 + t • u.1, z.2 + t • u.2)) =
          fun t : ℝ => rSq z + t * (2 * ip z u) + t ^ 2 * rSq u := funext fun t => by
        unfold rSq
        rw [ip_add_smul, ip_comm z, ip_comm u, ip_add_smul, ip_add_smul, ip_comm u z]
        ring
      rw [hfun]
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * ip z u)).const_add (rSq z)
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (rSq u)
      simpa using h1.fun_add h2
    have hd_phi : HasDerivAt
        (fun t : ℝ => ip (z.1 + t • u.1, z.2 + t • u.2)
          (hermAct S K (z.1 + t • u.1, z.2 + t • u.2)) /
          rSq (z.1 + t • u.1, z.2 + t • u.2))
        (ip ((2 / rSq z) • ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1),
             (2 / rSq z) • ((hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2)) u) 0 := by
      have hq := hd_num.fun_div hd_den (by simpa using hrz.ne')
      have hval : (2 * ip (hermAct S K z) u * rSq (z.1 + (0 : ℝ) • u.1, z.2 + (0 : ℝ) • u.2) -
          ip (z.1 + (0 : ℝ) • u.1, z.2 + (0 : ℝ) • u.2)
            (hermAct S K (z.1 + (0 : ℝ) • u.1, z.2 + (0 : ℝ) • u.2)) * (2 * ip z u)) /
          rSq (z.1 + (0 : ℝ) • u.1, z.2 + (0 : ℝ) • u.2) ^ 2 =
          ip ((2 / rSq z) • ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1),
              (2 / rSq z) • ((hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2)) u := by
        simp only [zero_smul, add_zero]
        have hlin : ip ((2 / rSq z) • ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1),
            (2 / rSq z) • ((hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2)) u =
            (2 / rSq z) * (ip (hermAct S K z) u - (ip z (hermAct S K z) / rSq z) * ip z u) := by
          unfold ip
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sub_mul,
            Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          ring
        rw [hlin]
        field_simp [hrz.ne']
      rwa [hval] at hq
    have heta : eta z (cplxJ (hermAct S K z)) = ip z (hermAct S K z) / rSq z := by
      unfold eta kOmega
      rw [ip_cplxJ_cplxJ]
    have hdecomp : cplxJ (hermAct S K z) =
        (eta z (cplxJ (hermAct S K z)) • (cplxJ z).1 +
          (rSq z / 2) • (cplxJ ((2 / rSq z) • ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1),
            (2 / rSq z) • ((hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2))).1,
         eta z (cplxJ (hermAct S K z)) • (cplxJ z).2 +
          (rSq z / 2) • (cplxJ ((2 / rSq z) • ((hermAct S K z).1 - (ip z (hermAct S K z) / rSq z) • z.1),
            (2 / rSq z) • ((hermAct S K z).2 - (ip z (hermAct S K z) / rSq z) • z.2))).2) := by
      rw [heta]
      ext i <;> simp only [cplxJ, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] <;> field_simp [hrz.ne'] <;> ring
    have hham : kOmega (cplxJ (hermAct S K z)) W = -(1 / 2) * (2 * ip (hermAct S K z) W) := by
      unfold kOmega
      rw [cplxJ_sq]
      unfold ip; simp [Finset.sum_neg_distrib]; ring
    exact ⟨hdeg, hreeb, hd_num, hd_phi, heta, hdecomp, hham⟩
  · -- (4) Special Reeb case S = 1, K = 0
    intro n z hrz
    have hact : hermAct (1 : Matrix (Fin n) (Fin n) ℝ) 0 z = z := by
      ext i <;> simp [hermAct]
    rw [hact]
    refine ⟨rfl, ?_⟩
    unfold eta kOmega
    rw [ip_cplxJ_cplxJ]
    exact div_self hrz.ne'
