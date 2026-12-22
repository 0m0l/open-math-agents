import OMAStatements.S_mo_254774
import Mathlib
open OMA.S_mo_254774 Filter Topology
open scoped BigOperators
private lemma gen {A D : Type} [CStarAlgebra A] [CStarAlgebra D]
    (s : ℕ → A) (hs : ∀ i j, star (s i) * s j = if i = j then 1 else 0)
    (u v : A →⋆ₐ[ℂ] D) (hc : ∀ a b, Commute (u a) (v b))
    (hd : (products u v).topologicalClosure = ⊤) :
    (products (u.prod (.id ℂ A)) (v.prod (.id ℂ A))).topologicalClosure = ⊤ := by
  classical
  let P := products (u.prod (.id ℂ A)) (v.prod (.id ℂ A))
  let Q := P.topologicalClosure
  have base (a b : A) : (u a * v b, a*b) ∈ P := Submodule.subset_span ⟨(a,b),rfl⟩
  let t (n : ℕ) := ∑ i ∈ Finset.range n, u (star (s i)) * v (s i)
  have ht (n : ℕ) : ‖t n‖ ≤ 1 := by
    let w := t n
    have contract : w * star w * w = w := by
      dsimp [w,t]
      simp only [star_sum, star_mul, ← map_star, star_star, Finset.sum_mul, Finset.mul_sum]
      have term (i j k : ℕ) : u (star (s i)) * v (s i) * (v (star (s j)) * u (s j)) * (u (star (s k)) * v (s k)) = if j = i then (if k = i then u (star (s i)) * v (s i) else 0) else 0 := by
        calc
          _ = u (star (s i) * s j) * u (star (s k)) * v (s i) * v (star (s j) * s k) := by
            simp only [map_mul, mul_assoc, ← (hc _ _).left_comm]  
          _ = _ := by rw [hs,hs]; split_ifs <;> simp_all
      simp_rw [term]
      simp [Finset.sum_ite_irrel]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_eq_single x] <;> simp_all <;> grind
    have h := congrArg norm (congrArg (fun z => star w * z) contract)
    have eqn : (star w * w) * (star w * w) = star w * w := by simpa [mul_assoc] using congrArg (fun z => star w * z) contract
    have hn := congrArg norm eqn
    have he := CStarRing.norm_star_mul_self (x := star w * w)
    simp only [star_mul, star_star, eqn, CStarRing.norm_star_mul_self] at he
    change ‖w‖ ≤ 1
    by_contra! hh
    have h1 : 1 < ‖w‖ * ‖w‖ := by nlinarith [sq_nonneg (‖w‖ - 1)]
    nlinarith [mul_pos (sub_pos.mpr h1) (lt_trans zero_lt_one h1)]
  have vert (a : A) : ((0,a) : D × A) ∈ Q := by
    let z (n : ℕ) : D := ((n+1 : ℕ) : ℂ)⁻¹ • (u a * t (n+1))
    have mem (n : ℕ) : (z n,a) ∈ P := by
      have h := P.smul_mem (((n+1 : ℕ) : ℂ)⁻¹) (P.sum_mem (t := Finset.range (n+1)) (fun i _ => base (a * star (s i)) (s i)))
      convert h using 1
      ext <;> simp [z,t,Finset.mul_sum,map_mul,mul_assoc,hs, Prod.fst_sum, Prod.snd_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_add_one_ne_zero]
    have hz : Tendsto z atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n : ℕ => ((n:ℝ)+1)⁻¹ * (‖u a‖ * 1)) (fun n => ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖u a‖ * 1))
      · calc
          _ ≤ ((n+1 : ℝ)⁻¹) * (‖u a‖ * 1) := by
            simp only [z,norm_smul,norm_inv, Nat.cast_add,Nat.cast_one]; rw [show ‖(n : ℂ)+1‖ = (n:ℝ)+1 by norm_cast]
            gcongr; exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ht _) (norm_nonneg _))
          _ = _ := rfl

    exact P.isClosed_topologicalClosure.mem_of_tendsto (hz.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall fun n => P.le_topologicalClosure (mem n))
  let L : D →ₗ[ℂ] D × A := LinearMap.inl ℂ D A
  have hL : Continuous L := continuous_id.prodMk continuous_const
  have sub : products u v ≤ Q.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,b⟩,rfl⟩
    have h := Q.sub_mem (P.le_topologicalClosure (base a b)) (vert (a*b))
    simpa [L] using h
  have all : (products u v).topologicalClosure ≤ Q.comap L := by
    apply Submodule.topologicalClosure_minimal <;> first | exact sub | exact P.isClosed_topologicalClosure.preimage hL
  rw [hd] at all
  apply top_unique
  rintro ⟨x,y⟩ _
  have hx : (x,0) ∈ Q := all (Submodule.mem_top (x := x))
  simpa using Q.add_mem hx (vert y)

theorem OMA.solution : type_of% @OMA.S_mo_254774.main := by
  intro A D _ _ _ s hs u v hc hd hu
  refine ⟨D × A, inferInstance, u.prod (.id ℂ A), v.prod (.id ℂ A), .fst ℂ D A, fun _ _ h => congrArg Prod.snd h, fun _ _ h => congrArg Prod.snd h, gen s hs u v hc hd, ?_, fun _ _ => rfl, ?_⟩
  · apply gen s hs v u (fun a b => (hc b a).symm)
    convert hd using 2
    unfold products
    congr 1
    ext x
    constructor <;> rintro ⟨⟨a,b⟩,rfl⟩
    · exact ⟨(b,a),(hc b a).eq⟩
    · exact ⟨(b,a),(hc a b).eq.symm⟩
  · intro h
    exact zero_ne_one (congrArg Prod.snd (@h (0,0) (0,1) rfl))
