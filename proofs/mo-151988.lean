import OMAStatements.S_mo_151988
import Mathlib

open MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_151988.main := by
  intro R _ n
  dsimp only
  let pb : MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R →
      MvPolynomial (Fin n ⊕ Fin n) R :=
    fun f g => ∑ k : Fin n,
      (pderiv (Sum.inl k) f * pderiv (Sum.inr k) g -
       pderiv (Sum.inr k) f * pderiv (Sum.inl k) g)
  have hcomm_pd : ∀ (a b : Fin n ⊕ Fin n) (f : MvPolynomial (Fin n ⊕ Fin n) R),
      pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
    intro a b f
    induction f using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p c hp =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, pderiv_X, Pi.single_apply, hp]
      by_cases ha : c = a <;> by_cases hb : c = b <;> simp [ha, hb] <;> (try split_ifs) <;> simp <;> ring
  have hself : ∀ f, pb f f = 0 := by
    intro f
    refine Finset.sum_eq_zero fun k _ => by ring
  have hadd_l : ∀ f g h, pb (f + g) h = pb f h + pb g h := by
    intro f g h
    simp only [pb, map_add, add_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hadd_r : ∀ f g h, pb f (g + h) = pb f g + pb f h := by
    intro f g h
    simp only [pb, map_add, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hsmul_l : ∀ (r : R) f g, pb (r • f) g = r • pb f g := by
    intro r f g
    dsimp only [pb]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Derivation.map_smul, Derivation.map_smul, smul_mul_assoc, smul_mul_assoc, smul_sub]
  have hsmul_r : ∀ (r : R) f g, pb f (r • g) = r • pb f g := by
    intro r f g
    dsimp only [pb]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Derivation.map_smul, Derivation.map_smul, mul_smul_comm, mul_smul_comm, smul_sub]
  have hleib : ∀ f g h, pb f (g * h) = pb f g * h + g * pb f h := by
    intro f g h
    simp only [pb, Derivation.leibniz, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hjacobi : ∀ f g h, pb f (pb g h) + pb g (pb h f) + pb h (pb f g) = 0 := by
    intro f g h
    let sgn : Fin n ⊕ Fin n → R := Sum.elim (fun _ => 1) (fun _ => -1)
    let opp : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.elim Sum.inr Sum.inl
    have h_opp_opp : ∀ a, opp (opp a) = a := by rintro (k | k) <;> rfl
    have h_sgn_opp : ∀ a, sgn (opp a) = -sgn a := by rintro (k | k) <;> simp [sgn, opp]
    have hsum_opp : ∀ F : (Fin n ⊕ Fin n) → MvPolynomial (Fin n ⊕ Fin n) R,
        ∑ x, F x = ∑ x, F (opp x) := by
      intro F
      refine Finset.sum_nbij opp (fun _ _ => mem_univ _)
        (fun x y _ _ hxy => by simpa [h_opp_opp] using congrArg opp hxy)
        (fun x _ => ⟨opp x, mem_univ _, h_opp_opp x⟩) (fun x _ => by rw [h_opp_opp x])
    have hpb_eq : ∀ u v, pb u v =
        ∑ a : Fin n ⊕ Fin n, sgn a • (pderiv a u * pderiv (opp a) v) := by
      intro u v
      simp only [pb, Fintype.sum_sum_type, sgn, opp, Sum.elim_inl, Sum.elim_inr,
        one_smul, neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        sub_eq_add_neg]
    let S₁ : MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R :=
      fun u v w => ∑ a, ∑ b, (sgn a * sgn b) • (pderiv a u * pderiv (opp a) (pderiv b v) * pderiv (opp b) w)
    let S₂ : MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R → MvPolynomial (Fin n ⊕ Fin n) R :=
      fun u v w => ∑ a, ∑ b, (sgn a * sgn b) • (pderiv a u * pderiv b v * pderiv (opp a) (pderiv (opp b) w))
    have hexp : ∀ u v w, pb u (pb v w) = S₁ u v w + S₂ u v w := by
      intro u v w
      rw [hpb_eq u (pb v w)]
      have hinner : ∀ a, pderiv (opp a) (pb v w) =
          ∑ b, sgn b • (pderiv (opp a) (pderiv b v) * pderiv (opp b) w +
            pderiv b v * pderiv (opp a) (pderiv (opp b) w)) := by
        intro a
        rw [hpb_eq v w, map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Derivation.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        congr 1
        rw [add_comm, mul_comm (pderiv (opp b) w)]
      dsimp only [S₁, S₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hinner a, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul_comm, smul_smul, mul_add, smul_add, mul_assoc, mul_assoc]
    have hcancel : ∀ u v w, S₁ u v w + S₂ w u v = 0 := by
      intro u v w
      have hre : S₂ w u v = -S₁ u v w := by
        dsimp only [S₂, S₁]
        rw [hsum_opp (fun a => ∑ b, (sgn a * sgn b) •
          (pderiv a w * pderiv b u * pderiv (opp a) (pderiv (opp b) v)))]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hs : sgn (opp a) * sgn b = -(sgn b * sgn a) := by
          rw [h_sgn_opp a]; ring
        rw [hs, neg_smul, h_opp_opp a, hcomm_pd a (opp b) v]
        congr 2
        rw [mul_comm (pderiv (opp a) w), mul_assoc, mul_comm (pderiv (opp a) w), ← mul_assoc]
      rw [hre, add_neg_cancel]
    have h1 := hcancel f g h
    have h2 := hcancel g h f
    have h3 := hcancel h f g
    rw [hexp f g h, hexp g h f, hexp h f g]
    calc
      S₁ f g h + S₂ f g h + (S₁ g h f + S₂ g h f) + (S₁ h f g + S₂ h f g)
          = (S₁ f g h + S₂ h f g) + (S₁ g h f + S₂ f g h) + (S₁ h f g + S₂ g h f) := by abel
      _ = 0 := by rw [h1, h2, h3]; abel
  have hcoord : ∀ i j : Fin n,
      pb (X (Sum.inl i)) (X (Sum.inr j)) = (if i = j then 1 else 0) ∧
      pb (X (Sum.inl i)) (X (Sum.inl j)) = 0 ∧
      pb (X (Sum.inr i)) (X (Sum.inr j)) = 0 := by
    intro i j
    refine ⟨?_, ?_, ?_⟩
    · simp only [pb, pderiv_X, Pi.single_apply, reduceCtorEq, if_false, mul_zero, sub_zero]
      rw [Finset.sum_eq_single i]
      · by_cases hij : j = i <;> simp [hij, eq_comm]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (mem_univ i) h
    · simp [pb, pderiv_X, Pi.single_apply]
    · simp [pb, pderiv_X, Pi.single_apply]
  have hhom : ∀ (d₁ d₂ : ℕ) (f g : MvPolynomial (Fin n ⊕ Fin n) R),
      2 ≤ d₁ → 2 ≤ d₂ → f.IsHomogeneous d₁ → g.IsHomogeneous d₂ →
      (pb f g).IsHomogeneous (d₁ + d₂ - 2) := by
    intro d₁ d₂ f g hd₁ hd₂ hf hg
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    have hpd_hom : ∀ (c : Fin n ⊕ Fin n) (d : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) R),
        1 ≤ d → p.IsHomogeneous d → (pderiv c p).IsHomogeneous (d - 1) := by
      intro c d p hd hp m hm
      rw [MvPolynomial.coeff_pderiv] at hm
      have hpc : p.coeff (m + Finsupp.single c 1) ≠ 0 := fun hz => hm (by rw [hz, zero_mul])
      have hw : Finsupp.weight 1 (m + Finsupp.single c 1) = d := hp hpc
      have hsingle : Finsupp.weight (1 : (Fin n ⊕ Fin n) → ℕ) (Finsupp.single c 1) = 1 := by
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
        simp
      rw [map_add, hsingle] at hw
      omega
    have hp1 : (pderiv (Sum.inl k) f).IsHomogeneous (d₁ - 1) := hpd_hom _ _ _ (by omega) hf
    have hp2 : (pderiv (Sum.inr k) g).IsHomogeneous (d₂ - 1) := hpd_hom _ _ _ (by omega) hg
    have hq1 : (pderiv (Sum.inr k) f).IsHomogeneous (d₁ - 1) := hpd_hom _ _ _ (by omega) hf
    have hq2 : (pderiv (Sum.inl k) g).IsHomogeneous (d₂ - 1) := hpd_hom _ _ _ (by omega) hg
    have hdeg : (d₁ - 1) + (d₂ - 1) = d₁ + d₂ - 2 := by omega
    rw [← hdeg]
    exact (hp1.mul hp2).sub (hq1.mul hq2)
  exact ⟨hself, fun f g h => ⟨hadd_l f g h, hadd_r f g h⟩,
    fun r f g => ⟨hsmul_l r f g, hsmul_r r f g⟩, hjacobi, hleib, hcoord, hhom⟩
