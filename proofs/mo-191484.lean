import OMAStatements.S_mo_191484
import Mathlib

open MvPolynomial OMA.S_mo_191484

private lemma mvpoly_eq_zero_of_nat_eval :
    ∀ (d : ℕ) (P : MvPolynomial (Fin d) ℚ),
      (∀ m : Fin d → ℕ, MvPolynomial.eval (fun i => (m i : ℚ)) P = 0) → P = 0 := by
  intro d
  induction d with
  | zero =>
    intro P hP
    have h0 := hP Fin.elim0
    have hC : P = C (coeff 0 P) := by
      have hd : P.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        exact Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by
          have hs : s = 0 := Subsingleton.elim s 0
          rw [hs]; simp)
      exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
    rw [hC] at h0 ⊢
    simp only [MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | succ k ih =>
    intro P hP
    let e := MvPolynomial.finSuccEquiv ℚ k
    have hQ : e P = 0 := by
      refine Polynomial.ext fun j => ?_
      change (e P).coeff j = 0
      refine ih ((e P).coeff j) fun m => ?_
      let Q : Polynomial ℚ := Polynomial.map (MvPolynomial.eval (fun i => (m i : ℚ))) (e P)
      have hQ_eval : ∀ n : ℕ, Q.eval (n : ℚ) = 0 := by
        intro n
        have hev := MvPolynomial.eval_eq_eval_mv_eval' (fun i => (m i : ℚ)) (n : ℚ) P
        have := hP (Fin.cons n m)
        have hcons : (fun i : Fin (k + 1) => ((Fin.cons (α := fun _ => ℕ) n m i : ℕ) : ℚ)) =
            Fin.cons (n : ℚ) (fun i => (m i : ℚ)) := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hcons] at this
        exact hev.symm.trans this
      have hQ0 : Q = 0 := by
        by_contra hne
        have hfin : (Q.roots.toFinset : Set ℚ).Finite := Finset.finite_toSet _
        have hinf : (Set.range (Nat.cast : ℕ → ℚ)).Infinite :=
          Set.infinite_range_of_injective Nat.cast_injective
        obtain ⟨_, ⟨n, rfl⟩, hnot⟩ := (hinf.sdiff hfin).nonempty
        have hroot : Q.IsRoot (n : ℚ) := by rw [Polynomial.IsRoot, hQ_eval n]
        exact hnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot))
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff j) hQ0
      simpa [Q, Polynomial.coeff_map] using hc
    exact e.injective (by rwa [map_zero])

theorem OMA.solution : type_of% @OMA.S_mo_191484.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d P Q hPQ
    have hsub : P - Q = 0 := mvpoly_eq_zero_of_nat_eval d (P - Q) fun m => by
      rw [map_sub, hPQ m, sub_self]
    exact sub_eq_zero.mp hsub
  · intro c1 c0 m; unfold diff1; ring
  · intro a b c l1 l2 c0 m1 m2; unfold diff2 surfRR; ring
  · intro f m1 m2; unfold diff2; ring
  · intro b b' a1 a2 c l1 l1' l2 c0 m1 m2; unfold diff2 surfRR; ring
  · intro g m1 m2; unfold diff2; exact ⟨by ring, by ring⟩
  · intro K _ hfin
    let d := Module.finrank K (Polynomial K)
    have hli : LinearIndependent K (fun i : Fin (d + 1) => (Polynomial.X : Polynomial K) ^ i.val) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hc := congrArg (fun p : Polynomial K => p.coeff i.val) hg
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single i] at hc
      · simpa [Polynomial.coeff_smul, Polynomial.coeff_X_pow] using hc
      · intro j _ hj
        have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [Polynomial.coeff_smul, Polynomial.coeff_X_pow, hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
