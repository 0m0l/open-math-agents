import OMAStatements.S_mo_162335
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

open OMA.S_mo_162335

namespace OMA.P_mo_162335

theorem quotientEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (p : Submodule R M) (f : M →ₗ[R] N)
    (h : ∀ x, f x = 0 ↔ x ∈ p) (hs : Function.Surjective f) :
    ∃ e : (M ⧸ p) ≃ₗ[R] N, ∀ x, e (Submodule.Quotient.mk x) = f x := by
  let g := p.liftQ f (fun x hx => (h x).2 hx)
  have hg (x : M) : g (Submodule.Quotient.mk x) = f x := Submodule.liftQ_apply p f x
  have hz (q : M ⧸ p) (hq : g q = 0) : q = 0 := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective p q
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((h x).1 ((hg x).symm.trans hq))
  refine ⟨LinearEquiv.ofBijective g ⟨?_, ?_⟩, hg⟩
  · intro x y hxy
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, hxy, sub_self]
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Submodule.Quotient.mk x, hg x⟩

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] (G : DGBVAlgebra R A)

theorem anti (a : A) : G.Δ (G.d a) = -G.d (G.Δ a) :=
  eq_neg_of_add_eq_zero_right (G.d_Δ_anticomm a)

theorem anti' (a : A) : G.d (G.Δ a) = -G.Δ (G.d a) :=
  eq_neg_of_add_eq_zero_left (G.d_Δ_anticomm a)

theorem closed {a : A} (h : G.Δ a = 0) : G.Δ (G.d a) = 0 := by
  simp [anti G, h]

theorem epsClosed {a : A} (h : G.Δ a = 0) : G.Δ (G.ε a) = 0 := by
  have he := G.ε_Δ a
  simpa [h] using he.symm

theorem bracket {a b : A} (ha : G.Δ a = 0) (hb : G.Δ b = 0) :
    dgbvBracket G a b = G.Δ (G.ε a * b) := by
  simp [dgbvBracket, epsClosed G ha, hb]

theorem compare (h : SatisfiesDDLambdaLemma G) :
    (∃ e : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyD G,
      ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨x.1, x.2.1⟩) ∧
    (let q : LinearMap.ker G.Δ →ₗ[R] dgbvCohomologyΔ G :=
        Submodule.mkQ ((LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype)
     (∀ (x : LinearMap.ker G.Δ) (hx : G.d x.1 ∈ LinearMap.ker G.Δ),
        q ⟨G.d x.1, hx⟩ = 0) ∧
     (∀ (x y : LinearMap.ker G.Δ) (hxy : dgbvBracket G x.1 y.1 ∈ LinearMap.ker G.Δ),
        q ⟨dgbvBracket G x.1 y.1, hxy⟩ = 0) ∧
     ∃ e : dgbvKerΔCohomologyD G ≃ₗ[R] dgbvCohomologyΔ G,
        ∀ x : ↥(LinearMap.ker G.d ⊓ LinearMap.ker G.Δ),
          e (Submodule.Quotient.mk x) = q ⟨x.1, x.2.2⟩) := by
  obtain ⟨hd, hΔ⟩ := h
  let C := LinearMap.ker G.d ⊓ LinearMap.ker G.Δ
  let B := LinearMap.range (G.d.domRestrict (LinearMap.ker G.Δ))
  have solveD {x : A} (hx : x ∈ LinearMap.range G.d) (hc : x ∈ LinearMap.ker G.Δ) :
      ∃ t, G.d (G.Δ t) = x := by
    have hm : x ∈ LinearMap.range (G.d.comp G.Δ) := hd ▸ ⟨hx, hc⟩
    exact hm
  have solveΔ {x : A} (hc : x ∈ LinearMap.ker G.d) (hx : x ∈ LinearMap.range G.Δ) :
      ∃ t, G.d (G.Δ t) = x := by
    have hm : x ∈ LinearMap.range (G.d.comp G.Δ) := hΔ ▸ ⟨hc, hx⟩
    exact hm
  have fromComp {x : A} (hx : ∃ t, G.d (G.Δ t) = x) : x ∈ B := by
    obtain ⟨t, ht⟩ := hx
    exact ⟨⟨G.Δ t, G.Δ_sq t⟩, ht⟩
  let pd := (LinearMap.range G.d).comap (LinearMap.ker G.d).subtype
  let pΔ := (LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype
  let fd := pd.mkQ.comp (Submodule.inclusion (inf_le_left : C ≤ LinearMap.ker G.d))
  let fΔ := pΔ.mkQ.comp (Submodule.inclusion (inf_le_right : C ≤ LinearMap.ker G.Δ))
  refine ⟨quotientEquiv (B.comap C.subtype) fd ?_ ?_, ?_⟩
  · intro x
    change Submodule.Quotient.mk (p := pd) ⟨x.1, x.2.1⟩ = 0 ↔ x.1 ∈ B
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ LinearMap.range G.d ↔ x.1 ∈ B
    exact ⟨fun hx => fromComp (solveD hx x.2.2), fun ⟨t, ht⟩ => ⟨t.1, ht⟩⟩
  · intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective pd z
    have hx : G.d x.1 = 0 := x.2
    obtain ⟨t, ht⟩ := solveΔ (x := G.Δ x.1) (by simp [LinearMap.mem_ker, anti' G, hx]) ⟨x.1, rfl⟩
    have hc : x.1 + G.d t ∈ C := by
      constructor
      · simp [LinearMap.mem_ker, hx, G.d_sq]
      · simp [LinearMap.mem_ker, anti G, ht]
    refine ⟨⟨_, hc⟩, ?_⟩
    change Submodule.Quotient.mk (p := pd) ⟨_, hc.1⟩ = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    exact ⟨t, by change G.d t = x.1 + G.d t - x.1; abel⟩
  · dsimp
    refine ⟨?_, ?_, quotientEquiv (B.comap C.subtype) fΔ ?_ ?_⟩
    · intro x hx
      rw [Submodule.Quotient.mk_eq_zero]
      obtain ⟨t, ht⟩ := solveD (x := G.d x.1) ⟨x.1, rfl⟩ hx
      exact ⟨-G.d t, by change G.Δ (-G.d t) = G.d x.1; rw [map_neg, anti G, neg_neg, ht]⟩
    · intro x y hxy
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨G.ε x.1 * y.1, (bracket G x.2 y.2).symm⟩
    · intro x
      change Submodule.Quotient.mk (p := pΔ) ⟨x.1, x.2.2⟩ = 0 ↔ x.1 ∈ B
      rw [Submodule.Quotient.mk_eq_zero]
      change x.1 ∈ LinearMap.range G.Δ ↔ x.1 ∈ B
      refine ⟨fun hx => fromComp (solveΔ x.2.1 hx), ?_⟩
      intro hx
      obtain ⟨t, ht⟩ := solveD (show x.1 ∈ LinearMap.range G.d from
        let ⟨s, hs⟩ := hx; ⟨s.1, hs⟩) x.2.2
      exact ⟨-G.d t, by rw [map_neg, anti G, neg_neg, ht]⟩
    · intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective pΔ z
      have hx : G.Δ x.1 = 0 := x.2
      obtain ⟨t, ht⟩ := solveD (x := G.d x.1) ⟨x.1, rfl⟩ (closed G hx)
      have hc : x.1 - G.Δ t ∈ C := by
        constructor
        · simp [LinearMap.mem_ker, ht]
        · simp [LinearMap.mem_ker, hx, G.Δ_sq]
      refine ⟨⟨_, hc⟩, ?_⟩
      change Submodule.Quotient.mk (p := pΔ) ⟨_, hc.2⟩ = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      exact ⟨-t, by change G.Δ (-t) = x.1 - G.Δ t - x.1; rw [map_neg]; abel⟩

theorem wedgeSupport {K : Type} [CommRing K] {u v : Fin 16 → K}
    (s t : Finset (Fin 16)) (hu : ∀ a ∉ s, u a = 0) (hv : ∀ b ∉ t, v b = 0)
    (m : Fin 16) :
    ktWedge u v m = ∑ a ∈ s, ∑ b ∈ t,
      if (a.val ||| b.val) = m.val then (ktWedgeSign a b : K) * u a * v b else 0 := by
  unfold ktWedge
  calc
    _ = ∑ a ∈ s, ∑ b : Fin 16,
        if (a.val ||| b.val) = m.val then (ktWedgeSign a b : K) * u a * v b else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro a _ ha
      simp [hu a ha]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      apply Finset.sum_subset (Finset.subset_univ t)
      intro b _ hb
      simp [hv b hb]

theorem omegaSupport (K : Type) [CommRing K] (a : Fin 16) (ha : a ∉ ({6, 9} : Finset (Fin 16))) :
    ktOmega K a = 0 := by
  have h6 : a.val ≠ 6 := fun h => ha (by rw [show a = 6 from Fin.ext h]; simp)
  have h9 : a.val ≠ 9 := fun h => ha (by rw [show a = 9 from Fin.ext h]; simp)
  simp [ktOmega, h6, h9]

theorem basisSupport (K : Type) [CommRing K] (a : Fin 16) (ha : a ∉ ({2} : Finset (Fin 16))) :
    ktBasis K ⟨2, by omega⟩ a = 0 := by
  have h : a ≠ (2 : Fin 16) := fun e => ha (Finset.mem_singleton.mpr e)
  exact if_neg h

theorem wedgeOmega (K : Type) [CommRing K] :
    ktWedge (ktOmega K) (ktOmega K) (15 : Fin 16) = 2 := by
  rw [wedgeSupport {6, 9} {6, 9} (omegaSupport K) (omegaSupport K)]
  simp only [Finset.sum_insert (by decide : (6 : Fin 16) ∉ ({9} : Finset (Fin 16))),
    Finset.sum_singleton]
  have h66 : ktWedgeSign 6 6 = 0 := by decide
  have h99 : ktWedgeSign 9 9 = 0 := by decide
  have h69 : ktWedgeSign 6 9 = 1 := by decide
  have h96 : ktWedgeSign 9 6 = 1 := by decide
  norm_num [h66, h99, h69, h96, ktOmega, show (6 ||| 9 : ℕ) = 15 by decide,
    show (9 ||| 6 : ℕ) = 15 by decide, show (6 ||| 6 : ℕ) = 6 by decide,
    show (9 ||| 9 : ℕ) = 9 by decide]

theorem wedgeBasis (K : Type) [CommRing K] (m : Fin 16) :
    ktWedge (ktOmega K) (ktBasis K ⟨2, by omega⟩) m =
      ktD (fun a => -ktBasis K ⟨12, by omega⟩ a) m := by
  rw [wedgeSupport {6, 9} {2} (omegaSupport K) (basisSupport K)]
  simp only [Finset.sum_insert (by decide : (6 : Fin 16) ∉ ({9} : Finset (Fin 16))),
    Finset.sum_singleton]
  have h62 : ktWedgeSign 6 2 = 0 := by decide
  have h92 : ktWedgeSign 9 2 = -1 := by decide
  have h2 : ktBasis K ⟨2, by omega⟩ (2 : Fin 16) = 1 := if_pos rfl
  have h12 : ktBasis K ⟨12, by omega⟩ (12 : Fin 16) = 1 := if_pos rfl
  have h4 : ktBasis K ⟨12, by omega⟩ (4 : Fin 16) = 0 := if_neg (by decide)
  change (if (6 ||| 2 : ℕ) = m.val then _ else _) +
    (if (9 ||| 2 : ℕ) = m.val then _ else _) = _
  simp [h62, h92, h2, h12, h4, ktOmega, ktD, eq_comm (a := 11),
    show (9 ||| 2 : ℕ) = 11 by decide]
  split <;> simp_all

end OMA.P_mo_162335

open OMA.P_mo_162335

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_162335.main := by
  refine ⟨?_, fun R A _ _ _ G => compare G, ?_⟩
  · intro R A _ _ _ G
    refine ⟨?_, fun a ha => ⟨closed G ha, epsClosed G ha⟩, ?_⟩
    · intro a b
      simp only [dgbvBracket, map_sub, G.d_leibniz, anti' G, G.ε_invol, G.ε_d, G.ε_Δ,
        map_neg, neg_mul, map_add]
      noncomm_ring
    · intro a ha b hb
      rw [bracket G ha hb]
      exact ⟨rfl, G.Δ_sq _⟩
  · intro K _ hK
    refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro u
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        funext m <;> fin_cases m <;> norm_num [ktD, ktDelta, ktStar, maskDeg]
    · funext m
      fin_cases m <;> norm_num [ktD, ktOmega]
    · intro h
      have hm := congrFun h (15 : Fin 16)
      exact hK ((wedgeOmega K).symm.trans hm)
    · funext m
      fin_cases m <;> norm_num [ktD, ktBasis, Fin.ext_iff]
    · intro u h
      have hm := congrFun h (2 : Fin 16)
      change (0 : K) = 1 at hm
      exact hK (by rw [← one_add_one_eq_two, ← hm, add_zero])
    · exact funext (wedgeBasis K)
    · intro h
      have hm := congrFun h (3 : Fin 16)
      change (1 : K) = 0 at hm
      exact hK (by rw [← one_add_one_eq_two, hm, add_zero])
    · funext m
      fin_cases m <;> norm_num [ktD, ktBasis, Fin.ext_iff]
    · funext m
      fin_cases m <;> norm_num [ktDelta, ktStar, ktD, maskDeg, ktBasis, Fin.ext_iff]
    · funext m
      fin_cases m <;> norm_num [ktDelta, ktStar, ktD, maskDeg, ktBasis, Fin.ext_iff]
    · intro u h
      have hm := congrFun h (3 : Fin 16)
      norm_num [ktD, ktDelta, ktStar, maskDeg, ktBasis, Fin.ext_iff] at hm
      exact hK (by rw [← one_add_one_eq_two, ← hm, add_zero])
