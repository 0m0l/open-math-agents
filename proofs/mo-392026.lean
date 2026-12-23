import OMAStatements.S_mo_392026

open OMA.S_mo_392026
open MvPolynomial Submodule

namespace OMA.P_mo_392026

lemma dim_le {P A : Type} [CommRing P] [CommRing A] [Algebra P A]
    [Algebra.IsIntegral P A] [FaithfulSMul P A] [Nontrivial P] :
    ringKrullDim P ≤ ringKrullDim A := by
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro L
  obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective P A L.head
  haveI : q.asIdeal.LiesOver L.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
  obtain ⟨T, ht, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp L q.asIdeal
  rw [← ht]
  exact le_iSup (fun T : LTSeries (PrimeSpectrum A) => (T.length : WithBot ℕ∞)) T

lemma sum_bound {s r : ℕ} (part : Fin s → Fin r) (a : Fin s →₀ ℕ) (lam : Fin r → ℕ)
    (h : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => part k = i), a k ≤ lam i) :
    a.toMultiset.card ≤ ∑ i, lam i := by
  rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  change (∑ k, a k) ≤ _
  rw [← Finset.sum_fiberwise Finset.univ part (fun k => a k)]
  exact Finset.sum_le_sum fun i _ => h i

end OMA.P_mo_392026

open OMA.P_mo_392026

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_392026.main := by
  classical
  intro K _ s r part M _ _ _ _ l m hm
  by_cases hM : Subsingleton M
  · letI := hM
    exact ⟨0, fun lam e he => by simp⟩
  let S := MvPolynomial (Fin s) K
  let I := Module.annihilator S M
  let A := S ⧸ I
  haveI : Module.Finite S M := ⟨Submodule.fg_iff_exists_fin_generating_family.mpr ⟨l, m, hm⟩⟩
  have hI : I ≠ ⊤ := fun h => hM (Module.annihilator_eq_top_iff.mp h)
  haveI : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨d, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  letI : Algebra P A := g.toRingHom.toAlgebra
  haveI : Module.Finite P A := hfin
  haveI : Algebra.IsIntegral P A := inferInstance
  haveI : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hg
  have hd : (d : WithBot ℕ∞) ≤ Module.supportDim S M := by
    have h := dim_le (P := P) (A := A)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_fin] at h
    rwa [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  letI : Module A M := Module.quotientAnnihilator
  letI : IsScalarTower S A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K A M := IsScalarTower.of_algebraMap_smul (by
    intro c x
    change (algebraMap K S c) • x = c • x
    exact IsScalarTower.algebraMap_smul S c x)
  haveI : Module.Finite A M := Module.Finite.of_restrictScalars_finite S A M
  letI : Module P M := Module.compHom M g.toRingHom
  letI : IsScalarTower P A M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K P M := IsScalarTower.of_algebraMap_smul (by
    intro c x
    change g (algebraMap K P c) • x = c • x
    rw [g.commutes]
    exact IsScalarTower.algebraMap_smul A c x)
  haveI : Module.Finite P M := Module.Finite.trans A M
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := P) (M := M)
  have hcoeff (x : M) : ∃ c : Fin n → P, ∑ i, c i • b i = x :=
    (Submodule.mem_span_range_iff_exists_fun P).mp (hb ▸ Submodule.mem_top)
  choose c hc using fun j : Fin l => hcoeff (m j)
  choose f hf using fun (k : Fin s) (j : Fin n) => hcoeff ((X k : S) • b j)
  let D := (Finset.univ.sup fun j : Fin l => Finset.univ.sup fun i : Fin n => (c j i).totalDegree) +
    (Finset.univ.sup fun k : Fin s => Finset.univ.sup fun j : Fin n =>
      Finset.univ.sup fun i : Fin n => (f k j i).totalDegree)
  have hcD (j i) : (c j i).totalDegree ≤ D :=
    le_trans (Finset.le_sup (f := fun j : Fin l => Finset.univ.sup fun i => (c j i).totalDegree)
      (Finset.mem_univ j) |> fun h => (Finset.le_sup (Finset.mem_univ i)).trans h) (Nat.le_add_right _ _)
  have hfD (k j i) : (f k j i).totalDegree ≤ D := by
    apply le_trans _ (Nat.le_add_left _ _)
    calc
      (f k j i).totalDegree ≤ Finset.univ.sup (fun i => (f k j i).totalDegree) :=
        Finset.le_sup (f := fun i : Fin n => (f k j i).totalDegree) (Finset.mem_univ i)
      _ ≤ Finset.univ.sup (fun j => Finset.univ.sup (fun i => (f k j i).totalDegree)) :=
        Finset.le_sup (f := fun j : Fin n => Finset.univ.sup (fun i => (f k j i).totalDegree)) (Finset.mem_univ j)
      _ ≤ Finset.univ.sup (fun k => Finset.univ.sup (fun j => Finset.univ.sup (fun i => (f k j i).totalDegree))) :=
        Finset.le_sup (f := fun k : Fin s => Finset.univ.sup (fun j => Finset.univ.sup (fun i => (f k j i).totalDegree))) (Finset.mem_univ k)
  have hcomm (k : Fin s) (p : P) (x : M) : (X k : S) • (p • x) = p • ((X k : S) • x) := by
    change (Ideal.Quotient.mk I (X k)) • (g p • x) = g p • ((Ideal.Quotient.mk I (X k)) • x)
    rw [← mul_smul, ← mul_smul, mul_comm]
  have hrep (t : Multiset (Fin s)) (j : Fin l) :
      ∃ v : Fin n → P, (∀ i, (v i).totalDegree ≤ D * (1 + t.card)) ∧
        (∑ i, v i • b i) = monomial t.toFinsupp (1 : K) • m j := by
    induction t using Multiset.induction_on with
    | empty => exact ⟨c j, by simpa using hcD j, by simpa [Multiset.toFinsupp_zero] using hc j⟩
    | cons k t ih =>
      obtain ⟨v, hv, hv'⟩ := ih
      refine ⟨fun i => ∑ q, v q * f k q i, fun i => ?_, ?_⟩
      · apply totalDegree_finsetSum_le
        intro q _
        have h := (totalDegree_mul (v q) (f k q i)).trans (Nat.add_le_add (hv q) (hfD k q i))
        simpa [Nat.mul_add, Nat.add_assoc] using h
      · rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton,
          monomial_single_add, pow_one, mul_smul, ← hv', Finset.smul_sum]
        simp_rw [hcomm, ← hf, Finset.smul_sum, Finset.sum_smul (R := P), mul_smul]
        exact Finset.sum_comm
  refine ⟨n * (D + 1) ^ d, fun lam e he => ?_⟩
  let L := ∑ i, lam i
  let N := D * (1 + L)
  let B := {a : Fin d →₀ ℕ // ∀ i, a i ≤ N}
  let v : Fin n × B → M := fun x => monomial x.2.val (1 : K) • b x.1
  let U := Submodule.span K (Set.range v)
  have hU (p : P) (i : Fin n) (hp : p.totalDegree ≤ N) : p • b i ∈ U := by
    have hp' := restrictTotalDegree_le_restrictDegree (Fin d) K N ((mem_restrictTotalDegree _ _ _).mpr hp)
    rw [← support_sum_monomial_coeff p, Finset.sum_smul (R := P)]
    apply U.sum_mem
    intro a ha
    have hb' : ∀ k, a k ≤ N := (mem_restrictDegree _ _ _).mp hp' a ha
    rw [show monomial a (p.coeff a) = p.coeff a • monomial a (1 : K) by simp [smul_monomial], smul_assoc]
    exact U.smul_mem _ (Submodule.subset_span ⟨(i, ⟨a, hb'⟩), rfl⟩)
  have hle : filt (K := K) part m lam ≤ U := by
    apply Submodule.span_le.mpr
    rintro x ⟨j, a, ha, rfl⟩
    obtain ⟨p, hp, hp'⟩ := hrep a.toMultiset j
    rw [Finsupp.toMultiset_toFinsupp] at hp'
    rw [← hp']
    exact U.sum_mem fun i _ => hU (p i) i ((hp i).trans
      (Nat.mul_le_mul_left D (Nat.add_le_add_left (sum_bound part a lam ha) 1)))
  have hcard : Cardinal.mk (Fin n × B) ≤ (n * (N+1)^d : ℕ) := by
    let emb : Fin n × B → Fin n × (Fin d → Fin (N+1)) :=
      fun x => (x.1, fun i => ⟨x.2.val i, Nat.lt_succ_of_le (x.2.property i)⟩)
    have hinj : Function.Injective emb := by
      intro x y h
      apply Prod.ext
      · exact congrArg (fun z : Fin n × (Fin d → Fin (N+1)) => z.1) h
      · apply Subtype.ext
        ext i
        exact congrArg (fun z => (z.2 i).val) h
    simpa using Cardinal.mk_le_of_injective hinj
  have hde : d ≤ e := by exact_mod_cast hd.trans he
  refine (Submodule.rank_mono hle).trans ((rank_span_le (R := K) _).trans
    (Cardinal.mk_range_le.trans (hcard.trans ?_)))
  apply Nat.cast_le.mpr
  calc
    n * (N + 1)^d ≤ n * ((D+1)*(1+L))^d := by
      gcongr
      dsimp [N]
      nlinarith
    _ = (n * (D+1)^d) * (1+L)^d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by gcongr <;> omega
