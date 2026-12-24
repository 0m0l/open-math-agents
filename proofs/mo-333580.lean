import OMAStatements.S_mo_333580
import Mathlib
-- Credit: @pankajarm
open scoped TensorProduct

namespace OMA.P333580
open OMA.S_mo_333580

section gen
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem mem_sat {r : R} {A : Submodule R V} {x : V} : x ∈ sat r A ↔ ∃ n : ℕ, r ^ n • x ∈ A :=
  Iff.rfl

theorem le_sat (r : R) (A : Submodule R V) : A ≤ sat r A := fun x hx => ⟨0, by simpa using hx⟩

theorem sat_mono (r : R) {A B : Submodule R V} (h : A ≤ B) : sat r A ≤ sat r B := by
  rintro x ⟨n, hn⟩
  exact ⟨n, h hn⟩

theorem pow_mono_mem {r : R} {A : Submodule R V} {x : V} {n m : ℕ} (hnm : n ≤ m)
    (h : r ^ n • x ∈ A) : r ^ m • x ∈ A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [pow_add, mul_comm, mul_smul]
  exact A.smul_mem _ h

theorem sat_sat (r : R) (A : Submodule R V) : sat r (sat r A) = sat r A := by
  apply le_antisymm
  · rintro x ⟨n, m, hm⟩
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_smul]
    exact hm
  · exact le_sat r _

theorem uniform {I : Type} [Fintype I] (f : I → R) (N : I → Submodule R V) (x : V)
    (h : ∀ i, ∃ n : ℕ, f i ^ n • x ∈ N i) : ∃ M : ℕ, ∀ i, f i ^ M • x ∈ N i := by
  choose n hn using h
  refine ⟨Finset.univ.sup n, fun i => ?_⟩
  exact pow_mono_mem (Finset.le_sup (Finset.mem_univ i)) (hn i)

theorem key {I : Type} [Fintype I] (f : I → R) (hf : Ideal.span (Set.range f) = ⊤)
    (N : Submodule R V) (x : V) (h : ∀ i, ∃ n : ℕ, f i ^ n • x ∈ N) : x ∈ N := by
  obtain ⟨M, hM⟩ := uniform f (fun _ => N) x h
  have hspan : Ideal.span (Set.range (fun i => f i ^ M)) = ⊤ := by
    have := Ideal.span_pow_eq_top (Set.range f) hf M
    rwa [← Set.range_comp] at this
  have h1 : (1 : R) ∈ Ideal.span (Set.range (fun i => f i ^ M)) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  have : x = ∑ i, c i • (f i ^ M • x) := by
    calc x = (1 : R) • x := (one_smul R x).symm
      _ = _ := by rw [← hc, Finset.sum_smul]; simp only [mul_smul]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => N.smul_mem _ (hM i)

end gen

section hopf
variable {R K H : Type} [CommRing R] [Field K] [Algebra R K] [CommRing H] [Algebra R H]
    [HopfAlgebra K H] [IsScalarTower R K H]

theorem rsmul_tmul (r : R) (x y : H) : r • (x ⊗ₜ[K] y) = x ⊗ₜ[K] (r • y) := by
  rw [TensorProduct.smul_tmul', ← algebraMap_smul K r x, ← algebraMap_smul K r y,
    TensorProduct.smul_tmul]

theorem square_mono {A B : Submodule R H} (h : A ≤ B) : square K A ≤ square K B := by
  apply Submodule.span_mono
  rintro z ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, h hx, y, h hy, rfl⟩

theorem square_le_sat (r : R) (A : Submodule R H) :
    square K (sat r A) ≤ sat r (square K A) := by
  apply Submodule.span_le.2
  rintro z ⟨x, ⟨n, hn⟩, y, ⟨m, hm⟩, rfl⟩
  refine ⟨n + m, ?_⟩
  rw [pow_add, mul_smul, rsmul_tmul, TensorProduct.smul_tmul']
  exact Submodule.subset_span ⟨_, hn, _, hm, rfl⟩

theorem comul_rsmul (r : R) (x : H) :
    Coalgebra.comul (R := K) (r • x) = r • Coalgebra.comul (R := K) x :=
  LinearMap.CompatibleSMul.map_smul _ r x

theorem counit_rsmul (r : R) (x : H) :
    Coalgebra.counit (R := K) (r • x) = r • Coalgebra.counit (R := K) x :=
  LinearMap.CompatibleSMul.map_smul _ r x

theorem antipode_rsmul (r : R) (x : H) :
    HopfAlgebra.antipode K (r • x) = r • HopfAlgebra.antipode K x :=
  LinearMap.CompatibleSMul.map_smul _ r x

end hopf

end OMA.P333580

namespace OMA.P333580
open OMA.S_mo_333580

theorem reverse_dir (R K H : Type) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing H] [Algebra R H]
    [HopfAlgebra K H] [IsScalarTower R K H]
    (I : Type) (f : I → R) (L : I → Submodule R H)
    (A : Submodule R H) (hA : OrderData K A) (hs : ∀ i, sat (f i) A = L i) :
    (∀ i, Patch K (f i) (L i)) ∧ (∀ i j, L i ≤ sat (f i) (L j)) := by
  obtain ⟨hfg, -, hfull, h1, hmul, hanti, hcounit, hcomul⟩ := hA
  have hAL : ∀ i, A ≤ L i := fun i => (hs i) ▸ le_sat (f i) A
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [← hs i]
    refine ⟨?_, ?_, le_sat _ _ h1, ?_, ?_, ?_, ?_⟩
    · obtain ⟨s, hs'⟩ := hfg
      exact ⟨s, by rw [hs']⟩
    · intro x
      obtain ⟨c, hc, hcx⟩ := hfull x
      exact ⟨c, hc, le_sat _ _ hcx⟩
    · rintro x ⟨n, hn⟩ y ⟨m, hm⟩
      refine ⟨n + m, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hmul _ hn _ hm
    · rintro x ⟨n, hn⟩
      exact ⟨n, by rw [← antipode_rsmul]; exact hanti _ hn⟩
    · rintro x ⟨n, hn⟩
      exact ⟨n, by rw [← counit_rsmul]; exact hcounit _ hn⟩
    · rintro x ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← comul_rsmul]
      exact square_mono (le_sat _ _) (hcomul _ hn)
  · rw [← hs i]
    exact sat_mono _ (hAL j)

theorem forward_dir (R K H : Type) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing H] [Algebra R H]
    [HopfAlgebra K H] [IsScalarTower R K H]
    (I : Type) [Fintype I] (f : I → R)
    (_hf0 : ∀ i, f i ≠ 0) (hf : Ideal.span (Set.range f) = ⊤) (L : I → Submodule R H)
    (hP : ∀ i, Patch K (f i) (L i)) (hc : ∀ i j, L i ≤ sat (f i) (L j)) :
    ∃! A : Submodule R H, OrderData K A ∧ ∀ i, sat (f i) A = L i := by
  choose s hs using fun i => (hP i).1
  have hfull := fun i => (hP i).2.1
  have h1 := fun i => (hP i).2.2.1
  have hmul := fun i => (hP i).2.2.2.1
  have hanti := fun i => (hP i).2.2.2.2.1
  have hcounit := fun i => (hP i).2.2.2.2.2.1
  have hcomul := fun i => (hP i).2.2.2.2.2.2
  have hLsat : ∀ i, sat (f i) (L i) = L i := fun i => by rw [← hs i, sat_sat]
  set A : Submodule R H := ⨅ i, L i with hAdef
  have memA : ∀ x, x ∈ A ↔ ∀ i, x ∈ L i := fun x => Submodule.mem_iInf _
  have hsatA : ∀ i, sat (f i) A = L i := by
    intro i
    apply le_antisymm
    · rw [← hLsat i]
      exact sat_mono _ (iInf_le _ i)
    · intro x hx
      obtain ⟨M, hM⟩ := uniform (fun _ => f i) L x (fun j => hc i j hx)
      exact ⟨M, (memA _).2 hM⟩
  refine ⟨A, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hsatA⟩, ?_⟩
  · -- FG
    classical
    let T : Finset H := Finset.univ.biUnion s
    have hle : A ≤ Submodule.span R (T : Set H) := by
      intro x hx
      apply key f hf
      intro i
      have hxi : x ∈ L i := (memA x).1 hx i
      rw [← hs i] at hxi
      obtain ⟨n, hn⟩ := hxi
      refine ⟨n, Submodule.span_mono ?_ hn⟩
      intro y hy
      simp only [T, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
        Set.mem_iUnion]
      exact ⟨i, hy⟩
    have hfgT : (Submodule.span R (T : Set H)).FG := ⟨T, rfl⟩
    exact Submodule.FG.of_le hfgT hle
  · -- flat
    rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    have ha' : ((a : R) • (x : H)) = 0 := by
      have := congrArg Subtype.val ha
      exact this
    rw [← algebraMap_smul K (a : R) (x : H)] at ha'
    have hne : algebraMap R K (a : R) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
    have : (x : H) = 0 := (smul_eq_zero.1 ha').resolve_left hne
    exact Subtype.ext this
  · -- full
    classical
    intro x
    choose c hc0 hcx using fun i => hfull i x
    refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ => hc0 i, (memA _).2 fun i => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    exact (L i).smul_mem _ (hcx i)
  · exact (memA _).2 h1
  · intro x hx y hy
    exact (memA _).2 fun i => hmul i _ ((memA _).1 hx i) _ ((memA _).1 hy i)
  · intro x hx
    exact (memA _).2 fun i => hanti i _ ((memA _).1 hx i)
  · intro x hx
    exact key f hf _ _ fun i => hcounit i _ ((memA _).1 hx i)
  · intro x hx
    apply key f hf
    intro i
    have h := hcomul i _ ((memA _).1 hx i)
    have h2 : sat (f i) (square K (L i)) ≤ sat (f i) (square K A) := by
      calc sat (f i) (square K (L i)) = sat (f i) (square K (sat (f i) A)) := by rw [hsatA i]
        _ ≤ sat (f i) (sat (f i) (square K A)) := sat_mono _ (square_le_sat _ _)
        _ = sat (f i) (square K A) := sat_sat _ _
    exact h2 h
  · rintro B ⟨-, hB⟩
    ext x
    rw [memA]
    constructor
    · intro hx i
      rw [← hB i]
      exact le_sat _ _ hx
    · intro hx
      apply key f hf
      intro i
      have := hx i
      rw [← hB i] at this
      exact this

end OMA.P333580

theorem OMA.solution : type_of% @OMA.S_mo_333580.main := by
  intro R K H _ _ _ _ _ _ _ _ _ _ I _ _ f hf0 hf L
  constructor
  · rintro ⟨hP, hc⟩
    exact OMA.P333580.forward_dir R K H I f hf0 hf L hP hc
  · rintro ⟨A, ⟨hA, hs⟩, -⟩
    exact OMA.P333580.reverse_dir R K H I f L A hA hs
