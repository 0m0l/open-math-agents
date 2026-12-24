import OMAStatements.S_mo_167585
import Mathlib

/-!
Disproof of MathOverflow 167585 (Schreier's formula and descending chains).

For `F = FreeGroup (Fin 2)` and `Q = F / F^(2)` (the free metabelian group on 2 generators),
we construct the strictly descending chain `H n = ker (Q -> ZMod (2 ^ (n + 1)))` of finite-index
subgroups (`[Q : H n] = 2 ^ (n + 1)`). We show `d(Q) = 2` and `d(H n) = 2 ^ (n + 1) + 1` for
every `n`, using:
* an explicit generating set of size `2 ^ (n + 1) + 1` for the upper bound, and
* a homomorphism from `Q` to a finite metabelian wreath-product group mapping `H n` surjectively
  onto an elementary abelian 2-group of cardinality `2 ^ (2 ^ (n + 1) + 1)` for the lower bound.

Hence every `H n` satisfies Schreier's formula `d(H n) - 1 = [Q : H n] * (d(Q) - 1)`.
-/

namespace MO167585

/-! ### Part 1: Elementary abelian 2-group generator lower bound -/

private lemma card_le_two_pow_card_of_elem_abelian_two
    {M : Type*} [CommGroup M] [Fintype M] [DecidableEq M]
    (h2 : ∀ a : M, a * a = 1)
    (t : Finset M) (ht : Subgroup.closure (t : Set M) = ⊤) :
    Fintype.card M ≤ 2 ^ t.card := by
  let ψ : (t → Bool) → M := fun b => ∏ x ∈ t.attach, if b x then (x : M) else 1
  have hinv : ∀ a : M, a⁻¹ = a := fun a => (eq_inv_of_mul_eq_one_left (h2 a)).symm
  have hmul : ∀ b₁ b₂ : t → Bool, ψ b₁ * ψ b₂ = ψ (fun x => xor (b₁ x) (b₂ x)) := by
    intro b₁ b₂
    simp only [ψ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hb₁ : b₁ x = true <;> by_cases hb₂ : b₂ x = true <;> simp [hb₁, hb₂, h2]
  have h1 : ψ (fun _ => false) = 1 := by simp [ψ]
  let R : Subgroup M :=
    { carrier := Set.range ψ
      one_mem' := ⟨fun _ => false, h1⟩
      mul_mem' := by
        rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
        exact ⟨fun x => xor (b₁ x) (b₂ x), (hmul b₁ b₂).symm⟩
      inv_mem' := by
        rintro _ ⟨b, rfl⟩
        exact ⟨b, by rw [hinv]⟩ }
  have htR : (t : Set M) ⊆ R := by
    intro m hm
    refine ⟨fun x => decide ((x : M) = m), ?_⟩
    let x₀ : {x // x ∈ t} := ⟨m, hm⟩
    have hx₀ : x₀ ∈ t.attach := Finset.mem_attach t x₀
    dsimp only [ψ]
    rw [Finset.prod_eq_single x₀]
    · simp [x₀]
    · intro y _ hy
      have hne : (y : M) ≠ m := fun h => hy (Subtype.ext h)
      simp [hne]
    · intro h
      exact absurd hx₀ h
  have hRtop : R = ⊤ := by
    rw [eq_top_iff, ← ht, Subgroup.closure_le]
    exact htR
  have hsurj : Function.Surjective ψ := by
    intro m
    have hm : m ∈ R := hRtop ▸ Subgroup.mem_top m
    exact hm
  have hcard := Fintype.card_le_of_surjective ψ hsurj
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hcard

private lemma le_minGenCount_of_surj_elem_abelian_two
    {G M : Type*} [Group G] [CommGroup M] [Fintype M] [DecidableEq M]
    (h2 : ∀ a : M, a * a = 1)
    (f : G →* M) (hf : Function.Surjective f)
    {k : ℕ} (hk : 2 ^ k ≤ Fintype.card M)
    (hfg : ∃ s : Finset G, Subgroup.closure (s : Set G) = ⊤) :
    k ≤ OMA.S_mo_167585.minGenCount G := by
  classical
  have hne : {n : ℕ | ∃ s : Finset G, s.card = n ∧ Subgroup.closure (s : Set G) = ⊤}.Nonempty := by
    rcases hfg with ⟨s, hs⟩
    exact ⟨s.card, s, rfl, hs⟩
  refine le_csInf hne ?_
  rintro n ⟨s, rfl, hs⟩
  let t : Finset M := s.image f
  have ht : Subgroup.closure (t : Set M) = ⊤ := by
    have h1 : Subgroup.closure (t : Set M) = (Subgroup.closure (s : Set G)).map f := by
      rw [MonoidHom.map_closure, Finset.coe_image]
    rw [h1, hs, Subgroup.map_top_of_surjective f hf]
  have hcard := card_le_two_pow_card_of_elem_abelian_two h2 t ht
  have hpow : 2 ^ k ≤ 2 ^ s.card := by
    calc 2 ^ k ≤ Fintype.card M := hk
      _ ≤ 2 ^ t.card := hcard
      _ ≤ 2 ^ s.card := Nat.pow_le_pow_right (by norm_num) Finset.card_image_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

/-! ### Part 2: Derived series lemmas and the free metabelian group `Q = F_2 / F_2^(2)` -/

private lemma derivedSeries_le_ker_of_comm {G A : Type*} [Group G] [CommGroup A]
    (f : G →* A) {r : ℕ} (hr : 1 ≤ r) :
    derivedSeries G r ≤ f.ker := by
  refine le_trans (derivedSeries_antitone G hr) ?_
  rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
  intro g₁ _ g₂ _
  change f (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1
  simp [map_mul, map_inv]

private lemma map_derivedSeries_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    ∀ k : ℕ, (derivedSeries G k).map f ≤ derivedSeries H k
  | 0 => by simp [derivedSeries_zero]
  | k + 1 => by
      rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
      exact Subgroup.commutator_mono (map_derivedSeries_le f k) (map_derivedSeries_le f k)

private abbrev F2 : Type := FreeGroup (Fin 2)
private abbrev Q2 : Type := F2 ⧸ derivedSeries F2 2

private def π : F2 →* Q2 := QuotientGroup.mk' (derivedSeries F2 2)
private def gx : F2 := FreeGroup.of 0
private def gy : F2 := FreeGroup.of 1

private lemma π_surjective : Function.Surjective π := QuotientGroup.mk'_surjective _

private lemma closure_gx_gy : Subgroup.closure ({gx, gy} : Set F2) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  refine FreeGroup.induction_on w (Subgroup.one_mem _) ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact Subgroup.subset_closure (by simp [gx])
    · exact Subgroup.subset_closure (by simp [gy])
  · intro i hi
    exact Subgroup.inv_mem _ hi
  · intro u v hu hv
    exact Subgroup.mul_mem _ hu hv

private lemma Q2_generated_by_two :
    ∃ s : Finset Q2, s.card ≤ 2 ∧ Subgroup.closure (s : Set Q2) = ⊤ := by
  classical
  refine ⟨({π gx, π gy} : Finset Q2), Finset.card_le_two, ?_⟩
  have h1 : (({π gx, π gy} : Finset Q2) : Set Q2) = π '' ({gx, gy} : Set F2) := by
    ext z
    simp [eq_comm]
  rw [h1, ← MonoidHom.map_closure, closure_gx_gy, Subgroup.map_top_of_surjective π π_surjective]

private lemma minGenCount_Q2 : OMA.S_mo_167585.minGenCount Q2 = 2 := by
  apply le_antisymm
  · rcases Q2_generated_by_two with ⟨s, hcard, hcl⟩
    exact le_trans (Nat.sInf_le ⟨s, rfl, hcl⟩) hcard
  · let fF : F2 →* Multiplicative (ZMod 2 × ZMod 2) :=
      FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd (1, 0)
        else Multiplicative.ofAdd (0, 1))
    let fQ : Q2 →* Multiplicative (ZMod 2 × ZMod 2) :=
      QuotientGroup.lift (derivedSeries F2 2) fF (derivedSeries_le_ker_of_comm fF (by norm_num))
    have hsurj : Function.Surjective fQ := by
      intro a
      rcases a with ⟨a₁, a₂⟩
      have h0 : fQ (π gx) = Multiplicative.ofAdd (1, 0) := by
        change fF gx = _
        simp [fF, gx]
      have h1 : fQ (π gy) = Multiplicative.ofAdd (0, 1) := by
        change fF gy = _
        simp [fF, gy]
      fin_cases a₁ <;> fin_cases a₂
      · exact ⟨1, by simp; rfl⟩
      · exact ⟨π gy, h1⟩
      · exact ⟨π gx, h0⟩
      · refine ⟨π gx * π gy, ?_⟩
        rw [map_mul, h0, h1]
        rfl
    have h2 : ∀ a : Multiplicative (ZMod 2 × ZMod 2), a * a = 1 := by
      rintro ⟨a₁, a₂⟩
      change Multiplicative.ofAdd ((a₁, a₂) + (a₁, a₂)) = Multiplicative.ofAdd (0, 0)
      congr 1
      fin_cases a₁ <;> fin_cases a₂ <;> decide
    have hcard : 2 ^ 2 ≤ Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) := by
      simp
    rcases Q2_generated_by_two with ⟨s, _, hcl⟩
    exact le_minGenCount_of_surj_elem_abelian_two h2 fQ hsurj hcard ⟨s, hcl⟩

/-! ### Part 3: The descending chain `H n` of index `2 ^ (n + 1)` -/

private def αF (M : ℕ) : F2 →* Multiplicative (ZMod M) :=
  FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd (1 : ZMod M) else 1)

private def αQ (M : ℕ) : Q2 →* Multiplicative (ZMod M) :=
  QuotientGroup.lift (derivedSeries F2 2) (αF M) (derivedSeries_le_ker_of_comm (αF M) (by norm_num))

private lemma αQ_π (M : ℕ) (w : F2) : αQ M (π w) = αF M w := rfl

private lemma αF_gx (M : ℕ) : αF M gx = Multiplicative.ofAdd (1 : ZMod M) := by
  simp [αF, gx]

private lemma αF_gy (M : ℕ) : αF M gy = 1 := by
  simp [αF, gy]

private lemma αF_gx_pow (M k : ℕ) : αF M (gx ^ k) = Multiplicative.ofAdd (k : ZMod M) := by
  rw [map_pow, αF_gx]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih]
      change Multiplicative.ofAdd ((k : ZMod M) + 1) = Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod M)
      simp

private lemma αF_gx_zpow (M : ℕ) (k : ℤ) : αF M (gx ^ k) = Multiplicative.ofAdd (k : ZMod M) := by
  rw [map_zpow, αF_gx]
  cases k with
  | ofNat n =>
      simpa [map_pow, αF_gx] using αF_gx_pow M n
  | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      have h1 : (Multiplicative.ofAdd (1 : ZMod M)) ^ (n + 1) =
          Multiplicative.ofAdd ((n + 1 : ℕ) : ZMod M) := by
        simpa [map_pow, αF_gx] using αF_gx_pow M (n + 1)
      rw [inv_pow, h1]
      change Multiplicative.ofAdd (-((n + 1 : ℕ) : ZMod M)) =
        Multiplicative.ofAdd (Int.negSucc n : ZMod M)
      simp [Int.negSucc_eq]

private lemma αQ_surjective (M : ℕ) [NeZero M] : Function.Surjective (αQ M) := by
  intro a
  refine ⟨π (gx ^ (Multiplicative.toAdd a).val), ?_⟩
  rw [αQ_π, αF_gx_pow, ZMod.natCast_zmod_val]
  rfl

private def chainH (n : ℕ) : Subgroup Q2 := (αQ (2 ^ (n + 1))).ker

private lemma chainH_index (n : ℕ) : (chainH n).index = 2 ^ (n + 1) := by
  have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
  rw [Subgroup.index_eq_card]
  change Nat.card (Q2 ⧸ (αQ (2 ^ (n + 1))).ker) = 2 ^ (n + 1)
  have e := QuotientGroup.quotientKerEquivOfSurjective (αQ (2 ^ (n + 1))) (αQ_surjective _)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  simp [ZMod.card]

private lemma chainH_finiteIndex (n : ℕ) : (chainH n).FiniteIndex := by
  refine ⟨?_⟩
  rw [chainH_index]
  positivity

private lemma chainH_strictAnti (n : ℕ) : chainH (n + 1) < chainH n := by
  rw [lt_iff_le_and_ne]
  constructor
  · let c : ZMod (2 ^ (n + 2)) →+* ZMod (2 ^ (n + 1)) :=
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1))) (ZMod (2 ^ (n + 1)))
    let cM : Multiplicative (ZMod (2 ^ (n + 2))) →* Multiplicative (ZMod (2 ^ (n + 1))) :=
      AddMonoidHom.toMultiplicative c.toAddMonoidHom
    have hcomp : ∀ w : F2, cM (αF (2 ^ (n + 2)) w) = αF (2 ^ (n + 1)) w := by
      have hhom : cM.comp (αF (2 ^ (n + 2))) = αF (2 ^ (n + 1)) := by
        apply FreeGroup.ext_hom
        intro i
        fin_cases i
        · change cM (αF (2 ^ (n + 2)) gx) = αF (2 ^ (n + 1)) gx
          rw [αF_gx, αF_gx]
          change Multiplicative.ofAdd (c 1) = Multiplicative.ofAdd 1
          rw [map_one]
        · change cM (αF (2 ^ (n + 2)) gy) = αF (2 ^ (n + 1)) gy
          rw [αF_gy, αF_gy, map_one]
      intro w
      exact congrArg (fun f => f w) hhom
    intro q hq
    rcases π_surjective q with ⟨w, rfl⟩
    change αQ (2 ^ (n + 1)) (π w) = 1
    rw [αQ_π, ← hcomp w]
    have hq' : αF (2 ^ (n + 2)) w = 1 := hq
    rw [hq', map_one]
  · intro heq
    let g : Q2 := π (gx ^ (2 ^ (n + 1)))
    have hmem1 : g ∈ chainH n := by
      change αQ (2 ^ (n + 1)) (π (gx ^ (2 ^ (n + 1)))) = 1
      rw [αQ_π, αF_gx_pow, ZMod.natCast_self]
      rfl
    have hmem2 : g ∈ chainH (n + 1) := heq ▸ hmem1
    have hzero : ((2 ^ (n + 1) : ℕ) : ZMod (2 ^ (n + 2))) = 0 := by
      have h2 : αF (2 ^ (n + 2)) (gx ^ (2 ^ (n + 1))) = 1 := hmem2
      rw [αF_gx_pow] at h2
      exact h2
    have hdvd : 2 ^ (n + 2) ∣ 2 ^ (n + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hle : 2 ^ (n + 2) ≤ 2 ^ (n + 1) := Nat.le_of_dvd (by positivity) hdvd
    have hlt : 2 ^ (n + 1) < 2 ^ (n + 2) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self (n + 1))
    omega

/-! ### Part 4: Upper bound `minGenCount (chainH n) ≤ 2 ^ (n + 1) + 1` -/

private def genConj (j : ℕ) : F2 := gx ^ j * gy * (gx ^ j)⁻¹

private noncomputable def genFinset (N : ℕ) : Finset F2 :=
  insert (gx ^ N) ((Finset.range N).image genConj)

private def subL (N : ℕ) : Subgroup F2 := Subgroup.closure (genFinset N : Set F2)

private lemma gx_pow_mem_subL (N : ℕ) : gx ^ N ∈ subL N :=
  Subgroup.subset_closure (by simp [genFinset])

private lemma genConj_mem_subL {N j : ℕ} (hj : j < N) : genConj j ∈ subL N := by
  apply Subgroup.subset_closure
  simp only [genFinset, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
    Set.mem_image, Set.mem_Iio]
  right
  exact ⟨j, hj, rfl⟩

private lemma gy_mem_subL {N : ℕ} (hN : 1 ≤ N) : gy ∈ subL N := by
  have h := genConj_mem_subL (N := N) (j := 0) (by omega)
  simpa [genConj] using h

private lemma subL_le_ker (N : ℕ) : subL N ≤ (αF N).ker := by
  rw [subL, Subgroup.closure_le]
  intro g hg
  simp only [genFinset, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
    Set.mem_image, Set.mem_Iio] at hg
  rcases hg with rfl | ⟨j, _, rfl⟩
  · change αF N (gx ^ N) = 1
    rw [αF_gx_pow, ZMod.natCast_self]
    rfl
  · change αF N (gx ^ j * gy * (gx ^ j)⁻¹) = 1
    simp [map_mul, map_inv, αF_gy]

private lemma conj_gx_mem_subL {N : ℕ} (hN : 2 ≤ N) {g : F2} (hg : g ∈ subL N) :
    gx * g * gx⁻¹ ∈ subL N := by
  refine Subgroup.closure_induction (p := fun u _ => gx * u * gx⁻¹ ∈ subL N) ?_ ?_ ?_ ?_ hg
  · intro u hu
    simp only [genFinset, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Iio] at hu
    rcases hu with rfl | ⟨j, hj, rfl⟩
    · have hcomm : gx * gx ^ N * gx⁻¹ = gx ^ N := by
        rw [← pow_succ', pow_succ, mul_inv_cancel_right]
      rw [hcomm]
      exact gx_pow_mem_subL N
    · have hcalc : gx * genConj j * gx⁻¹ = gx ^ (j + 1) * gy * (gx ^ (j + 1))⁻¹ := by
        simp only [genConj, pow_succ', mul_inv_rev, mul_assoc]
      rw [hcalc]
      by_cases hj1 : j + 1 < N
      · exact genConj_mem_subL hj1
      · have hjeq : j + 1 = N := by omega
        rw [hjeq]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (gx_pow_mem_subL N) (gy_mem_subL (by omega)))
          (Subgroup.inv_mem _ (gx_pow_mem_subL N))
  · simp
  · intro u v _ _ hu hv
    have hmul : gx * (u * v) * gx⁻¹ = (gx * u * gx⁻¹) * (gx * v * gx⁻¹) := by group
    rw [hmul]
    exact Subgroup.mul_mem _ hu hv
  · intro u _ hu
    have hinv : gx * u⁻¹ * gx⁻¹ = (gx * u * gx⁻¹)⁻¹ := by group
    rw [hinv]
    exact Subgroup.inv_mem _ hu

private lemma conj_gx_inv_mem_subL {N : ℕ} (hN : 2 ≤ N) {g : F2} (hg : g ∈ subL N) :
    gx⁻¹ * g * gx ∈ subL N := by
  refine Subgroup.closure_induction (p := fun u _ => gx⁻¹ * u * gx ∈ subL N) ?_ ?_ ?_ ?_ hg
  · intro u hu
    simp only [genFinset, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Iio] at hu
    rcases hu with rfl | ⟨j, hj, rfl⟩
    · have hcomm : gx⁻¹ * gx ^ N * gx = gx ^ N := by
        have h1 : gx ^ N * gx = gx * gx ^ N := by rw [← pow_succ, ← pow_succ']
        rw [mul_assoc, h1, inv_mul_cancel_left]
      rw [hcomm]
      exact gx_pow_mem_subL N
    · cases j with
      | zero =>
          have hpow1 : gx ^ N = gx * gx ^ (N - 1) := by
            conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
          have hpow2 : gx ^ N = gx ^ (N - 1) * gx := by
            conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
          have hcalc : gx⁻¹ * genConj 0 * gx = (gx ^ N)⁻¹ * genConj (N - 1) * gx ^ N := by
            simp only [genConj, pow_zero, one_mul, inv_one, mul_one]
            calc gx⁻¹ * gy * gx
                = (gx * gx ^ (N - 1))⁻¹ * (gx ^ (N - 1) * gy * (gx ^ (N - 1))⁻¹) *
                    (gx ^ (N - 1) * gx) := by group
              _ = (gx ^ N)⁻¹ * (gx ^ (N - 1) * gy * (gx ^ (N - 1))⁻¹) * gx ^ N := by
                    rw [← hpow1, ← hpow2]
          rw [hcalc]
          exact Subgroup.mul_mem _
            (Subgroup.mul_mem _ (Subgroup.inv_mem _ (gx_pow_mem_subL N))
              (genConj_mem_subL (by omega)))
            (gx_pow_mem_subL N)
      | succ k =>
          have hcalc : gx⁻¹ * genConj (k + 1) * gx = genConj k := by
            simp only [genConj, pow_succ']
            group
          rw [hcalc]
          exact genConj_mem_subL (by omega)
  · simp
  · intro u v _ _ hu hv
    have hmul : gx⁻¹ * (u * v) * gx = (gx⁻¹ * u * gx) * (gx⁻¹ * v * gx) := by group
    rw [hmul]
    exact Subgroup.mul_mem _ hu hv
  · intro u _ hu
    have hinv : gx⁻¹ * u⁻¹ * gx = (gx⁻¹ * u * gx)⁻¹ := by group
    rw [hinv]
    exact Subgroup.inv_mem _ hu

private lemma subL_normal {N : ℕ} (hN : 2 ≤ N) : (subL N).Normal := by
  have hconj : ∀ w : F2, ∀ g ∈ subL N, w * g * w⁻¹ ∈ subL N := by
    intro w
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · intro g hg; simpa using hg
    · intro i g hg
      fin_cases i
      · exact conj_gx_mem_subL hN hg
      · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (gy_mem_subL (by omega)) hg)
          (Subgroup.inv_mem _ (gy_mem_subL (by omega)))
    · intro i _ g hg
      fin_cases i
      · simpa [gx] using conj_gx_inv_mem_subL hN hg
      · simpa [gy] using Subgroup.mul_mem _
          (Subgroup.mul_mem _ (Subgroup.inv_mem _ (gy_mem_subL (by omega))) hg)
          (gy_mem_subL (by omega))
    · intro u v hu hv g hg
      have hcalc : u * v * g * (u * v)⁻¹ = u * (v * g * v⁻¹) * u⁻¹ := by group
      rw [hcalc]
      exact hu _ (hv g hg)
  exact ⟨fun g hg w => hconj w g hg⟩

private lemma exists_zpow_subL {N : ℕ} (hN : 2 ≤ N) (w : F2) :
    ∃ k : ℤ, w * (gx ^ k)⁻¹ ∈ subL N := by
  have hnorm := subL_normal hN
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · intro i
    fin_cases i
    · exact ⟨1, by simp [gx]⟩
    · exact ⟨0, by simpa [gy] using gy_mem_subL (by omega)⟩
  · intro i _
    fin_cases i
    · exact ⟨-1, by simp [gx]⟩
    · exact ⟨0, by simpa [gy] using Subgroup.inv_mem _ (gy_mem_subL (by omega))⟩
  · rintro u v ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have hcalc : u * v * (gx ^ (k₁ + k₂))⁻¹ =
        (u * (gx ^ k₁)⁻¹) * (gx ^ k₁ * (v * (gx ^ k₂)⁻¹) * (gx ^ k₁)⁻¹) := by
      rw [zpow_add, mul_inv_rev]
      group
    rw [hcalc]
    exact Subgroup.mul_mem _ hk₁ (hnorm.conj_mem _ hk₂ (gx ^ k₁))

private lemma ker_le_subL {N : ℕ} (hN : 2 ≤ N) : (αF N).ker ≤ subL N := by
  intro w hw
  rcases exists_zpow_subL hN w with ⟨k, hk⟩
  have hk_ker : w * (gx ^ k)⁻¹ ∈ (αF N).ker := subL_le_ker N hk
  have hxk_ker : gx ^ k ∈ (αF N).ker := by
    have h1 : (w * (gx ^ k)⁻¹)⁻¹ * w ∈ (αF N).ker :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ hk_ker) hw
    have h2 : (w * (gx ^ k)⁻¹)⁻¹ * w = gx ^ k := by group
    simpa [h2] using h1
  have hz : (k : ZMod N) = 0 := by
    have h1 : αF N (gx ^ k) = 1 := hxk_ker
    rw [αF_gx_zpow] at h1
    exact h1
  have hdvd : (N : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k N).mp hz
  rcases hdvd with ⟨t, rfl⟩
  have hxk_mem : gx ^ ((N : ℤ) * t) ∈ subL N := by
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.zpow_mem _ (gx_pow_mem_subL N) t
  have hre : (w * (gx ^ ((N : ℤ) * t))⁻¹) * gx ^ ((N : ℤ) * t) = w := by group
  rw [← hre]
  exact Subgroup.mul_mem _ hk hxk_mem

private lemma chainH_generated_by_le (n : ℕ) :
    ∃ s : Finset (chainH n), s.card ≤ 2 ^ (n + 1) + 1 ∧
      Subgroup.closure (s : Set (chainH n)) = ⊤ := by
  classical
  let N := 2 ^ (n + 1)
  have hN : 2 ≤ N := by
    change 2 ≤ 2 ^ (n + 1)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
  have hmem : ∀ g ∈ genFinset N, π g ∈ chainH n := by
    intro g hg
    have hgL : g ∈ subL N := Subgroup.subset_closure hg
    have hgK : g ∈ (αF N).ker := subL_le_ker N hgL
    exact hgK
  let liftGen : {g // g ∈ genFinset N} → chainH n := fun g => ⟨π g.1, hmem g.1 g.2⟩
  let s : Finset (chainH n) := (genFinset N).attach.image liftGen
  refine ⟨s, ?_, ?_⟩
  · calc s.card ≤ (genFinset N).attach.card := Finset.card_image_le
      _ = (genFinset N).card := Finset.card_attach
      _ ≤ ((Finset.range N).image genConj).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.range N).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = N + 1 := by simp
  · rw [eq_top_iff]
    rintro ⟨q, hq⟩ _
    rcases π_surjective q with ⟨w, rfl⟩
    have hwK : w ∈ (αF N).ker := hq
    have hwL : w ∈ subL N := ker_le_subL hN hwK
    have hcl : ∀ u, u ∈ subL N → ∀ hu : π u ∈ chainH n,
        (⟨π u, hu⟩ : chainH n) ∈ Subgroup.closure (s : Set (chainH n)) := by
      intro u hu
      refine Subgroup.closure_induction
        (p := fun v _ => ∀ hv : π v ∈ chainH n,
          (⟨π v, hv⟩ : chainH n) ∈ Subgroup.closure (s : Set (chainH n)))
        ?_ ?_ ?_ ?_ hu
      · intro v hv hv'
        apply Subgroup.subset_closure
        simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
          true_and]
        exact ⟨⟨v, hv⟩, Subtype.ext rfl⟩
      · intro hv
        have heq : (⟨π 1, hv⟩ : chainH n) = 1 := Subtype.ext (map_one π)
        rw [heq]
        exact Subgroup.one_mem _
      · intro u₁ u₂ hu₁ hu₂ ih₁ ih₂ h12
        have hm₁ : π u₁ ∈ chainH n := subL_le_ker N hu₁
        have hm₂ : π u₂ ∈ chainH n := subL_le_ker N hu₂
        have heq : (⟨π (u₁ * u₂), h12⟩ : chainH n) = ⟨π u₁, hm₁⟩ * ⟨π u₂, hm₂⟩ :=
          Subtype.ext (map_mul π u₁ u₂)
        rw [heq]
        exact Subgroup.mul_mem _ (ih₁ hm₁) (ih₂ hm₂)
      · intro u₁ hu₁ ih₁ h1
        have hm₁ : π u₁ ∈ chainH n := subL_le_ker N hu₁
        have heq : (⟨π u₁⁻¹, h1⟩ : chainH n) = (⟨π u₁, hm₁⟩ : chainH n)⁻¹ :=
          Subtype.ext (map_inv π u₁)
        rw [heq]
        exact Subgroup.inv_mem _ (ih₁ hm₁)
    exact hcl w hwL hq

private lemma minGenCount_chainH_le (n : ℕ) :
    OMA.S_mo_167585.minGenCount (chainH n) ≤ 2 ^ (n + 1) + 1 := by
  rcases chainH_generated_by_le n with ⟨s, hcard, hcl⟩
  exact le_trans (Nat.sInf_le ⟨s, rfl, hcl⟩) hcard

/-! ### Part 5: Metabelian wreath product and lower bound `2 ^ (n + 1) + 1 ≤ minGenCount (chainH n)` -/

private def castMod (N : ℕ) : ZMod (2 * N) →+ ZMod N :=
  (ZMod.castHom (dvd_mul_left N 2) (ZMod N)).toAddMonoidHom

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private structure Wreath (N : ℕ) where
  fn : ZMod N → ZMod 2
  shift : ZMod (2 * N)

private lemma Wreath.ext {N : ℕ} {a b : Wreath N}
    (h1 : a.fn = b.fn) (h2 : a.shift = b.shift) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨h1, h2⟩

private instance (N : ℕ) : Group (Wreath N) where
  mul a b := ⟨fun i => a.fn i + b.fn (i - castMod N a.shift), a.shift + b.shift⟩
  one := ⟨0, 0⟩
  inv a := ⟨fun i => a.fn (i + castMod N a.shift), -a.shift⟩
  mul_assoc a b c := by
    apply Wreath.ext
    · funext i
      change (a.fn i + b.fn (i - castMod N a.shift)) + c.fn (i - castMod N (a.shift + b.shift)) =
        a.fn i + (b.fn (i - castMod N a.shift) + c.fn (i - castMod N a.shift - castMod N b.shift))
      rw [map_add, sub_sub, add_assoc]
    · exact add_assoc _ _ _
  one_mul a := by
    apply Wreath.ext
    · funext i
      change (0 : ZMod 2) + a.fn (i - castMod N 0) = a.fn i
      simp
    · exact zero_add _
  mul_one a := by
    apply Wreath.ext
    · funext i
      change a.fn i + (0 : ZMod 2) = a.fn i
      simp
    · exact add_zero _
  inv_mul_cancel a := by
    apply Wreath.ext
    · funext i
      change a.fn (i + castMod N a.shift) + a.fn (i - castMod N (-a.shift)) = (0 : ZMod 2)
      rw [map_neg, sub_neg_eq_add, zmod2_add_self]
    · exact neg_add_cancel _

private def wreathSnd (N : ℕ) : Wreath N →* Multiplicative (ZMod (2 * N)) where
  toFun w := Multiplicative.ofAdd w.shift
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma derivedSeries_wreath_two (N : ℕ) : derivedSeries (Wreath N) 2 = ⊥ := by
  rw [eq_bot_iff, derivedSeries_succ, Subgroup.commutator_le]
  intro u hu v hv
  have hu0 : u.shift = 0 :=
    derivedSeries_le_ker_of_comm (wreathSnd N) (le_refl 1) hu
  have hv0 : v.shift = 0 :=
    derivedSeries_le_ker_of_comm (wreathSnd N) (le_refl 1) hv
  have hcomm : u * v = v * u := by
    apply Wreath.ext
    · funext i
      change u.fn i + v.fn (i - castMod N u.shift) = v.fn i + u.fn (i - castMod N v.shift)
      rw [hu0, hv0, map_zero, sub_zero, add_comm]
    · change u.shift + v.shift = v.shift + u.shift
      rw [add_comm]
  change u * v * u⁻¹ * v⁻¹ = 1
  rw [hcomm]
  group

private def wreathC (N : ℕ) : Wreath N →* Multiplicative (ZMod N) where
  toFun w := Multiplicative.ofAdd (castMod N w.shift)
  map_one' := by
    change Multiplicative.ofAdd (castMod N 0) = Multiplicative.ofAdd 0
    rw [map_zero]
  map_mul' a b := by
    change Multiplicative.ofAdd (castMod N (a.shift + b.shift)) =
      Multiplicative.ofAdd (castMod N a.shift + castMod N b.shift)
    rw [map_add]

private lemma ker_castMod_cases {N : ℕ} [NeZero N] {a : ZMod (2 * N)}
    (ha : castMod N a = 0) : a = 0 ∨ a = (N : ZMod (2 * N)) := by
  have : NeZero (2 * N) := ⟨mul_ne_zero (by norm_num) (NeZero.ne N)⟩
  have hval : a.val < 2 * N := ZMod.val_lt a
  have hcast : ((a.val : ℕ) : ZMod N) = 0 := by
    have h1 : castMod N ((a.val : ℕ) : ZMod (2 * N)) = ((a.val : ℕ) : ZMod N) := by
      simp [castMod]
    rw [← h1, ZMod.natCast_zmod_val, ha]
  have hdvd : N ∣ a.val := (ZMod.natCast_eq_zero_iff a.val N).mp hcast
  rcases hdvd with ⟨q, hq⟩
  have hq2 : q < 2 := by nlinarith [NeZero.pos N]
  have hq01 : q = 0 ∨ q = 1 := by omega
  rcases hq01 with rfl | rfl
  · left
    have hv : a.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val a, hv, Nat.cast_zero]
  · right
    have hv : a.val = N := by omega
    rw [← ZMod.natCast_zmod_val a, hv]

private lemma natCast_N_ne_zero {N : ℕ} [NeZero N] : ((N : ℕ) : ZMod (2 * N)) ≠ 0 := by
  intro h
  have hdvd : 2 * N ∣ N := (ZMod.natCast_eq_zero_iff N (2 * N)).mp h
  have hle : 2 * N ≤ N := Nat.le_of_dvd (NeZero.pos N) hdvd
  have hpos := NeZero.pos N
  omega

private lemma natCast_N_add_self (N : ℕ) :
    ((N : ℕ) : ZMod (2 * N)) + ((N : ℕ) : ZMod (2 * N)) = 0 := by
  rw [← Nat.cast_add, show N + N = 2 * N by omega, ZMod.natCast_self]

private abbrev ElemTarget (N : ℕ) : Type := Multiplicative ((ZMod N → ZMod 2) × ZMod 2)

private noncomputable def toElemTarget (N : ℕ) [NeZero N] :
    (wreathC N).ker →* ElemTarget N where
  toFun w := Multiplicative.ofAdd (w.1.fn, if w.1.shift = 0 then (0 : ZMod 2) else 1)
  map_one' := by
    change Multiplicative.ofAdd ((0 : ZMod N → ZMod 2), if (0 : ZMod (2 * N)) = 0 then 0 else 1) =
      Multiplicative.ofAdd (0, 0)
    simp
  map_mul' u v := by
    have hu : castMod N u.1.shift = 0 := u.2
    have hv : castMod N v.1.shift = 0 := v.2
    change Multiplicative.ofAdd
      ((fun i => u.1.fn i + v.1.fn (i - castMod N u.1.shift)),
        if u.1.shift + v.1.shift = 0 then (0 : ZMod 2) else 1) =
      Multiplicative.ofAdd
        (u.1.fn + v.1.fn,
          (if u.1.shift = 0 then (0 : ZMod 2) else 1) +
            (if v.1.shift = 0 then (0 : ZMod 2) else 1))
    congr 1
    ext1
    · funext i
      simp [hu]
    · rcases ker_castMod_cases hu with hu0 | huN <;>
      rcases ker_castMod_cases hv with hv0 | hvN
      · simp [hu0, hv0]
      · simp [hu0, hvN, natCast_N_ne_zero]
      · simp [huN, hv0, natCast_N_ne_zero]
      · simp [huN, hvN, natCast_N_ne_zero, natCast_N_add_self, zmod2_add_self]

private noncomputable def φF (N : ℕ) : F2 →* Wreath N :=
  FreeGroup.lift (fun i =>
    if i = 0 then (⟨0, 1⟩ : Wreath N)
    else (⟨fun j => if j = 0 then 1 else 0, 0⟩ : Wreath N))

private noncomputable def φQ (N : ℕ) : Q2 →* Wreath N :=
  QuotientGroup.lift (derivedSeries F2 2) (φF N) (by
    intro w hw
    change φF N w = 1
    have hmem : φF N w ∈ (derivedSeries F2 2).map (φF N) := ⟨w, hw, rfl⟩
    have hbot : φF N w ∈ (⊥ : Subgroup (Wreath N)) :=
      derivedSeries_wreath_two N ▸ map_derivedSeries_le (φF N) 2 hmem
    exact Subgroup.mem_bot.mp hbot)

private lemma φF_gx_pow (N k : ℕ) : φF N (gx ^ k) = ⟨0, (k : ZMod (2 * N))⟩ := by
  induction k with
  | zero =>
      simp only [pow_zero, map_one, Nat.cast_zero]
      rfl
  | succ k ih =>
      rw [pow_succ, map_mul, ih]
      have hgx : φF N gx = ⟨0, 1⟩ := by simp [φF, gx]
      rw [hgx]
      apply Wreath.ext
      · funext i
        change (0 : ZMod 2) + (0 : ZMod 2) = 0
        simp
      · change (k : ZMod (2 * N)) + 1 = ((k + 1 : ℕ) : ZMod (2 * N))
        simp

private lemma φF_genConj (N j : ℕ) :
    φF N (genConj j) = ⟨fun i => if i = (j : ZMod N) then 1 else 0, 0⟩ := by
  have h1 : φF N (gx ^ j) = ⟨0, (j : ZMod (2 * N))⟩ := φF_gx_pow N j
  have h2 : φF N gy = ⟨fun i => if i = 0 then 1 else 0, 0⟩ := by simp [φF, gy]
  have hcast : castMod N (j : ZMod (2 * N)) = (j : ZMod N) := by simp [castMod]
  simp only [genConj, map_mul, map_inv, h1, h2]
  apply Wreath.ext
  · funext i
    change ((0 : ZMod 2) + (if i - castMod N (j : ZMod (2 * N)) = 0 then (1 : ZMod 2) else 0)) +
        (0 : ZMod 2) = if i = (j : ZMod N) then 1 else 0
    simp only [zero_add, add_zero, hcast, sub_eq_zero]
  · change ((j : ZMod (2 * N)) + 0) + -(j : ZMod (2 * N)) = 0
    simp

private lemma wreathC_comp_φQ (N : ℕ) (q : Q2) : wreathC N (φQ N q) = αQ N q := by
  rcases π_surjective q with ⟨w, rfl⟩
  change wreathC N (φF N w) = αF N w
  have hhom : (wreathC N).comp (φF N) = αF N := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change wreathC N (φF N gx) = αF N gx
      rw [αF_gx]
      have hgx : φF N gx = ⟨0, 1⟩ := by simp [φF, gx]
      rw [hgx]
      change Multiplicative.ofAdd ((ZMod.castHom (dvd_mul_left N 2) (ZMod N)) 1) =
        Multiplicative.ofAdd 1
      rw [map_one]
    · change wreathC N (φF N gy) = αF N gy
      rw [αF_gy]
      have hgy : φF N gy = ⟨fun j => if j = 0 then 1 else 0, 0⟩ := by simp [φF, gy]
      rw [hgy]
      change Multiplicative.ofAdd (castMod N 0) = 1
      rw [map_zero]
      rfl
  exact congrArg (fun f => f w) hhom

private lemma minGenCount_chainH_ge (n : ℕ) :
    2 ^ (n + 1) + 1 ≤ OMA.S_mo_167585.minGenCount (chainH n) := by
  classical
  let N := 2 ^ (n + 1)
  have : NeZero N := ⟨by positivity⟩
  let φH : chainH n →* (wreathC N).ker :=
    { toFun := fun g => ⟨φQ N g.1, by
        change wreathC N (φQ N g.1) = 1
        rw [wreathC_comp_φQ]
        exact g.2⟩
      map_one' := Subtype.ext (map_one (φQ N))
      map_mul' := fun a b => Subtype.ext (map_mul (φQ N) a.1 b.1) }
  let ψH : chainH n →* ElemTarget N := (toElemTarget N).comp φH
  have hsurj : Function.Surjective ψH := by
    have hbit : Multiplicative.ofAdd ((0 : ZMod N → ZMod 2), (1 : ZMod 2)) ∈ ψH.range := by
      have hg : π (gx ^ N) ∈ chainH n := by
        change αQ N (π (gx ^ N)) = 1
        rw [αQ_π, αF_gx_pow, ZMod.natCast_self]
        rfl
      refine ⟨⟨π (gx ^ N), hg⟩, ?_⟩
      change Multiplicative.ofAdd ((φF N (gx ^ N)).fn,
        if (φF N (gx ^ N)).shift = 0 then (0 : ZMod 2) else 1) = _
      rw [φF_gx_pow]
      simp [natCast_N_ne_zero]
    have hbasis : ∀ j : ZMod N,
        Multiplicative.ofAdd ((fun i => if i = j then (1 : ZMod 2) else 0), (0 : ZMod 2)) ∈
          ψH.range := by
      intro j
      have hg : π (genConj j.val) ∈ chainH n := by
        change αQ N (π (genConj j.val)) = 1
        rw [αQ_π]
        simp [genConj, map_mul, map_inv, αF_gy]
      refine ⟨⟨π (genConj j.val), hg⟩, ?_⟩
      change Multiplicative.ofAdd ((φF N (genConj j.val)).fn,
        if (φF N (genConj j.val)).shift = 0 then (0 : ZMod 2) else 1) = _
      rw [φF_genConj, ZMod.natCast_zmod_val]
      simp
    intro target
    rcases target with ⟨f, b⟩
    have hf_mem : Multiplicative.ofAdd (f, (0 : ZMod 2)) ∈ ψH.range := by
      have hsum :
          (∑ j : ZMod N,
            if f j = 0 then ((0 : ZMod N → ZMod 2), (0 : ZMod 2))
            else ((fun i => if i = j then (1 : ZMod 2) else 0), (0 : ZMod 2))) =
          (f, (0 : ZMod 2)) := by
        ext1
        · funext i
          rw [Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single i]
          · split_ifs with hfi
            · simp [hfi]
            · have hv : f i = 0 ∨ f i = 1 := by
                generalize f i = z
                fin_cases z
                · left; rfl
                · right; rfl
              rcases hv with h0 | h1
              · exact absurd h0 hfi
              · simp [h1]
          · intro j _ hji
            split_ifs <;> simp [Ne.symm hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        · rw [Prod.snd_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs <;> rfl
      have hprod :
          (∏ j : ZMod N,
            if f j = 0 then (1 : ElemTarget N)
            else Multiplicative.ofAdd
              ((fun i => if i = j then (1 : ZMod 2) else 0), (0 : ZMod 2))) =
          Multiplicative.ofAdd (f, (0 : ZMod 2)) := by
        rw [← hsum, ofAdd_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      rw [← hprod]
      refine Subgroup.prod_mem _ fun j _ => ?_
      split_ifs
      · exact Subgroup.one_mem _
      · exact hbasis j
    have hb_mem : Multiplicative.ofAdd ((0 : ZMod N → ZMod 2), b) ∈ ψH.range := by
      fin_cases b
      · exact Subgroup.one_mem _
      · exact hbit
    have hmul :
        Multiplicative.ofAdd (f, (0 : ZMod 2)) *
          Multiplicative.ofAdd ((0 : ZMod N → ZMod 2), b) =
        Multiplicative.ofAdd (f, b) := by
      change Multiplicative.ofAdd ((f + 0), ((0 : ZMod 2) + b)) = _
      simp
    have hmem : Multiplicative.ofAdd (f, b) ∈ ψH.range := by
      rw [← hmul]
      exact Subgroup.mul_mem _ hf_mem hb_mem
    exact hmem
  have h2 : ∀ a : ElemTarget N, a * a = 1 := by
    rintro ⟨f, b⟩
    change Multiplicative.ofAdd (f + f, b + b) = Multiplicative.ofAdd (0, 0)
    congr 1
    ext1
    · funext i
      exact zmod2_add_self (f i)
    · exact zmod2_add_self b
  have hcard : 2 ^ (N + 1) ≤ Fintype.card (ElemTarget N) := by
    simp [Fintype.card_prod, ZMod.card, pow_succ]
  rcases chainH_generated_by_le n with ⟨s, _, hcl⟩
  exact le_minGenCount_of_surj_elem_abelian_two h2 ψH hsurj hcard ⟨s, hcl⟩

private lemma minGenCount_chainH (n : ℕ) :
    OMA.S_mo_167585.minGenCount (chainH n) = 2 ^ (n + 1) + 1 :=
  le_antisymm (minGenCount_chainH_le n) (minGenCount_chainH_ge n)

end MO167585

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167585.main) := by
  intro hmain
  rcases hmain 2 2 (le_refl 2) (by norm_num) MO167585.chainH
    MO167585.chainH_finiteIndex MO167585.chainH_strictAnti with ⟨n, hviol⟩
  apply hviol
  rw [MO167585.minGenCount_chainH, MO167585.chainH_index, MO167585.minGenCount_Q2]
  push_cast
  ring
